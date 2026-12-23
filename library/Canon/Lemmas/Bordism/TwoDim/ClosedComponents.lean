/-
The partition function of a closed surface with several components.
-/
import Canon.Bordism.PartitionFunction
import Canon.Lemmas.Bordism.HandledForest
import Canon.Lemmas.Surface.BordismModel
import Canon.Lemmas.Surface.TypeCompact
import Canon.Lemmas.Surface.TypeGenus

/-!
# Partition functions of closed surfaces with several components

A topological quantum field theory takes the disjoint union of closed manifolds to the product of
their partition functions.  In dimension two the partition function of a closed surface is therefore
the product of those of its components, and these depend only on the genera.

## Main results

* `BordismB.TQFT.partitionFunction_of_isGluing`: two closed manifolds next to each other.
* `BordismB.TQFT.partitionFunction_eq_prod_genus`: the product over the components of a surface.
* `BordismB.TQFT.partitionFunction_eq_prod`: the disjoint union of given closed surfaces.
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory

noncomputable section

universe u

namespace BordismB

open ClosedOrientedManifold

section Genus

variable {M N M' N' : ClosedOrientedManifold 1} {R : Type*} [CommMonoid R] (f : ℕ → R)

/-- The genera of the components of a surface do not depend on the labels of its ends. -/
theorem genus_connectedComponentsEquiv {W : BordismB M N} {W' : BordismB M' N'}
    (ψ : W.carrier ≃ₜ W'.carrier) (c : ConnectedComponents W.carrier) :
    genus W' (ψ.connectedComponentsEquiv c) = genus W c := by
  refine ((isTyped W' _).of_homeomorph (ψ.subtype fun x => ?_).symm).genus_unique (isTyped W c)
  exact (ψ.connectedComponentsEquiv.apply_eq_iff_eq (x := ConnectedComponents.mk x)).symm

/-- The components of a gluing along the empty manifold are those of the two surfaces, with their
genera. -/
theorem prod_genus_of_isGluing {W₁ : BordismB M (𝟙_ (ClosedOrientedManifold 1))}
    {W₂ : BordismB (𝟙_ _) N} {X : BordismB M N} {j₁ : W₁.carrier → X.carrier}
    {j₂ : W₂.carrier → X.carrier} (h : IsGluing W₁ W₂ X j₁ j₂) :
    ∏ c, f (genus X c) = (∏ c, f (genus W₁ c)) * ∏ c, f (genus W₂ c) := by
  have hb : Function.Bijective (Sum.elim j₁ j₂) := by
    refine ⟨Function.Injective.sumElim h.injective_left h.injective_right fun x y e => ?_,
      fun x => ?_⟩
    · obtain ⟨p, -⟩ := (h.eq_iff x y).1 e
      exact isEmptyElim (α := (ClosedOrientedManifold.empty 1).carrier) p
    · obtain ⟨y, rfl⟩ | ⟨y, rfl⟩ := h.range_union.ge (Set.mem_univ x)
      exacts [⟨.inl y, rfl⟩, ⟨.inr y, rfl⟩]
  let ψ : (W₁.sum W₂).carrier ≃ₜ X.carrier :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hb)
      (h.continuous_left.sumElim h.continuous_right)
  calc ∏ c, f (genus X c) = ∏ c, f (genus (W₁.sum W₂) c) :=
        (Fintype.prod_equiv ψ.connectedComponentsEquiv _ _ fun c =>
          congrArg f (genus_connectedComponentsEquiv ψ c).symm).symm
    _ = ∏ v, f (Sum.elim (genus W₁) (genus W₂) v) := by
        refine (Fintype.prod_equiv (sumCompEquiv W₁ W₂) _ _ fun v => ?_).symm
        obtain c | c := v <;> obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
        exacts [congrArg f (genus_sum_inl W₁ W₂ x).symm, congrArg f (genus_sum_inr W₁ W₂ x).symm]
    _ = _ := Fintype.prod_sum_type _

/-- The components of a disjoint union of surfaces are these surfaces, with their genera. -/
theorem prod_genus_of_sigma (W : BordismB M N) {ι : Type*} [Fintype ι] {S : ι → Type*}
    [∀ i, TopologicalSpace (S i)] {g n : ι → ℕ} (hS : ∀ i, Surface.IsOfType (S i) (g i) (n i) 0)
    (e : (Σ i, S i) ≃ₜ W.carrier) : ∏ c, f (genus W c) = ∏ i, f (g i) := by
  have := fun i => (hS i).connectedSpace
  have hm : ∀ i (x : S i), connectedComponent (⟨i, x⟩ : Σ i, S i) = Set.range (Sigma.mk i) :=
    fun i x => ((isPreconnected_range continuous_sigmaMk).subset_connectedComponent
      ⟨x, rfl⟩).antisymm' (isClopen_range_sigmaMk.connectedComponent_subset ⟨x, rfl⟩)
  have x : ∀ i, S i := fun i => Classical.arbitrary _
  have hx : ∀ i y, ConnectedComponents.mk (⟨i, y⟩ : Σ i, S i) = ConnectedComponents.mk ⟨i, x i⟩ :=
    fun i y => ConnectedComponents.coe_eq_coe.2 ((hm i y).trans (hm i _).symm)
  refine (Fintype.prod_bijective (fun i => ConnectedComponents.mk (e ⟨i, x i⟩)) ⟨fun i j h => ?_,
    fun c => ?_⟩ _ _ fun i => congrArg f ?_).symm
  · have h := ConnectedComponents.coe_eq_coe'.1 (e.connectedComponentsEquiv.injective h)
    rw [hm] at h
    obtain ⟨y, hy⟩ := h
    exact (congrArg Sigma.fst hy).symm
  · obtain ⟨w, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨⟨i, y⟩, rfl⟩ := e.surjective w
    exact ⟨i, congrArg e.connectedComponentsEquiv (hx i y).symm⟩
  · refine ((hS i).of_homeomorph (Topology.IsOpenEmbedding.sigmaMk.toIsEmbedding.toHomeomorph.trans
      (e.subtype fun p => ?_))).genus_unique (isTyped W _)
    rw [← hm i (x i), ← ConnectedComponents.coe_eq_coe']
    exact (e.connectedComponentsEquiv.apply_eq_iff_eq (x := ConnectedComponents.mk p)).symm

end Genus

namespace TQFT

section General

variable {m : ℕ} {k : Type u} [CommRing k] (Z : TQFT m (ModuleCat.{u} k))

/-- Equivalent closed manifolds have the same partition function. -/
theorem partitionFunction_congr {W W' : BordismB (𝟙_ (ClosedOrientedManifold m)) (𝟙_ _)}
    (h : W.Equiv W') : Z.partitionFunction W = Z.partitionFunction W' := by
  rw [partitionFunction, partitionFunction, Hom.mk_eq_mk_iff.2 h]

/-- The empty manifold has the partition function `1`. -/
theorem partitionFunction_of_mk_eq_id {W : BordismB (𝟙_ (ClosedOrientedManifold m)) (𝟙_ _)}
    (h : (Hom.mk W : 𝟙_ (ClosedOrientedManifold m) ⟶ 𝟙_ (ClosedOrientedManifold m)) =
      𝟙 (𝟙_ (ClosedOrientedManifold m))) : Z.partitionFunction W = 1 := by
  have : Functor.LaxMonoidal.ε Z.toFunctor ≫
      Z.map (Hom.mk W : 𝟙_ (ClosedOrientedManifold m) ⟶ 𝟙_ (ClosedOrientedManifold m)) ≫
        Functor.OplaxMonoidal.η Z.toFunctor = 𝟙 _ := by
    rw [h, CategoryTheory.Functor.map_id, Category.id_comp, Functor.Monoidal.ε_η]
  exact congrArg (fun f : 𝟙_ (ModuleCat.{u} k) ⟶ 𝟙_ (ModuleCat.{u} k) => f.hom (1 : k)) this

/-- Two closed manifolds next to each other are a gluing along the empty manifold, and its partition
function is the **product** of theirs. -/
theorem partitionFunction_of_isGluing {W₁ W₂ X : BordismB (𝟙_ (ClosedOrientedManifold m)) (𝟙_ _)}
    {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier} (h : IsGluing W₁ W₂ X j₁ j₂) :
    Z.partitionFunction X = Z.partitionFunction W₁ * Z.partitionFunction W₂ := by
  have e : ((Hom.mk W₁ : 𝟙_ (ClosedOrientedManifold m) ⟶ 𝟙_ (ClosedOrientedManifold m)) ≫
      (Hom.mk W₂ : 𝟙_ (ClosedOrientedManifold m) ⟶ 𝟙_ (ClosedOrientedManifold m)) :
        𝟙_ (ClosedOrientedManifold m) ⟶ 𝟙_ (ClosedOrientedManifold m)) = Hom.mk X :=
    Hom.mk_comp_mk_eq_of_isGluing h
  let φ : BordismB (𝟙_ (ClosedOrientedManifold m)) (𝟙_ _) →
      (𝟙_ (ModuleCat.{u} k) ⟶ 𝟙_ (ModuleCat.{u} k)) := fun W =>
    Functor.LaxMonoidal.ε Z.toFunctor ≫
      Z.map (Hom.mk W : 𝟙_ (ClosedOrientedManifold m) ⟶ 𝟙_ (ClosedOrientedManifold m)) ≫
        Functor.OplaxMonoidal.η Z.toFunctor
  have hφ : φ X = φ W₁ ≫ φ W₂ := by
    simp only [φ]
    rw [← e, Functor.map_comp]
    simp
  have hl : ∀ x : k, (φ W₂).hom x = (φ W₂).hom (1 : k) * x := fun x => by
    have := (φ W₂).hom.map_smul x (1 : k)
    rw [smul_eq_mul, mul_one] at this
    exact this.trans (mul_comm _ _)
  change (φ X).hom (1 : k) = (φ W₁).hom (1 : k) * (φ W₂).hom (1 : k)
  rw [hφ]
  exact (hl _).trans (mul_comm _ _)

end General

variable {k : Type u} [CommRing k] (Z : TQFT 1 (ModuleCat.{u} k)) {f : ℕ → k}

/-- **The partition function of a closed surface is the product over its components**: if a
connected closed surface of genus `g` has the value `f g`, then every closed surface has the product
of the values of the genera of its components. -/
theorem partitionFunction_eq_prod_genus
    (hf : ∀ g (W : BordismB (𝟙_ (ClosedOrientedManifold 1)) (𝟙_ _)),
      Surface.IsOfType W.carrier g 0 0 → Z.partitionFunction W = f g)
    (W : BordismB (𝟙_ (ClosedOrientedManifold 1)) (𝟙_ _)) :
    Z.partitionFunction W = ∏ c, f (genus W c) := by
  suffices H : ∀ {X : ClosedOrientedManifold 1} {a : 𝟙_ (ClosedOrientedManifold 1) ⟶ X},
      IsHandledForest a → ∀ {φ : X ≅ 𝟙_ (ClosedOrientedManifold 1)}, IsGeometric φ →
      ∀ W : BordismB (𝟙_ (ClosedOrientedManifold 1)) (𝟙_ _),
        (Hom.mk W : 𝟙_ (ClosedOrientedManifold 1) ⟶ 𝟙_ (ClosedOrientedManifold 1)) = a ≫ φ.hom →
          Z.partitionFunction W = ∏ c, f (genus W c) from
    H (isHandledForest_mk W) (isGeometric_refl _) W
      (Category.comp_id (obj := ClosedOrientedManifold 1) _).symm
  intro X a ha
  induction ha with
  | unit =>
    rintro _ ⟨d, hd, rfl⟩ W hW
    replace hW : (Hom.mk W : 𝟙_ (ClosedOrientedManifold 1) ⟶ 𝟙_ (ClosedOrientedManifold 1)) =
        𝟙 (𝟙_ (ClosedOrientedManifold 1)) :=
      (hW.trans (Category.id_comp _)).trans <| Hom.ofDiffeo_congr hd (preserves_refl _) fun y =>
        isEmptyElim (α := (ClosedOrientedManifold.empty 1).carrier) y
    have hc := Hom.compCount_mk W
    rw [hW, Hom.compCount_id, card_circles_unit, eq_comm, Fintype.card_eq_zero_iff] at hc
    rw [Z.partitionFunction_of_mk_eq_id hW, Fintype.prod_empty]
  | @tree Y g h k hg ih =>
    intro φ hφ W hW
    have := hφ.card_circles_eq
    rw [card_circles_tensorObj, card_circles_tensorPow_circle, card_circles_unit] at this
    omega
  | @closed Y g h hg ih =>
    intro φ hφ W hW
    obtain ⟨W₁, h₁⟩ := Hom.exists_rep (closedSurface h)
    obtain ⟨W₂, h₂⟩ := Hom.exists_rep (g ≫ φ.hom)
    obtain ⟨X, j₁, j₂, hX⟩ := exists_isGluing W₁ W₂
    have hXW : X.Equiv W := Hom.mk_eq_mk_iff.1 <| (Hom.mk_comp_mk_eq_of_isGluing hX).symm.trans
      (by rw [h₁, h₂]; exact ((Category.assoc _ _ _).symm.trans hW.symm))
    have hc := Hom.compCount_mk W₁
    have hs := Hom.genusSum_mk W₁
    rw [h₁, compCount_closedSurface, eq_comm] at hc
    rw [h₁, genusSum_closedSurface] at hs
    have := connectedSpace_of_card_connectedComponents_eq_one W₁ hc
    obtain ⟨c₀, hc₀⟩ := Fintype.card_eq_one_iff.1 hc
    have hu : (Finset.univ : Finset (ConnectedComponents W₁.carrier)) = {c₀} :=
      Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_univ _, fun c _ => hc₀ c⟩
    rw [hu, Finset.sum_singleton] at hs
    have ht := isOfType_carrier_of_connectedSpace W₁ c₀
    rw [card_circles_unit, ← hs] at ht
    obtain ⟨ψ, -, -⟩ := hXW.exists_homeomorph
    rw [← Z.partitionFunction_congr hXW, Z.partitionFunction_of_isGluing hX, hf h W₁ ht,
      ih hφ W₂ h₂, ← Fintype.prod_equiv ψ.connectedComponentsEquiv _ _ fun c =>
        congrArg f (genus_connectedComponentsEquiv ψ c).symm, prod_genus_of_isGluing f hX, hu,
      Finset.prod_singleton, ← hs]
  | @iso X X' f φ hφ hf ih =>
    intro ψ hψ W hW
    exact ih (hφ.trans hψ) W (hW.trans (Category.assoc _ _ _))

/-- **The partition function of a disjoint union of closed surfaces**: if a connected closed surface
of genus `g` has the value `f g`, then the disjoint union of closed surfaces of the genera `g i` has
the product of the values `f (g i)`. -/
theorem partitionFunction_eq_prod
    (hf : ∀ g (W : BordismB (𝟙_ (ClosedOrientedManifold 1)) (𝟙_ _)),
      Surface.IsOfType W.carrier g 0 0 → Z.partitionFunction W = f g)
    {ι : Type*} [Fintype ι] {S : ι → Type*} [∀ i, TopologicalSpace (S i)] {g : ι → ℕ}
    (hS : ∀ i, Surface.IsOfType (S i) (g i) 0 0)
    (W : BordismB (𝟙_ (ClosedOrientedManifold 1)) (𝟙_ _)) (e : (Σ i, S i) ≃ₜ W.carrier) :
    Z.partitionFunction W = ∏ i, f (g i) :=
  (Z.partitionFunction_eq_prod_genus hf W).trans (prod_genus_of_sigma f W hS e)

end TQFT

end BordismB

end
