import Canon.AlgebraicTopology.Quasicategory.InnerFibration
import Canon.AlgebraicTopology.SimplicialSet.Marked
import Canon.Lemmas.FoundationalLemmas.Joyal.Isofibration
import Canon.Lemmas.InfinityCat.RelativeLocalization.FibreInvariants
import Canon.Lemmas.InfinityCat.LocalizationDeformation
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Data.ZMod.Defs
import Canon.AlgebraicTopology.Quasicategory.Correspondence

universe u

open CategoryTheory Limits Simplicial

namespace SSet.InnerFibrationSanity

/-- The cyclic group of order two, written multiplicatively. -/
abbrev G : Type := Multiplicative (ZMod 2)

/-- The generator of `G`. -/
def σ : G := Multiplicative.ofAdd 1

/-- The generator of `G` is not the identity. -/
lemma σ_ne_one : σ ≠ 1 := by decide

/-- The generator of `G` is an involution. -/
lemma σ_mul_σ : σ * σ = 1 := by decide

/-- The automorphism `σ` of the object of `B(ℤ/2)`. -/
def σIso : SingleObj.star G ≅ SingleObj.star G where
  hom := σ
  inv := σ
  hom_inv_id := by rw [SingleObj.comp_as_mul, SingleObj.id_as_one]; exact σ_mul_σ
  inv_hom_id := by rw [SingleObj.comp_as_mul, SingleObj.id_as_one]; exact σ_mul_σ

/-- The functor from the point to `B(ℤ/2)`. -/
def ptToBG : Discrete PUnit.{1} ⥤ SingleObj G := (Functor.const _).obj (SingleObj.star G)

end SSet.InnerFibrationSanity

open SSet.InnerFibrationSanity

/-- Test (inner fibration): a map `X ⟶ Δ[0]` is an inner fibration iff `X` is a quasi-category. -/
theorem SSet.innerFibration_isTerminalObj₀_from_iff (X : SSet.{u}) :
    SSet.InnerFibration (SSet.stdSimplex.isTerminalObj₀.from X) ↔ X.Quasicategory :=
  (SSet.quasicategory_iff_of_isTerminal _ SSet.stdSimplex.isTerminalObj₀).symm

/-- An equivalence of categories which is surjective on objects is an isofibration. -/
theorem CategoryTheory.Functor.isIsofibration_of_isEquivalence {A B : Type*} [Category A]
    [Category B] (F : A ⥤ B) [F.IsEquivalence] (hF : Function.Surjective F.obj) :
    F.IsIsofibration := by
  intro a b e
  obtain ⟨a', rfl⟩ := hF b
  exact ⟨a', F.preimageIso e, rfl, by
    simp only [preimageIso_hom, map_preimage, eqToHom_refl, Category.comp_id]⟩

/-- Non-instance: the functor from the point to `B(ℤ/2)` is not an isofibration (the
automorphism `σ` has no lift), although every object isomorphic to its image is hit. -/
theorem CategoryTheory.Functor.not_isIsofibration_ptToBG : ¬ ptToBG.IsIsofibration := by
  intro h
  obtain ⟨a', e', h', he⟩ := h ⟨⟨⟩⟩ _ σIso
  have he' : (𝟙 (SingleObj.star G) : G) = σ := by
    simpa only [ptToBG, const_obj_obj, Discrete.functor_map_id, eqToHom_refl, Category.comp_id,
      σIso] using he
  exact σ_ne_one (by rw [← he', SingleObj.id_as_one])

/-- The map `X ⟶ Δ[0]` is an isofibration iff `X` is a quasi-category. -/
theorem SSet.isofibrations_isTerminalObj₀_from_iff (X : SSet.{u}) :
    SSet.isofibrations (SSet.stdSimplex.isTerminalObj₀.from X) ↔ X.Quasicategory := by
  rw [SSet.quasicategory_iff_of_isTerminal _ SSet.stdSimplex.isTerminalObj₀,
    SSet.innerFibration_iff]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ⟨fun {f g} sq ↦ ⟨⟨{
    l := SSet.stdSimplex.isTerminalObj₀.from _ ≫ f
    fac_left := ?_
    fac_right := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _ }⟩⟩⟩⟩⟩
  rw [← Category.assoc, SSet.stdSimplex.isTerminalObj₀.hom_ext (_ ≫ _) (𝟙 _), Category.id_comp]

/-- Non-instance: the vertex `x₀ : Δ[0] ⟶ J` of the free-living isomorphism is not an
isofibration (the isomorphism `x₀ ≅ x₁` does not lift). -/
theorem SSet.not_isofibrations_coherentIso_x₀ :
    ¬ SSet.isofibrations (SSet.const SSet.coherentIso.x₀ : Δ[0] ⟶ SSet.coherentIso.{u}) := by
  rintro ⟨-, h⟩
  have sq : CommSq (𝟙 Δ[0]) (SSet.const SSet.coherentIso.x₀)
      (SSet.const SSet.coherentIso.x₀) (𝟙 SSet.coherentIso.{u}) := ⟨by
    simp only [Category.id_comp, Category.comp_id]⟩
  have hl := sq.fac_right
  rw [SSet.comp_const] at hl
  have h1 := congr_arg (fun f ↦ f.app (Opposite.op ⦋0⦌) SSet.coherentIso.x₁) hl
  have h2 : WalkingIso.zero.{u} = WalkingIso.one :=
    congr_arg (fun F : ComposableArrows WalkingIso.{u} 0 ↦ F.obj 0) h1
  exact Bool.false_ne_true (congr_arg WalkingIso.equivBool h2)

/-- Non-instance: the nerve `N(∗) ⟶ B(ℤ/2)` of the functor from the point is not an isofibration:
the equivalence `σ` does not lift. -/
theorem SSet.not_isofibrations_nerveMap_ptToBG : ¬ SSet.isofibrations (nerveMap ptToBG) := by
  rintro ⟨-, h⟩
  let g : SSet.coherentIso.{0} ⟶ nerve (SingleObj G) := nerveMap (WalkingIso.fromIso σIso)
  let x : nerve (Discrete PUnit.{1}) _⦋0⦌ := ComposableArrows.mk₀ ⟨⟨⟩⟩
  have h₀ : g.app _ SSet.coherentIso.x₀ = (nerveMap ptToBG).app _ x := ComposableArrows.ext₀ rfl
  have sq : CommSq (SSet.const x) (SSet.const SSet.coherentIso.x₀ : Δ[0] ⟶ _) (nerveMap ptToBG) g :=
    ⟨by rw [SSet.const_comp, SSet.const_comp, h₀]⟩
  have hσ : g.app _ SSet.coherentIso.hom.edge =
      ComposableArrows.mk₁ (σ : SingleObj.star G ⟶ SingleObj.star G) :=
    nerveMap_app_mk₁ (WalkingIso.fromIso σIso) WalkingIso.iso.hom
  have h1 := congr_arg (fun f ↦ f.app (Opposite.op ⦋1⦌) SSet.coherentIso.hom.edge) sq.fac_right
  have h2 : (1 : G) = σ :=
    congr_arg (fun F : ComposableArrows (SingleObj G) 1 ↦ (F.map' 0 1 : G)) (h1.trans hσ)
  exact σ_ne_one h2.symm

namespace SSet.InnerFibrationSanity

open CobordismGeneral.Localisation FoundationalLemmas.Joyal in
/-- Restriction along the vertex `x₀` of the free isomorphism is bijective on the natural
equivalence classes of maps into every quasi-category. -/
theorem restrictionBijective_x₀ :
    RestrictionBijective (const coherentIso.x₀ : Δ[0] ⟶ coherentIso.{u}) := fun Z _ => by
  let r := stdSimplex.isTerminalObj₀.from coherentIso.{u}
  have hr : (const coherentIso.x₀ : Δ[0] ⟶ coherentIso.{u}) ≫ r = 𝟙 _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  have hα : nerveMap ((Functor.const WalkingIso.{u}).obj WalkingIso.zero) =
      r ≫ const coherentIso.x₀ := SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ =>
    CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => Subsingleton.elim (α := Unit) _ _
  have key (c : coherentIso.{u} ⟶ Z) : NatEquiv (r ≫ const coherentIso.x₀ ≫ c) c := by
    have h : NatEquiv (nerveMap ((Functor.const WalkingIso.{u}).obj WalkingIso.zero) ≫ c)
        (nerveMap (𝟭 WalkingIso.{u}) ≫ c) :=
      InfinityCat.natEquiv_nerveMap_comp_of_app (T := ⊤) (fun e _ => by
        have : IsIso (e : ComposableArrows WalkingIso.{u} 1).hom := ⟨⟨Unit.unit, rfl, rfl⟩⟩
        obtain ⟨I⟩ := isInvertibleEdge_nerve_mk₁ (e : ComposableArrows WalkingIso.{u} 1).hom
        rw [← ComposableArrows.mk₁_hom (e : ComposableArrows WalkingIso.{u} 1)]
        exact ⟨(I.map c).ofEq rfl⟩) ⟨fun _ => Unit.unit, fun _ _ _ => rfl⟩ fun _ => trivial
    rw [hα, Category.assoc] at h
    exact h
  refine ⟨fun a => ⟨r ≫ a, ?_⟩, fun b b' h => ?_⟩
  · rw [← Category.assoc, hr, Category.id_comp]
    exact ⟨Iso.refl _⟩
  · exact natEquiv_trans (natEquiv_symm (key b)) (natEquiv_trans (natEquiv_comp_left r h) (key b'))

/-- Agreement: between quasi-categories the isofibrations are the inner fibrations along which
invertible edges lift. -/
theorem isofibrations_iff_isIsofibration {X S : SSet.{u}} [X.Quasicategory] [S.Quasicategory]
    (p : X ⟶ S) : isofibrations p ↔ IsIsofibration p := by
  constructor
  · rintro ⟨hi, hl⟩
    refine ⟨hi, fun x e he hie => ?_⟩
    obtain ⟨g, hg⟩ := InfinityCat.exists_coherentIso_of_isInvertibleEdge hie
    have hg' : g.app _ coherentIso.hom.edge = e := by
      have h := congrArg yonedaEquiv hg
      rwa [yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
    have h₀ : p.app _ x = g.app _ coherentIso.x₀ :=
      he.symm.trans ((congrArg _ hg').symm.trans ((δ_naturality_apply g 1 _).symm.trans
        (congrArg (g.app _) coherentIso.hom.src_eq)))
    have sq : CommSq (const x) (const coherentIso.x₀ : Δ[0] ⟶ _) p g :=
      ⟨by rw [const_comp, const_comp, h₀]⟩
    refine ⟨sq.lift.app _ coherentIso.hom.edge, ?_, ?_,
      ⟨(coherentIso.invStructHom.map _).ofEq rfl⟩⟩
    · exact (δ_naturality_apply sq.lift 1 _).symm.trans
        ((congrArg (sq.lift.app _) coherentIso.hom.src_eq).trans
          (yonedaEquiv.symm.injective (by
            rw [yonedaEquiv_symm_zero, yonedaEquiv_symm_zero, ← const_comp, sq.fac_left])))
    · exact (congr_arg (fun f ↦ f.app (Opposite.op ⦋1⦌) coherentIso.hom.edge)
        sq.fac_right).trans hg'
  · intro hp
    have : Mono (const coherentIso.x₀ : Δ[0] ⟶ coherentIso.{u}) :=
      ⟨fun _ _ _ => stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    exact ⟨hp.1, restrictionBijective_x₀.hasLiftingProperty
      ((isIsofibration_iff_infinityCat p).1 hp)⟩

end SSet.InnerFibrationSanity

/-- Characterisation: the source of a correspondence is a quasi-category (it is a fibre of an
inner fibration). -/
theorem SSet.Quasicategory.Correspondence.quasicategory_source {C D : SSet.{u}}
    (c : SSet.Quasicategory.Correspondence C D) : C.Quasicategory := by
  have h : SSet.innerFibrations
      (pullback.snd c.proj (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1])) :=
    MorphismProperty.pullback_snd (P := SSet.innerFibrations) _ _ c.innerFibration.mem
  rw [SSet.quasicategory_iff_of_isTerminal (c.isoFiberZero.inv ≫ pullback.snd _ _)
    SSet.stdSimplex.isTerminalObj₀, SSet.innerFibration_iff]
  exact SSet.innerFibrations.comp_mem _ _ (SSet.innerFibrations.of_isIso _) h

/-- Characterisation: if the whole total space of a correspondence lies over the vertex `1`,
its source has no objects (the source is the fibre over `0`, not over `1`). -/
theorem SSet.Quasicategory.Correspondence.isEmpty_source_of_proj_eq_one {C D : SSet.{u}}
    (c : SSet.Quasicategory.Correspondence C D)
    (h : ∀ x : c.total _⦋0⦌, c.proj.app _ x = SSet.stdSimplex.obj₀Equiv.symm 1) :
    IsEmpty (C _⦋0⦌) := by
  refine ⟨fun y ↦ ?_⟩
  have hz := congr_arg (fun f ↦ f.app (Opposite.op ⦋0⦌) (c.isoFiberZero.inv.app _ y))
    (pullback.condition (f := c.proj)
      (g := (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1])))
  simp only [NatTrans.comp_app_apply, h] at hz
  have h3 := congr_arg SSet.stdSimplex.obj₀Equiv hz
  simp only [Nat.reduceAdd, Fin.isValue, stdSimplex.obj₀Equiv_symm_apply,
    stdSimplex.obj₀Equiv_apply, const_app, SimplexCategory.const_eq_id, op_id,
    CategoryTheory.Functor.map_id, id_apply, TypeCat.ofHom_apply] at h3
  revert h3
  decide

/-- Degenerate case: the identity of `Δ[1]` is a correspondence from `Δ[0]` to `Δ[0]`. -/
theorem SSet.Quasicategory.Correspondence.nonempty_stdSimplex_zero :
    Nonempty (SSet.Quasicategory.Correspondence (Δ[0] : SSet.{u}) Δ[0]) :=
  ⟨{ total := Δ[1]
     proj := 𝟙 _
     innerFibration := ⟨SSet.innerFibrations.id_mem _⟩
     isoFiberZero := asIso (pullback.snd _ _)
     isoFiberOne := asIso (pullback.snd _ _) }⟩

namespace SSet.InnerFibrationSanity

/-- The product square exhibiting `X × Δ[1] ⟶ Δ[1]` as the base change of `X ⟶ Δ[0]`. -/
theorem isPullback_prod_stdSimplex_one (X : SSet.{u}) :
    IsPullback (prod.fst : X ⨯ Δ[1] ⟶ X) prod.snd (stdSimplex.isTerminalObj₀.from X)
      (stdSimplex.isTerminalObj₀.from Δ[1]) :=
  IsPullback.of_is_product' (prodIsProd _ _) _

/-- The fibre of `X × Δ[1] ⟶ Δ[1]` over a vertex `v` is `X`, embedded at height `v`. -/
theorem isPullback_prod_stdSimplex_one_fiber (X : SSet.{u}) (v : Δ[0] ⟶ Δ[1]) :
    IsPullback (prod.lift (𝟙 X) (stdSimplex.isTerminalObj₀.from X ≫ v))
      (stdSimplex.isTerminalObj₀.from X) prod.snd v := by
  refine IsPullback.of_right (h₁₂ := prod.fst)
    (h₂₂ := stdSimplex.isTerminalObj₀.from Δ[1]) ?_ (prod.lift_snd _ _)
    (isPullback_prod_stdSimplex_one X)
  have h₁ : prod.lift (𝟙 X) (stdSimplex.isTerminalObj₀.from X ≫ v) ≫ prod.fst = 𝟙 X :=
    prod.lift_fst _ _
  have h₂ : v ≫ stdSimplex.isTerminalObj₀.from Δ[1] = 𝟙 _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [h₁, h₂]
  exact IsPullback.of_horiz_isIso ⟨by simp⟩

/-- The identity correspondence from a quasi-category `X` to itself: the projection
`X × Δ[1] ⟶ Δ[1]`, an inner fibration as the base change of `X ⟶ Δ[0]`, with both fibres
identified with `X`. -/
noncomputable def prodStdSimplexOneCorrespondence (X : SSet.{u}) [X.Quasicategory] :
    Quasicategory.Correspondence X X where
  total := X ⨯ Δ[1]
  proj := prod.snd
  innerFibration := ⟨MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (isPullback_prod_stdSimplex_one X)
    ((quasicategory_iff_of_isTerminal _ stdSimplex.isTerminalObj₀).mp inferInstance).mem⟩
  isoFiberZero := (isPullback_prod_stdSimplex_one_fiber X _).isoPullback.symm
  isoFiberOne := (isPullback_prod_stdSimplex_one_fiber X _).isoPullback.symm

/-- The identity correspondence of the quasi-category `N(Fin 3)` (the nerve of the poset
`0 < 1 < 2`): the projection `N(Fin 3) × Δ[1] ⟶ Δ[1]`, whose fibres over `0` and `1` are both
`N(Fin 3)` (Groth, A short course on ∞-categories, §1.2, p. 18-19). It is the correspondence of
the mapping-space profunctor of `N(Fin 3)`.
Catalogue: ht-def-correspondence-distributor-profunctor-bimodule. -/
noncomputable def idCorrFin3_prepWitness :
    Quasicategory.Correspondence (nerve (Fin 3)) (nerve (Fin 3)) :=
  prodStdSimplexOneCorrespondence (nerve (Fin 3))

/-- Agreement with Mathlib: `SSet.innerFibrations` are exactly the maps having the right
lifting property against every inner horn inclusion `Λ[n, k] ⟶ Δ[n]`, `0 < k < n`.
Catalogue: ht-def-inner-fibration. -/
theorem innerFibrations_agreement {X S : SSet.{u}} (p : X ⟶ S) :
    innerFibrations p ↔ ∀ (n : ℕ) (k : Fin (n + 1)), 0 < k → k < Fin.last n →
      HasLiftingProperty Λ[n, k].ι p :=
  ⟨fun h _ _ h0 hn ↦ h _ (horn_ι_mem_innerHornInclusions h0 hn),
    fun h _ _ _ ⟨k, h0, hn⟩ ↦ h _ k h0 hn⟩

/-- Mathlib agreement: a marked simplicial set `SSet.Marked` has a set of marked edges containing
the degenerate edges, and a simplicial map `f` underlies a map of marked simplicial sets iff
`f` carries marked edges to marked edges.
Catalogue: ht-def-marked-simplicial-set. -/
theorem marked_agreement :
    (∀ X : SSet.Marked.{u}, X.toSSet.degenerate 1 ⊆ X.marked) ∧
    ∀ (X Y : SSet.Marked.{u}) (f : X.toSSet ⟶ Y.toSSet),
      (∃ g : X ⟶ Y, SSet.Marked.forget.map g = f) ↔ ∀ e ∈ X.marked, f.app _ e ∈ Y.marked :=
  ⟨fun X ↦ X.degenerate_subset, fun _ _ f ↦
    ⟨by rintro ⟨g, rfl⟩; exact SSet.Marked.Hom.map_marked g,
      fun h ↦ ⟨SSet.Marked.Hom.mk f h, rfl⟩⟩⟩

/-- The presheaf on `Fin 2` that is a point at `0` and empty at `1`. Its restriction along
`c' ≤ c` exists because `c' ≤ 0` forces `c' = 0`; there is no covariant functor with these
values. -/
def asymmetricPresheaf : (Fin 2)ᵒᵖ ⥤ Type where
  obj c := PLift (c.unop = 0)
  map f := TypeCat.ofHom fun x ↦ ⟨Fin.le_zero_iff.mp (x.down ▸ leOfHom f.unop)⟩

/-- The distributor from `Fin 2` to the point whose value is `asymmetricPresheaf`: a point at
`(0, ∗)` and empty at `(1, ∗)`. -/
def asymmetricDistributor : Distributor.{0} (Fin 2) (Discrete PUnit.{1}) :=
  (Functor.const _).obj asymmetricPresheaf

/-- Test (orientation): in the collage of the asymmetric distributor from `Fin 2` to the
point there is an arrow from the source object `0` to the target object, and none from the
source object `1`. A distributor from `C` to `D` is a functor `Cᵒᵖ × D ⥤ Type`, and the arrows
of its collage run from `C` to `D`; with `C` covariant (a reading `Dᵒᵖ × C`) the arrow
`0 ⟶ 1` of `Fin 2` would carry the arrow out of `0` to one out of `1`.
Catalogue: ht-con-collage-of-a-profunctor. -/
theorem collage_asymmetric_orientation :
    Nonempty (asymmetricDistributor.collage.inl.obj 0 ⟶
        asymmetricDistributor.collage.inr.obj ⟨⟨⟩⟩) ∧
      IsEmpty (asymmetricDistributor.collage.inl.obj 1 ⟶
        asymmetricDistributor.collage.inr.obj ⟨⟨⟩⟩) :=
  ⟨⟨(⟨rfl⟩ : PLift ((0 : Fin 2) = 0))⟩,
    ⟨fun x ↦ absurd (show PLift ((1 : Fin 2) = 0) from x).down (by decide)⟩⟩

end SSet.InnerFibrationSanity

