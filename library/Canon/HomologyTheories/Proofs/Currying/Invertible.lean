/-
Invertible transformations of maps into simplicial sets of symmetric monoidal functors.
-/
import Canon.Bridge.Proofs.HigherCat.Morita.PredicateSpace
import Canon.FactorizationHomology.Basic
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.PointwiseCore

/-!
# Invertible transformations between families of symmetric monoidal functors

A transformation between maps into the simplicial set of symmetric monoidal functors is
invertible as soon as all its components in the target are; the same holds for transformations
between maps into homology theories.

## Main results

* `HomologyTheories.isInvertibleTransformation_ihom`
* `HomologyTheories.isInvertibleTransformation_funTensor`
* `HomologyTheories.isInvertibleTransformation_homologyTheory`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite InfinityCat

namespace HomologyTheories

variable {A B D K X : SSet.{u}}

/-- An edge of a simplicial set `A` is invertible as soon as its image under an injective map is,
if that map lifts every triangle whose three vertices lift. -/
theorem isInvertibleEdge_of_map (i : A ⟶ D) [Mono i]
    (hi : ∀ z : D _⦋2⦌, (∀ v : Fin 3, D.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ v).op z ∈
      Set.range (i.app (op ⦋0⦌))) → z ∈ Set.range (i.app (op ⦋2⦌)))
    {x y : A _⦋0⦌} (e : Edge x y) (he : IsInvertibleEdge (e.map i)) : IsInvertibleEdge e := by
  have hinj : ∀ {n : ℕ}, Function.Injective (i.app (op ⦋n⦌)) := fun {n} =>
    (mono_iff_injective _).1 inferInstance
  have hv : ∀ z : D _⦋2⦌, D.δ 1 (D.δ 2 z) ∈ Set.range (i.app (op ⦋0⦌)) →
      D.δ 0 (D.δ 2 z) ∈ Set.range (i.app (op ⦋0⦌)) →
      D.δ 0 (D.δ 0 z) ∈ Set.range (i.app (op ⦋0⦌)) → z ∈ Set.range (i.app (op ⦋2⦌)) := by
    intro z h₀ h₁ h₂
    refine hi z fun v => ?_
    have hc : ∀ (j : Fin 3) (k : Fin 2) (a b : Fin 3), (∀ l : Fin 1, j.succAbove
        (k.succAbove l) = a) → D.δ k (D.δ j z) ∈ Set.range (i.app (op ⦋0⦌)) → b = a →
        D.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ b).op z ∈ Set.range (i.app (op ⦋0⦌)) := by
      rintro j k a b hl hm rfl
      convert hm using 1
      change _ = D.map _ (D.map _ z)
      rw [← Functor.map_comp_apply, ← op_comp]
      refine congrArg (fun φ : ⦋0⦌ ⟶ ⦋2⦌ => D.map φ.op z) ?_
      ext l
      exact congrArg Fin.val (hl l).symm
    fin_cases v
    · exact hc 2 1 0 _ (by decide) h₀ rfl
    · exact hc 2 0 1 _ (by decide) h₁ rfl
    · exact hc 0 0 2 _ (by decide) h₂ rfl
  obtain ⟨g, l, ⟨σ⟩, ⟨τ⟩⟩ := he
  obtain ⟨σ', hσ'⟩ := hv σ.simplex ⟨x, by rw [σ.d₂, (e.map i).src_eq]⟩
    ⟨y, by rw [σ.d₂, (e.map i).tgt_eq]⟩ ⟨x, by rw [σ.d₀, g.tgt_eq]⟩
  obtain ⟨τ', hτ'⟩ := hv τ.simplex ⟨y, by rw [τ.d₂, l.src_eq]⟩
    ⟨x, by rw [τ.d₂, l.tgt_eq]⟩ ⟨y, by rw [τ.d₀, (e.map i).tgt_eq]⟩
  have face : ∀ (k : Fin 3) (w : A _⦋2⦌), i.app _ (A.δ k w) = D.δ k (i.app _ w) := fun k w =>
    SSet.δ_naturality_apply i k w
  refine ⟨Edge.mk (A.δ 0 σ') (hinj ?_) (hinj ?_), Edge.mk (A.δ 2 τ') (hinj ?_) (hinj ?_),
    ⟨Edge.CompStruct.mk σ' (hinj ?_) rfl (hinj ?_)⟩,
    ⟨Edge.CompStruct.mk τ' rfl (hinj ?_) (hinj ?_)⟩⟩
  · rw [SSet.δ_naturality_apply, face, hσ', σ.d₀, g.src_eq]
  · rw [SSet.δ_naturality_apply, face, hσ', σ.d₀, g.tgt_eq]
  · rw [SSet.δ_naturality_apply, face, hτ', τ.d₂, l.src_eq]
  · rw [SSet.δ_naturality_apply, face, hτ', τ.d₂, l.tgt_eq]
  · rw [face, hσ', σ.d₂]; rfl
  · rw [face, hσ', σ.d₁, ← Edge.map_id]; rfl
  · rw [face, hτ', τ.d₀]; rfl
  · rw [face, hτ', τ.d₁, ← Edge.map_id]; rfl

/-- An edge of the intersection of a simplicial subset `U` with a full one is invertible as soon
as it is invertible in `U`. -/
theorem isInvertibleEdge_inf_fullSubcomplex (U : D.Subcomplex) (P : Set (D _⦋0⦌))
    (e : ((U ⊓ fullSubcomplex D P : D.Subcomplex) : SSet.{u}) _⦋1⦌)
    (he : IsInvertibleEdge (Edge.mk'
      ((Subcomplex.homOfLE (inf_le_left : U ⊓ fullSubcomplex D P ≤ U)).app _ e))) :
    IsInvertibleEdge (Edge.mk' e) := by
  refine isInvertibleEdge_of_map (Subcomplex.homOfLE inf_le_left) (fun z hz => ?_) _
    (isInvertibleEdge_of_edge_eq rfl he)
  refine ⟨⟨z.1, z.2, fun v => ?_⟩, rfl⟩
  obtain ⟨j, rfl⟩ := SimplexCategory.exists_eq_const_of_zero v
  obtain ⟨a, ha⟩ := hz j
  have hm : a.1 ∈ P := (vertex_mem_fullSubcomplex_iff a.1).1 a.2.2
  exact (congrArg Subtype.val ha).subst (motive := fun w => w ∈ P) hm

/-- An edge of a full simplicial subset is invertible as soon as it is invertible in the whole
simplicial set. -/
theorem isInvertibleEdge_fullSubcomplex (P : Set (D _⦋0⦌))
    (e : (fullSubcomplex D P : SSet.{u}) _⦋1⦌) (he : IsInvertibleEdge (Edge.mk' e.1)) :
    IsInvertibleEdge (Edge.mk' e) := by
  refine isInvertibleEdge_of_map (fullSubcomplex D P).ι (fun z hz => ?_) _
    (isInvertibleEdge_of_edge_eq rfl he)
  refine ⟨⟨z, fun v => ?_⟩, rfl⟩
  obtain ⟨j, rfl⟩ := SimplexCategory.exists_eq_const_of_zero v
  obtain ⟨a, ha⟩ := hz j
  exact ha ▸ (vertex_mem_fullSubcomplex_iff a.1).1 a.2

/-- A transformation between maps into a full simplicial subset is invertible as soon as it is
invertible in the whole simplicial set. -/
theorem isInvertibleTransformation_fullSubcomplex (P : Set (D _⦋0⦌))
    (T : K ⊗ Δ[1] ⟶ (fullSubcomplex D P : SSet.{u}))
    (h : IsInvertibleTransformation (T ≫ (fullSubcomplex D P).ι)) :
    IsInvertibleTransformation T := fun k =>
  isInvertibleEdge_fullSubcomplex P _ (h k)

/-- A transformation between maps into a simplicial set of maps into a quasicategory is
invertible as soon as all its values are. -/
theorem isInvertibleTransformation_ihom [Quasicategory D] (T : K ⊗ Δ[1] ⟶ (ihom X).obj D)
    (h : IsInvertibleTransformation ((α_ X K Δ[1]).hom ≫ uncurry T)) :
    IsInvertibleTransformation T := by
  intro k
  rw [isInvertibleEdge_iff_isEquivalenceEdge, isEquivalenceEdge_iff_evalVertex]
  intro x
  rw [← isInvertibleEdge_iff_isEquivalenceEdge]
  refine isInvertibleEdge_of_edge_eq ?_ (h (x, k))
  change yonedaEquiv _ = (Canon.evalVertex x D).app _ (yonedaEquiv _)
  rw [← yonedaEquiv_comp, Canon.comp_evalVertex, uncurry_natural_left]
  refine congrArg yonedaEquiv ?_
  ext m t
  rfl

/-- A transformation between families of symmetric monoidal functors is invertible as soon as
its values in the symmetric monoidal ∞-category are. -/
theorem isInvertibleTransformation_funTensor {p : X ⟶ NFin.{u}} {q : D ⟶ NFin.{u}}
    [InnerFibration q] [Quasicategory D] (T : K ⊗ Δ[1] ⟶ (FunTensor p q : SSet.{u}))
    (h : IsInvertibleTransformation ((α_ X K Δ[1]).hom ≫ uncurry (T ≫ (FunTensor p q).ι))) :
    IsInvertibleTransformation T := by
  intro k
  let e := yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ T)
  have he : IsInvertibleEdge (Edge.mk' e.1) := isInvertibleTransformation_ihom _ h k
  obtain ⟨f, hf⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 e.2.1
  obtain rfl : f = SimplexCategory.σ 0 := Subsingleton.elim _ _
  obtain ⟨e', he', hinv⟩ := exists_invertible_fibre_edge (q := (ihom X).map q) he
    (s := homVertexEquiv X NFin.{u} p) hf.symm
  obtain rfl : (Subcomplex.homOfLE (inf_le_left :
      FunTensor p q ≤ fibre _ (homVertexEquiv X NFin.{u} p))).app _ e = e' := Subtype.ext he'.symm
  exact isInvertibleEdge_inf_fullSubcomplex _ _ e hinv

variable {n : ℕ} {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} [IsSymmetricMonoidal q]
  {L : SSet.{u + 1}}

/-- A transformation between families of homology theories is invertible as soon as its values
in the symmetric monoidal ∞-category are. -/
theorem isInvertibleTransformation_homologyTheory [Quasicategory V]
    (T : L ⊗ Δ[1] ⟶ (FactorizationHomology.HomologyTheory n q).obj)
    (h : IsInvertibleTransformation ((α_ _ L Δ[1]).hom ≫ uncurry (T ≫ (fullSubcomplex _ _).ι ≫
      (FunTensor (FactorizationHomology.MfldOp.proj.{u} n) q).ι))) :
    IsInvertibleTransformation T :=
  isInvertibleTransformation_fullSubcomplex _ T
    (isInvertibleTransformation_funTensor _ h)

end HomologyTheories
