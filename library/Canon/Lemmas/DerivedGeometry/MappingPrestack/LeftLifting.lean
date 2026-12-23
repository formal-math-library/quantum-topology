/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/AlgebraicTopology/SimplicialSet/AnodyneExtensions/Basic.lean
  Copyright (c) 2026 Joël Riou. Authors: Joël Riou
Mathlib/AlgebraicTopology/SimplicialSet/AnodyneExtensions/PushoutProduct.lean
  Copyright (c) 2026 Joël Riou. Authors: Joël Riou, Jack McKoen
-/
import Canon.AlgebraicTopology.Quasicategory.LeftFibration
import Canon.Lemmas.InfinityCat.CoCartesianTransport
import Canon.Lemmas.InfinityCat.RightAnodyne

/-!
# Homotopy lifting for left fibrations

A left fibration lifts homotopies from the end `0`, relative to any subobject.  This rests on the
pairing of the prism `(Λ[1, 0] ⊗ Δ[n]) ∪ (Δ[1] ⊗ ∂Δ[n])`, all of whose horns have a non-final
index.

## Main results

* `SSet.leftFibrations.exists_homotopy_lift`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial
open MorphismProperty HomotopicalAlgebra

namespace SSet

/-- A subcomplex with a regular pairing all of whose horns have a non-final index has the left
lifting property against left fibrations. -/
lemma llp_leftFibrations_of_pairing {Y : SSet.{u}} {A : Y.Subcomplex} (P : A.Pairing)
    [P.IsRegular] (hP : P.IndexNeLast) : leftFibrations.{u}.llp A.ι :=
  transfiniteCompositionsOfShape_le _ _ _
    ⟨P.rankFunction.relativeCellComplex.toTransfiniteCompositionOfShape, fun j hj ↦ by
      refine (?_ : (_ : MorphismProperty _) ≤ _ ) _
        (P.rankFunction.relativeCellComplex.attachCells j hj).pushouts_coproducts
      simp only [pushouts_le_iff, coproducts_le_iff]
      rintro _ _ _ ⟨c⟩
      exact le_llp_rlp _ _ (leftHornInclusions.intro c.index
        (lt_of_le_of_ne (Fin.le_last _) (hP c.s rfl)))⟩

/-- A product of simplices relative to a left horn and the boundary lifts against left
fibrations. -/
lemma llp_leftFibrations_unionProd {m : ℕ} (k : Fin (m + 1)) (n : ℕ) :
    leftFibrations.{u}.llp
      (Subcomplex.unionProd.{u} Λ[m + 1, k.castSucc] ∂Δ[n]).ι :=
  llp_leftFibrations_of_pairing (prodStdSimplex.pairingCore k n).pairing
    (prodStdSimplex.indexNeLast_pairingCore k n)

open MonoidalClosed in
/-- The pushout-product of a monomorphism with a left horn lifts against left fibrations. -/
lemma llp_leftFibrations_pushoutObjObjι {A B : SSet.{u}} (i : A ⟶ B) [Mono i] {m : ℕ}
    (k : Fin (m + 1)) (sq₁₂ : (curriedTensor SSet.{u}).PushoutObjObj i
      (Λ[m + 1, k.castSucc] : (Δ[m + 1] : SSet.{u}).Subcomplex).ι) :
    leftFibrations.{u}.llp sq₁₂.ι := by
  intro E B' p hp
  rw [HasLiftingProperty.iff_of_arrow_iso_left
    (show Arrow.mk sq₁₂.ι ≅ Arrow.mk sq₁₂.flipTensor.ι from
      Arrow.isoMk (Iso.refl _) (β_ _ _))]
  let sq₁₃' := Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom
    (Λ[m + 1, k.castSucc] : (Δ[m + 1] : SSet.{u}).Subcomplex).ι p
  rw [internalHomAdjunction₂.hasLiftingProperty_iff _ sq₁₃']
  suffices (MorphismProperty.monomorphisms _).rlp sq₁₃'.π from this _ inferInstance
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  rw [← internalHomAdjunction₂.hasLiftingProperty_iff
    (Subcomplex.unionProd.pushoutObjObj.{u} _ _),
    Subcomplex.unionProd.pushoutObjObj_ι]
  exact llp_leftFibrations_unionProd k n _ hp

/-- Whiskering with the constant map at the vertex `0` of `Δ[1]`. -/
lemma whiskerLeft_const_zero (S A : SSet.{u}) :
    S ◁ (const (stdSimplex.obj₀Equiv.symm 0) : A ⟶ Δ[1]) = fst S A ≫ ι₀ := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [whiskerLeft_fst, Category.assoc, ι₀_fst, Category.comp_id]
  · rw [whiskerLeft_snd, Category.assoc, ι₀_snd]
    rfl

/-- Relative homotopy lifting for left fibrations, from the end `0`. -/
theorem leftFibrations.exists_homotopy_lift {X T : SSet.{u}} {q : X ⟶ T} (hq : leftFibrations q)
    {A B : SSet.{u}} (i : A ⟶ B) [Mono i] (H : B ⊗ Δ[1] ⟶ T) (u : A ⊗ Δ[1] ⟶ X) (v : B ⟶ X)
    (hu : u ≫ q = (i ▷ Δ[1]) ≫ H) (hv : v ≫ q = ι₀ ≫ H) (huv : i ≫ v = ι₀ ≫ u) :
    ∃ L : B ⊗ Δ[1] ⟶ X, L ≫ q = H ∧ (i ▷ Δ[1]) ≫ L = u ∧ ι₀ ≫ L = v := by
  let sq := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) i
    (Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex).ι
  have hl : HasLiftingProperty sq.ι q := llp_leftFibrations_pushoutObjObjι i (0 : Fin 1) sq q hq
  have e : ∀ Z : SSet.{u}, Z ◁ (Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex).ι = fst _ _ ≫ ι₀ :=
    fun Z ↦ by rw [InfinityCat.horn_one_zero_ι, whiskerLeft_const_zero]
  have hinl : sq.inl ≫ sq.ι = fst _ _ ≫ ι₀ := sq.inl_ι.trans (e B)
  have hinr : sq.inr ≫ sq.ι = i ▷ Δ[1] := sq.inr_ι
  let top : sq.pt ⟶ X := sq.isPushout.desc (fst _ _ ≫ v) u (by
    change (i ▷ _) ≫ fst _ _ ≫ v = (A ◁ _) ≫ u
    rw [e A, whiskerRight_fst_assoc, huv, Category.assoc])
  have htl : sq.inl ≫ top = fst _ _ ≫ v := sq.isPushout.inl_desc _ _ _
  have htr : sq.inr ≫ top = u := sq.isPushout.inr_desc _ _ _
  have sqc : CommSq top sq.ι q H := ⟨by
    apply sq.hom_ext
    · rw [reassoc_of% htl, reassoc_of% hinl, hv]
    · rw [reassoc_of% htr, reassoc_of% hinr, hu]⟩
  refine ⟨sqc.lift, sqc.fac_right, ?_, ?_⟩
  · rw [← hinr, Category.assoc, sqc.fac_left, htr]
  · have h₀ : (ι₀ : B ⟶ B ⊗ Δ[1]) =
        lift (𝟙 B) (const InfinityCat.hornZeroVertex) ≫ sq.inl ≫ sq.ι := by
      rw [hinl, lift_fst_assoc, Category.id_comp]
    rw [h₀, Category.assoc, Category.assoc, sqc.fac_left, htl, lift_fst_assoc, Category.id_comp]

end SSet
