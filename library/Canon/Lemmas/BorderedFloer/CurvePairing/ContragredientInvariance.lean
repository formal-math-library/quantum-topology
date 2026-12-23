/-
Floer homology does not change when both collections get the contragredient local systems.
-/
import Canon.Lemmas.BorderedFloer.CurveFloer.LiftedPair.ClassHomology
import Canon.Lemmas.BorderedFloer.CurvePairing.Contragredient
import Canon.Lemmas.BorderedFloer.CurvePairing.Independence
import Canon.Lemmas.BorderedFloer.CurvePairing.Swap

/-!
# Contragredient collections have the same Floer homology

A class without a period only sees the ranks, and one with a period sees the kernel of one plus
the transport.  The contragredient local systems transport by the inverse transpose, and for an
invertible matrix `T` over a field `1 + T` and `1 + (T⁻¹)ᵀ` have one rank.

## Main statements

* `BorderedFloer.CurvePairing.finrank_floerHomology_contragredient`: the invariance.
* `BorderedFloer.CurvePairing.finrank_floerHomology_swap_eq_morphisms`: the pairing in the other
  order.
-/

open Matrix Module LinearMap

noncomputable section

namespace BorderedFloer.CurvePairing

open PuncturedTorus CurveFloer

/-- One plus an invertible matrix and one plus its contragredient have kernels of one
dimension. -/
theorem finrank_ker_one_add_contragredient {X : Type*} [Fintype X] [DecidableEq X]
    (U : (Matrix X X (ZMod 2))ˣ) :
    finrank (ZMod 2) (ker (1 + (↑U⁻¹ : Matrix X X (ZMod 2))ᵀ).vecMulLinear) =
      finrank (ZMod 2) (ker (1 + (↑U : Matrix X X (ZMod 2))).vecMulLinear) := by
  have hr : ∀ A : Matrix X X (ZMod 2), finrank (ZMod 2) (range A.vecMulLinear) = A.rank := fun A =>
    by rw [← Matrix.mulVecLin_transpose, ← Matrix.rank, Matrix.rank_transpose]
  have h1 := (1 + (↑U⁻¹ : Matrix X X (ZMod 2))ᵀ).vecMulLinear.finrank_range_add_finrank_ker
  have h2 := (1 + (↑U : Matrix X X (ZMod 2))).vecMulLinear.finrank_range_add_finrank_ker
  have he : (1 + (↑U⁻¹ : Matrix X X (ZMod 2))ᵀ) =
      ((↑U⁻¹ : Matrix X X (ZMod 2)) * (1 + (↑U : Matrix X X (ZMod 2))))ᵀ := by
    rw [Matrix.mul_add, Matrix.mul_one, Units.inv_mul, Matrix.transpose_add, Matrix.transpose_one,
      add_comm]
  rw [hr, he, Matrix.rank_transpose, Matrix.rank_mul_eq_right_of_isUnit_det _ _
    ((Matrix.isUnit_iff_isUnit_det _).1 U⁻¹.isUnit)] at h1
  rw [hr] at h2
  rw [he]
  omega

/-- The transport of contragredient local systems is the inverse transpose. -/
theorem transport_contragredient (c c' : DecoratedCurve) (a : ℤ × ℤ) :
    transport (contragredient c) (contragredient c') a = (transport c c' (-a))ᵀ := by
  simp only [transport, zpow_transposeUnit_inv, Prod.fst_neg, Prod.snd_neg,
    Matrix.transpose_transpose, Matrix.kroneckerMap_transpose]

open Classical in
/-- The bigons of two curves have the homology of those of the curves with contragredient local
systems, once the classes of both pairs are computed. -/
theorem finrank_homology_bigonMatrix_contragredient {c c' : DecoratedCurve}
    [Fintype (intersectionParameters c.curve c'.curve)] (L : LiftedPair c.curve c'.curve)
    (h₁ : L.period₁ ≠ 1) (h₂ : L.period₂ ≠ 1) (hL : HasClassHomology L)
    (hL' : HasClassHomology (c := contragredient c) (c' := contragredient c') L) :
    finrank (ZMod 2) (homology (bigonMatrix (contragredient c) (contragredient c')).vecMulLinear) =
      finrank (ZMod 2) (homology (bigonMatrix c c').vecMulLinear) := by
  rw [finrank_homology_bigonMatrix_eq_finsum (c := contragredient c) (c' := contragredient c') L,
    finrank_homology_bigonMatrix_eq_finsum L]
  refine finsum_congr fun q => ?_
  rcases LiftedPair.fixer_eq_bot_or_eq_zmultiples h₁ h₂ (Quotient.out q) with
    hbot | ⟨a, ha1, ha2, ha⟩
  · exact (hL'.1 _ hbot).trans (hL.1 _ hbot).symm
  · rw [hL'.2 _ a ha ha1 ha2, hL.2 _ a ha ha1 ha2, transport_contragredient]
    exact congrArg _ (finrank_ker_one_add_contragredient (transportUnit c c' a))

variable
  (hclass : ∀ (c c' : DecoratedCurve) [Fintype (intersectionParameters c.curve c'.curve)],
    c.IsPulledTight → c'.IsPulledTight → IsTransverse c.curve c'.curve →
      ¬ BoundsImmersedAnnulus c.curve c'.curve →
        ∀ L : LiftedPair c.curve c'.curve, HasClassHomology L)
  {r r' : ℕ} {C : Fin r → DecoratedCurve} {C' : Fin r' → DecoratedCurve}

include hclass in
/-- **Contragredient collections have the same Floer homology.** -/
theorem finrank_floerHomology_contragredient (hC : ∀ c, (C c).IsPulledTight)
    (hC' : ∀ c, (C' c).IsPulledTight) (h : IsAdmissiblePair C C') :
    finrank (ZMod 2) (bigonHomology (fun a => contragredient (C a)) (fun a => contragredient (C' a))
      (isAdmissiblePair_contragredient h)) = finrank (ZMod 2) (bigonHomology C C' h) := by
  let _ : ∀ i : Fin r × Fin r', Fintype (intersectionParameters (C i.1).curve (C' i.2).curve) :=
    fun i => (finite_intersectionParameters (C i.1).isImmersed (C' i.2).isImmersed
      (h i.1 i.2).1).fintype
  rw [CurveFloer.finrank_floerHomology C C' h, CurveFloer.finrank_floerHomology
    (fun a => contragredient (C a)) (fun a => contragredient (C' a))
    (isAdmissiblePair_contragredient h)]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨L⟩ := nonempty_liftedPair (C i.1).isImmersed.1 (C' i.2).isImmersed.1
  have hL' : HasClassHomology (c := contragredient (C i.1)) (c' := contragredient (C' i.2)) L :=
    @hclass (contragredient (C i.1)) (contragredient (C' i.2)) _ (hC i.1) (hC' i.2) (h i.1 i.2).1
      (h i.1 i.2).2 L
  exact finrank_homology_bigonMatrix_contragredient L
    (LiftedPair.period_ne_one (L := L) (hC i.1).1) (LiftedPair.period₂_ne_one (L := L) (hC' i.2).1)
    (hclass (C i.1) (C' i.2) (hC i.1) (hC' i.2) (h i.1 i.2).1 (h i.1 i.2).2 L) hL'

include hclass in
/-- **The pairing in the other order**: Floer homology is the homology of the morphisms from a type
D structure of the contragredient of the second collection to one of the first. -/
theorem finrank_floerHomology_swap_eq_morphisms (hC : ∀ c, (C c).IsPulledTight)
    (hC' : ∀ c, (C' c).IsPulledTight) (h : IsAdmissiblePair C C') {G G' : Type*} [Fintype G]
    [DecidableEq G] [Fintype G'] [DecidableEq G'] {N : TypeD G} {N' : TypeD G'}
    (hN : IsTypeDOfCurves N C (Homeomorph.refl (ℝ × ℝ)))
    (hN' : IsTypeDOfCurves N' (fun a => contragredient (C' a)) (Homeomorph.refl (ℝ × ℝ))) :
    finrank (ZMod 2) (bigonHomology C C' h) =
      finrank (ZMod 2) (homology (morphismDiff N' N)) := by
  rw [← finrank_floerHomology_eq_of_isPulledTight hclass hC' hC (isAdmissiblePair_swap h) hN' hN,
    finrank_floerHomology_swap h (isAdmissiblePair_swap h),
    finrank_floerHomology_contragredient hclass hC hC' h]

end BorderedFloer.CurvePairing
