/-
The SO(3) state sums of the exterior of the figure-eight knot.
-/
import Canon.Bridge.Proofs.TuraevViro.CircleTubeValue
import Canon.Bridge.Proofs.TuraevViro.FigureEightBracket
import Canon.Bridge.Proofs.TuraevViro.LinkExteriorValue

/-!
# The values of the state sums of the figure-eight knot

At an odd level the state sum of the exterior is a sum of squared norms of coloured brackets, and
for the figure-eight knot Habiro's formula gives these.

## Main results

* `Knot.Tube.invariantSO3_figureEight`
-/

noncomputable section

open Set Finset LaurentPolynomial
open scoped Manifold Real

namespace Knot

open Canon (bracketEval bracketQInt) in
open Canon.FigureEight in
/-- **The state sums of the exterior of the figure-eight knot.** -/
theorem Tube.invariantSO3_figureEight (T : Tube figureEight.toSphere)
    (G : TuraevViro.GluedTetrahedra ↥T.exterior) {r : ℕ} (hodd : Odd r) (hr : 3 ≤ r) :
    G.invariantSO3 r (Units.mk0 (Complex.exp (π * Complex.I / r)) (Complex.exp_ne_zero _)) =
      (figureEightTuraevViro (r / 2) : ℂ) := by
  classical
  obtain ⟨v, hv, -⟩ :=
    Canon.SpatialFramedLink.exists_framingNumber_eq_apply figureEight.toPeriodOne fun _ => 0
  set F : Canon.SpatialFramedLink := ⟨figureEight.toPeriodOne, v, hv⟩
  obtain ⟨D, hD⟩ := F.exists_representsFramed
  obtain ⟨t, ht, hcore, hval⟩ := F.exists_tubes_so3TuraevViroSum_eq (show 0 < 1 from one_pos)
  set A : ℂˣ := Units.mk0 (Complex.exp (π * Complex.I / r)) (Complex.exp_ne_zero _) with hA
  obtain ⟨m, rfl⟩ := hodd
  rw [show (2 * m + 1) / 2 = m by omega]
  refine Tube.invariantSO3_eq_of_circleTubes (Link.IsotopicB.refl _) rfl T ht hcore
    (r := 2 * m + 1) (by omega) (A := A) (fun G' => ?_) G
  have hq : ((A ^ 2 : ℂˣ) : ℂ) = Complex.exp (2 * π * Complex.I / (2 * m + 1 : ℕ)) := by
    rw [Units.val_pow_eq_pow_val, hA, Units.val_mk0, ← Complex.exp_nat_mul]
    ring_nf
  have hone : D.numComponents = 1 := hD.represents.isKnotDiagram_iff.2 figureEight.toPeriodOneKnot.2
  have hcard : Fintype.card D.Component = 1 := D.card_component.trans hone
  have : Unique D.Component := (Fintype.equivFinOfCardEq hcard).unique
  have hnorm : ∀ n : ℕ, n ≠ 0 → ‖bracketEval A (D.coloredBracket fun _ => (n : ℤ) - 1)‖ ^ 2 =
      (Real.sin (n * (2 * π / (2 * m + 1 : ℕ))) / Real.sin (2 * π / (2 * m + 1 : ℕ)) *
        VolumeConjecture.figureEightSum (2 * n / (2 * m + 1 : ℕ)) n) ^ 2 := by
    intro n hn
    have h := congrArg (fun p => ‖bracketEval A p‖)
      ((coloredJones_eq_of_represents (K := figureEight.toPeriodOneKnot)
        isFigureEight_toPeriodOne hD.represents n).trans (coloredJones_eq n))
    have hu : ∀ u : ℤˣ, ‖bracketEval A (C (u : ℤ))‖ = 1 := fun u => by
      obtain rfl | rfl := Int.units_eq_one_or u <;> simp
    simp only [Canon.LinkDiagram.coloredJones, map_mul, norm_mul, hu,
      bracketEval_T_of_eq_exp (a := A) rfl, Complex.norm_exp_ofReal_mul_I, one_mul,
      bracketEval_reducedSum (a := A) rfl hn, Complex.norm_real,
      bracketEval_bracketQInt_of_eq_exp (a := A) rfl hr] at h
    rw [h, ← norm_mul, Real.norm_eq_abs, sq_abs]
  rw [hval (2 * m + 1) ⟨m, rfl⟩ hr _ A hq rfl D hD G', Canon.LinkDiagram.so3Eta_of_eq_exp rfl,
    show (2 * m + 1 - 1) / 2 = m by omega]
  have hsum : ∑ c : D.Component → Fin m, ‖bracketEval A (D.coloredBracket fun i => (c i : ℤ))‖ ^ 2 =
      ∑ i ∈ Icc 1 m, (Real.sin (i * (2 * π / (2 * m + 1 : ℕ))) /
        Real.sin (2 * π / (2 * m + 1 : ℕ)) *
          VolumeConjecture.figureEightSum (2 * i / (2 * m + 1 : ℕ)) i) ^ 2 := by
    refine Finset.sum_bij (fun c _ => (c default : ℕ) + 1)
      (fun c _ => Finset.mem_Icc.2 ⟨by omega, (c default).2⟩)
      (fun c _ c' _ h => funext fun i => Fin.ext ?_) (fun n hn => ?_) fun c _ => ?_
    · rw [Subsingleton.elim i default]
      omega
    · rw [Finset.mem_Icc] at hn
      exact ⟨fun _ => ⟨n - 1, by omega⟩, Finset.mem_univ _, by simp; omega⟩
    · rw [← hnorm _ (Nat.succ_ne_zero _)]
      simp only [Nat.cast_succ, add_sub_cancel_right]
      exact congrArg (fun d => ‖bracketEval A (D.coloredBracket d)‖ ^ 2)
        (funext fun i => by rw [Subsingleton.elim i default])
  rw [hsum, figureEightTuraevViro, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    div_pow, mul_pow, Real.sq_sqrt (by positivity)]
  norm_num

end Knot

end
