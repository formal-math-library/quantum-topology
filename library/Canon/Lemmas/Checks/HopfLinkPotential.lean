/-
The Conway potential function of the Hopf link.
-/
import Canon.LinkPoly.ConwayPotential
import Canon.Lemmas.Homfly.Examples
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The Conway potential function of the Hopf link

The Hopf link is drawn with two crossings.  With the orientation for which both are positive the
linking number of the two circles is `1`, and the potential function is `1` at every point with
coordinates in a field (`Checks.HopfLinkPotential.conwayPotential_hopf`).
-/

noncomputable section

namespace Checks.HopfLinkPotential

open Diagram LinkPoly HomflyExample

/-- Both crossings are positive. -/
theorem sign_eq_one : ∀ c, hopf.sign hopfPosO c = 1 := by decide

/-- The dart at the place `i` of the crossing `c`. -/
def dart (c : Fin 2) (i : ZMod 4) : hopf.Dart := (c, i)

/-- The state sum with two states. -/
theorem potentialSum_eq_pair {R : Type*} [CommRing R] (x : hopf.Dart → Rˣ) (b : hopf.Dart)
    (i j k l : ZMod 4) (hne : (![i, j] : Fin 2 → ZMod 4) ≠ ![k, l])
    (h : Finset.univ.filter (IsPotentialState hopf b) = {![i, j], ![k, l]}) :
    potentialSum hopf hopfPosO x (Sum.inl b) =
      potentialWeight hopf hopfPosO x (dart 0 i) *
          potentialWeight hopf hopfPosO x (dart 1 j) +
        potentialWeight hopf hopfPosO x (dart 0 k) *
          potentialWeight hopf hopfPosO x (dart 1 l) := by
  rw [potentialSum, if_pos (show hopf.loops = 0 from rfl), ← Finset.sum_filter, h]
  exact (Finset.sum_pair hne).trans
    (congrArg₂ (· + ·) (Fin.prod_univ_two _) (Fin.prod_univ_two _))

/-- The state sum relative to a base arc is `t - t⁻¹`, with `t` the variable of its circle, over
every commutative ring. -/
theorem potentialSum_hopf {R : Type*} [CommRing R] (x : hopf.Component → Rˣ) (b : hopf.Dart) :
    potentialSum hopf hopfPosO (fun d => x (hopf.componentOf d)) (Sum.inl b) =
      (x (hopf.componentOf b) : R) - (((x (hopf.componentOf b))⁻¹ : Rˣ) : R) := by
  set y : hopf.Dart → Rˣ := fun d => x (hopf.componentOf d) with hy
  change potentialSum hopf hopfPosO y (Sum.inl b) = (y b : R) - (((y b)⁻¹ : Rˣ) : R)
  have hc : ∀ d e, hopf.componentOf d = hopf.componentOf e → y d = y e := fun d e h => congrArg x h
  clear_value y
  obtain ⟨u, hu⟩ : ∃ u, y (dart 0 0) = u := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, y (dart 0 1) = v := ⟨_, rfl⟩
  have y02 : y (dart 0 2) = u := (hc _ _ (by decide)).trans hu
  have y03 : y (dart 0 3) = v := (hc _ _ (by decide)).trans hv
  have y10 : y (dart 1 0) = v := (hc _ _ (by decide)).trans hv
  have y11 : y (dart 1 1) = u := (hc _ _ (by decide)).trans hu
  have y12 : y (dart 1 2) = v := (hc _ _ (by decide)).trans hv
  have y13 : y (dart 1 3) = u := (hc _ _ (by decide)).trans hu
  have w00 : potentialWeight hopf hopfPosO y (dart 0 0) = -((u⁻¹ : Rˣ) : R) := by
    rw [← hu]; rfl
  have w01 : potentialWeight hopf hopfPosO y (dart 0 1) = (1 : R) := rfl
  have w02 : potentialWeight hopf hopfPosO y (dart 0 2) = (v : R) := by rw [← hv]; rfl
  have w03 : potentialWeight hopf hopfPosO y (dart 0 3) = (v : R) * ((u⁻¹ : Rˣ) : R) := by
    rw [← hv, ← hu]; rfl
  have w10 : potentialWeight hopf hopfPosO y (dart 1 0) = (u : R) := by rw [← y11]; rfl
  have w11 : potentialWeight hopf hopfPosO y (dart 1 1) = (u : R) * ((v⁻¹ : Rˣ) : R) := by
    rw [← y11, ← y10]; rfl
  have w12 : potentialWeight hopf hopfPosO y (dart 1 2) = -((v⁻¹ : Rˣ) : R) := by
    rw [← y10]; rfl
  have w13 : potentialWeight hopf hopfPosO y (dart 1 3) = (1 : R) := rfl
  have huu : (u : R) * ((u⁻¹ : Rˣ) : R) = 1 := Units.mul_inv u
  have hvv : (v : R) * ((v⁻¹ : Rˣ) : R) = 1 := Units.mul_inv v
  have h1 : ∀ c : Fin 2, c = 0 ∨ c = 1 := by decide
  have h2 : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  obtain ⟨c, i, rfl⟩ : ∃ c i, b = dart c i := ⟨b.1, b.2, rfl⟩
  rcases h1 c with rfl | rfl <;> rcases h2 i with rfl | rfl | rfl | rfl
  · rw [potentialSum_eq_pair y _ 2 1 3 2 (by decide) (by decide), w02, w11, w03, w12, hu]
    linear_combination ((u : R) - ((u⁻¹ : Rˣ) : R)) * hvv
  · rw [potentialSum_eq_pair y _ 0 1 3 0 (by decide) (by decide), w00, w11, w03, w10, hv]
    linear_combination ((v : R) - ((v⁻¹ : Rˣ) : R)) * huu
  · rw [potentialSum_eq_pair y _ 0 3 1 0 (by decide) (by decide), w00, w13, w01, w10, y02]
    ring
  · rw [potentialSum_eq_pair y _ 1 2 2 3 (by decide) (by decide), w01, w12, w02, w13, y03]
    ring
  · rw [potentialSum_eq_pair y _ 1 2 2 3 (by decide) (by decide), w01, w12, w02, w13, y10]
    ring
  · rw [potentialSum_eq_pair y _ 0 3 1 0 (by decide) (by decide), w00, w13, w01, w10, y11]
    ring
  · rw [potentialSum_eq_pair y _ 0 1 3 0 (by decide) (by decide), w00, w11, w03, w10, y12]
    linear_combination ((v : R) - ((v⁻¹ : Rˣ) : R)) * huu
  · rw [potentialSum_eq_pair y _ 2 1 3 2 (by decide) (by decide), w02, w11, w03, w12, y13]
    linear_combination ((u : R) - ((u⁻¹ : Rˣ) : R)) * hvv

/-- The Laurent polynomial `t T - t⁻¹ T⁻¹` is not zero. -/
theorem scaledVariable_sub_inv_ne_zero {K : Type*} [Field K] (t : Kˣ) :
    (scaledVariable t : LaurentPolynomial K) - ((scaledVariable t)⁻¹ : (LaurentPolynomial K)ˣ) ≠
      0 := fun h => by
  have h1 := congrArg (fun p : LaurentPolynomial K => p.coeff 1) h
  simp [scaledVariable, ← LaurentPolynomial.single_eq_C_mul_T] at h1

/-- The potential function of the Hopf link with linking number `1` is `1` at every point. -/
theorem conwayPotential_hopf {K : Type*} [Field K] (x : hopf.Component → Kˣ) :
    conwayPotential hopf hopfPosO x = 1 := by
  have h1 : ∀ b : hopf.Dart ⊕ Fin hopf.loops,
      potentialSum hopf hopfPosO (fun d => x (hopf.componentOf d)) b =
        1 * ((x (Sum.elim hopf.componentOf hopf.loopComponent b) : K) -
          ((x (Sum.elim hopf.componentOf hopf.loopComponent b))⁻¹ : Kˣ)) := by
    rintro (b | k)
    · exact (potentialSum_hopf x b).trans (one_mul _).symm
    · exact k.elim0
  have h2 : ∀ b : hopf.Dart ⊕ Fin hopf.loops,
      potentialSum hopf hopfPosO (fun d => scaledVariable (x (hopf.componentOf d))) b =
        1 * ((scaledVariable (x (Sum.elim hopf.componentOf hopf.loopComponent b)) :
            LaurentPolynomial K) -
          ((scaledVariable (x (Sum.elim hopf.componentOf hopf.loopComponent b)))⁻¹ :
            (LaurentPolynomial K)ˣ)) := by
    rintro (b | k)
    · exact (potentialSum_hopf (fun c => scaledVariable (x c)) b).trans (one_mul _).symm
    · exact k.elim0
  unfold conwayPotential
  split_ifs with hu hQ
  · exact (hu.choose_spec.2 1 h1).symm
  · exact (congrArg _ (hQ.choose_spec.2 1 h2).symm).trans (map_one _)
  · exact absurd ⟨1, h2, fun Q hQ' => mul_right_cancel₀ (scaledVariable_sub_inv_ne_zero _)
      ((hQ' (Sum.inl (dart 0 0))).symm.trans (h2 (Sum.inl (dart 0 0))))⟩ hQ

end Checks.HopfLinkPotential
