/-
Connected alternating diagrams have few Fox colourings modulo large primes.
-/
import Canon.Bridge.Proofs.Knot.SeifertCircleSurface
import Canon.Knot.SeifertAlexander
import Canon.Lemmas.Knot.CrowellMurasugi.Coefficients
import Canon.Lemmas.Knot.CrowellMurasugi.SurfaceMatrixSize
import Canon.Lemmas.Knot.Signature.Colourings
import Mathlib.Data.Nat.Prime.Infinite

/-!
# Fox colourings of connected alternating diagrams

By Crowell and Murasugi the coefficients of `det (V - t Vᵀ)` alternate in sign for a link with a
connected alternating diagram, so the value at `t = -1`, which is `det (V + Vᵀ)`, is not zero.
Modulo a prime that does not divide it the only Fox colourings are the constant ones.

## Main results

* `LaurentPolynomial.eval₂_neg_one_ne_zero_of_alternating`: an integer Laurent polynomial with
  alternating coefficients does not vanish at `-1`;
* `Knot.IsSeifertMatrix.det_add_transpose_ne_zero_of_isAlternating`: the determinant of a link
  with a connected alternating diagram is not zero;
* `Knot.exists_prime_numFoxColourings_eq_of_isAlternating`: only constant colourings.
-/

open scoped Manifold LaurentPolynomial Matrix
open LaurentPolynomial

namespace LaurentPolynomial

/-- An integer Laurent polynomial whose coefficients alternate strictly in sign on an interval
and vanish outside it, and whose first coefficient is not zero, does not vanish at `-1`. -/
theorem eval₂_neg_one_ne_zero_of_alternating (f : ℤ[T;T⁻¹]) {a : ℤ} {d : ℕ} (ha : f.coeff a ≠ 0)
    (hout : ∀ k : ℤ, k < a ∨ a + d < k → f.coeff k = 0)
    (halt : ∀ i : ℕ, i < d → f.coeff (a + i) * f.coeff (a + i + 1) < 0) :
    eval₂ (RingHom.id ℤ) (-1) f ≠ 0 := by
  classical
  -- all terms of the value have the sign of the first one
  have hsign : ∀ i : ℕ, i ≤ d →
      0 < f.coeff a * a.negOnePow * (f.coeff (a + i) * (a + i).negOnePow) := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [Nat.cast_zero, add_zero]
      exact mul_self_pos.2 (mul_ne_zero ha (Units.ne_zero _))
    | succ i ih =>
      intro hi
      have h1 := ih (Nat.le_of_succ_le hi)
      have h2 := halt i hi
      have h3 : ((a + (i + 1 : ℕ) : ℤ).negOnePow : ℤ) = -((a + i : ℤ).negOnePow : ℤ) := by
        rw [Nat.cast_add, Nat.cast_one, ← add_assoc, Int.negOnePow_succ, Units.val_neg]
      rw [h3, show a + ((i + 1 : ℕ) : ℤ) = a + i + 1 by push_cast; ring]
      set x := f.coeff (a + i)
      set y := f.coeff (a + i + 1)
      set c := f.coeff a * (a.negOnePow : ℤ)
      set s := ((a + i : ℤ).negOnePow : ℤ)
      have h4 : 0 < -(x * y) * (c * (x * s)) := mul_pos (neg_pos.2 h2) h1
      have h5 : -(x * y) * (c * (x * s)) = x * x * (c * (y * -s)) := by ring
      rw [h5] at h4
      exact pos_of_mul_pos_right h4 (mul_self_nonneg x)
  have hval : ∀ k : ℤ, eval₂ (RingHom.id ℤ) (-1) (C (f.coeff k) * T k) =
      f.coeff k * k.negOnePow := fun k => by
    simp [Int.negOnePow_def]
  have hf : f = ∑ i ∈ Finset.range (d + 1), C (f.coeff (a + i)) * T (a + i) := by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun k => ?_)
    simp only [AddMonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply,
      ← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases hk : k < a ∨ a + d < k
    · rw [hout k hk, Finset.sum_eq_zero fun i hi => if_neg ?_]
      have := Finset.mem_range.1 hi
      omega
    · simp only [not_or, not_lt] at hk
      rw [Finset.sum_eq_single (k - a).toNat]
      · rw [if_pos (by omega), show a + ((k - a).toNat : ℤ) = k by omega]
      · exact fun i _ hi => if_neg (by omega)
      · exact fun h => absurd (Finset.mem_range.2 (by omega)) h
  have hsum : eval₂ (RingHom.id ℤ) (-1) f =
      ∑ i ∈ Finset.range (d + 1), f.coeff (a + i) * ((a + i : ℤ).negOnePow : ℤ) := by
    conv_lhs => rw [hf, map_sum]
    exact Finset.sum_congr rfl fun i _ => hval _
  rw [hsum]
  intro h
  have hpos : 0 < f.coeff a * a.negOnePow *
      ∑ i ∈ Finset.range (d + 1), f.coeff (a + i) * ((a + i : ℤ).negOnePow : ℤ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_pos (fun i hi => hsign i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))) (by simp)
  rw [h, mul_zero] at hpos
  exact lt_irrefl _ hpos

end LaurentPolynomial

namespace Knot

open Diagram

variable {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- The determinant `det (V + Vᵀ)` of a link with a connected alternating diagram is not zero. -/
theorem IsSeifertMatrix.det_add_transpose_ne_zero_of_isAlternating (hn : 0 < n) {r : ℕ}
    {V : Matrix (Fin r) (Fin r) ℤ} (hV : IsSeifertMatrix L V) {D : PD} {o : D.Orientation}
    (hD : D.IsDiagramOf o L) (halt : D.IsAlternating) (hconn : D.IsConnected) :
    (V + V.transpose).det ≠ 0 := by
  obtain ⟨a, d, -, ha, -, hout, hsgn⟩ :=
    CrowellMurasugi.exists_coeff_seifertAlexander hn hV hD halt hconn
  have h := eval₂_neg_one_ne_zero_of_alternating V.seifertAlexander ha hout hsgn
  have he : eval₂ (RingHom.id ℤ) (-1) V.seifertAlexander = (V + V.transpose).det := by
    rw [Matrix.seifertAlexander, RingHom.map_det]
    congr 1
    ext i j
    simp
  rwa [he] at h

/-- **A connected alternating diagram has only constant Fox colourings modulo some prime.** -/
theorem exists_prime_numFoxColourings_eq_of_isAlternating (hn : 0 < n) {D : PD}
    {o : D.Orientation} (hD : D.IsDiagramOf o L) (halt : D.IsAlternating)
    (hconn : D.IsConnected) : ∃ p : ℕ, p.Prime ∧ D.numFoxColourings p = p := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨F, ν, g, hF, hg, -⟩ := exists_isOrientedSurface_seifertCircles L hD hconn
  obtain ⟨V, hV'⟩ := hF.exists_onSurface_of_isOfType hg
  have hV : IsSeifertMatrix L V := ⟨F, ν, hF, hV'⟩
  have hdet := hV.det_add_transpose_ne_zero_of_isAlternating m.succ_pos hD halt hconn
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes ((V + V.transpose).det.natAbs + 1)
  refine ⟨p, hprime, ?_⟩
  have : Fact p.Prime := ⟨hprime⟩
  rw [hV.numFoxColourings_eq_mul_natCard_ker hD p]
  have hu : IsUnit ((V + V.transpose).map (Int.cast : ℤ → ZMod p)) := by
    refine (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 fun h => ?_)
    have h' : ((Int.castRingHom (ZMod p)).mapMatrix (V + V.transpose)).det = 0 := h
    rw [← RingHom.map_det, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at h'
    have := Nat.le_of_dvd (Int.natAbs_pos.2 hdet) (Int.natCast_dvd.1 h')
    omega
  refine (mul_eq_left₀ hprime.ne_zero).2 (Nat.card_eq_one_iff_unique.2 ⟨?_, ?_⟩)
  · exact ⟨fun x y => Subtype.ext
      (Matrix.mulVec_injective_iff_isUnit.2 hu (x.2.trans y.2.symm))⟩
  · exact ⟨⟨0, Matrix.mulVec_zero _⟩⟩

end Knot
