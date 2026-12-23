import Canon.GaussDiagram.Formula.Witnesses.Trefoil
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Long knots over an S-shaped path

For a smooth `g` the long knot with first coordinate that of the long trefoil, second `g t` and
height `t` in the middle. Its shadow can have a tangency or a triple point.

## Main results

* `Knot.LongKnot.SShape.exists_tangency`: immersed, no triple point, not regular.
* `Knot.LongKnot.SShape.exists_triplePoint`: immersed, transversal, not regular.
-/

open scoped ContDiff

namespace Knot.LongKnot.SShape

open Trefoil

/-- The S-shaped long knot with second coordinate `g` in the middle. -/
noncomputable def knot (g g' : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (hd : ∀ t, HasDerivAt g (g' t) t)
    (h1 : g' 1 ≠ 0) (h1' : g' (-1) ≠ 0) : LongKnot where
  toFun t := !₂[coordX t, cutoff t * g t, cutoff t * t]
  contDiff' := by
    refine (contDiff_euclidean (𝕜 := ℝ)).2 fun i => ?_
    fin_cases i
    · exact contDiff_coordX
    · exact contDiff_cutoff.mul hg
    · exact contDiff_cutoff.mul contDiff_id
  deriv_ne_zero' t := by
    obtain ⟨x', _, hx, _, hp, hm⟩ := hasDerivAt_coord t
    obtain ⟨d, hc, -, hmid, -⟩ := hasDerivAt_cutoff t
    have h : HasDerivAt (fun u => ![coordX u, cutoff u * g u, cutoff u * u])
        ![x', d * (-t / 3) * g t + cutoff t * g' t, d * (-t / 3) * t + cutoff t * 1] t := by
      refine hasDerivAt_pi.2 fun i => ?_
      fin_cases i
      · exact hx
      · exact hc.mul (hd t)
      · exact hc.mul (hasDerivAt_id t)
    have h' : HasDerivAt (fun u => !₂[coordX u, cutoff u * g u, cutoff u * u])
        !₂[x', d * (-t / 3) * g t + cutoff t * g' t, d * (-t / 3) * t + cutoff t * 1] t :=
      (PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 _).comp_hasDerivAt t h
    rw [h'.deriv]
    intro e
    rcases lt_or_ge (5 / 2) |t| with ht | ht
    · exact (hp ht).ne' (by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) e)
    · have e2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) e
      simp [hmid ht, cutoff_eq_one ht] at e2
  injective' s t e := by
    by_contra hst
    obtain ⟨hs, ht⟩ := abs_lt_of_coordX_eq hst
      (by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) e)
    have e2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) e
    simp [cutoff_eq_one hs.le, cutoff_eq_one ht.le] at e2
    exact hst e2
  eq_line' := ⟨7 / 2, fun t ht => by simp [line, coordX, cutoff_eq_zero ht]⟩

variable {g g' : ℝ → ℝ} {hg : ContDiff ℝ ∞ g} {hd : ∀ t, HasDerivAt g (g' t) t} {h1 : g' 1 ≠ 0}
  {h1' : g' (-1) ≠ 0}

/-- The shadow. -/
theorem proj_knot (t : ℝ) : (knot g g' hg hd h1 h1').proj t = !₂[coordX t, cutoff t * g t] := by
  ext i
  fin_cases i <;> simp [proj, knot, Diagram.vertProj]

/-- The velocity of the shadow in the middle, and that it vanishes nowhere. -/
theorem deriv_proj_knot (t : ℝ) :
    deriv (knot g g' hg hd h1 h1').proj t ≠ 0 ∧
      (|t| ≤ 5 / 2 → deriv (knot g g' hg hd h1 h1').proj t = !₂[(3 * t ^ 2 - 3) / 10, g' t]) := by
  obtain ⟨x', _, hx, _, hp, hm⟩ := hasDerivAt_coord t
  obtain ⟨d, hc, -, hmid, -⟩ := hasDerivAt_cutoff t
  have h : HasDerivAt (fun u => ![coordX u, cutoff u * g u])
      ![x', d * (-t / 3) * g t + cutoff t * g' t] t := by
    refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i
    · exact hx
    · exact hc.mul (hd t)
  have h' : deriv (knot g g' hg hd h1 h1').proj t =
      !₂[x', d * (-t / 3) * g t + cutoff t * g' t] := by
    rw [funext proj_knot]
    exact ((PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 _).comp_hasDerivAt t h).deriv
  refine ⟨fun e => ?_, fun ht => by rw [h', (hm ht).1, hmid ht, cutoff_eq_one ht]; simp⟩
  rw [h'] at e
  have e0 : x' = 0 := by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) e
  rcases lt_or_ge (5 / 2) |t| with ht | ht
  · exact (hp ht).ne' e0
  · have e1 : g' t = 0 := by
      simpa [hmid ht, cutoff_eq_one ht] using
        congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) e
    have h2 : (t - 1) * (t + 1) = 0 := by
      rw [(hm ht).1] at e0
      linear_combination 10 / 3 * e0
    rcases mul_eq_zero.1 h2 with h | h
    · rw [show t = 1 by linarith] at e1; exact h1 e1
    · rw [show t = -1 by linarith] at e1; exact h1' e1

/-- Two parameters over one point of the shadow. -/
theorem crossing_knot {s t : ℝ} (hst : s ≠ t)
    (h : (knot g g' hg hd h1 h1').proj s = (knot g g' hg hd h1 h1').proj t) :
    |s| < 5 / 2 ∧ |t| < 5 / 2 ∧ s ^ 2 + s * t + t ^ 2 = 3 ∧ g s = g t := by
  rw [proj_knot, proj_knot] at h
  have hX : coordX s = coordX t := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
  obtain ⟨hs, ht⟩ := abs_lt_of_coordX_eq hst hX
  refine ⟨hs, ht, ?_, ?_⟩
  · simp only [coordX, cutoff_eq_one hs.le, cutoff_eq_one ht.le] at hX
    have e1 : (s - t) * (s ^ 2 + s * t + t ^ 2 - 3) = 0 := by linear_combination 10 * hX
    linarith [(mul_eq_zero.1 e1).resolve_left (sub_ne_zero.2 hst)]
  · simpa [cutoff_eq_one hs.le, cutoff_eq_one ht.le] using
      congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h

/-- A shadow with a self-tangency, immersed and without triple point. -/
theorem exists_tangency : ∃ K : LongKnot, (∀ t, deriv K.proj t ≠ 0) ∧
    (∀ s t u, K.proj s = K.proj t → K.proj t = K.proj u → s = t ∨ t = u ∨ s = u) ∧
    ¬ K.IsRegular := by
  let g : ℝ → ℝ := fun t => (t ^ 2 - 3) ^ 2
  let g' : ℝ → ℝ := fun t => 4 * t * (t ^ 2 - 3)
  have hd : ∀ t, HasDerivAt g (g' t) t := fun t =>
    ((((hasDerivAt_id t).pow 2).sub_const 3).pow 2).congr_deriv (by simp [g']; ring)
  refine ⟨knot g g' ((contDiff_id.pow 2).sub contDiff_const |>.pow 2) hd (by norm_num [g'])
    (by norm_num [g']), fun t => (deriv_proj_knot t).1, fun s t u h h' => ?_, fun h => ?_⟩
  · by_contra hne
    simp only [not_or] at hne
    obtain ⟨hst, htu, hsu⟩ := hne
    have key : ∀ a b : ℝ, a ^ 2 + a * b + b ^ 2 = 3 → g a = g b → a ≠ b → b = -a := by
      intro a b e1 e2 hab
      have e3 : (a - b) * (a + b) ^ 3 = 0 := by
        have e4 : (a - b) * (a + b) * (a ^ 2 + b ^ 2 - 6) = 0 := by
          simp only [g] at e2; linear_combination e2
        linear_combination -e4 + 2 * (a - b) * (a + b) * e1
      have := pow_eq_zero_iff three_ne_zero |>.1
        ((mul_eq_zero.1 e3).resolve_left (sub_ne_zero.2 hab))
      linarith
    obtain ⟨-, -, e1, e2⟩ := crossing_knot hst h
    obtain ⟨-, -, e3, e4⟩ := crossing_knot hsu (h.trans h')
    exact htu ((key s t e1 e2 hst).trans (key s u e3 e4 hsu).symm)
  · have hr := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    have h0 : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
    have hlt : |√3| ≤ 5 / 2 := by rw [abs_of_pos h0]; nlinarith
    have hli := h.2.1 (√3) (-√3) (by linarith) (by
      rw [proj_knot, proj_knot]
      simp [coordX, cutoff_eq_one hlt, cutoff_eq_one ((abs_neg (√3)).trans_le hlt), g, hr]
      linear_combination (2 * √3) * hr)
    rw [(deriv_proj_knot _).2 hlt, (deriv_proj_knot _).2 ((abs_neg (√3)).trans_le hlt),
      LinearIndependent.pair_iff] at hli
    have := hli 1 (-1) (by ext i; fin_cases i <;> simp [g', hr])
    norm_num at this

/-- A shadow with a transversal triple point. -/
theorem exists_triplePoint : ∃ K : LongKnot, (∀ t, deriv K.proj t ≠ 0) ∧
    (∀ s t, s ≠ t → K.proj s = K.proj t →
      LinearIndependent ℝ ![deriv K.proj s, deriv K.proj t]) ∧
    ¬ K.IsRegular := by
  let g : ℝ → ℝ := fun t => t ^ 4 - 3 * t ^ 2
  let g' : ℝ → ℝ := fun t => 4 * t ^ 3 - 6 * t
  have hd : ∀ t, HasDerivAt g (g' t) t := fun t =>
    (((hasDerivAt_id t).pow 4).sub (((hasDerivAt_id t).pow 2).const_mul 3)).congr_deriv
      (by simp [g']; ring)
  refine ⟨knot g g' ((contDiff_id.pow 4).sub (contDiff_const.mul (contDiff_id.pow 2))) hd
    (by norm_num [g']) (by norm_num [g']), fun t => (deriv_proj_knot t).1, fun s t hst h => ?_,
    fun h => ?_⟩
  · obtain ⟨hs, ht, e1, e2⟩ := crossing_knot hst h
    have e3 : (s + t) * (s * t) = 0 := by
      have e4 : (s - t) * ((s + t) * (s * t)) = 0 := by
        simp only [g] at e2
        linear_combination (s - t) * (s + t) * e1 - e2
      exact (mul_eq_zero.1 e4).resolve_left (sub_ne_zero.2 hst)
    have hdet : (3 * s ^ 2 - 3) * g' t - (3 * t ^ 2 - 3) * g' s ≠ 0 := by
      simp only [g']
      rcases mul_eq_zero.1 e3 with e | e
      · obtain rfl : t = -s := by linarith
        have hs2 : s ^ 2 = 3 := by linarith
        have hs0 : s ≠ 0 := fun e => by rw [e] at hs2; norm_num at hs2
        intro hc
        exact hs0 (by linear_combination (-1 / 72) * hc - (s * (s ^ 2) / 3 + s / 6) * hs2)
      · rcases mul_eq_zero.1 e with e | e <;> rw [e] at e1 hst ⊢ <;> intro hc
        · exact hst (by linear_combination (1 / 18) * hc + (2 / 3) * t * e1)
        · exact hst (by linear_combination (1 / 18) * hc + (-2 / 3) * s * e1)
    rw [(deriv_proj_knot s).2 hs.le, (deriv_proj_knot t).2 ht.le, LinearIndependent.pair_iff]
    intro p q hpq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hpq
    have h3 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hpq
    simp at h0 h3
    exact ⟨(mul_eq_zero.1 (show p * ((3 * s ^ 2 - 3) * g' t - (3 * t ^ 2 - 3) * g' s) = 0 by
        linear_combination 10 * g' t * h0 - (3 * t ^ 2 - 3) * h3)).resolve_right hdet,
      (mul_eq_zero.1 (show q * ((3 * s ^ 2 - 3) * g' t - (3 * t ^ 2 - 3) * g' s) = 0 by
        linear_combination (3 * s ^ 2 - 3) * h3 - 10 * g' s * h0)).resolve_right hdet⟩
  · have hr := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    have h0 : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
    have hlt : |√3| ≤ 5 / 2 := by rw [abs_of_pos h0]; nlinarith
    have hp : ∀ u : ℝ, |u| ≤ 5 / 2 → u * (u ^ 2 - 3) = 0 →
        (knot g g' ((contDiff_id.pow 4).sub (contDiff_const.mul (contDiff_id.pow 2))) hd
          (by norm_num [g']) (by norm_num [g'])).proj u = !₂[(0 : ℝ), 0] := fun u hu e => by
      rw [proj_knot, coordX, cutoff_eq_one hu]
      simp only [g]
      rw [show u + 1 * ((u ^ 3 - 3 * u) / 10 - u) = 0 by linear_combination e / 10,
        show (1 : ℝ) * (u ^ 4 - 3 * u ^ 2) = 0 by linear_combination u * e]
    have a := hp 0 (by norm_num) (by ring)
    have b := hp (√3) hlt (by rw [hr]; ring)
    have c := hp (-√3) ((abs_neg (√3)).trans_le hlt) (by rw [neg_sq, hr]; ring)
    rcases h.2.2 0 (√3) (-√3) (a.trans b.symm) (b.trans c.symm) with e | e | e <;> linarith

end Knot.LongKnot.SShape
