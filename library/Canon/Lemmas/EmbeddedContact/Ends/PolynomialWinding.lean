/-
The winding numbers of polynomials.
-/
import Canon.Lemmas.EmbeddedContact.Ends.WindingRules
import Mathlib.Analysis.Complex.Polynomial.Basic
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.EmbeddedContact.Ends.StrandProducts
import Canon.Lemmas.EmbeddedContact.Ends.WindingNumbers

/-!
# Winding numbers of polynomials

Along the boundary of a disc a polynomial turns as often as it has roots in the disc.

## Main result

* `EmbeddedContact.Ends.hasWinding_eval`
-/

open Complex Metric Polynomial

noncomputable section

namespace EmbeddedContact.Ends

variable {f g : ℝ → ℂ} {T : ℝ} {k l : ℤ}

/-- The winding number of a product of two functions. -/
theorem HasWinding.mul (hf : HasWinding f T k) (hg : HasWinding g T l) :
    HasWinding (fun t => f t * g t) T (k + l) := by
  simpa [Fin.prod_univ_two] using
    HasWinding.prod (f := ![f, g]) (k := ![k, l]) (Fin.forall_fin_two.2 ⟨hf, hg⟩)

/-- The exponential of a closed curve does not turn. -/
theorem hasWinding_exp {φ : ℝ → ℂ} (hφ : Continuous φ) (hT : φ T = φ 0) :
    HasWinding (fun t => exp (φ t)) T 0 := by
  refine ⟨fun t => exp_ne_zero _, fun t => (φ t).im / (2 * Real.pi), by fun_prop, fun t => ?_,
    by simp [hT]⟩
  beta_reduce
  rw [norm_exp, ofReal_exp, ← exp_add]
  congr 1
  conv_lhs => rw [← re_add_im (φ t)]
  have := Real.pi_ne_zero
  push_cast
  field_simp

/-- The points of a circle. -/
theorem circle_mem_sphere (z : ℂ) {s : ℝ} (hs : 0 ≤ s) (t : ℝ) :
    z + s * exp (2 * Real.pi * t * I) ∈ sphere z s := by
  have h := norm_exp_ofReal_mul_I (2 * Real.pi * t)
  push_cast at h
  rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_mul, h, norm_real, Real.norm_of_nonneg hs,
    mul_one]

open Classical in
/-- A circle turns once round the points inside and not round those outside. -/
private theorem hasWinding_circle_sub {z a : ℂ} {s : ℝ} (hs : 0 < s) (ha : a ∉ sphere z s) :
    HasWinding (fun t => z + s * exp (2 * Real.pi * t * I) - a) 1
      (if a ∈ ball z s then 1 else 0) := by
  have hc : Continuous fun t : ℝ => z + s * exp (2 * Real.pi * t * I) - a := by fun_prop
  have h1 : z + s * exp (2 * Real.pi * (1 : ℝ) * I) - a =
      z + s * exp (2 * Real.pi * (0 : ℝ) * I) - a := by simp
  have h2 (t : ℝ) : ‖(s : ℂ) * exp (2 * Real.pi * t * I)‖ = s := by
    simpa [mem_sphere_iff_norm] using circle_mem_sphere z hs.le t
  split_ifs with h
  · have h3 : HasWinding (fun t => (s : ℂ) * exp (2 * Real.pi * t * I)) 1 1 := by
      exact ⟨fun t => norm_ne_zero_iff.1 ((h2 t).trans_ne hs.ne'), id, continuous_id,
        fun t => by rw [h2]; rfl, by simp⟩
    refine h3.of_norm_sub_lt (by fun_prop) (by simp) hc h1 (r := 1) fun t => ?_
    rw [h2, one_mul, ofReal_one, one_mul, add_sub_right_comm, add_sub_cancel_right,
      ← dist_eq_norm, dist_comm]
    exact h
  · have h3 : s < dist a z := lt_of_le_of_ne (not_lt.1 h) fun h => ha h.symm
    have h4 : z - a ≠ 0 := fun h => by
      rw [dist_comm, dist_eq_norm, h, norm_zero] at h3
      exact h3.not_gt hs
    have h5 : HasWinding (fun _ => z - a) 1 0 := by
      simpa [exp_log h4] using hasWinding_exp (T := 1) (continuous_const (y := log (z - a))) rfl
    refine h5.of_norm_sub_lt continuous_const rfl hc h1 (r := 1) fun t => ?_
    rw [ofReal_one, one_mul, one_mul, add_sub_right_comm, add_sub_cancel_left, h2, ← dist_eq_norm,
      dist_comm]
    exact h3

open Classical in
/-- **The winding number of a polynomial** along a circle is the number of its roots inside. -/
theorem hasWinding_eval {Q : ℂ[X]} {z : ℂ} {s : ℝ} (hs : 0 < s)
    (h : ∀ x ∈ sphere z s, Q.eval x ≠ 0) :
    HasWinding (fun t => Q.eval (z + s * exp (2 * Real.pi * t * I))) 1
      ((Q.roots.filter (· ∈ ball z s)).card) := by
  have h1 (S : Multiset ℂ) (hS : ∀ a ∈ S, a ∉ sphere z s) :
      HasWinding (fun t => (S.map (z + s * exp (2 * Real.pi * t * I) - ·)).prod) 1
        ((S.filter (· ∈ ball z s)).card) := by
    induction S using Multiset.induction_on with
    | empty => simpa using hasWinding_exp (T := 1) (continuous_const (y := 0)) rfl
    | cons a S ih =>
      have h2 := (hasWinding_circle_sub hs (hS a (Multiset.mem_cons_self a S))).mul
        (ih fun b hb => hS b (Multiset.mem_cons_of_mem hb))
      simp only [Multiset.map_cons, Multiset.prod_cons]
      convert h2 using 1
      by_cases ha : a ∈ ball z s
      · rw [Multiset.filter_cons_of_pos _ ha, Multiset.card_cons, if_pos ha]
        push_cast
        ring
      · rw [Multiset.filter_cons_of_neg _ ha, if_neg ha, zero_add]
  have h0 : Q ≠ 0 := fun h0 => h _ (circle_mem_sphere z hs.le 0) (by simp [h0])
  simp only [(IsAlgClosed.splits Q).eval_eq_prod_roots]
  exact (h1 _ fun a ha h2 => h a h2 ((mem_roots h0).1 ha)).const_mul
    (leadingCoeff_ne_zero.2 h0)

end EmbeddedContact.Ends
