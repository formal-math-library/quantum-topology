/-
Complex volume forms on real vector spaces with a complex structure.
-/
import Canon.Lemmas.BareCurves.Linear.SplitFrame
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Complex volume forms

Let `j` be a complex structure on a real vector space of dimension six, and `ω` a complex volume
form.

## Main results

* `BareCurves.apply_update_coordMap_self`: Cramer's rule.
* `BareCurves.surjective_coordMap`: three vectors on which `ω` does not vanish span the space.
-/

open Function

noncomputable section

namespace BareCurves

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {j : V →L[ℝ] V}
  {ω : V [⋀^Fin 3]→L[ℝ] ℂ} (hω : ∀ v, ω (update v 0 (j (v 0))) = Complex.I * ω v)
include hω

/-- The form is complex linear in each variable. -/
theorem apply_update_structure (k : Fin 3) (v : Fin 3 → V) :
    ω (update v k (j (v k))) = Complex.I * ω v := by
  rcases eq_or_ne 0 k with rfl | hk
  · exact hω v
  have h (w : Fin 3 → V) : ω (w ∘ Equiv.swap 0 k) = -ω w := ω.toAlternatingMap.map_swap w hk
  have h1 := hω (v ∘ Equiv.swap 0 k)
  rw [h, comp_apply, Equiv.swap_apply_left, ← neg_inj, ← h, mul_neg, neg_neg] at h1
  rw [← h1]
  congr 1
  funext l
  rcases eq_or_ne l k with rfl | hl
  · simp
  · rw [update_of_ne hl, comp_apply, update_of_ne, comp_apply, Equiv.swap_apply_self]
    exact fun h => hl ((Equiv.swap_apply_eq_iff.1 h).trans (Equiv.swap_apply_left 0 k))

/-- The form on a complex multiple of a vector. -/
theorem apply_update_smul (v : Fin 3 → V) (k : Fin 3) (x : V) (c : ℂ) :
    ω (update v k (c.re • x + c.im • j x)) = c * ω (update v k x) := by
  have h1 : ω (update v k (j x)) = Complex.I * ω (update v k x) := by
    simpa using apply_update_structure hω k (update v k x)
  have h2 (x : V) : ω (update v k x) = ω.toMultilinearMap.toLinearMap v k x := rfl
  rw [h2, map_add, map_smul, map_smul, ← h2, ← h2, h1, Complex.real_smul, Complex.real_smul,
    ← mul_assoc, ← add_mul, Complex.re_add_im]

/-- The form on combinations of vectors with complex coefficients. -/
theorem apply_update_coordMap {n : ℕ} (v : Fin 3 → V) (k : Fin 3) (f : Fin n → V)
    (z : Fin n → ℂ) : ω (update v k (coordMap f (fun l => j (f l)) z)) =
      ∑ l, z l * ω (update v k (f l)) := by
  have h1 (x : V) : ω (update v k x) = ω.toMultilinearMap.toLinearMap v k x := rfl
  rw [h1, coordMap_apply, map_sum]
  exact Finset.sum_congr rfl fun l _ => apply_update_smul hω v k (f l) (z l)

/-- **Cramer's rule.** -/
theorem apply_update_coordMap_self (v : Fin 3 → V) (k : Fin 3) (z : Fin 3 → ℂ) :
    ω (update v k (coordMap v (fun l => j (v l)) z)) = z k * ω v := by
  rw [apply_update_coordMap hω, Finset.sum_eq_single k, update_eq_self]
  · exact fun l _ hl => mul_eq_zero_of_right _ (ω.toAlternatingMap.map_update_self v hl.symm)
  · simp

omit hω in
/-- The form changes its sign when two vectors are exchanged. -/
theorem apply_swap (a b c : V) : ω ![a, b, c] = -ω ![a, c, b] := by
  refine Eq.trans (congrArg ω ?_)
    (ω.toAlternatingMap.map_swap ![a, c, b] (i := 1) (j := 2) (by decide))
  funext l
  fin_cases l <;> rfl

/-- The form on a vector and a combination of two vectors. -/
theorem apply_coordMap_pair (a y : V) (f : Fin 2 → V) {z h : Fin 2 → ℂ} (h0 : z 0 = -h 1)
    (h1 : z 1 = h 0) : ω ![a, y, coordMap f (fun k => j (f k)) z] =
      ∑ k, h k * ω (update ![a, f 0, f 1] k.succ y) := by
  have h2 (x y' : V) : update ![a, y', 0] 2 x = ![a, y', x] := by
    funext l
    fin_cases l <;> rfl
  have h3 := apply_update_coordMap hω ![a, y, 0] 2 f z
  have h5 : update ![a, f 0, f 1] (Fin.succ 0) y = ![a, y, f 1] := by
    funext l
    fin_cases l <;> rfl
  have h6 : update ![a, f 0, f 1] (Fin.succ 1) y = ![a, f 0, y] := by
    funext l
    fin_cases l <;> rfl
  rw [h2] at h3
  rw [h3, Fin.sum_univ_two, Fin.sum_univ_two, h2, h2, h5, h6, apply_swap a (f 0) y, h0,
    h1]
  ring

/-- Three vectors on which the form does not vanish span a space of dimension six. -/
theorem surjective_coordMap (hV : Module.finrank ℝ V = 6) {v : Fin 3 → V} (hv : ω v ≠ 0) :
    Surjective (coordMap v fun l => j (v l)) := by
  have := Module.finite_of_finrank_pos (R := ℝ) (M := V) (by omega)
  have h1 : Module.finrank ℝ (Fin 3 → ℂ) = Module.finrank ℝ V := by
    rw [hV, Module.finrank_pi_fintype]
    simp
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (coordMap v fun l => j (v l)).toLinearMap) h1).1 ?_
  refine (injective_iff_map_eq_zero _).2 fun z hz => funext fun k => ?_
  have h := apply_update_coordMap_self hω v k z
  rw [show coordMap v (fun l => j (v l)) z = 0 from hz] at h
  exact (mul_eq_zero.1 (h.symm.trans (ω.toMultilinearMap.map_update_zero v k))).resolve_right hv

end BareCurves
