import Canon.AlgebraicGeometry.EtaleCohomology.CompleteIntersection

open Finset
open LinearMap (BilinForm)
open LinearMap.BilinForm (matchingForm symplecticGroup)

namespace CompleteIntersectionSanity

/-- The standard symplectic form `ω(x, y) = x₀y₁ - x₁y₀` on `ℚ²`. -/
def stdSymp : BilinForm ℚ (Fin 2 → ℚ) :=
  LinearMap.mk₂ ℚ (fun x y => x 0 * y 1 - x 1 * y 0)
    (fun _ _ _ => by simp only [Pi.add_apply]; ring)
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [Pi.add_apply]; ring)
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)

/-- The matching `{0, 1}` of `Fin 2`, as the involution `0 ↔ 1`. -/
def swapTwo : Fin 2 → Fin 2 := ![1, 0]

/-- The matching `{0, 3}, {1, 2}` of `Fin 4`. -/
def crossFour : Fin 4 → Fin 4 := ![3, 2, 1, 0]

/-- The matching `{0, 1}, {2, 3}` of `Fin 4`. -/
def adjFour : Fin 4 → Fin 4 := ![1, 0, 3, 2]

theorem stdSymp_apply (x y : Fin 2 → ℚ) : stdSymp x y = x 0 * y 1 - x 1 * y 0 := rfl

theorem swapTwo_involutive : Function.Involutive swapTwo := by
  intro i; fin_cases i <;> rfl

theorem swapTwo_ne (i : Fin 2) : swapTwo i ≠ i := by
  fin_cases i <;> decide

theorem crossFour_involutive : Function.Involutive crossFour := by
  intro i; fin_cases i <;> rfl

theorem crossFour_ne (i : Fin 4) : crossFour i ≠ i := by
  fin_cases i <;> decide

theorem adjFour_involutive : Function.Involutive adjFour := by
  intro i; fin_cases i <;> rfl

theorem adjFour_ne (i : Fin 4) : adjFour i ≠ i := by
  fin_cases i <;> decide

/-- Test (`k = 1`): for `P = {0, 1}`, `f_P(e₀, e₁) = ω(e₀, e₁) = 1`. Under the reversed
orientation `Φ(v_b, v_a)`, or with `-Φ` in place of `Φ`, the value is `-1`. -/
theorem matchingForm_swapTwo :
    matchingForm stdSymp swapTwo swapTwo_involutive swapTwo_ne
      (![![1, 0], ![0, 1]] : Fin 2 → Fin 2 → ℚ) = 1 := by
  simp only [matchingForm, MultilinearMap.coe_mk]
  rw [prod_filter, Fin.prod_univ_two]
  norm_num [stdSymp_apply, swapTwo]

/-- Test (`k = 2`): on `(e₀, e₁, e₀, e₁)` the matching `{0, 3}, {1, 2}` gives
`ω(e₀, e₁) ω(e₁, e₀) = -1` and the matching `{0, 1}, {2, 3}` gives `ω(e₀, e₁)² = 1`. -/
theorem matchingForm_fin_four :
    matchingForm stdSymp crossFour crossFour_involutive crossFour_ne
        (![![1, 0], ![0, 1], ![1, 0], ![0, 1]] : Fin 4 → Fin 2 → ℚ) = -1 ∧
      matchingForm stdSymp adjFour adjFour_involutive adjFour_ne
        (![![1, 0], ![0, 1], ![1, 0], ![0, 1]] : Fin 4 → Fin 2 → ℚ) = 1 := by
  constructor
  · simp only [matchingForm, MultilinearMap.coe_mk]
    rw [prod_filter, Fin.prod_univ_four]
    simp [stdSymp_apply, crossFour]
  · simp only [matchingForm, MultilinearMap.coe_mk]
    rw [prod_filter, Fin.prod_univ_four]
    simp [stdSymp_apply, adjFour]

/-- Degenerate (`k = 0`): the empty matching of the empty index set gives the empty product, the
constant `1` on `V⁰`. -/
theorem matchingForm_fin_zero :
    matchingForm stdSymp (fun i : Fin 0 => i) (fun _ => rfl) (fun i => i.elim0)
      (![] : Fin 0 → Fin 2 → ℚ) = 1 := by
  simp [matchingForm]

/-- Characterisation (invariance): for any bilinear form `Φ` and any `g ∈ Sp(Φ)`,
`f_P(gv₁, …, gv_n) = f_P(v₁, …, v_n)`. -/
theorem matchingForm_symplecticGroup_invariant {R M ι : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Fintype ι] [LinearOrder ι] (Φ : BilinForm R M) (P : ι → ι)
    (hP : Function.Involutive P) (hfix : ∀ i, P i ≠ i) (g : LinearMap.GeneralLinearGroup R M)
    (hg : g ∈ symplecticGroup Φ) (v : ι → M) :
    matchingForm Φ P hP hfix (fun i => (g : Module.End R M) (v i)) =
      matchingForm Φ P hP hfix v := by
  have h : ∀ u w, Φ ((g : Module.End R M) u) ((g : Module.End R M) w) = Φ u w := by
    intro u w
    have h' := (show ∀ u w, Φ ((g : Module.End R M) u) ((g : Module.End R M) w) =
      ((1 : Rˣ) : R) * Φ u w from hg) u w
    simpa using h'
  simp only [matchingForm, MultilinearMap.coe_mk, h]

end CompleteIntersectionSanity
