/-
The identity of Biedenharn and Elliott for the coefficients of Kauffman and Lins.
-/
import Canon.Lemmas.Checks.TuraevViro.Pentagon

/-!
# The identity of Biedenharn and Elliott for the tetrahedral coefficients

The trihedral and the tetrahedral coefficient differ from the weights of triangles and tetrahedra by
factors that belong to the triangles and edges.  They cancel in the identity of the pentagon.

## Main results

* `Checks.TuraevViroMoves.tet_mul_tet_div_theta`
-/

namespace Checks.TuraevViroMoves

open QuantumGroup _root_.TuraevViro Finset

variable {K : Type*} [Field K] {A : Kˣ} {r : ℕ} (hq : QIntNeZero (K := K) (A ^ 2) r)

/-- The tetrahedral coefficient as a multiple of the `6j`-symbol. -/
theorem tet_eq_mul_tetra {a b c d e f : ℕ} (h₁ : Admissible r a b c) (h₂ : Admissible r a e f)
    (h₃ : Admissible r b d f) (h₄ : Admissible r c d e) :
    tet A a b c d e f = triX A {a, b, c} * triX A {a, e, f} * triX A {b, d, f} * triX A {c, d, e} /
      (qFactorial (A ^ 2) a * qFactorial (A ^ 2) b * qFactorial (A ^ 2) c * qFactorial (A ^ 2) d *
        qFactorial (A ^ 2) e * qFactorial (A ^ 2) f) * tetra A r a b c d e f := by
  have h {i j k : ℕ} (h : Admissible r i j k) :
      Even (i + j + k) ∧ k ≤ i + j ∧ i ≤ j + k ∧ j ≤ k + i :=
    ⟨h.2.2.2.2.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩
  rw [tet_eq A (h h₁) (h h₂) (h h₃) (h h₄), tetra, if_pos ⟨h₁, h₂, h₃, h₄⟩]

include hq in
/-- The inverse of the trihedral coefficient as a multiple of the face symbol. -/
theorem inv_theta_eq_mul_tri {a b c : ℕ} (h : Admissible r a b c) :
    (theta A a b c)⁻¹ = tri A r a b c * (qFactorial (A ^ 2) a * qFactorial (A ^ 2) b *
      qFactorial (A ^ 2) c) / triX A {a, b, c} ^ 2 := by
  rw [inv_theta_eq hq h, tri, if_pos h]
  simp only [triD, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.prod_cons,
    Multiset.map_singleton, Multiset.prod_singleton, mul_assoc]

/-- The factors of three tetrahedral and three trihedral coefficients with common colours. -/
private theorem cancel_factors
    {X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ x p a b z u w y u' w' L t₁ t₂ t₃ f₁ f₂ f₃ : K}
    (h₇ : X₇ ≠ 0) (h₈ : X₈ ≠ 0) (h₉ : X₉ ≠ 0) (hx : x ≠ 0) (hp : p ≠ 0) (ha : a ≠ 0)
    (hb : b ≠ 0) (hz : z ≠ 0) (hu' : u' ≠ 0) (hw' : w' ≠ 0) :
    L * (X₁ * X₄ * X₇ * X₈ / (u * p * a * x * u' * z) * t₁ *
        (X₂ * X₅ * X₇ * X₉ / (w * p * b * x * w' * z) * t₂) *
        (X₃ * X₆ * X₈ * X₉ / (y * a * b * x * w' * u') * t₃)) *
      (f₁ * (p * z * x) / X₇ ^ 2 * (f₂ * (a * u' * x) / X₈ ^ 2) *
        (f₃ * (b * w' * x) / X₉ ^ 2)) =
    X₁ * X₄ * X₂ * X₅ * X₃ * X₆ / (u * w * y * p * a * b * u' * w' * z) *
      (L * (t₁ * t₂ * t₃ * (f₁ * f₂ * f₃))) := by
  have c {n : K} (h : n ≠ 0) := mul_inv_cancel₀ h
  trans (X₇ * X₇⁻¹) ^ 2 * (X₈ * X₈⁻¹) ^ 2 * (X₉ * X₉⁻¹) ^ 2 * (x * x⁻¹) ^ 3 * (p * p⁻¹) *
    (a * a⁻¹) * (b * b⁻¹) * (z * z⁻¹) * (u' * u'⁻¹) * (w' * w'⁻¹) *
    (X₁ * X₄ * X₂ * X₅ * X₃ * X₆ / (u * w * y * p * a * b * u' * w' * z) *
      (L * (t₁ * t₂ * t₃ * (f₁ * f₂ * f₃))))
  · ring
  · rw [c h₇, c h₈, c h₉, c hx, c hp, c ha, c hb, c hz, c hu', c hw']
    simp only [one_pow, one_mul]

include hq in
/-- **The identity of Biedenharn and Elliott** for the tetrahedral and trihedral coefficients. -/
theorem tet_mul_tet_div_theta (hr0 : qInt (A ^ 2) (r : ℤ) = (0 : K)) {u w y p a b u' w' z : ℕ}
    (h : Admissible r u w y) (h₁ : Admissible r u p a) (h₂ : Admissible r w p b)
    (h₃ : Admissible r y a b) (h₄ : Admissible r u u' z) (h₅ : Admissible r w w' z)
    (h₆ : Admissible r y w' u') :
    tet A u w y b a p * tet A u w y w' u' z / theta A u w y =
      ∑ x ∈ range (r - 1) with Admissible r p z x ∧ Admissible r a u' x ∧ Admissible r b w' x,
        (-1) ^ x * qInt (A ^ 2) (x + 1) *
          (tet A u p a x u' z * tet A w p b x w' z * tet A y a b x w' u') /
            (theta A p z x * theta A a u' x * theta A b w' x) := by
  have D {a b c : ℕ} (h : Admissible r a b c) : qFactorial (A ^ 2) a ≠ (0 : K) :=
    hq.qFactorial_ne_zero (by have := h.1; omega)
  have X {a b c : ℕ} (h : Admissible r a b c) := triX_ne_zero hq h
  have s (a b c : ℕ) : triX A {a, b, c} = triX A {a, c, b} :=
    congrArg _ (multiset_triple_swap a b c)
  have du := D h
  have dw := D h.rotate
  have dy := D h₃
  have da := D h₃.rotate
  have db := D h₃.rotate.rotate
  have dp := D h₁.rotate
  have du' := D h₄.rotate
  have dz := D h₄.rotate.rotate
  have dw' := D h₅.rotate
  let C := triX A {u, p, a} * triX A {u, u', z} * triX A {w, p, b} * triX A {w, w', z} *
    triX A {y, a, b} * triX A {y, w', u'} / (qFactorial (A ^ 2) u * qFactorial (A ^ 2) w *
      qFactorial (A ^ 2) y * qFactorial (A ^ 2) p * qFactorial (A ^ 2) a * qFactorial (A ^ 2) b *
      qFactorial (A ^ 2) u' * qFactorial (A ^ 2) w' * qFactorial (A ^ 2) z)
  trans C * ∑ x ∈ range (r - 1), summand A r u w y p a b u' w' z x
  · rw [isPentagon hq hr0, div_eq_mul_inv, inv_theta_eq_mul_tri hq h,
      tet_eq_mul_tetra h h₁.swap_right h₂.swap_right h₃.swap_right, tet_eq_mul_tetra h h₄ h₅ h₆,
      s u a, s w b, s y b]
    trans (triX A {u, w, y} * (triX A {u, w, y})⁻¹) ^ 2 *
      (qFactorial (A ^ 2) u * (qFactorial (A ^ 2) u)⁻¹) *
      (qFactorial (A ^ 2) w * (qFactorial (A ^ 2) w)⁻¹) *
      (qFactorial (A ^ 2) y * (qFactorial (A ^ 2) y)⁻¹) *
      (C * (tetra A r u w y b a p * tetra A r u w y w' u' z * tri A r u w y))
    · ring
    · rw [mul_inv_cancel₀ (X h), mul_inv_cancel₀ du, mul_inv_cancel₀ dw, mul_inv_cancel₀ dy]
      simp only [one_pow, one_mul]
  · rw [mul_sum, ← sum_filter_of_ne (p := fun x => Admissible r p z x ∧ Admissible r a u' x ∧
      Admissible r b w' x)]
    · refine sum_congr rfl fun x hx => ?_
      obtain ⟨h₇, h₈, h₉⟩ := (mem_filter.1 hx).2
      rw [div_eq_mul_inv, mul_inv, mul_inv, inv_theta_eq_mul_tri hq h₇, inv_theta_eq_mul_tri hq h₈,
        inv_theta_eq_mul_tri hq h₉, tet_eq_mul_tetra h₁ h₄ h₇.swap_right h₈.swap_right,
        tet_eq_mul_tetra h₂ h₅ h₇.swap_right h₉.swap_right,
        tet_eq_mul_tetra h₃ h₆ h₈.swap_right h₉.swap_right, s p x, s a x, s b x, summand, loop]
      exact (cancel_factors (X h₇) (X h₈) (X h₉) (D h₇.rotate.rotate) dp da db dz du' dw').symm
    · intro x _ hx
      simp only [summand, mul_ne_zero_iff] at hx
      exact ⟨admissible_of_tri_ne_zero hx.2.2.2.1.1, admissible_of_tri_ne_zero hx.2.2.2.1.2,
        admissible_of_tri_ne_zero hx.2.2.2.2⟩

end Checks.TuraevViroMoves
