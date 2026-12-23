/-
Forms on the plane of the periods of three legs.
-/
import Canon.Lemmas.CassonGordon.Signature.SignatureOn
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Forms on the plane of the periods of three legs

Let three functionals with sum zero be independent on a space, let each vector have periods
`y i` with sum zero such that the `i`-th functional vanishes where `y i` does, and let a form be
`∑ (f i * y i - v) * L i`.  Then the functionals are one multiple of the periods, and the form is
that multiple of `∑ f i * y i ^ 2` on the plane, indefinite if `f 0 f 1 + f 1 f 2 + f 2 f 0 < 0`.

## Main results

* `LinearMap.BilinForm.signatureOn_eq_zero_of_det_neg`: an indefinite form on a plane.
* `LinearMap.BilinForm.signatureOn_eq_zero_of_legs`.
-/

noncomputable section

namespace LinearMap.BilinForm

/-- A symmetric form on the plane with negative determinant has signature zero. -/
theorem signatureOn_eq_zero_of_det_neg (Q : LinearMap.BilinForm ℚ (ℚ × ℚ)) {a b d : ℚ}
    (hQ : ∀ x y, Q x y = a * x.1 * y.1 + b * (x.1 * y.2 + x.2 * y.1) + d * x.2 * y.2)
    (h : a * d - b ^ 2 < 0) : Q.signatureOn ⊤ = 0 := by
  have hsymm : Q.IsSymm := ⟨fun x y => by rw [hQ, hQ]; ring⟩
  -- an orthogonal basis with values of opposite signs suffices
  suffices ∃ u w : ℚ × ℚ, Q u w = 0 ∧ Q u u * Q w w < 0 ∧ u.1 * w.2 - u.2 * w.1 ≠ 0 by
    obtain ⟨u, w, horth, hsign, hdet⟩ := this
    rw [signatureOn_eq_sum_sign Q hsymm (A := ⊤)
      ![⟨u, Submodule.mem_top⟩, ⟨w, Submodule.mem_top⟩] (fun i j hij => ?_) fun x => ?_]
    · rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rcases mul_neg_iff.1 hsign with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        simp [sign_pos, sign_neg, h1, h2]
    · fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | skip
      · simpa using horth
      · simpa [hsymm.eq w u] using horth
    · refine ⟨![(x.1.1 * w.2 - x.1.2 * w.1) / (u.1 * w.2 - u.2 * w.1),
        (u.1 * x.1.2 - u.2 * x.1.1) / (u.1 * w.2 - u.2 * w.1)], Subtype.ext ?_⟩
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      ext <;>
        simp only [Submodule.coe_add, Submodule.coe_smul, Prod.fst_add, Prod.snd_add,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hdet] <;> ring
  by_cases ha : a = 0
  · have hb : b ≠ 0 := fun hb => by simp [ha, hb] at h
    refine ⟨((1 - d) / (2 * b), 1), ((-1 - d) / (2 * b), 1), ?_, ?_, ?_⟩
    · rw [hQ, ha]
      field_simp
      ring
    · have hu : Q ((1 - d) / (2 * b), 1) ((1 - d) / (2 * b), 1) = 1 := by
        rw [hQ, ha]
        field_simp
        ring
      have hw : Q ((-1 - d) / (2 * b), 1) ((-1 - d) / (2 * b), 1) = -1 := by
        rw [hQ, ha]
        field_simp
        ring
      rw [hu, hw]
      norm_num
    · simp only [mul_one, one_mul, ← sub_div]
      refine div_ne_zero ?_ (mul_ne_zero two_ne_zero hb)
      norm_num
  · refine ⟨(1, 0), (-b, a), ?_, ?_, ?_⟩
    · rw [hQ]
      ring
    · rw [hQ, hQ]
      have h' : a * a * (a * d - b ^ 2) < 0 := mul_neg_of_pos_of_neg (mul_self_pos.2 ha) h
      ring_nf
      ring_nf at h'
      linarith
    · simpa using ha

variable {M H : Type*} [AddCommGroup M] [Module ℚ M] [AddCommGroup H] [Module ℚ H]

/-- **The form of three legs.**  With the periods related to the three functionals as in the
module docstring the signature is zero. -/
theorem signatureOn_eq_zero_of_legs [FiniteDimensional ℚ H] (B : LinearMap.BilinForm ℚ H)
    (p : M →ₗ[ℚ] H) {f : Fin 3 → ℚ} (hf : f 0 * f 1 + f 1 * f 2 + f 2 * f 0 < 0)
    (L : M →ₗ[ℚ] Fin 3 → ℚ) (hL : ∀ m, ∑ i, L m i = 0) (hL₀₁ : ∀ x y, ∃ m, L m 0 = x ∧ L m 1 = y)
    (R : M → (Fin 3 → ℚ) → Prop) (htot : ∀ m, ∃ y, R m y)
    (hlin : ∀ m y m' y' (r : ℚ), R m y → R m' y' → R (m - r • m') (y - r • y'))
    (hzero : ∀ m y i, R m y → y i = 0 → L m i = 0) (hsum : ∀ m y, R m y → ∑ i, y i = 0)
    (hform : ∀ m y, R m y → ∃ v, ∀ m', B (p m) (p m') = ∑ i, (f i * y i - v) * L m' i) :
    B.signatureOn (LinearMap.range p) = 0 := by
  -- proportionality, leg by leg
  have hprop : ∀ {m y m' y'}, R m y → R m' y' → ∀ i, y' i ≠ 0 →
      L m i * y' i = L m' i * y i := fun {m y m' y'} hm hm' i hi => by
    have h := hzero _ _ i (hlin _ _ _ _ (y i / y' i) hm hm')
      (by simp [div_mul_cancel₀ _ hi])
    simp only [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h
    field_simp at h
    linarith
  obtain ⟨m₀, h₀, h₁⟩ := hL₀₁ 1 0
  obtain ⟨y₀, hy₀⟩ := htot m₀
  have h₂ : L m₀ 2 = -1 := by
    have := hL m₀
    rw [Fin.sum_univ_three, h₀, h₁] at this
    linarith
  have hy00 : y₀ 0 ≠ 0 := fun e => one_ne_zero (h₀ ▸ hzero _ _ 0 hy₀ e)
  have hy01 : y₀ 1 = 0 := by
    by_contra e
    obtain ⟨m, -, hm⟩ := hL₀₁ 0 1
    obtain ⟨y, hy⟩ := htot m
    have := hprop hy hy₀ 1 e
    rw [hm, h₁, zero_mul, one_mul] at this
    exact e this
  have hy02 : y₀ 2 = -y₀ 0 := by
    have := hsum _ _ hy₀
    rw [Fin.sum_univ_three, hy01] at this
    linarith
  set c := (y₀ 0)⁻¹ with hc
  have hLy : ∀ m y, R m y → ∀ i, L m i = c * y i := by
    intro m y hm
    have e0 : L m 0 = c * y 0 := by
      have := hprop hm hy₀ 0 hy00
      rw [h₀, one_mul] at this
      rw [hc, ← this]
      field_simp
    have e2 : L m 2 = c * y 2 := by
      have := hprop hm hy₀ 2 (by rw [hy02]; exact neg_ne_zero.2 hy00)
      rw [h₂, hy02] at this
      rw [hc, show y 2 = L m 2 * y₀ 0 by linarith]
      field_simp
    intro i
    fin_cases i
    · exact e0
    · show L m 1 = c * y 1
      have h1 := hL m
      have h2 := hsum _ _ hm
      rw [Fin.sum_univ_three] at h1 h2
      linear_combination h1 - c * h2 - e0 - e2
    · exact e2
  -- the form as a form of the first two functionals
  have hc0 : c⁻¹ = y₀ 0 := inv_inv _
  let Q : LinearMap.BilinForm ℚ (ℚ × ℚ) := LinearMap.mk₂ ℚ
    (fun x y => y₀ 0 * ((f 0 + f 2) * x.1 * y.1 + f 2 * (x.1 * y.2 + x.2 * y.1) +
      (f 1 + f 2) * x.2 * y.2))
    (fun x x' y => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun r x y => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (fun x y y' => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun r x y => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
  let q : M →ₗ[ℚ] ℚ × ℚ :=
    ((LinearMap.proj 0).comp L).prod ((LinearMap.proj 1).comp L)
  have hq : LinearMap.range q = ⊤ := LinearMap.range_eq_top.2 fun x => by
    obtain ⟨m, hm0, hm1⟩ := hL₀₁ x.1 x.2
    exact ⟨m, Prod.ext hm0 hm1⟩
  refine (signatureOn_eq_of_pullback B Q (p := p) (p' := q) rfl hq fun m => ?_).trans ?_
  · obtain ⟨y, hy⟩ := htot m
    obtain ⟨v, hv⟩ := hform m y hy
    have hy' : ∀ i, y i = y₀ 0 * L m i := fun i => by
      rw [hLy m y hy i, hc, mul_inv_cancel_left₀ hy00]
    have hs := hL m
    rw [Fin.sum_univ_three] at hs
    rw [hv m, Fin.sum_univ_three, hy', hy', hy']
    show _ = y₀ 0 * ((f 0 + f 2) * L m 0 * L m 0 + f 2 * (L m 0 * L m 1 + L m 1 * L m 0) +
      (f 1 + f 2) * L m 1 * L m 1)
    linear_combination (f 2 * y₀ 0 * (L m 2 - L m 0 - L m 1) - v) * hs
  · refine signatureOn_eq_zero_of_det_neg Q (a := y₀ 0 * (f 0 + f 2)) (b := y₀ 0 * f 2)
      (d := y₀ 0 * (f 1 + f 2)) (fun x y => ?_) ?_
    · simp only [Q, LinearMap.mk₂_apply]
      ring
    · have := mul_neg_of_pos_of_neg (mul_self_pos.2 hy00) hf
      linear_combination this

end LinearMap.BilinForm
