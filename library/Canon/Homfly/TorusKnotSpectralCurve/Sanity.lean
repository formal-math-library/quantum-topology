/-
Tests for the spectral curve of a torus knot.
-/
import Canon.Analysis.Complex.TopologicalRecursion.GenusZero.Sanity
import Canon.Homfly.TorusKnotCurve.Sanity
import Canon.Homfly.TorusKnotSpectralCurve
import Canon.Lemmas.FurtherNotions.TopologicalRecursion.SecondFunction
import Canon.Lemmas.StatementNotions.TorusKnotCurve.Exists
import Canon.FurtherNotions.TopologicalRecursion.GenusZeroCurve.Sanity

/-!
# Tests for the spectral curve of a torus knot

* The function `Y`: a value, the equation of the mirror curve for `U` and `V`, the function `X` as a
  case, and `log Y = (γ log X + log V) / P`.
* For generic `λ` the curve exists for coprime `P` and `Q` alone, with its differentials as rational
  functions and the two ramification points of the page; the second row of the matrix does not change
  the differentials, and the curve of the mirror image is the one with the inverse parameter.
* The function `V` that `X` and `Y` give: its polynomial equation and the page's disc invariants.
* The curve `X = s (2 - s)` is not one of a torus knot, and where the discriminant vanishes there is no
  spectral curve.
-/

namespace Homfly.TorusKnot.SpectralCurveSanity

open Filter FurtherNotions.TopologicalRecursion TopologicalRecursion
open FurtherNotions.TopologicalRecursion.Sanity (isGenusZeroInvariants_logDeriv)
open scoped Nat Topology

/-! ### The function `Y` -/

/-- A value of `Y` for `γ = 1`, `δ = 2`, `l = 2`, `s = -1`: `-2 (5 / 2)²`. -/
theorem spectralY_value : spectralY 1 2 (Units.mk0 2 two_ne_zero) (-1) = -(25 / 2) := by
  norm_num [spectralY, conifoldV]

/-- **The mirror curve of the resolved conifold**: `V - c⁻¹ U V + c U - 1 = 0` for `c = l`. -/
theorem spectralY_conifold (l : ℂˣ) {s : ℂ} (hs : s ≠ 1) :
    spectralY 0 1 l s - (l : ℂ)⁻¹ * spectralY 1 0 l s * spectralY 0 1 l s +
      l * spectralY 1 0 l s - 1 = 0 := by
  have h1 : 1 - s ≠ 0 := sub_ne_zero.2 hs.symm
  have h2 : (l : ℂ) ≠ 0 := l.ne_zero
  simp only [spectralY, conifoldV, zpow_zero, zpow_one, one_mul, mul_one]
  field_simp
  ring

/-- The function with the exponents of `X` is `X`, up to the page's change of scale. -/
theorem spectralY_eq_spectralX (P Q : ℤ) (l : ℂˣ) (s : ℂ) :
    spectralY P Q l s = (l : ℂ) ^ Q * spectralX P Q l s := by
  rw [spectralY, spectralX, mul_zpow, ← mul_assoc, ← mul_assoc, ← zpow_add₀ l.ne_zero,
    add_sub_cancel]

/-- On the page `log Y` is `(γ log X + log V) / P`: its power `Y^P` is `(l^Q X)^γ V`. -/
theorem spectralY_zpow {P Q γ δ : ℤ} (h : P * δ - Q * γ = 1) (l : ℂˣ) {s : ℂ}
    (hV : conifoldV l s ≠ 0) :
    spectralY γ δ l s ^ P = ((l : ℂ) ^ Q * spectralX P Q l s) ^ γ * conifoldV l s := by
  rw [← spectralY_eq_spectralX, spectralY, spectralY]
  generalize (l : ℂ) * s = U
  rw [mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul, mul_comm γ P,
    show δ * P = Q * γ + 1 by linear_combination h, zpow_add₀ hV, zpow_one, mul_assoc]

/-! ### The spectral curve -/

/-- **Existence**: for generic `λ` the curve of `T(P, Q)` exists for every matrix of determinant one
and has two ramification points. -/
theorem exists_curve {P Q : ℕ} (hP : 0 < P) (hQ : 0 < Q) {γ δ : ℤ} (h : (P : ℤ) * δ - Q * γ = 1)
    {l : ℂˣ} (hl : (l : ℂ) ^ 2 ≠ 1)
    (hD : ((Q : ℂ) * (1 - (l : ℂ) ^ 2) - P * (1 + (l : ℂ) ^ 2)) ^ 2 -
      4 * (l : ℂ) ^ 2 * (P : ℂ) ^ 2 ≠ 0) :
    ∃ S, IsSpectralCurve P Q γ δ l S ∧ S.ramification.card = 2 := by
  obtain ⟨S, hX, hY⟩ := exists_genusZeroCurve hP hQ hl hD (γ := γ) (δ := δ) (by
    rw [show (P : ℤ) * -δ + Q * γ = -1 by linear_combination -h]
    exact neg_ne_zero.2 one_ne_zero)
  exact ⟨S, ⟨h, hX, hY⟩, card_ramification hX hP hQ hl hD⟩

/-- **Knots alone have such a curve**: a matrix of determinant one exists exactly for coprime `P` and
`Q`, not for a torus link of more components. -/
theorem exists_curve_iff {P Q : ℕ} (hP : 0 < P) (hQ : 0 < Q) {l : ℂˣ} (hl : (l : ℂ) ^ 2 ≠ 1)
    (hD : ((Q : ℂ) * (1 - (l : ℂ) ^ 2) - P * (1 + (l : ℂ) ^ 2)) ^ 2 -
      4 * (l : ℂ) ^ 2 * (P : ℂ) ^ 2 ≠ 0) :
    (∃ γ δ S, IsSpectralCurve P Q γ δ l S) ↔ P.Coprime Q := by
  constructor
  · rintro ⟨γ, δ, S, hS⟩
    exact Nat.isCoprime_iff_coprime.1 ⟨δ, -γ, by linear_combination hS.det_eq⟩
  · intro h
    obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 h
    obtain ⟨S, hS, -⟩ := exists_curve hP hQ (γ := -b) (δ := a) (by linear_combination hab) hl hD
    exact ⟨_, _, S, hS⟩

/-- Off the zeros and poles of `U` and `V` the differentials are rational functions. -/
theorem differentials {P Q γ δ : ℤ} {l : ℂˣ} {S : GenusZeroCurve}
    (hS : IsSpectralCurve P Q γ δ l S) {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1)
    (h2 : (l : ℂ) ^ 2 * s ≠ 1) :
    S.dx s = P / s + Q * (1 / (1 - s) - (l : ℂ) ^ 2 / (1 - (l : ℂ) ^ 2 * s)) ∧
      S.dy s = γ / s + δ * (1 / (1 - s) - (l : ℂ) ^ 2 / (1 - (l : ℂ) ^ 2 * s)) := by
  constructor
  · rw [S.dx_eq, hS.X_eq]
    exact CurveSanity.spectralDx_rational P Q l h0 h1 h2
  · rw [S.dy_eq, hS.Y_eq, logDeriv_spectralY, spectralDy_eq h0 h1 h2]
    push_cast
    ring

/-- **The second row of the matrix is immaterial**: the differentials of the recursion are the same
for all `γ` and `δ`. -/
theorem form_eq {P Q γ δ γ' δ' : ℤ} {l : ℂˣ} {S S' : GenusZeroCurve}
    (hS : IsSpectralCurve P Q γ δ l S) (hS' : IsSpectralCurve P Q γ' δ' l S') :
    S'.ramification = S.ramification ∧ ∀ g n, 2 ≤ 2 * g + n → ∀ p : Fin (n + 1) → ℂ,
      (∀ i, p i ∉ S.ramification) → S'.form g (n + 1) p = S.form g (n + 1) p := by
  refine GenusZeroCurve.form_eq_of_dy_eq (hS'.X_eq.trans hS.X_eq.symm)
    ((δ * γ' - γ * δ' : ℤ) : ℂ) fun a => ?_
  have h1 : (γ' : ℂ) = γ + (δ * γ' - γ * δ') * P := by
    have h2 := hS.det_eq
    have h3 := hS'.det_eq
    exact_mod_cast show γ' = γ + (δ * γ' - γ * δ') * P by linear_combination γ * h3 - γ' * h2
  have h2 : (δ' : ℂ) = δ + (δ * γ' - γ * δ') * Q := by
    have h2 := hS.det_eq
    have h3 := hS'.det_eq
    exact_mod_cast show δ' = δ + (δ * γ' - γ * δ') * Q by linear_combination δ * h3 - δ' * h2
  have h3 : ∀ᶠ s in 𝓝 a, s ∉ ({0, 1, ((l : ℂ) ^ 2)⁻¹} : Set ℂ) \ {a} :=
    (Set.toFinite _).isClosed.isOpen_compl.eventually_mem (by simp)
  filter_upwards [h3.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hs hsa
  simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, not_and_not_right] at hs
  have h4 : s ≠ 0 := fun h => hsa (hs (Or.inl h))
  have h5 : s ≠ 1 := fun h => hsa (hs (Or.inr (Or.inl h)))
  have h6 : (l : ℂ) ^ 2 * s ≠ 1 := fun h => hsa (hs (Or.inr (Or.inr (eq_inv_of_mul_eq_one_right h))))
  rw [(differentials hS' h4 h5 h6).2, (differentials hS h4 h5 h6).1, (differentials hS h4 h5 h6).2]
  push_cast
  linear_combination h1 / s + h2 * (1 / (1 - s) - (l : ℂ) ^ 2 / (1 - (l : ℂ) ^ 2 * s))

/-- **The mirror image** `T(P, -Q)`: its curve is the one of `T(P, Q)` with the inverse parameter and
the inverse of `Y`, in the coordinate `s / λ`. -/
theorem exists_mirrorImage {P Q γ δ : ℤ} {l : ℂˣ} {S : GenusZeroCurve}
    (hS : IsSpectralCurve P Q γ δ l S) : ∃ S', IsSpectralCurve P (-Q) (-γ) δ l⁻¹ S' ∧
      ∀ g n p, S.form g n p = (-(l : ℂ) ^ 2) ^ n * S'.form g n fun i => (l : ℂ) ^ 2 * p i := by
  have hl : (l : ℂ) ≠ 0 := l.ne_zero
  obtain ⟨S₁, e1, e2, e3⟩ := FurtherNotions.TopologicalRecursion.Sanity.exists_comp_mul S
    (inv_ne_zero (pow_ne_zero 2 hl))
  obtain ⟨S', h1, h2, h3⟩ := S₁.exists_inv
  refine ⟨S', ⟨by linear_combination hS.det_eq, ?_, ?_⟩, fun g n p => ?_⟩
  · rw [h1, e1, hS.X_eq]
    funext s
    rw [← CurveSanity.spectralX_mirrorImage, mul_inv_cancel_left₀ (pow_ne_zero 2 hl)]
  · rw [h2, e2, hS.Y_eq]
    funext s
    have hV : conifoldV l (((l : ℂ) ^ 2)⁻¹ * s) = (conifoldV l⁻¹ s)⁻¹ := by
      rw [conifoldV, conifoldV, Units.val_inv_eq_inv_val, inv_div, inv_pow,
        mul_inv_cancel_left₀ (pow_ne_zero 2 hl)]
    change (spectralY γ δ l (((l : ℂ) ^ 2)⁻¹ * s))⁻¹ = _
    have hU : (l : ℂ) * (((l : ℂ) ^ 2)⁻¹ * s) = (l : ℂ)⁻¹ * s := by field_simp
    rw [spectralY, spectralY, hV, hU, inv_zpow', Units.val_inv_eq_inv_val, mul_inv, zpow_neg,
      zpow_neg, inv_inv]
  · rw [h3, e3, ← mul_assoc, ← mul_assoc, ← mul_pow, ← mul_pow]
    simp [hl]

/-- The ramification points are the ones of the page: `2 P λ s` is
`± √(λ - 1) √((λ - 1) Q² + 2 (λ + 1) P Q + (λ - 1) P²) + (λ - 1) Q + (λ + 1) P`. -/
theorem ramification_eq {P Q : ℕ} (hP : 0 < P) (hQ : 0 < Q) {γ δ : ℤ} {l : ℂˣ}
    (hl : (l : ℂ) ^ 2 ≠ 1) {S : GenusZeroCurve} (hS : IsSpectralCurve P Q γ δ l S) {r : ℂ}
    (hr : r ^ 2 = ((l : ℂ) ^ 2 - 1) * (((l : ℂ) ^ 2 - 1) * Q ^ 2 +
      2 * ((l : ℂ) ^ 2 + 1) * Q * P + ((l : ℂ) ^ 2 - 1) * P ^ 2)) (w : ℂ) :
    S.ramification.image (fun s => w / s) =
      {w * (r + ((l : ℂ) ^ 2 - 1) * Q + (l : ℂ) ^ 2 * P + P) / (2 * P),
        w * (-r + ((l : ℂ) ^ 2 - 1) * Q + (l : ℂ) ^ 2 * P + P) / (2 * P)} :=
  TopologicalRecursion.Sanity.torusKnot_ramificationPoints hP hQ hl
    (hS.X_eq ▸ isGenusZeroInvariants_logDeriv S) w hr

/-- **The function `V` of `X`**: with `log Y = (γ log X + log V) / P` it has the equation
`V^Q (V - 1)^P = l^(Q - P) X (V - λ)^P` of the page. -/
theorem polynomial {P Q γ δ : ℤ} {l : ℂˣ} (hl : (l : ℂ) ^ 2 ≠ 1) {S : GenusZeroCurve}
    (hS : IsSpectralCurve P Q γ δ l S) {s V : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1)
    (h2 : (l : ℂ) ^ 2 * s ≠ 1) (hV : S.Y s ^ P = ((l : ℂ) ^ Q * S.X s) ^ γ * V) :
    V ^ Q * (V - 1) ^ P = (l : ℂ) ^ (Q - P) * S.X s * (V - (l : ℂ) ^ 2) ^ P := by
  have h3 : conifoldV l s ≠ 0 := div_ne_zero (sub_ne_zero.2 h2.symm) (sub_ne_zero.2 h1.symm)
  have h4 : spectralX P Q l s ≠ 0 := by simp [spectralX, zpow_ne_zero, h0, h3]
  rw [hS.X_eq, hS.Y_eq, spectralY_zpow hS.det_eq l h3] at hV
  rw [hS.X_eq, ← mul_left_cancel₀ (zpow_ne_zero γ (mul_ne_zero (by simp [zpow_ne_zero]) h4)) hV]
  refine (CurveSanity.spectralX_polynomial P Q hl (fun h => ?_) _).2 ⟨s, h1, rfl, rfl⟩
  rw [conifoldV, div_eq_iff (sub_ne_zero.2 h1.symm)] at h
  exact hl (by linear_combination -h)

/-- **The disc invariants** of the page, the coefficients of `-log V`. -/
theorem disc {P : ℕ} {Q γ δ : ℤ} {l : ℂˣ} {S : GenusZeroCurve} (hS : IsSpectralCurve P Q γ δ l S)
    {T : ℂ → ℂ} (h : IsLocalCoordinate P Q l T) :
    ∃ V : ℂ → ℂ, AnalyticAt ℂ V 0 ∧
      (∀ᶠ z in 𝓝[≠] 0, S.Y (T z) ^ P = ((l : ℂ) ^ Q * S.X (T z)) ^ γ * V z) ∧
      ∀ n, 0 < n → iteratedDeriv n (fun z => -Complex.log (V z)) 0 / n ! =
        deriv T 0 ^ n * ((n ! : ℂ)⁻¹ *
          ∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ (n - k) * n.choose k * ((l : ℂ) ^ 2) ^ k *
            ∏ j ∈ Finset.Ioo (-(k : ℤ)) (n - k), ((Q : ℂ) / P * n - j)) := by
  have h1 : AnalyticAt ℂ (fun z => conifoldV l (T z)) 0 := by
    have h2 : AnalyticAt ℂ (conifoldV l) (T 0) := by
      unfold conifoldV
      fun_prop (disch := simp [h.2.2.1])
    exact h2.comp h.2.1
  refine ⟨_, h1, ?_, fun n hn => CurveSanity.iteratedDeriv_log h hn⟩
  filter_upwards [(h1.continuousAt.eventually_ne (y := 0)
    (by simp [conifoldV, h.2.2.1])).filter_mono nhdsWithin_le_nhds] with z hz
  rw [hS.X_eq, hS.Y_eq, ← spectralY_zpow hS.det_eq l hz, zpow_natCast]

/-! ### What is not such a curve -/

/-- The curve `X = s (2 - s)`, which exists, is not the curve of a torus knot. -/
theorem not_isSpectralCurve_quadratic {P Q γ δ : ℤ} {l : ℂˣ} {S : GenusZeroCurve}
    (h : S.X = fun s => s * (2 - s)) : ¬ IsSpectralCurve P Q γ δ l S := fun hS => by
  have h1 := congrFun (h.symm.trans hS.X_eq)
  rcases eq_or_ne Q 0 with rfl | hQ
  · have h2 := h1 2
    simp [spectralX, zpow_ne_zero] at h2
  · have h2 := h1 1
    norm_num [spectralX, conifoldV, zero_zpow Q hQ] at h2

/-- For `T(2, 1)` at `λ = 1 / 9` the two ramification points come together at `s = 3`, and there is no
spectral curve. -/
theorem not_isSpectralCurve_discriminant (γ δ : ℤ) (S : GenusZeroCurve) :
    ¬ IsSpectralCurve 2 1 γ δ (Units.mk0 (1 / 3) (by norm_num)) S := fun hS => by
  have hev : S.dx =ᶠ[𝓝 3] fun s => (s - 3) ^ 2 * (2 / 9 / (s * (1 - s) * (1 - s / 9))) := by
    have h1 : ∀ᶠ s : ℂ in 𝓝 3, s ≠ 0 ∧ s ≠ 1 ∧ s ≠ 9 :=
      (eventually_ne_nhds (by norm_num)).and
        ((eventually_ne_nhds (by norm_num)).and (eventually_ne_nhds (by norm_num)))
    filter_upwards [h1] with s hs
    have h2 : (((Units.mk0 (1 / 3) (by norm_num) : ℂˣ) : ℂ)) ^ 2 * s ≠ 1 := fun h => hs.2.2 (by
      rw [Units.val_mk0] at h
      linear_combination 9 * h)
    rw [S.dx_eq, hS.X_eq]
    refine (spectralDx_eq_div hs.1 hs.2.1 h2).trans ?_
    rw [Units.val_mk0]
    push_cast
    ring
  have han : AnalyticAt ℂ (fun s : ℂ => (s - 3) ^ 2 * (2 / 9 / (s * (1 - s) * (1 - s / 9)))) 3 := by
    fun_prop (disch := norm_num)
  have h3 : (3 : ℂ) ∈ S.ramification := (S.isGenusZeroInvariants.1.1 3).2
    ⟨han.congr hev.symm, by rw [hev.self_of_nhds]; simp⟩
  refine (S.isGenusZeroInvariants.2.1 3 h3).2.2.2.2.2.2 ?_
  have hd : DifferentiableAt ℂ (fun s : ℂ => 2 / 9 / (s * (1 - s) * (1 - s / 9))) 3 := by
    fun_prop (disch := norm_num)
  rw [hev.deriv_eq,
    ((((hasDerivAt_id' (3 : ℂ)).sub_const 3).fun_pow 2).fun_mul hd.hasDerivAt).deriv]
  simp

end Homfly.TorusKnot.SpectralCurveSanity
