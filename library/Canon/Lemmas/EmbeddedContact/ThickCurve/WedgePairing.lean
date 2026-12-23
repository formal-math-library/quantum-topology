/-
The exterior product of two two-forms on `ℂ × ℂ`.
-/
import Canon.Lemmas.EmbeddedContact.ThickCurve.Norm
import Canon.Lemmas.EmbeddedContact.ThickCurve.Radial
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The exterior product of two two-forms

The exterior product of two two-forms on `ℂ × ℂ` is a number, the component on the standard basis.
Its integral is zero for the exterior derivative of a one-form with compact support and a closed
two-form. If both forms are positive on the complex lines of an almost complex structure near the
standard one, and one of them is nearly of type `(1, 1)`, then it is bounded from below.

## Main definition

* `EmbeddedContact.wedgePairing S T`: the exterior product.

## Main results

* `EmbeddedContact.integral_wedgePairing`: Stokes' theorem.
* `EmbeddedContact.mul_abs_le_wedgePairing`: the lower bound.
-/

open Complex MeasureTheory Metric Set
open scoped ContDiff

namespace EmbeddedContact

/-- The exterior product of two two-forms on `ℂ × ℂ`, given by their values on two vectors. -/
def wedgePairing (S T : ℂ × ℂ → ℂ × ℂ → ℝ) : ℝ :=
  S (1, 0) (I, 0) * T (0, 1) (0, I) - S (1, 0) (0, 1) * T (I, 0) (0, I) +
    S (1, 0) (0, I) * T (I, 0) (0, 1) + S (I, 0) (0, 1) * T (1, 0) (0, I) -
      S (I, 0) (0, I) * T (1, 0) (0, 1) + S (0, 1) (0, I) * T (1, 0) (I, 0)

variable {τ : ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ} {V : Set (ℂ × ℂ)} {g : ℂ × ℂ → ℝ}

/-- **Stokes' theorem** for the product of a function and a one-form, and a closed two-form. -/
theorem integral_wedgePairing (hV : IsOpen V) (hτ : ContDiffOn ℝ 1 τ V)
    (hd : ∀ x ∈ V, extDeriv τ x = 0) (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g)
    (hgV : tsupport g ⊆ V) {θ : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} (hθ : ContDiffOn ℝ 1 θ V) :
    Integrable (fun p => wedgePairing (fun x y => g p * (fderiv ℝ θ p x y - fderiv ℝ θ p y x) +
        (fderiv ℝ g p x * θ p y - fderiv ℝ g p y * θ p x)) fun x y => τ p ![x, y]) ∧
      ∫ p, wedgePairing (fun x y => g p * (fderiv ℝ θ p x y - fderiv ℝ θ p y x) +
        (fderiv ℝ g p x * θ p y - fderiv ℝ g p y * θ p x)) (fun x y => τ p ![x, y]) = 0 := by
  have ht (v w : ℂ × ℂ) : ContDiffOn ℝ 1 (fun x => τ x ![v, w]) V :=
    (ContinuousAlternatingMap.apply ℝ (ℂ × ℂ) ℝ ![v, w]).contDiff.comp_contDiffOn hτ
  have hl (v : ℂ × ℂ) : ContDiffOn ℝ 1 (fun x => θ x v) V := hθ.clm_apply contDiffOn_const
  have hm (u v w : ℂ × ℂ) : ContDiffOn ℝ 1 (fun x => θ x u * τ x ![v, w]) V := (hl u).mul (ht v w)
  have hD (u v w : ℂ × ℂ) {x : ℂ × ℂ} (hx : x ∈ V) :
      HasFDerivAt (fun x => θ x u * τ x ![v, w]) (θ x u • ((ContinuousAlternatingMap.apply ℝ
        (ℂ × ℂ) ℝ ![v, w]) ∘L fderiv ℝ τ x) + τ x ![v, w] • (fderiv ℝ θ x).flip u) x := by
    have h1 := ((hθ.contDiffAt (hV.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
    have h2 := ((hτ.contDiffAt (hV.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
    have h3 := h1.clm_apply (hasFDerivAt_const u x)
    have h4 := (ContinuousAlternatingMap.apply ℝ (ℂ × ℂ) ℝ ![v, w]).hasFDerivAt.comp x h2
    exact (h3.mul h4).congr_fderiv (by ext <;> simp)
  -- the vector field
  let W₁ : ℂ × ℂ → ℝ := fun x => θ x (I, 0) * τ x ![(0, 1), (0, I)] -
    θ x (0, 1) * τ x ![(I, 0), (0, I)] + θ x (0, I) * τ x ![(I, 0), (0, 1)]
  let W₂ : ℂ × ℂ → ℝ := fun x => θ x (0, 1) * τ x ![(1, 0), (0, I)] -
    θ x (1, 0) * τ x ![(0, 1), (0, I)] - θ x (0, I) * τ x ![(1, 0), (0, 1)]
  let W₃ : ℂ × ℂ → ℝ := fun x => θ x (1, 0) * τ x ![(I, 0), (0, I)] -
    θ x (I, 0) * τ x ![(1, 0), (0, I)] + θ x (0, I) * τ x ![(1, 0), (I, 0)]
  let W₄ : ℂ × ℂ → ℝ := fun x => θ x (I, 0) * τ x ![(1, 0), (0, 1)] -
    θ x (1, 0) * τ x ![(I, 0), (0, 1)] - θ x (0, 1) * τ x ![(1, 0), (I, 0)]
  have w₁ := integral_mul_fderiv_add hV hg hc hgV (w := W₁)
    (((hm _ _ _).sub (hm _ _ _)).add (hm _ _ _)) (1, 0)
  have w₂ := integral_mul_fderiv_add hV hg hc hgV (w := W₂)
    (((hm _ _ _).sub (hm _ _ _)).sub (hm _ _ _)) (I, 0)
  have w₃ := integral_mul_fderiv_add hV hg hc hgV (w := W₃)
    (((hm _ _ _).sub (hm _ _ _)).add (hm _ _ _)) (0, 1)
  have w₄ := integral_mul_fderiv_add hV hg hc hgV (w := W₄)
    (((hm _ _ _).sub (hm _ _ _)).sub (hm _ _ _)) (0, I)
  have key : (fun p => wedgePairing (fun x y => g p * (fderiv ℝ θ p x y - fderiv ℝ θ p y x) +
      (fderiv ℝ g p x * θ p y - fderiv ℝ g p y * θ p x)) fun x y => τ p ![x, y]) = fun x =>
      (g x * fderiv ℝ W₁ x (1, 0) + fderiv ℝ g x (1, 0) * W₁ x) +
      (g x * fderiv ℝ W₂ x (I, 0) + fderiv ℝ g x (I, 0) * W₂ x) +
      (g x * fderiv ℝ W₃ x (0, 1) + fderiv ℝ g x (0, 1) * W₃ x) +
      (g x * fderiv ℝ W₄ x (0, I) + fderiv ℝ g x (0, I) * W₄ x) := by
    funext x
    by_cases hx : x ∈ V
    · have d₁ : fderiv ℝ W₁ x = _ := (((hD (I, 0) (0, 1) (0, I) hx).sub
        (hD (0, 1) (I, 0) (0, I) hx)).add (hD (0, I) (I, 0) (0, 1) hx)).fderiv
      have d₂ : fderiv ℝ W₂ x = _ := (((hD (0, 1) (1, 0) (0, I) hx).sub
        (hD (1, 0) (0, 1) (0, I) hx)).sub (hD (0, I) (1, 0) (0, 1) hx)).fderiv
      have d₃ : fderiv ℝ W₃ x = _ := (((hD (1, 0) (I, 0) (0, I) hx).sub
        (hD (I, 0) (1, 0) (0, I) hx)).add (hD (0, I) (1, 0) (I, 0) hx)).fderiv
      have d₄ : fderiv ℝ W₄ x = _ := (((hD (I, 0) (1, 0) (0, 1) hx).sub
        (hD (1, 0) (I, 0) (0, 1) hx)).sub (hD (0, 1) (1, 0) (I, 0) hx)).fderiv
      have c₁ := fderiv_apply_of_extDeriv (hd x hx) (1, 0) (0, 1) (0, I)
      have c₂ := fderiv_apply_of_extDeriv (hd x hx) (1, 0) (I, 0) (0, I)
      have c₃ := fderiv_apply_of_extDeriv (hd x hx) (1, 0) (I, 0) (0, 1)
      have c₄ := fderiv_apply_of_extDeriv (hd x hx) (I, 0) (0, 1) (0, I)
      rw [d₁, d₂, d₃, d₄]
      simp [wedgePairing, W₁, W₂, W₃, W₄, c₁, c₂, c₃, c₄]
      ring
    · have h₀ : x ∉ tsupport g := fun h => hx (hgV h)
      have h₁ : fderiv ℝ g x = 0 := image_eq_zero_of_notMem_tsupport fun h =>
        h₀ (tsupport_fderiv_subset ℝ h)
      simp [wedgePairing, image_eq_zero_of_notMem_tsupport h₀, h₁]
  rw [key]
  refine ⟨((w₁.1.add w₂.1).add w₃.1).add w₄.1, ?_⟩
  have hs := (integral_add ((w₁.1.add w₂.1).add w₃.1) w₄.1).trans (congrArg₂ _ ((integral_add
    (w₁.1.add w₂.1) w₃.1).trans (congrArg₂ _ (integral_add w₁.1 w₂.1) rfl)) rfl)
  rw [w₁.2, w₂.2, w₃.2, w₄.2] at hs
  refine hs.trans ?_
  norm_num

/-- A quadratic form in three variables that is not negative. -/
private theorem sq_add_sq_le {p q A B : ℝ}
    (h : ∀ a b c : ℝ, 0 ≤ a ^ 2 * p + a * (b * B - c * A) + (b ^ 2 + c ^ 2) * q) :
    A ^ 2 + B ^ 2 ≤ 4 * (p * q) := by
  have hp : 0 ≤ p := by simpa using h 1 0 0
  have hq : 0 ≤ q := by simpa using h 0 1 0
  rcases (add_nonneg (sq_nonneg A) (sq_nonneg B)).eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  · have h1 := h (2 * q) (-B) A
    rcases hq.eq_or_lt with hq | hq
    · have h2 := h 1 (-(p + 1) * B / (A ^ 2 + B ^ 2)) ((p + 1) * A / (A ^ 2 + B ^ 2))
      rw [← hq] at h2
      have h3 : -(p + 1) * B / (A ^ 2 + B ^ 2) * B - (p + 1) * A / (A ^ 2 + B ^ 2) * A =
          -(p + 1) := by
        field_simp
        ring
      rw [h3] at h2
      linarith
    · nlinarith

/-- The components of a positive form of type `(1, 1)` and one that is nearly so. -/
private theorem le_of_sq_add_sq_le {p q a₁ a₂ a₃ a₄ s t b₁ b₂ b₃ b₄ c k N : ℝ}
    (hp : c / 2 ≤ p) (hq : c / 2 ≤ q) (hs : 0 ≤ s + k) (ht : 0 ≤ t + k) (hc : 0 ≤ c)
    (hT : (a₁ + a₂) ^ 2 + (a₃ - a₄) ^ 2 ≤ 4 * ((p - c / 2) * (q - c / 2)))
    (hS : (b₁ + b₂) ^ 2 + (b₃ - b₄) ^ 2 ≤ 4 * ((s + k) * (t + k)))
    (h₁ : |b₂ - b₁| ≤ k) (h₂ : |-b₄ - b₃| ≤ k) (hpN : |p| ≤ N) (hqN : |q| ≤ N)
    (h₁N : |a₁| ≤ N) (h₂N : |a₂| ≤ N) (h₃N : |a₃| ≤ N) (h₄N : |a₄| ≤ N) :
    c / 2 * (s + t) ≤ p * t - a₁ * b₂ + a₃ * b₄ + a₄ * b₃ - a₂ * b₁ + q * s + 4 * k * N := by
  have hk : 0 ≤ k := (abs_nonneg _).trans h₁
  have hN : 0 ≤ N := (abs_nonneg _).trans hpN
  have h₃ : |(b₁ + b₂) * (a₁ + a₂) + (b₃ - b₄) * (a₃ - a₄)| ≤
      2 * ((s + k) * (q - c / 2) + (t + k) * (p - c / 2)) := by
    refine abs_le_of_sq_le_sq ?_ (by
      have := mul_nonneg hs (sub_nonneg.2 hq)
      have := mul_nonneg ht (sub_nonneg.2 hp)
      positivity)
    calc _ ≤ ((b₁ + b₂) ^ 2 + (b₃ - b₄) ^ 2) * ((a₁ + a₂) ^ 2 + (a₃ - a₄) ^ 2) := by
          linarith [sq_nonneg ((b₁ + b₂) * (a₃ - a₄) - (b₃ - b₄) * (a₁ + a₂))]
      _ ≤ 4 * ((s + k) * (t + k)) * (4 * ((p - c / 2) * (q - c / 2))) :=
          mul_le_mul hS hT (by positivity) (by positivity)
      _ ≤ _ := by
          linarith [sq_nonneg ((s + k) * (q - c / 2) - (t + k) * (p - c / 2))]
  have h₄ : |(a₂ - a₁) / 2 * (b₂ - b₁)| ≤ N * k := by
    rw [abs_mul]
    refine mul_le_mul (abs_le.2 ⟨?_, ?_⟩) h₁ (abs_nonneg _) hN <;>
      linarith [abs_le.1 h₁N, abs_le.1 h₂N]
  have h₅ : |(a₃ + a₄) / 2 * (-b₄ - b₃)| ≤ N * k := by
    rw [abs_mul]
    refine mul_le_mul (abs_le.2 ⟨?_, ?_⟩) h₂ (abs_nonneg _) hN <;>
      linarith [abs_le.1 h₃N, abs_le.1 h₄N]
  have h₆ := mul_le_mul_of_nonneg_left ((le_abs_self p).trans hpN) hk
  have h₇ := mul_le_mul_of_nonneg_left ((le_abs_self q).trans hqN) hk
  linarith [abs_le.1 h₃, abs_le.1 h₄, abs_le.1 h₅, mul_nonneg hk hc]

/-- The linear algebra for the standard complex structure. -/
private theorem mul_add_le_wedgePairing {S T : LinearMap.BilinForm ℝ (ℂ × ℂ)} {c k N : ℝ}
    (hS : ∀ x y, S y x = -S x y) (hT : ∀ x y, T y x = -T x y) (hk : 0 ≤ k)
    (hSp : ∀ x, -(k * ‖x‖ ^ 2) ≤ S x (I • x))
    (hSs : ∀ x y, |S (I • x) (I • y) - S x y| ≤ k * ‖x‖ * ‖y‖)
    (hTp : ∀ x, c * ‖x‖ ^ 2 ≤ T x (I • x)) (hTN : ∀ x y, |T x y| ≤ N * ‖x‖ * ‖y‖) (hc : 0 ≤ c) :
    c / 2 * (S (1, 0) (I, 0) + S (0, 1) (0, I)) ≤
      wedgePairing (fun x y => T x y) (fun x y => S x y) + 4 * k * N := by
  -- the values on the complex lines through three basis vectors
  have key {R : LinearMap.BilinForm ℝ (ℂ × ℂ)} (hR : ∀ x y, R y x = -R x y) (a b d : ℝ) :
      R ((a : ℂ), b + d * I) (I • ((a : ℂ), b + d * I)) = a ^ 2 * R (1, 0) (I, 0) +
        a * (b * (R (1, 0) (0, I) - R (I, 0) (0, 1)) - d * (R (1, 0) (0, 1) + R (I, 0) (0, I))) +
          (b ^ 2 + d ^ 2) * R (0, 1) (0, I) := by
    have h0 (x : ℂ × ℂ) : R x x = 0 := self_eq_neg.1 (hR x x)
    have h1 : ((a : ℂ), b + d * I) = a • (1, 0) + (b • (0, 1) + d • (0, I)) := by ext <;> simp
    have h2 : I • ((a : ℂ), b + d * I) = a • (I, 0) + (b • (0, I) - d • (0, 1)) := by
      refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp
    rw [h2, h1]
    simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      h0, hR (I, 0) (0, 1), hR (I, 0) (0, I), hR (0, 1) (0, I)]
    ring
  have hn (a b d : ℝ) : ‖((a : ℂ), (b : ℂ) + d * I)‖ ^ 2 ≤ a ^ 2 + b ^ 2 + d ^ 2 ∧
      a ^ 2 + b ^ 2 + d ^ 2 ≤ 2 * ‖((a : ℂ), (b : ℂ) + d * I)‖ ^ 2 := by
    have h1 := sq_norm_le_euclid ((a : ℂ), (b : ℂ) + d * I)
    have h2 := euclid_le ((a : ℂ), (b : ℂ) + d * I)
    have h3 : euclid ((a : ℂ), (b : ℂ) + d * I) ((a : ℂ), (b : ℂ) + d * I) =
        a ^ 2 + b ^ 2 + d ^ 2 := by
      rw [euclid_apply]
      simp
      ring
    rw [h3] at h1 h2
    exact ⟨h1, h2⟩
  have hN (x y : ℂ × ℂ) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : |T x y| ≤ N := by
    simpa [hx, hy] using hTN x y
  have e₁ := hN (1, 0) (I, 0) (by simp) (by simp)
  have e₂ := hN (0, 1) (0, I) (by simp) (by simp)
  have e₃ := hN (1, 0) (0, 1) (by simp) (by simp)
  have e₄ := hN (I, 0) (0, I) (by simp) (by simp)
  have e₅ := hN (1, 0) (0, I) (by simp) (by simp)
  have e₆ := hN (I, 0) (0, 1) (by simp) (by simp)
  have s₁ := hSs (1, 0) (0, 1)
  have s₂ := hSs (1, 0) (0, I)
  have hI : ((0, -1) : ℂ × ℂ) = -(0, 1) := by simp
  simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, I_mul_I, Prod.norm_mk, norm_one,
    norm_zero, norm_I, zero_le_one, sup_of_le_left, sup_of_le_right, hI, map_neg] at s₁ s₂
  have hT₁ := sq_add_sq_le (p := T (1, 0) (I, 0) - c / 2) (q := T (0, 1) (0, I) - c / 2)
    (A := T (1, 0) (0, 1) + T (I, 0) (0, I)) (B := T (1, 0) (0, I) - T (I, 0) (0, 1))
    fun a b d => by
      have h1 := hTp ((a : ℂ), b + d * I)
      rw [key hT] at h1
      nlinarith [(hn a b d).2]
  have hS₁ := sq_add_sq_le (p := S (1, 0) (I, 0) + k) (q := S (0, 1) (0, I) + k)
    (A := S (1, 0) (0, 1) + S (I, 0) (0, I)) (B := S (1, 0) (0, I) - S (I, 0) (0, 1))
    fun a b d => by
      have h1 := hSp ((a : ℂ), b + d * I)
      rw [key hS] at h1
      nlinarith [(hn a b d).1]
  have t₁ := hTp (1, 0)
  have t₂ := hTp (0, 1)
  have r₁ := hSp (1, 0)
  have r₂ := hSp (0, 1)
  simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Prod.norm_mk, norm_one, norm_zero,
    zero_le_one, sup_of_le_left, sup_of_le_right, one_pow] at t₁ t₂ r₁ r₂
  exact le_of_sq_add_sq_le (by linarith) (by linarith) (neg_le_iff_add_nonneg.1 r₁)
      (neg_le_iff_add_nonneg.1 r₂) hc
      hT₁ hS₁ s₁ s₂
    e₁ e₂ e₃ e₄ e₅ e₆

/-- The exterior product on another basis. -/
private theorem eq_mul_wedgePairing {S T : LinearMap.BilinForm ℝ (ℂ × ℂ)}
    (hS : ∀ x y, S y x = -S x y) (hT : ∀ x y, T y x = -T x y) (f h : ℂ × ℂ) :
    T (1, 0) f * S (0, 1) h - T (1, 0) (0, 1) * S f h + T (1, 0) h * S f (0, 1) +
        T f (0, 1) * S (1, 0) h - T f h * S (1, 0) (0, 1) + T (0, 1) h * S (1, 0) f =
      (f.1.im * h.2.im - h.1.im * f.2.im) *
        wedgePairing (fun x y => T x y) (fun x y => S x y) := by
  have h₁ (x : ℂ × ℂ) :
      x = x.1.re • (1, 0) + x.1.im • (I, 0) + (x.2.re • (0, 1) + x.2.im • (0, I)) := by
    ext <;> simp
  have h₂ (x : ℂ × ℂ) : S x x = 0 := self_eq_neg.1 (hS x x)
  have h₃ (x : ℂ × ℂ) : T x x = 0 := self_eq_neg.1 (hT x x)
  obtain ⟨⟨a, b⟩, c, d⟩ := f
  obtain ⟨⟨a', b'⟩, c', d'⟩ := h
  rw [h₁ (⟨a, b⟩, ⟨c, d⟩), h₁ (⟨a', b'⟩, ⟨c', d'⟩)]
  simp only [wedgePairing, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, h₂, h₃, hS (1, 0) (I, 0), hS (1, 0) (0, 1), hS (1, 0) (0, I), hS (I, 0) (0, 1),
    hS (I, 0) (0, I), hS (0, 1) (0, I), hT (1, 0) (I, 0), hT (1, 0) (0, 1), hT (1, 0) (0, I),
    hT (I, 0) (0, 1), hT (I, 0) (0, I), hT (0, 1) (0, I)]
  simp
  ring

/-- **The exterior product of two positive forms** is bounded from below by one of them. -/
theorem mul_abs_le_wedgePairing {S T : LinearMap.BilinForm ℝ (ℂ × ℂ)} {J : ℂ × ℂ →L[ℝ] ℂ × ℂ}
    {c k N : ℝ} (hS : ∀ x y, S y x = -S x y) (hT : ∀ x y, T y x = -T x y)
    (hJ : ∀ x, J (J x) = -x) (hi : ∀ x, ‖J x - I • x‖ ≤ ‖x‖ / 8) (hk : 0 ≤ k) (hc : 0 ≤ c)
    (hSp : ∀ x, -(k * ‖x‖ ^ 2) ≤ S x (J x))
    (hSs : ∀ x y, |S (J x) (J y) - S x y| ≤ k * ‖x‖ * ‖y‖)
    (hTp : ∀ x, c * ‖x‖ ^ 2 ≤ T x (J x)) (hTN : ∀ x y, |T x y| ≤ N * ‖x‖ * ‖y‖) (x y : ℂ × ℂ) :
    c * |S x y| ≤ 160 * (wedgePairing (fun x y => T x y) (fun x y => S x y) + 40 * k * N) *
      (‖x‖ * ‖y‖) := by
  have n₁ : ‖((1, 0) : ℂ × ℂ)‖ = 1 := by simp
  have n₂ : ‖((0, 1) : ℂ × ℂ)‖ = 1 := by simp
  -- coordinates in which the structure is standard
  let P : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ := {
    toFun x := x.1.re • (1, 0) + x.1.im • J (1, 0) + (x.2.re • (0, 1) + x.2.im • J (0, 1))
    map_add' x y := by
      simp only [Prod.fst_add, Prod.snd_add, add_re, add_im, add_smul]
      abel
    map_smul' a x := by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_re, smul_im, smul_assoc, smul_add,
        RingHom.id_apply] }
  have hP (x : ℂ × ℂ) : P x =
    x.1.re • (1, 0) + x.1.im • J (1, 0) + (x.2.re • (0, 1) + x.2.im • J (0, 1)) := rfl
  have hPJ (x : ℂ × ℂ) : P (I • x) = J (P x) := by
    simp only [hP, map_add, map_smul, hJ]
    simp
    module
  have hPx (x : ℂ × ℂ) : ‖P x - x‖ ≤ ‖x‖ / 4 := by
    have h1 : P x - x = x.1.im • (J (1, 0) - I • (1, 0)) + x.2.im • (J (0, 1) - I • (0, 1)) := by
      rw [hP]
      refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp <;> ring
    have h2 := hi (1, 0)
    have h3 := hi (0, 1)
    have h4 := (abs_im_le_norm x.1).trans (norm_fst_le x)
    have h5 := (abs_im_le_norm x.2).trans (norm_snd_le x)
    rw [n₁] at h2
    rw [n₂] at h3
    rw [h1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have h6 := mul_le_mul h4 h2 (norm_nonneg _) (norm_nonneg _)
    have h7 := mul_le_mul h5 h3 (norm_nonneg _) (norm_nonneg _)
    linarith
  have hPu (x : ℂ × ℂ) : ‖P x‖ ≤ 5 / 4 * ‖x‖ := by
    linarith [norm_le_norm_sub_add (P x) x, hPx x]
  have hPl (x : ℂ × ℂ) : 3 / 4 * ‖x‖ ≤ ‖P x‖ := by
    linarith [norm_le_norm_sub_add x (P x), hPx x, norm_sub_rev x (P x)]
  have hPs : Function.Surjective P := LinearMap.injective_iff_surjective.1
    ((injective_iff_map_eq_zero P).2 fun x hx => norm_eq_zero.1 (le_antisymm (by
      have := hPl x
      rw [hx, norm_zero] at this
      linarith) (norm_nonneg x)))
  have hN : c ≤ 2 * N := by
    have h1 := (hTp (1, 0)).trans ((le_abs_self _).trans (hTN (1, 0) (J (1, 0))))
    have h2 := (norm_le_norm_sub_add (J (1, 0)) (I • (1, 0))).trans
      (add_le_add_left (hi (1, 0)) _)
    have h3 := (abs_nonneg _).trans (hTN (1, 0) (1, 0))
    rw [norm_smul, norm_I, n₁] at h2
    rw [n₁] at h1 h3
    nlinarith
  have hN0 : 0 ≤ N := by linarith
  have p₁ (x : ℂ × ℂ) : -(2 * k * ‖x‖ ^ 2) ≤ S.compl₁₂ P P x (I • x) := by
    rw [LinearMap.compl₁₂_apply, hPJ]
    refine le_trans (neg_le_neg ?_) (hSp (P x))
    have := pow_le_pow_left₀ (norm_nonneg _) (hPu x) 2
    nlinarith [mul_le_mul_of_nonneg_left this hk, mul_nonneg hk (sq_nonneg ‖x‖)]
  have p₂ (x y : ℂ × ℂ) : |S.compl₁₂ P P (I • x) (I • y) - S.compl₁₂ P P x y| ≤
      2 * k * ‖x‖ * ‖y‖ := by
    rw [LinearMap.compl₁₂_apply, LinearMap.compl₁₂_apply, hPJ, hPJ]
    refine (hSs (P x) (P y)).trans ?_
    have := mul_le_mul (hPu x) (hPu y) (norm_nonneg _) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left this hk,
      mul_nonneg hk (mul_nonneg (norm_nonneg x) (norm_nonneg y))]
  have p₃ (x : ℂ × ℂ) : c / 2 * ‖x‖ ^ 2 ≤ T.compl₁₂ P P x (I • x) := by
    rw [LinearMap.compl₁₂_apply, hPJ]
    refine le_trans ?_ (hTp (P x))
    have := pow_le_pow_left₀ (by positivity) (hPl x) 2
    nlinarith [mul_le_mul_of_nonneg_left this hc, mul_nonneg hc (sq_nonneg ‖x‖)]
  have p₄ (x y : ℂ × ℂ) : |T.compl₁₂ P P x y| ≤ 2 * N * ‖x‖ * ‖y‖ := by
    rw [LinearMap.compl₁₂_apply]
    refine (hTN (P x) (P y)).trans ?_
    have := mul_le_mul (hPu x) (hPu y) (norm_nonneg _) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left this hN0,
      mul_nonneg hN0 (mul_nonneg (norm_nonneg x) (norm_nonneg y))]
  have q₁ := mul_add_le_wedgePairing (fun x y => hS (P x) (P y)) (fun x y => hT (P x) (P y))
    (by positivity) p₁ p₂ p₃ p₄ (by positivity)
  have q₂ := (abs_le_trace (J := I • ContinuousLinearMap.id ℝ (ℂ × ℂ)) (fun x y => hS (P x) (P y))
    (fun x => by simp [smul_smul]) (fun x => by simp; positivity) (by positivity) p₁ p₂).2
  -- the determinant of the change of coordinates
  set d := (J (1, 0)).1.im * (J (0, 1)).2.im - (J (0, 1)).1.im * (J (1, 0)).2.im with hd
  have q₃ : wedgePairing (fun x y => T.compl₁₂ P P x y) (fun x y => S.compl₁₂ P P x y) =
      d * wedgePairing (fun x y => T x y) (fun x y => S x y) := by
    have b₁ : P (1, 0) = (1, 0) := by simp [hP]
    have b₂ : P (0, 1) = (0, 1) := by simp [hP]
    have b₃ : P (I, 0) = J (1, 0) := by simp [hP]
    have b₄ : P (0, I) = J (0, 1) := by simp [hP]
    simp only [wedgePairing, LinearMap.compl₁₂_apply, b₁, b₂, b₃, b₄]
    exact eq_mul_wedgePairing hS hT _ _
  set W := wedgePairing (fun x y => T x y) (fun x y => S x y)
  have q₄ (x y : ℂ × ℂ) : c * |S (P x) (P y)| ≤ 40 * (d * W + 22 * k * N) * (‖x‖ * ‖y‖) := by
    refine (mul_le_mul_of_nonneg_left (q₂ x y) hc).trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [q₃] at q₁
    nlinarith [mul_le_mul_of_nonneg_left hN hk]
  have q₅ : 0 ≤ d * W + 22 * k * N := by
    have h1 := (mul_nonneg hc (abs_nonneg _)).trans (q₄ (1, 0) (1, 0))
    rw [n₁] at h1
    linarith
  have d₁ : 3 / 4 ≤ d ∧ d ≤ 4 / 3 := by
    have h1 := hi (1, 0)
    have h2 := hi (0, 1)
    rw [n₁] at h1
    rw [n₂] at h2
    have a₁ := (abs_im_le_norm _).trans ((norm_fst_le _).trans h1)
    have a₂ := (abs_im_le_norm _).trans ((norm_snd_le _).trans h1)
    have a₃ := (abs_im_le_norm _).trans ((norm_fst_le _).trans h2)
    have a₄ := (abs_im_le_norm _).trans ((norm_snd_le _).trans h2)
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one,
      mul_zero, sub_im, I_im, sub_zero, abs_le] at a₁ a₂ a₃ a₄
    constructor <;> nlinarith
  obtain ⟨x, rfl⟩ := hPs x
  obtain ⟨y, rfl⟩ := hPs y
  have q₆ : ‖x‖ * ‖y‖ ≤ 16 / 9 * (‖P x‖ * ‖P y‖) := by
    have := mul_le_mul (hPl x) (hPl y) (by positivity) (norm_nonneg _)
    linarith
  have q₇ : 640 / 9 * (d * W + 22 * k * N) ≤ 160 * (W + 40 * k * N) := by
    have h1 := mul_nonneg hk hN0
    rcases le_total 0 W with hW | hW
    · have := mul_le_mul_of_nonneg_right d₁.2 hW
      linarith
    · have := mul_le_mul_of_nonpos_right d₁.1 hW
      linarith
  calc _ ≤ 40 * (d * W + 22 * k * N) * (‖x‖ * ‖y‖) := q₄ x y
    _ ≤ 40 * (d * W + 22 * k * N) * (16 / 9 * (‖P x‖ * ‖P y‖)) := by gcongr
    _ = 640 / 9 * (d * W + 22 * k * N) * (‖P x‖ * ‖P y‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right q₇ (by positivity)

end EmbeddedContact
