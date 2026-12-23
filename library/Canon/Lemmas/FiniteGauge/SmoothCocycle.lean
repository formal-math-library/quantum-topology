import Canon.Lemmas.FiniteGauge.CocycleLineBundle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Smooth complex functions and cocycles on Lie groups

Fixtures for the tests of multiplicative line bundles over Lie groups: a discrete group is a Lie
group of dimension zero; products, conjugates, hermitian products and quotients of smooth complex
functions on a real manifold are smooth; the gluing of the lines `ℂ` by a multiple of the product;
and a cocycle on the circle group with values `±1` which is not continuous, the coboundary of the
function which is `1` at the identity and `-1` elsewhere.
-/

open scoped Manifold ContDiff InnerProductSpace TensorProduct

open CategoryTheory.Groupoid.MultiplicativeLineBundle (scaledMul scaledMul_tmul)

noncomputable section

namespace SmoothCocycle

section Discrete

attribute [local instance] ChartedSpace.ofDiscreteTopology

/-- A discrete group is a Lie group of dimension zero. -/
theorem lieGroup_of_discreteTopology (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Unique E] (G : Type*) [TopologicalSpace G] [DiscreteTopology G] [Group G] :
    LieGroup 𝓘(ℝ, E) ∞ G :=
  { IsManifold.of_discreteTopology (𝕜 := ℝ) (E := E) (M := G) ∞ with
    contMDiff_mul := contMDiff_of_discreteTopology
    contMDiff_inv := contMDiff_of_discreteTopology }

end Discrete

section Smooth

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The product of two smooth complex functions on a real manifold is smooth. -/
theorem contMDiff_mul {f g : M → ℂ} (hf : ContMDiff I 𝓘(ℝ, ℂ) ∞ f)
    (hg : ContMDiff I 𝓘(ℝ, ℂ) ∞ g) : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x => f x * g x :=
  (contDiff_mul (𝕜 := ℝ)).comp_contMDiff (hf.prodMk_space hg)

/-- The conjugate of a smooth complex function on a real manifold is smooth. -/
theorem contMDiff_conj {f : M → ℂ} (hf : ContMDiff I 𝓘(ℝ, ℂ) ∞ f) :
    ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x => (starRingEnd ℂ) (f x) :=
  Complex.conjCLE.contDiff.comp_contMDiff hf

/-- The hermitian product of two smooth complex functions on a real manifold is smooth. -/
theorem contMDiff_inner {f g : M → ℂ} (hf : ContMDiff I 𝓘(ℝ, ℂ) ∞ f)
    (hg : ContMDiff I 𝓘(ℝ, ℂ) ∞ g) : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x => ⟪f x, g x⟫_ℂ := by
  simp only [RCLike.inner_apply]
  exact contMDiff_mul hg (contMDiff_conj hf)

/-- A complex function on a real manifold is smooth exactly when its hermitian products with the
smooth functions are smooth. -/
theorem contMDiff_iff_inner (t : M → ℂ) : ContMDiff I 𝓘(ℝ, ℂ) ∞ t ↔
    ∀ s : M → ℂ, ContMDiff I 𝓘(ℝ, ℂ) ∞ s → ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x => ⟪s x, t x⟫_ℂ := by
  refine ⟨fun ht s hs => contMDiff_inner hs ht, fun h => ?_⟩
  have h1 := h (fun _ => 1) contMDiff_const
  simp only [RCLike.inner_apply, map_one, mul_one] at h1
  exact h1

/-- The quotient of two complex functions on a real manifold which are smooth at a point, the
denominator not vanishing there, is smooth at this point. -/
theorem contMDiffAt_div {f g : M → ℂ} {x : M} (hf : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ f x)
    (hg : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ g x) (h0 : g x ≠ 0) :
    ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun y => f y / g y) x := by
  have hinv : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun y => (g y)⁻¹) x :=
    (contDiffAt_inv ℝ h0).comp_contMDiffAt hg
  simp only [div_eq_mul_inv]
  exact (contDiff_mul (𝕜 := ℝ)).comp_contMDiffAt (hf.prodMk_space hinv)

/-- The quotient of a smooth complex function on a real manifold by one without zeros is
smooth. -/
theorem contMDiff_div {f g : M → ℂ} (hf : ContMDiff I 𝓘(ℝ, ℂ) ∞ f)
    (hg : ContMDiff I 𝓘(ℝ, ℂ) ∞ g) (h0 : ∀ x, g x ≠ 0) :
    ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x => f x / g x :=
  fun x => contMDiffAt_div (hf x) (hg x) (h0 x)

end Smooth

section Line

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- In a hermitian line, the coordinate of a vector `b` in the basis `a` is the quotient of the
hermitian products `⟪a, b⟫` and `⟪a, a⟫`. -/
theorem inner_div_inner_smul (h : Module.finrank ℂ V = 1) {a : V} (ha : a ≠ 0) (b : V) :
    (⟪a, b⟫_ℂ / ⟪a, a⟫_ℂ) • a = b := by
  obtain ⟨c, rfl⟩ := exists_smul_eq_of_finrank_eq_one h ha b
  rw [inner_smul_right, mul_div_cancel_right₀ _ (inner_self_ne_zero.2 ha)]

end Line

section ScaledMul

/-- The gluing of `ℂ ⊗ ℂ` to `ℂ` by a multiple of modulus one of the product is isometric. -/
theorem norm_scaledMul {c : ℂ} (hc : ‖c‖ = 1) (h0 : c ≠ 0) (a b : ℂ) :
    ‖scaledMul c h0 (a ⊗ₜ b)‖ = ‖a‖ * ‖b‖ := by
  rw [scaledMul_tmul, norm_mul, hc, one_mul, norm_mul]

/-- The gluings of the lines `ℂ` by multiples of the product are associative when the multiples
satisfy the cocycle identity. -/
theorem scaledMul_assoc {c₁ c₂ c₃ c₄ : ℂ} (h : c₁ * c₂ = c₃ * c₄) (h₁ : c₁ ≠ 0) (h₂ : c₂ ≠ 0)
    (h₃ : c₃ ≠ 0) (h₄ : c₄ ≠ 0) (a b d : ℂ) :
    scaledMul c₂ h₂ (scaledMul c₁ h₁ (a ⊗ₜ b) ⊗ₜ d) =
      scaledMul c₄ h₄ (a ⊗ₜ scaledMul c₃ h₃ (b ⊗ₜ d)) := by
  simp only [scaledMul_tmul]
  linear_combination (a * b * d) * h

end ScaledMul

section Coefficient

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]

/-- The coefficients in smooth functions of the gluing of the lines `ℂ` over a Lie group by a
smooth multiple of the product are smooth. -/
theorem contMDiff_inner_scaledMul {c : G → G → ℂ} (h0 : ∀ x y, c x y ≠ 0)
    (hc : ContMDiff (I.prod I) 𝓘(ℝ, ℂ) ∞ fun p : G × G => c p.1 p.2) {s t u : G → ℂ}
    (hs : ContMDiff I 𝓘(ℝ, ℂ) ∞ s) (ht : ContMDiff I 𝓘(ℝ, ℂ) ∞ t)
    (hu : ContMDiff I 𝓘(ℝ, ℂ) ∞ u) :
    ContMDiff (I.prod I) 𝓘(ℝ, ℂ) ∞ fun p : G × G =>
      ⟪u (p.1 * p.2), scaledMul (c p.1 p.2) (h0 p.1 p.2) (s p.1 ⊗ₜ t p.2)⟫_ℂ := by
  simp only [scaledMul_tmul]
  exact contMDiff_inner (hu.comp (_root_.contMDiff_mul I ∞))
    (contMDiff_mul hc (contMDiff_mul (hs.comp contMDiff_fst) (ht.comp contMDiff_snd)))

end Coefficient

section Jump

open scoped Classical in
/-- The function on the circle group which is `1` at the identity and `-1` elsewhere. -/
def jump (z : Circle) : ℂ := if z = 1 then 1 else -1

/-- The coboundary of `jump`: a cocycle on the circle group with values `±1`. -/
def jumpCocycle (x y : Circle) : ℂ := jump x * jump y * jump (x * y)

/-- The square of `jump z` is `1`. -/
theorem jump_mul_self (z : Circle) : jump z * jump z = 1 := by
  unfold jump
  split_ifs <;> norm_num

/-- The value `jump z` has norm `1`. -/
theorem norm_jump (z : Circle) : ‖jump z‖ = 1 := by
  unfold jump
  split_ifs <;> simp

/-- The value `jumpCocycle x y` has norm `1`. -/
theorem norm_jumpCocycle (x y : Circle) : ‖jumpCocycle x y‖ = 1 := by
  rw [jumpCocycle, norm_mul, norm_mul, norm_jump, norm_jump, norm_jump, one_mul, one_mul]

/-- The value `jumpCocycle x y` is not `0`. -/
theorem jumpCocycle_ne_zero (x y : Circle) : jumpCocycle x y ≠ 0 := fun h => by
  have := norm_jumpCocycle x y
  rw [h, norm_zero] at this
  exact zero_ne_one this

/-- The cocycle identity of the coboundary of `jump`. -/
theorem jumpCocycle_assoc (x y z : Circle) :
    jumpCocycle x y * jumpCocycle (x * y) z = jumpCocycle y z * jumpCocycle x (y * z) := by
  unfold jumpCocycle
  rw [mul_assoc x y z]
  linear_combination (jump x * jump y * jump z * jump (x * (y * z))) *
    (jump_mul_self (x * y) - jump_mul_self (y * z))

/-- The coboundary of `jump` is not continuous: it is `1` at `(1, -1)` and `-1` at the points
`(x, -1)` with `x` neither `1` nor `-1`. -/
theorem not_continuous_jumpCocycle :
    ¬ Continuous fun p : Circle × Circle => jumpCocycle p.1 p.2 := by
  intro hc
  have hg : Continuous fun x : Circle => jumpCocycle x (-1) :=
    hc.comp (continuous_id.prodMk continuous_const)
  have hx : Filter.Tendsto (fun n : ℕ => Circle.exp (1 / ((n : ℝ) + 1))) Filter.atTop (nhds 1) := by
    have h := (Circle.exp.continuous.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    rwa [Circle.exp_zero] at h
  have him : ∀ n : ℕ, ((Circle.exp (1 / ((n : ℝ) + 1)) : Circle) : ℂ).im ≠ 0 := by
    intro n
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hle : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    exact (Real.sin_pos_of_pos_of_lt_pi hpos (by linarith [Real.two_le_pi])).ne'
  have hval : ∀ n : ℕ, jumpCocycle (Circle.exp (1 / ((n : ℝ) + 1))) (-1) = -1 := by
    intro n
    have h1 : Circle.exp (1 / ((n : ℝ) + 1)) ≠ 1 := fun h => him n (by rw [h]; simp)
    have h2 : Circle.exp (1 / ((n : ℝ) + 1)) * -1 ≠ 1 := fun h => him n (by
      have h' : Circle.exp (1 / ((n : ℝ) + 1)) = -1 := by
        rw [mul_neg_one, neg_eq_iff_eq_neg] at h
        exact h
      rw [h']
      simp)
    have h3 : (-1 : Circle) ≠ 1 := fun h => by
      have := congrArg (fun z : Circle => (z : ℂ)) h
      norm_num at this
    rw [jumpCocycle, jump, jump, jump, if_neg h1, if_neg h3, if_neg h2]
    norm_num
  have hlim := (hg.tendsto 1).comp hx
  have hconst : Filter.Tendsto ((fun x : Circle => jumpCocycle x (-1)) ∘
      fun n : ℕ => Circle.exp (1 / ((n : ℝ) + 1))) Filter.atTop (nhds (-1)) := by
    have : ((fun x : Circle => jumpCocycle x (-1)) ∘
        fun n : ℕ => Circle.exp (1 / ((n : ℝ) + 1))) = fun _ => -1 := funext hval
    rw [this]
    exact tendsto_const_nhds
  have heq := tendsto_nhds_unique hconst hlim
  have h3 : (-1 : Circle) ≠ 1 := fun h => by
    have := congrArg (fun z : Circle => (z : ℂ)) h
    norm_num at this
  rw [jumpCocycle, one_mul, jump, jump, if_pos rfl, if_neg h3] at heq
  norm_num at heq

/-- The function `jump` is not continuous. -/
theorem not_continuous_jump : ¬ Continuous jump := fun h =>
  not_continuous_jumpCocycle
    (((h.comp continuous_fst).mul (h.comp continuous_snd)).mul (h.comp continuous_mul))

end Jump

end SmoothCocycle
