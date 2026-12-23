import Canon.Geometry.Manifold.Euclidean.SmoothFunction
import Canon.Geometry.Manifold.Euclidean.Defs
import Canon.Lemmas.Calculus.MulAbsSelf
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Inv

namespace CoordinateSpace

open scoped ContDiff Topology

variable {n k : ℕ}

/-- The function `g` of the definition is immaterial: a function on `U` is smooth exactly when
any one function on `ℝ^n` restricting to it is `C^∞` on `U`. -/
theorem isSmoothFunction_iff_contDiffOn (U : TopologicalSpace.Opens (Fin n → ℝ))
    (f : U → Fin k → ℝ) (g : (Fin n → ℝ) → Fin k → ℝ) (hg : ∀ x : U, g x = f x) :
    IsSmoothFunction U f ↔ ContDiffOn ℝ ∞ g U := by
  refine ⟨fun ⟨g', hg', h⟩ => hg'.congr fun x hx => ?_, fun h => ⟨g, h, hg⟩⟩
  rw [hg ⟨x, hx⟩, h ⟨x, hx⟩]

/-- Smoothness agrees with the coordinatewise notion `CoordinateSpace.SmoothOn` used for
parametrizations of submanifolds of coordinate space. -/
theorem isSmoothFunction_iff_smoothOn (U : TopologicalSpace.Opens (Fin n → ℝ))
    (f : U → Fin k → ℝ) (g : (Fin n → ℝ) → Fin k → ℝ) (hg : ∀ x : U, g x = f x) :
    IsSmoothFunction U f ↔ SmoothOn g U := by
  rw [isSmoothFunction_iff_contDiffOn U f g hg, SmoothOn, contDiffOn_pi]

/-- Smoothness is the existence and continuity of the derivatives of every order: `f` is smooth
on `U` exactly when, for a function `g` restricting to it, the iterated derivative of `g` of
each order `r` is differentiable at every point of `U` and continuous on `U`. -/
theorem isSmoothFunction_iff_iteratedFDeriv (U : TopologicalSpace.Opens (Fin n → ℝ))
    (f : U → Fin k → ℝ) (g : (Fin n → ℝ) → Fin k → ℝ) (hg : ∀ x : U, g x = f x) :
    IsSmoothFunction U f ↔ ∀ r : ℕ, ContinuousOn (iteratedFDeriv ℝ r g) U ∧
      ∀ x ∈ U, DifferentiableAt ℝ (iteratedFDeriv ℝ r g) x := by
  have hU : IsOpen (U : Set (Fin n → ℝ)) := U.isOpen
  rw [isSmoothFunction_iff_contDiffOn U f g hg,
    contDiffOn_iff_continuousOn_differentiableOn hU.uniqueDiffOn]
  have e : ∀ r : ℕ, Set.EqOn (iteratedFDerivWithin ℝ r g U) (iteratedFDeriv ℝ r g) U :=
    fun r => iteratedFDerivWithin_of_isOpen r hU
  constructor
  · rintro ⟨h1, h2⟩ r
    refine ⟨(h1 r (mod_cast le_top)).congr (e r).symm, fun x hx => ?_⟩
    exact (((h2 r (mod_cast ENat.natCast_lt_top r)).congr (e r).symm) x hx).differentiableAt
      (hU.mem_nhds hx)
  · intro h
    exact ⟨fun r _ => (h r).1.congr (e r),
      fun r _ => DifferentiableOn.congr (fun x hx => ((h r).2 x hx).differentiableWithinAt) (e r)⟩

/-- A smooth function is continuous. -/
theorem IsSmoothFunction.continuous {U : TopologicalSpace.Opens (Fin n → ℝ)}
    {f : U → Fin k → ℝ} (hf : IsSmoothFunction U f) : Continuous f := by
  obtain ⟨g, hg, h⟩ := hf
  have h1 : Continuous fun x : U => g x := hg.continuousOn.domRestrict
  exact h1.congr h

/-- The first partial derivatives of a smooth function exist at every point of `U`, and each
is again a smooth function on `U`; so, by induction, the partial derivatives of all orders
exist and are continuous on `U`. Here `f' x` is the partial derivative at `x` in the `i`-th
coordinate direction of any function `g` on `ℝ^n` that restricts to `f`. -/
theorem IsSmoothFunction.exists_partialDeriv {U : TopologicalSpace.Opens (Fin n → ℝ)}
    {f : U → Fin k → ℝ} (hf : IsSmoothFunction U f) (i : Fin n) :
    ∃ f' : U → Fin k → ℝ, IsSmoothFunction U f' ∧
      ∀ g : (Fin n → ℝ) → Fin k → ℝ, (∀ x : U, g x = f x) →
        ∀ x : U, HasLineDerivAt ℝ g (f' x) x (Pi.single i 1) := by
  have hU : IsOpen (U : Set (Fin n → ℝ)) := U.isOpen
  obtain ⟨g₀, hg₀, h₀⟩ := hf
  have hd := (contDiffOn_infty_iff_fderiv_of_isOpen hU).1 hg₀
  refine ⟨fun x => fderiv ℝ g₀ x (Pi.single i 1), ⟨fun x => fderiv ℝ g₀ x (Pi.single i 1),
    hd.2.clm_apply contDiffOn_const, fun _ => rfl⟩, fun g hg x => ?_⟩
  have hx : (U : Set (Fin n → ℝ)) ∈ 𝓝 (x : Fin n → ℝ) := hU.mem_nhds x.2
  have h1 : HasFDerivAt g₀ (fderiv ℝ g₀ x) x := ((hd.1 x x.2).differentiableAt hx).hasFDerivAt
  have h2 : g₀ =ᶠ[𝓝 (x : Fin n → ℝ)] g := by
    filter_upwards [hx] with y hy
    rw [hg ⟨y, hy⟩, h₀ ⟨y, hy⟩]
  exact (h1.congr_of_eventuallyEq h2.symm).hasLineDerivAt _

/-- Sums of smooth functions are smooth. -/
theorem IsSmoothFunction.add {U : TopologicalSpace.Opens (Fin n → ℝ)} {f₁ f₂ : U → Fin k → ℝ}
    (h₁ : IsSmoothFunction U f₁) (h₂ : IsSmoothFunction U f₂) : IsSmoothFunction U (f₁ + f₂) := by
  obtain ⟨g₁, hg₁, e₁⟩ := h₁
  obtain ⟨g₂, hg₂, e₂⟩ := h₂
  exact ⟨g₁ + g₂, hg₁.add hg₂, fun x => by simp [e₁ x, e₂ x]⟩

/-- A smooth function stays smooth on a smaller open set. -/
theorem IsSmoothFunction.mono {U V : TopologicalSpace.Opens (Fin n → ℝ)} {f : U → Fin k → ℝ}
    (hf : IsSmoothFunction U f) (hVU : V ≤ U) :
    IsSmoothFunction V fun x => f ⟨x, hVU x.2⟩ := by
  obtain ⟨g, hg, e⟩ := hf
  exact ⟨g, hg.mono hVU, fun x => e ⟨x, hVU x.2⟩⟩

/-- The open subset `ℝ ∖ {0}` of the line `ℝ^1`. -/
def puncturedLine : TopologicalSpace.Opens (Fin 1 → ℝ) :=
  ⟨{x | x 0 ≠ 0}, isOpen_ne_fun (continuous_apply 0) continuous_const⟩

/-- Inversion `x ↦ 1 / x` is a smooth function on the punctured line; it is the restriction of
no continuous function on the whole line. -/
theorem isSmoothFunction_inv :
    IsSmoothFunction puncturedLine fun x (_ : Fin 1) => (x.1 0)⁻¹ :=
  ⟨fun x _ => (x 0)⁻¹,
    contDiffOn_pi.2 fun _ => (contDiff_apply ℝ ℝ (0 : Fin 1)).contDiffOn.inv fun _ hx => hx,
    fun _ => rfl⟩

/-- The polynomial map `(x, y) ↦ (x² - y², 2xy)` of the plane is smooth. -/
theorem isSmoothFunction_sq_sub_sq :
    IsSmoothFunction (⊤ : TopologicalSpace.Opens (Fin 2 → ℝ))
      fun x => ![x.1 0 ^ 2 - x.1 1 ^ 2, 2 * x.1 0 * x.1 1] := by
  refine ⟨fun x => ![x 0 ^ 2 - x 1 ^ 2, 2 * x 0 * x 1], ContDiff.contDiffOn ?_, fun _ => rfl⟩
  refine contDiff_pi.2 fun i => ?_
  have h0 : ContDiff ℝ ∞ fun x : Fin 2 → ℝ => x 0 := contDiff_apply ℝ ℝ 0
  have h1 : ContDiff ℝ ∞ fun x : Fin 2 → ℝ => x 1 := contDiff_apply ℝ ℝ 1
  fin_cases i
  · exact (h0.pow 2).sub (h1.pow 2)
  · exact (contDiff_const.mul h0).mul h1

/-- The absolute value `x ↦ |x|` is not a smooth function on the line: it has no derivative
at the origin. -/
theorem not_isSmoothFunction_abs :
    ¬ IsSmoothFunction (⊤ : TopologicalSpace.Opens (Fin 1 → ℝ)) fun x (_ : Fin 1) => |x.1 0| := by
  rintro ⟨g, hg, h⟩
  have h0 : ContDiff ℝ ∞ g := contDiffOn_univ.1 (by simpa using hg)
  have h1 : ContDiff ℝ ∞ fun t : ℝ => g (fun _ => t) 0 :=
    (contDiff_apply ℝ ℝ (0 : Fin 1)).comp (h0.comp (contDiff_pi.2 fun _ => contDiff_id))
  have h2 : (fun t : ℝ => g (fun _ => t) 0) = fun t => |t| :=
    funext fun t => congrFun (h ⟨fun _ => t, trivial⟩) 0
  rw [h2] at h1
  exact not_differentiableAt_abs_zero ((h1.differentiable (by simp)).differentiableAt)

/-- Derivatives of every order are required: `x ↦ x |x|` is continuously differentiable, but
it is not a smooth function on the line, since its derivative `2 |x|` has no derivative at the
origin. -/
theorem not_isSmoothFunction_mul_abs :
    ¬ IsSmoothFunction (⊤ : TopologicalSpace.Opens (Fin 1 → ℝ))
      fun x (_ : Fin 1) => x.1 0 * |x.1 0| := by
  rintro ⟨g, hg, h⟩
  have h0 : ContDiff ℝ ∞ g := contDiffOn_univ.1 (by simpa using hg)
  have h1 : ContDiff ℝ ∞ fun t : ℝ => g (fun _ => t) 0 :=
    (contDiff_apply ℝ ℝ (0 : Fin 1)).comp (h0.comp (contDiff_pi.2 fun _ => contDiff_id))
  have h2 : (fun t : ℝ => g (fun _ => t) 0) = fun t => t * |t| :=
    funext fun t => congrFun (h ⟨fun _ => t, trivial⟩) 0
  rw [h2] at h1
  exact not_contDiff_two_mul_abs_self (by exact_mod_cast contDiff_infty.1 h1 2)

/-- On the open half-line `x > 0` the absolute value is smooth: smoothness depends on the
open set. -/
theorem isSmoothFunction_abs_of_pos :
    IsSmoothFunction (⟨{x : Fin 1 → ℝ | 0 < x 0},
        isOpen_lt continuous_const (continuous_apply 0)⟩ : TopologicalSpace.Opens (Fin 1 → ℝ))
      fun x (_ : Fin 1) => |x.1 0| :=
  ⟨fun x _ => x 0, (contDiff_pi.2 fun _ => contDiff_apply ℝ ℝ (0 : Fin 1)).contDiffOn,
    fun x => funext fun _ => (abs_of_pos x.2).symm⟩

end CoordinateSpace
