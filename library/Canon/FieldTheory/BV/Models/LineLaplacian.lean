/-
Minus the second derivative on the line.
-/
import Canon.FieldTheory.BV.Fields
import Canon.FieldTheory.BV.Models.TrivialBundle
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Minus the second derivative on the line

The line `ℝ¹` with its coordinate, and minus the second derivative of scalar functions as an
operator of order two that is symmetric for Lebesgue measure.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory

noncomputable section

namespace BVTheory.Models

/-- The line. -/
abbrev Line : Type := Space 1

/-- The coordinate of the line. -/
def coord (x : Line) : ℝ := x 0

/-- The point with a given coordinate. -/
def linePoint (a : ℝ) : Line := EuclideanSpace.single 0 a

theorem coord_linePoint (a : ℝ) : coord (linePoint a) = a := by simp [coord, linePoint]

theorem linePoint_coord (x : Line) : linePoint (coord x) = x := by
  ext i
  fin_cases i
  simp [coord, linePoint]

theorem contDiff_coord : ContDiff ℝ ∞ coord :=
  contDiff_euclidean.mp contDiff_id 0

theorem contDiff_linePoint : ContDiff ℝ ∞ linePoint :=
  contDiff_euclidean.mpr fun i => by
    fin_cases i
    simp only [linePoint]
    simpa using contDiff_fun_id

theorem measurePreserving_linePoint : MeasurePreserving linePoint volume volume := by
  have h := (PiLp.volume_preserving_toLp (Fin 1)).comp
    ((volume_preserving_funUnique (Fin 1) ℝ).symm _)
  rwa [show linePoint = WithLp.toLp 2 ∘ ⇑(MeasurableEquiv.funUnique (Fin 1) ℝ).symm from
    funext fun a => PiLp.ext fun i => by fin_cases i; simp [linePoint, MeasurableEquiv.funUnique]]

/-- An integral over the line in the coordinate. -/
theorem integral_line (g : Line → ℝ) : ∫ x, g x = ∫ a, g (linePoint a) := by
  have hemb : MeasurableEmbedding linePoint := by
    rw [show linePoint = ⇑((MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans
      (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))) from
      funext fun a => PiLp.ext fun i => by fin_cases i; simp [linePoint, MeasurableEquiv.funUnique]]
    exact MeasurableEquiv.measurableEmbedding _
  exact (measurePreserving_linePoint.integral_comp hemb g).symm

/-- Minus the second derivative. -/
def negSecond (g : Line → ℝ) : Line → ℝ :=
  fun x => -deriv (deriv fun a => g (linePoint a)) (coord x)

theorem contDiff_restrict {g : Line → ℝ} (hg : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ g) :
    ContDiff ℝ ∞ fun a => g (linePoint a) :=
  (contMDiff_iff_contDiff.mp hg).comp contDiff_linePoint

theorem contDiff_deriv' {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (deriv g) :=
  (contDiff_infty_iff_deriv.1 hg).2

theorem deriv2_mul {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (a : ℝ) :
    deriv (deriv fun t => f t * g t) a =
      deriv (deriv f) a * g a + 2 * (deriv f a * deriv g a) + f a * deriv (deriv g) a := by
  have h1 : deriv (fun t => f t * g t) = fun t => deriv f t * g t + f t * deriv g t :=
    funext fun t => deriv_fun_mul (hf.differentiable (by simp) t) (hg.differentiable (by simp) t)
  have hf' := (contDiff_deriv' hf).differentiable (by simp) a
  have hg' := (contDiff_deriv' hg).differentiable (by simp) a
  have hfa := hf.differentiable (by simp) a
  have hga := hg.differentiable (by simp) a
  rw [h1, deriv_fun_add (hf'.fun_mul hga) (hfa.fun_mul hg'), deriv_fun_mul hf' hga,
    deriv_fun_mul hfa hg']
  ring

theorem contMDiff_negSecond {g : Line → ℝ} (hg : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ g) :
    ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (negSecond g) :=
  contMDiff_iff_contDiff.mpr
    ((contDiff_deriv' (contDiff_deriv' (contDiff_restrict hg))).comp contDiff_coord).neg

theorem negSecond_add {g h : Line → ℝ} (hg : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ g)
    (hh : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ h) : negSecond (g + h) = negSecond g + negSecond h := by
  funext x
  have hg' := contDiff_restrict hg
  have hh' := contDiff_restrict hh
  have h1 : deriv (fun a => (g + h) (linePoint a)) =
      fun a => deriv (fun a => g (linePoint a)) a + deriv (fun a => h (linePoint a)) a :=
    funext fun a => deriv_fun_add (hg'.differentiable (by simp) a) (hh'.differentiable (by simp) a)
  simp only [negSecond, Pi.add_apply] at *
  rw [h1, deriv_fun_add ((contDiff_deriv' hg').differentiable (by simp) _)
    ((contDiff_deriv' hh').differentiable (by simp) _), neg_add]

theorem negSecond_smul (c : ℝ) (g : Line → ℝ) : negSecond (c • g) = c • negSecond g := by
  funext x
  simp [negSecond, deriv_const_mul_field]

/-- The commutators with two functions are multiplication by minus twice the product of their
derivatives. -/
theorem iteratedCommutator_negSecond {f h g : Line → ℝ} (hf : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ f)
    (hh : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ h) (hg : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ g) (x : Line) :
    iteratedCommutator [f, h] negSecond g x =
      -2 * (deriv (fun a => f (linePoint a)) (coord x) *
        deriv (fun a => h (linePoint a)) (coord x)) * g x := by
  have F := contDiff_restrict hf
  have H := contDiff_restrict hh
  have G := contDiff_restrict hg
  simp only [iteratedCommutator, List.foldr_cons, List.foldr_nil, commutator, negSecond,
    Pi.sub_apply, smul_eq_mul, Pi.mul_apply]
  rw [deriv2_mul H (F.mul G), deriv2_mul F G, deriv2_mul H G,
    deriv_fun_mul (F.differentiable (by simp) _) (G.differentiable (by simp) _)]
  simp only [linePoint_coord]
  ring

/-- Minus the second derivative has order two. -/
theorem isDiffOpOfOrder_negSecond : IsDiffOpOfOrder (𝓡 1) 2 negSecond where
  contMDiff_apply _ hu := contMDiff_negSecond hu
  map_add _ _ hu hv := negSecond_add hu hv
  map_smul c u _ := negSecond_smul c u
  iteratedCommutator_eq_zero fs hl hfs u hu := by
    obtain ⟨f, g, h, rfl⟩ := List.length_eq_three.mp hl
    have hf : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ f := hfs f (by simp)
    have hg : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ g := hfs g (by simp)
    have hh : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ h := hfs h (by simp)
    funext x
    change commutator f (iteratedCommutator [g, h] negSecond) u x = 0
    simp only [commutator, Pi.sub_apply, smul_eq_mul, Pi.mul_apply]
    rw [iteratedCommutator_negSecond hg hh (show ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (f * u) from hf.mul hu),
      iteratedCommutator_negSecond hg hh hu]
    simp only [Pi.mul_apply]
    ring

/-- A function that vanishes outside a compact set has a compactly supported restriction. -/
theorem hasCompactSupport_restrict {g : Line → ℝ} (hg : HasCompactSupport g) :
    HasCompactSupport fun a => g (linePoint a) :=
  HasCompactSupport.intro (hg.image (contDiff_coord.continuous)) fun a ha => by
    refine image_eq_zero_of_notMem_tsupport fun h => ha ⟨linePoint a, h, coord_linePoint a⟩

/-- Minus the second derivative is symmetric. -/
theorem integral_negSecond_mul {u v : Line → ℝ} (hu : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ u)
    (huc : HasCompactSupport u) (hv : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ v) :
    ∫ x, negSecond u x * v x = ∫ x, u x * negSecond v x := by
  rw [integral_line, integral_line]
  simp only [negSecond, coord_linePoint]
  set f := fun a => u (linePoint a) with hf
  set g := fun a => v (linePoint a) with hg
  have F : ContDiff ℝ ∞ f := contDiff_restrict hu
  have G : ContDiff ℝ ∞ g := contDiff_restrict hv
  have Fc : HasCompactSupport f := hasCompactSupport_restrict huc
  have i1 : Integrable fun a => -deriv (deriv f) a * g a :=
    (((contDiff_deriv' (contDiff_deriv' F)).continuous.neg).mul G.continuous)
      |>.integrable_of_hasCompactSupport Fc.deriv.deriv.neg.mul_right
  have i2 : Integrable fun a => f a * -deriv (deriv g) a :=
    (F.continuous.mul (contDiff_deriv' (contDiff_deriv' G)).continuous.neg)
      |>.integrable_of_hasCompactSupport Fc.mul_right
  rw [← sub_eq_zero, ← integral_sub i1 i2]
  set W : ℝ → ℝ := fun a => f a * deriv g a - deriv f a * g a with hW
  have hWd : ∀ a, HasDerivAt W (-deriv (deriv f) a * g a - f a * -deriv (deriv g) a) a := fun a => by
    have := (((F.differentiable (by simp) a).hasDerivAt.mul
      ((contDiff_deriv' G).differentiable (by simp) a).hasDerivAt).sub
      (((contDiff_deriv' F).differentiable (by simp) a).hasDerivAt.mul
        (G.differentiable (by simp) a).hasDerivAt))
    exact this.congr_deriv (by ring)
  have hWc : HasCompactSupport W := Fc.mul_right.sub Fc.deriv.mul_right
  refine integral_eq_zero_of_hasDerivAt_of_integrable hWd (i1.sub i2) ?_
  exact (continuous_iff_continuousAt.2 fun a => (hWd a).continuousAt).integrable_of_hasCompactSupport hWc

end BVTheory.Models
