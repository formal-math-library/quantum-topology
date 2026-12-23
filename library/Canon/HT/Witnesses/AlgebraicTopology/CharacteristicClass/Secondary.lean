import Canon.AlgebraicTopology.CharacteristicClass.Secondary
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section

open Set Manifold
open scoped Manifold ContDiff

namespace HT.Witnesses.AlgebraicTopology.CharacteristicClass.Secondary

section Foliation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- On the model space, a form is its own expression in the chart. -/
theorem formInChartFin_self {k : ℕ} (σ : E → E [⋀^Fin k]→L[ℝ] ℝ) (x : E) :
    LieGroup.formInChartFin 𝓘(ℝ, E) σ x = σ := by
  funext y
  simp only [LieGroup.formInChartFin, mfld_simps, mfderivWithin_univ, chartAt_self_eq,
    OpenPartialHomeomorph.refl_symm]
  ext v
  rfl

/-- On the model space, `d` of a form is Mathlib's `extDeriv`. -/
theorem extDerivForm_self {k : ℕ} (σ : E → E [⋀^Fin k]→L[ℝ] ℝ) (x : E) :
    LieGroup.extDerivForm 𝓘(ℝ, E) σ x = extDeriv σ x := by
  simp only [LieGroup.extDerivForm, formInChartFin_self, modelWithCornersSelf_coe, range_id,
    extDerivWithin_univ, extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq]

end Foliation

/-- The coordinate `1`-form `dx` on `ℝ²`. -/
def dx : (ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × ℝ) ℝ (0 : Fin 1)
    (ContinuousLinearMap.fst ℝ ℝ ℝ)

/-- The coordinate `1`-form `dy` on `ℝ²`. -/
def dy : (ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × ℝ) ℝ (0 : Fin 1)
    (ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- The defining form `θ = eʸ dx` of the foliation of `ℝ²` by the vertical lines `x = c`. -/
def theta : ℝ × ℝ → (ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ := fun p => Real.exp p.2 • dx

/-- The form `η = -dy`, with `dθ = eʸ dy ∧ dx = θ ∧ η`. -/
def eta : ℝ × ℝ → (ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ := fun _ => -dy

theorem theta_mem : theta ∈ DeRham.smoothForms 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) 1 := by
  intro x
  rw [formInChartFin_self]
  exact ((Real.contDiff_exp.comp contDiff_snd).smul contDiff_const).contDiffOn

theorem eta_mem : eta ∈ DeRham.smoothForms 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) 1 := by
  intro x
  rw [formInChartFin_self]
  exact contDiffOn_const

theorem hasFDerivAt_theta (x : ℝ × ℝ) :
    HasFDerivAt theta ((Real.exp x.2 • ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight dx) x :=
  ((Real.hasDerivAt_exp x.2).comp_hasFDerivAt x (hasFDerivAt_snd)).smul_const dx

/-- Model of `CodimOneFoliation`: the foliation of `ℝ²` by the vertical lines `x = c` (the
product foliation, leaves the fibres of the coordinate `x`), defined by the non-closed form
`θ = eʸ dx` (`dθ = eʸ dy ∧ dx ≠ 0`), with `η = -dy`, so that `dθ = θ ∧ η`.
Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Hurder–Langevin, Dynamics and the Godbillon-Vey class of C^1 foliations, arXiv:1403.0494,
§3.1.
Catalogue: ht-def-secondary-characteristic-classes-from-differential-forms. -/
def verticalFoliation : DeRham.CodimOneFoliation 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) where
  form := ⟨theta, theta_mem⟩
  form_ne_zero x h := by
    have := congrArg (fun f => f ![((1 : ℝ), (0 : ℝ))]) h
    simp [theta, dx] at this
  connForm := ⟨eta, eta_mem⟩
  extDeriv_form := by
    funext x
    change LieGroup.extDerivForm 𝓘(ℝ, ℝ × ℝ) theta x = _
    rw [extDerivForm_self, extDeriv, (hasFDerivAt_theta x).fderiv]
    ext v
    simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two, theta, eta,
      dx, dy, Fin.removeNth]
    ring

end HT.Witnesses.AlgebraicTopology.CharacteristicClass.Secondary
