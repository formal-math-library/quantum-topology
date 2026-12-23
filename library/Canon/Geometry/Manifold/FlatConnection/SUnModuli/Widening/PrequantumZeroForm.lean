import Canon.Geometry.Manifold.FlatConnection.SUnModuli
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus

open Bundle VectorField Complex Manifold
open scoped Manifold ContDiff InnerProductSpace

noncomputable section

namespace FlatConnection.SUnModuli.Widening.PrequantumZeroForm

lemma mvfderiv_eq_fderiv (g : ℂ → ℝ) (x : ℂ) : mvfderiv 𝓘(ℝ, ℂ) g x = fderiv ℝ g x := by
  unfold mvfderiv
  rw [mfderiv_eq_fderiv]
  rfl

lemma lieBracketWithin_univ_apply (X Y : ℂ → ℂ) (x : ℂ) :
    lieBracketWithin ℝ X Y .univ x = fderiv ℝ Y x (X x) - fderiv ℝ X x (Y x) := by
  simp only [lieBracketWithin_univ, lieBracket_eq]

lemma mlieBracket_apply (X Y : Π z : ℂ, TangentSpace 𝓘(ℝ, ℂ) z) (x : ℂ) :
    mlieBracket 𝓘(ℝ, ℂ) X Y x = fderiv ℝ Y x (X x) - fderiv ℝ X x (Y x) := by
  simp only [← mlieBracketWithin_univ, mlieBracketWithin_eq_lieBracketWithin]
  exact lieBracketWithin_univ_apply X Y x

/-- Sections of the trivial line bundle `ℂ × ℂ → ℂ`: `T% σ` is differentiable at `x` iff `σ` is. -/
lemma mdifferentiableAt_trivial_iff {σ : Π z : ℂ, Trivial ℂ ℂ z} {x : ℂ} :
    MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (fun z => TotalSpace.mk' ℂ z (σ z)) x ↔
      DifferentiableAt ℝ (σ : ℂ → ℂ) x := by
  rw [mdifferentiableAt_section]
  simp [mdifferentiableAt_iff_differentiableAt]

/-- Sections of the trivial line bundle `ℂ × ℂ → ℂ`: `T% σ` is `C^n` iff `σ` is. -/
lemma contMDiff_trivial_iff {n : WithTop ℕ∞} {σ : Π z : ℂ, Trivial ℂ ℂ z} :
    ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) n (fun z => TotalSpace.mk' ℂ z (σ z)) ↔
      ContDiff ℝ n (σ : ℂ → ℂ) := by
  refine ⟨fun h => contDiff_iff_contDiffAt.mpr fun x => ?_, fun h x => ?_⟩
  · simpa [contMDiffAt_iff_contDiffAt] using (contMDiffAt_section x).mp (h x)
  · exact (contMDiffAt_section x).mpr (by simpa [contMDiffAt_iff_contDiffAt] using h.contDiffAt)

/-- The flat connection `∇ = d` on the trivial line bundle `ℂ × ℂ → ℂ`, `∇_v σ = Dσ(v)`. -/
def flatCov : CovariantDerivative 𝓘(ℝ, ℂ) ℂ (Trivial ℂ ℂ) where
  toFun σ x := fderiv ℝ (σ : ℂ → ℂ) x
  isCovariantDerivativeOnUniv :=
    { add := fun hσ hσ' _ => fderiv_add (mdifferentiableAt_trivial_iff.mp hσ)
        (mdifferentiableAt_trivial_iff.mp hσ')
      leibniz := fun {σ g x} hσ hg _ => by
        rw [mvfderiv_eq_fderiv]
        exact fderiv_smul (mdifferentiableAt_iff_differentiableAt.mp hg)
          (mdifferentiableAt_trivial_iff.mp hσ) }

/-- `∇ = d` is smooth: it maps smooth sections to smooth `1`-forms. -/
theorem flatCov_contMDiff : CovariantDerivative.ContMDiffCovariantDerivative flatCov ∞ := by
  refine ⟨⟨fun {σ} hσ => ?_⟩⟩
  rw [contMDiffOn_univ] at hσ ⊢
  intro x₀
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  simp [ContinuousLinearMap.inCoordinates]
  rw [contMDiff_trivial_iff] at hσ
  exact ((hσ.fderiv_right le_rfl).contMDiff.contMDiffAt).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x => ContinuousLinearMap.comp_id _)

/-- Product rule for `y ↦ Dσ(y)(Y y)`. -/
lemma fderiv_fderiv_clm_apply {σ Y : ℂ → ℂ} (hσ : ContDiff ℝ ∞ σ) (hY : ContDiff ℝ ∞ Y)
    (x v : ℂ) :
    fderiv ℝ (fun y => fderiv ℝ σ y (Y y)) x v =
      fderiv ℝ (fderiv ℝ σ) x v (Y x) + fderiv ℝ σ x (fderiv ℝ Y x v) := by
  have hσ' : DifferentiableAt ℝ (fderiv ℝ σ) x :=
    (contDiff_infty_iff_fderiv.mp hσ).2.differentiable (by simp) x
  rw [(hσ'.hasFDerivAt.clm_apply (hY.differentiable (by simp) x).hasFDerivAt).fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply]
  ring

/-- `d⟨σ, τ⟩ = ⟨dσ, τ⟩ + ⟨σ, dτ⟩` for smooth `σ`, `τ : ℂ → ℂ`. -/
lemma flat_inner {σ τ : ℂ → ℂ} (hσ : ContDiff ℝ ∞ σ) (hτ : ContDiff ℝ ∞ τ) (x v : ℂ) :
    fderiv ℝ (fun y => ⟪σ y, τ y⟫_ℂ) x v = ⟪fderiv ℝ σ x v, τ x⟫_ℂ + ⟪σ x, fderiv ℝ τ x v⟫_ℂ := by
  rw [((hσ.differentiable (by simp) x).hasFDerivAt.inner ℂ
    (hτ.differentiable (by simp) x).hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply]
  rw [add_comm]

/-- `d` is flat: `∇_X∇_Y σ − ∇_Y∇_X σ − ∇_{[X,Y]} σ = 0` (symmetry of `D²σ`). -/
lemma flat_curvature {σ X Y : ℂ → ℂ} (hσ : ContDiff ℝ ∞ σ) (hX : ContDiff ℝ ∞ X)
    (hY : ContDiff ℝ ∞ Y) (x : ℂ) :
    fderiv ℝ (fun y => fderiv ℝ σ y (Y y)) x (X x) -
      fderiv ℝ (fun y => fderiv ℝ σ y (X y)) x (Y x) -
      fderiv ℝ σ x (fderiv ℝ Y x (X x) - fderiv ℝ X x (Y x)) = 0 := by
  have hs := (hσ.contDiffAt (x := x)).isSymmSndFDerivAt
    (by simp only [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out) (X x) (Y x)
  rw [fderiv_fderiv_clm_apply hσ hY, fderiv_fderiv_clm_apply hσ hX, map_sub]
  linear_combination hs

/-- The flat prequantum connection: the trivial Hermitian line bundle `ℂ × ℂ → ℂ` with `∇ = d`,
a prequantum connection for the zero form. -/
def flatPrequantumConnection : PrequantumConnection 𝓘(ℝ, ℂ) (Trivial ℂ ℂ) 0 where
  cov := flatCov
  contMDiff_cov := flatCov_contMDiff
  finrank_eq_one _ := Module.finrank_self ℂ
  contMDiff_smul c σ hσ := by
    rw [contMDiff_trivial_iff] at hσ ⊢
    exact hσ.const_smul c
  cov_smul c σ hσ x v := by
    rw [contMDiff_trivial_iff] at hσ
    change fderiv ℝ (c • (σ : ℂ → ℂ)) x v = c • fderiv ℝ (σ : ℂ → ℂ) x v
    rw [fderiv_const_smul (hσ.differentiable (by simp) x)]
    rfl
  contMDiff_inner σ τ hσ hτ := by
    rw [contMDiff_trivial_iff] at hσ hτ
    rw [contMDiff_iff_contDiff]
    exact hσ.inner ℂ hτ
  cov_inner σ τ hσ hτ x v := by
    rw [contMDiff_trivial_iff] at hσ hτ
    rw [mfderiv_eq_fderiv]
    exact flat_inner hσ hτ x v
  curvature σ X Y hσ hX hY x := by
    rw [contMDiff_trivial_iff] at hσ
    rw [contMDiff_vectorSpace_iff_contDiff] at hX hY
    rw [mlieBracket_apply]
    simp only [Pi.zero_apply, zero_apply, ofReal_zero, mul_zero, neg_zero,
      zero_smul]
    exact flat_curvature hσ hX hY x

/-- Widening witness: the trivial line bundle over `ℂ` with `∇ = d` is a prequantum connection
for the form `Ω = 0`, while the source's standing assumption that the form is symplectic fails
at `Ω = 0` (the vector `1 ≠ 0` pairs to `0` with every vector), and the base `ℂ` is not compact.
The witness is degenerate: its form is zero.
Catalogue: qt-con-prequantum-line-bundle-on-a-symplectic-manifold. -/
theorem nonempty_prequantumConnection_zero_form :
    Nonempty (PrequantumConnection 𝓘(ℝ, ℂ) (Trivial ℂ ℂ) 0) ∧
      (∃ (x : ℂ) (v : TangentSpace 𝓘(ℝ, ℂ) x), v ≠ 0 ∧ ∀ w : TangentSpace 𝓘(ℝ, ℂ) x,
        (0 : Π z : ℂ, TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] ℝ) x v w = 0) ∧
      ¬ CompactSpace ℂ := by
  refine ⟨⟨flatPrequantumConnection⟩, ⟨0, (1 : ℂ), show (1 : ℂ) ≠ 0 from one_ne_zero,
    fun _ => rfl⟩, fun _ => ?_⟩
  exact noncompact_univ ℂ isCompact_univ

end FlatConnection.SUnModuli.Widening.PrequantumZeroForm
