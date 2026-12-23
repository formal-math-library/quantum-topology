/-
Connections which agree at the points of the boundary and not near them.
-/
import Canon.Lemmas.Manifold.DerivativeAlongField
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Lemmas.Manifold.VectorFieldThrough
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic

/-!
# Connections which agree at the boundary alone

A connection on the tangent bundle of a manifold with boundary is changed near the boundary and not
at its points: the change is `f` times the derivative of a function, where `f` vanishes on the
boundary alone.

## Main results

* `ComparisonTheorems.FramingNumber.exists_connection_eq_on_boundary`: there is a smooth connection which
  agrees with the given one at the points of the boundary and not on a neighbourhood of it.
-/

open Filter Manifold Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComparisonTheorems.FramingNumber

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The connection `g⁻¹ ∇ g`, for a smooth function `g` without zeros. -/
def conjugateConnection (cov : CovariantDerivative I E (fun x : M => TangentSpace I x)) {g : M → ℝ}
    (hg : CMDiff ∞ g) (hg0 : ∀ x, g x ≠ 0) :
    CovariantDerivative I E (fun x : M => TangentSpace I x) where
  toFun σ x := (g x)⁻¹ • cov (g • σ) x
  isCovariantDerivativeOnUniv := by
    have hgd : ∀ x, MDiffAt g x := fun x => (hg x).mdifferentiableAt (by simp)
    refine ⟨fun {σ σ' x} hσ hσ' _ => ?_, fun {σ f x} hσ hf _ => ?_⟩
    · rw [smul_add, cov.isCovariantDerivativeOn.add ((hgd x).smul_section hσ)
        ((hgd x).smul_section hσ'), smul_add]
    · rw [smul_comm g f σ, cov.isCovariantDerivativeOn.leibniz ((hgd x).smul_section hσ) hf,
        smul_add, smul_comm]
      refine congrArg _ ?_
      ext v
      simp [smul_smul, mul_comm, hg0 x]

/-- The connection `g⁻¹ ∇ g` is smooth if `∇` is. -/
theorem contMDiff_conjugateConnection
    {cov : CovariantDerivative I E (fun x : M => TangentSpace I x)}
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞) {g : M → ℝ} (hg : CMDiff ∞ g)
    (hg0 : ∀ x, g x ≠ 0) :
    CovariantDerivative.ContMDiffCovariantDerivative (conjugateConnection cov hg hg0) ∞ := by
  refine ⟨⟨fun {σ} hσ => ?_⟩⟩
  exact ContMDiffOn.smul_section (fun x _ => ((hg x).inv₀ (hg0 x)).contMDiffWithinAt)
    (hcov.contMDiff.contMDiff (ContMDiffOn.smul_section hg.contMDiffOn hσ))

/-- Near every point of a manifold of positive dimension some smooth function has a derivative
without zeros along some smooth vector field. -/
theorem exists_contMDiff_mfderiv_ne_zero [T2Space M] [FiniteDimensional ℝ E] [Nontrivial E]
    (x₀ : M) : ∃ (G : M → ℝ) (X : (x : M) → TangentSpace I x), CMDiff ∞ G ∧ CMDiff ∞ (T% X) ∧
      ∀ᶠ x in 𝓝 x₀, (d% G x) (X x) ≠ 0 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  obtain ⟨L, hL⟩ := SeparatingDual.exists_eq_one (R := ℝ) hv
  obtain ⟨ψ⟩ : Nonempty (SmoothBumpFunction I x₀) := inferInstance
  obtain ⟨X, hX, hXv⟩ := exists_contMDiff_vectorField_apply_eq (I := I) x₀ v
  have hG : CMDiff ∞ fun y => ψ y • L (extChartAt I x₀ y) :=
    ψ.contMDiff_smul (L.contDiff.contMDiff.comp_contMDiffOn contMDiffOn_extChartAt)
  have hd : mfderiv I 𝓘(ℝ, ℝ) (fun y => ψ y • L (extChartAt I x₀ y)) x₀ = L := by
    have h : (fun y => ψ y • L (extChartAt I x₀ y)) =ᶠ[𝓝 x₀] L ∘ extChartAt I x₀ := by
      filter_upwards [ψ.eventuallyEq_one] with y hy
      simp [hy]
    rw [h.mfderiv_eq, (L.hasMFDerivAt.comp x₀
      (mdifferentiableAt_extChartAt (mem_chart_source H x₀)).hasMFDerivAt).mfderiv,
      mfderiv_extChartAt_self]
    rfl
  refine ⟨_, X, hG, hX, (contMDiffAt_mfderiv_apply hG.contMDiffAt
    hX.contMDiffAt).continuousAt.eventually_ne ?_⟩
  rw [hd, hXv]
  exact hL.trans_ne one_ne_zero

/-- **A connection which agrees with a given one at the points of the boundary**, and not on a
neighbourhood of the boundary. -/
theorem exists_connection_eq_on_boundary [T2Space M] [SigmaCompactSpace M] [FiniteDimensional ℝ E]
    [Nontrivial E] (hM : (I.boundary M).Nonempty)
    {cov : CovariantDerivative I E (fun x : M => TangentSpace I x)}
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞) :
    ∃ cov' : CovariantDerivative I E (fun x : M => TangentSpace I x),
      CovariantDerivative.ContMDiffCovariantDerivative cov' ∞ ∧
      (∀ σ, ∀ x ∈ I.boundary M, cov' σ x = cov σ x) ∧
      ¬ ∀ᶠ x in 𝓝ˢ (I.boundary M), ∀ σ : (x : M) → TangentSpace I x, MDiffAt (T% σ) x →
        cov' σ x = cov σ x := by
  obtain ⟨x₀, hx₀⟩ := hM
  obtain ⟨G, X, hG, hX, hGX⟩ := exists_contMDiff_mfderiv_ne_zero (I := I) x₀
  obtain ⟨f, hf, -, hf0, -⟩ := exists_contMDiff_zero_iff_one_iff_of_isClosed (n := ⊤) I
    (I.isClosed_boundary (M := M) (n := ∞) (by simp)) isClosed_empty (disjoint_empty _)
  have hg : CMDiff ∞ fun x => Real.exp (G x) := Real.contDiff_exp.contMDiff.comp hG
  refine ⟨_, CovariantDerivative.ContMDiffCovariantDerivative.affineCombination _ cov hf
    (contMDiff_conjugateConnection hcov hg fun x => (Real.exp_pos _).ne') hcov,
    fun σ x hx => ?_, fun h => ?_⟩
  · simp [(hf0 x).1 hx]
  · obtain ⟨x, ⟨h, hne⟩, hx⟩ := mem_closure_iff_nhds.1 (I.dense_interior (M := M) x₀) _
      ((h.filter_mono (nhds_le_nhdsSet hx₀)).and hGX)
    have hXx : X x ≠ 0 := fun h0 => hne (by rw [h0, map_zero])
    have hfx : f x ≠ 0 := fun h0 => by
      have := (hf0 x).2 h0
      rw [← I.compl_interior] at this
      exact this hx
    have hXd : MDiffAt (T% X) x := (hX x).mdifferentiableAt (by simp)
    have h1 := cov.isCovariantDerivativeOn.leibniz hXd ((hg x).mdifferentiableAt (by simp))
      (mem_univ x)
    have h2 : (d% (fun y => Real.exp (G y)) x) (X x) = (d% G x) (X x) * Real.exp (G x) :=
      DFunLike.congr_fun ((Real.hasDerivAt_exp (G x)).hasFDerivAt.hasMFDerivAt.comp x
        ((hG x).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv (X x)
    have h3 : (f x * (d% G x) (X x)) • X x = 0 := by
      refine Eq.trans ?_ (sub_eq_zero.2 (DFunLike.congr_fun (h X hXd) (X x)))
      simp [conjugateConnection, h1, h2, smul_smul]
      field_simp
      module
    exact smul_ne_zero (mul_ne_zero hfx hne) hXx h3

end ComparisonTheorems.FramingNumber
