/-
Unitary connections on a line bundle over the connections as covariant derivatives.
-/
import Canon.Lemmas.ChernSimons.CovariantDerivative.Frame
import Canon.Lemmas.ChernSimons.CovariantDerivative.OneForm

/-!
# Unitary connections are covariant derivatives

A relation between the maps of lines and the paths of connections is a unitary connection on a
Hermitian line bundle over the connections of a surface bundle exactly when it is the parallel
transport of a unitary covariant derivative.

## Main result

* `ChernSimons.isUnitaryConnection_iff_exists_unitaryDerivative`
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons

open SurfaceBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {P : SurfaceBundle I G} {L : P.Connection → Type} [∀ A, AddCommGroup (L A)]
  [∀ A, Module ℂ (L A)] {unit : ∀ A, Set (L A)}
  {smooth : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (γ : V → P.Connection), (∀ v, L (γ v)) → Prop}
  {R : ∀ (γ : ℝ → P.Connection) (a b : ℝ), (L (γ a) →ₗ[ℂ] L (γ b)) → Prop}

/-- **The transports of a covariant derivative are a unitary connection.** -/
theorem isUnitaryConnection_of_unitaryDerivative (hL : P.IsSmoothHermitianLineBundle L unit smooth)
    (D : UnitaryDerivative P L unit smooth)
    (hR : ∀ γ, P.IsSmoothFamily γ → ∀ a b T, R γ a b T ↔ D.IsTransport γ a b T) :
    IsUnitaryConnection P L unit smooth R := by
  obtain ⟨e, he, hes⟩ := D.exists_unit_section hL
  choose ε hε hεu using fun A => hL.exists_equiv (he A)
  obtain rfl : (fun A => (ε A).symm 1) = e := funext fun A => (ε A).symm_apply_eq.2 (hε A).symm
  obtain ⟨θ, hθ⟩ := UnitaryDerivative.exists_formIn_eq (D := D) hes
  let θ' : P.Connection → P.Variation →ₗ[ℝ] ℝ := fun A => (2 * Real.pi)⁻¹ • θ A
  have hθs : P.IsSmoothOneForm θ' := fun V _ _ _ γ d hγ hd u => by
    obtain ⟨c, hc, hcs⟩ := D.exists_form hL hγ (hes V γ hγ) fun v => he (γ v)
    have h : ∀ v, θ (γ v) (d v u) = c v u := fun v => by
      simp [← hθ V γ hγ v u _ (hd v u), UnitaryDerivative.formIn, hc]
    simpa [θ', h] using contDiff_const.mul (hcs u)
  have hp : ∀ γ, P.IsSmoothFamily γ → ∀ σ : ∀ t, L (γ t), D.IsParallel γ σ ↔
      (phaseDerivative hθs).IsParallel γ fun t => ε (γ t) (σ t) := fun γ hγ σ => by
    have hσ : (fun t => ε (γ t) (σ t) • (ε (γ t)).symm 1) = σ := funext fun t =>
      (ε (γ t)).injective (by simp)
    have hs : smooth ℝ γ σ ↔ ContDiff ℝ ∞ fun t => ε (γ t) (σ t) := by
      rw [← hL.smooth_smul_iff hγ (hes ℝ γ hγ) fun t => he (γ t), hσ]
    refine (and_congr_left' hs).trans (Iff.trans (and_congr_right fun hf =>
      forall_congr' fun t => ?_) (and_congr_left' isCurvewiseSmooth_iff.symm))
    have h1 := D.deriv_smul hγ hf (hes ℝ γ hγ) t 1
    rw [hσ, UnitaryDerivative.deriv_eq_formIn he hes hγ,
      hθ ℝ γ hγ t 1 _ (hγ.hasVariation t 1)] at h1
    rw [h1, ← (ε (γ t)).map_eq_zero_iff]
    refine iff_of_eq (congrArg (· = 0) ?_)
    simp [phaseDerivative, θ']
    field_simp
  have hT : ∀ γ, P.IsSmoothFamily γ → ∀ a b (T : L (γ a) →ₗ[ℂ] L (γ b)), D.IsTransport γ a b T ↔
      (phaseDerivative hθs).IsTransport γ a b ((ε (γ a)).arrowCongr (ε (γ b)) T) :=
    fun γ hγ a b T => by
      refine ⟨fun h σ hσ => ?_, fun h σ hσ => (ε (γ b)).injective ?_⟩
      · have h1 := h (fun t => (ε (γ t)).symm (σ t)) ((hp γ hγ _).2 (by simpa using hσ))
        simp [h1]
      · simpa using h _ ((hp γ hγ σ).1 hσ)
  refine ⟨hL, _, θ', he, fun V _ _ _ γ d hγ hd => ⟨hes V γ hγ, hθs V γ d hγ hd⟩,
    fun γ hγ a b T => ?_⟩
  rw [hR γ hγ, hT γ hγ, ← isPhaseTransport_iff_isTransport hθs hγ, isPhaseTransport_iff]
  refine exists_congr fun d => and_congr_right fun _ => ?_
  rw [← (ε (γ b)).injective.eq_iff]
  simp

/-- **A unitary connection on a line bundle over the connections is a covariant derivative**: the
maps of lines that `R` relates to the smooth paths are the parallel transports of a unitary
covariant derivative of the smooth sections. -/
theorem isUnitaryConnection_iff_exists_unitaryDerivative :
    IsUnitaryConnection P L unit smooth R ↔ P.IsSmoothHermitianLineBundle L unit smooth ∧
      ∃ D : UnitaryDerivative P L unit smooth, ∀ γ, P.IsSmoothFamily γ → ∀ a b T,
        R γ a b T ↔ D.IsTransport γ a b T :=
  ⟨fun h => ⟨h.1, h.exists_unitaryDerivative⟩,
    fun ⟨hL, D, hR⟩ => isUnitaryConnection_of_unitaryDerivative hL D hR⟩

end ChernSimons

end
