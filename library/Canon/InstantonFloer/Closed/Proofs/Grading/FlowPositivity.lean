/-
A regular trajectory that moves lowers the grading potential by at least one.
-/
import Canon.InstantonFloer.Closed.Proofs.Grading.ShiftedPathFlow
import Canon.InstantonFloer.Closed.Proofs.Spectral.Conjugation
import Canon.InstantonFloer.Closed.Proofs.Trajectory.ChainIndex
import Canon.Lemmas.TopologicalTheories.InstantonFloer.VelocityEquation

/-!
# The flow along a regular trajectory

Along a trajectory between non-degenerate critical points, the trivial connection included, the
linearised operator plus a small `δ > 0` times the function has ends without kernel, has the
velocity in its kernel, and is onto where the trajectory is regular.  Its index, which is then
positive for a trajectory that moves, is minus the spectral flow of the Hessians shifted by `δ`.

## Main results

* `FarTopology.InstantonClosed.flow_le_neg_one_of_isRegular`: the flow is at most minus one.
* `FarTopology.InstantonClosed.one_le_potential_drop_of_isRegular`: so the potential of the flow
  plus eight times the drop of the functional falls by at least one.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  (P : PerturbationFamily e) (π : P.Element)

/-- **An injective shifted end has a gap.** -/
theorem exists_isEndGap_shifted {A₀ c : Form M} (hA₀ : IsConnection A₀) (hc : IsConnection c)
    (hnd : IsNondegenerate P π c) {p : ℝ}
    (hinj : Function.Injective (shiftedHessianEnd P π hc p 0)) :
    ∃ Bc : Completion (PairFields e) →L[ℝ] Completion (PairFields e),
      (∀ u : PairFields e, Bc u =
        ((extendedHessianEnd hA₀ u - shiftedHessianEnd P π hc p 0 u : PairFields e) :
          Completion (PairFields e))) ∧
      ∃ μ, IsEndGap toCompletion (-(toCompletion ∘ₗ extendedHessianEnd hA₀)) Bc μ := by
  obtain ⟨Bc, hBc, hs, ι, b, ev, lam, hb, hAe, hne, hfin⟩ :=
    exists_shiftedEnd P π hA₀ hc hnd p 0 hinj
  obtain ⟨μ, hμ, hgap⟩ := exists_gap hne hfin
  have hsymm : ∀ φ ψ : PairFields e,
      ⟪(-(toCompletion ∘ₗ extendedHessianEnd (e := e) hA₀)) φ, toCompletion ψ⟫ =
        ⟪toCompletion φ, (-(toCompletion ∘ₗ extendedHessianEnd (e := e) hA₀)) ψ⟫ := fun φ ψ => by
    simp only [LinearMap.neg_apply, LinearMap.comp_apply, toCompletion_apply, inner_neg_left,
      inner_neg_right, Completion.inner_coe, isSymmetric_extendedHessianEnd hA₀ φ ψ]
  have h := isEndGap_of_eigenbasis hb hAe hsymm hs hfin hμ 0 fun k => by simpa using hgap k
  exact ⟨Bc, hBc, μ, by simpa using h⟩

section

variable [ConnectedSpace M] {α β : Form M} {A : ℝ → Form M} (h : IsFlowLine P π α β A)
  (hα : IsConnection α) (hβ : IsConnection β)

omit [T2Space M] [ConnectedSpace M] in
/-- The linearised operator less `p` times the function is linear on sections. -/
theorem isLinearMap_velocityOperator (p : ℝ → ℝ) (hA : ∀ t, IsConnection (A t)) :
    IsLinearMap ℝ fun (u : sectionsSubmodule e) t =>
      linearizedOperator P π A (u : PairPath M) t - (p t • ((u : PairPath M) t).1, 0) := by
  have hl := isLinearMap_linearizedOperator hA (P := P) (π := π)
    (sectionsSubmodule_le_smoothPaths (e := e))
  refine ⟨fun u v => funext fun t => ?_, fun c u => funext fun t => ?_⟩
  · have h2 := congrFun (hl.map_add u v) t
    simp only [Submodule.coe_add, Pi.add_apply] at h2
    simp only [Submodule.coe_add, Pi.add_apply, h2]
    refine Prod.ext ?_ ?_ <;> simp [sub_add_sub_comm]
  · have h2 := congrFun (hl.map_smul c u) t
    simp only [Submodule.coe_smul, Pi.smul_apply] at h2
    simp only [Submodule.coe_smul, Pi.smul_apply, h2]
    refine Prod.ext ?_ ?_ <;> simp [smul_sub, smul_comm c (p t)]

variable (hαn : IsNondegenerate P π α) (hβn : IsNondegenerate P π β) {s : ℝ}
  {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
  (hB : IsZeroOrderPath hα (velocityTerm P π hα h.1 (fun _ => s) 0) B)
  (hm : Function.Injective (shiftedHessianEnd P π hα s 0))
  (hp : Function.Injective (shiftedHessianEnd P π hβ s 0))

include h hβ hαn hβn hB hm hp in
/-- **The index is positive** along a regular trajectory that moves: the operator is onto and has
the velocity in its kernel. -/
theorem one_le_index_of_isRegular (hreg : IsRegular P π A) (hv : velocity A ≠ 0) :
    1 ≤ Cylinder.index toCompletion (-(toCompletion ∘ₗ extendedHessianEnd hα)) B := by
  obtain ⟨κ, hκ, C, hBp', hBm'⟩ :=
    exists_velocityTerm_sub_le h hα hβ hB (exists_rate_const s)
  obtain ⟨Bp, hBp, μ, hgp⟩ := exists_isEndGap_shifted P π hα hβ hβn hp
  obtain ⟨Bm, hBm, μ', hgm⟩ := exists_isEndGap_shifted P π hα hα hαn hm
  set D : PairPath M → PairPath M := fun u t =>
    linearizedOperator P π A u t - (s • (u t).1, 0)
  have hD : ∀ (u : smoothPaths M) t, D u t = timeDeriv (u : PairPath M) t +
      toPair (velocityTerm P π hα h.1 (fun _ => s) 0 t (smoothField e u t) -
        extendedHessianEnd hα (smoothField e u t)) :=
    fun u t => (toPair_velocityTerm_smoothField (p := fun _ => s) h hα u t).symm
  have honto := (isRegular_iff_forall_exists_isWeak h hα hβ hB (exists_rate_const s) hαn hβn
    ⟨0, fun t => ⟨hasDerivAt_const t _, le_rfl⟩⟩ hm hp).1 hreg
  have hlin : IsLinearMap ℝ fun u : sectionsSubmodule e => D u :=
    isLinearMap_velocityOperator P π (fun _ => s) h.1
  obtain ⟨hker, -, hind⟩ :=
    hB.index_sections hα hD hlin hκ (hBp' Bp hBp) (hBm' Bm hBm) hgp hgm
  rw [← hind]
  set f := restrictMap hlin (hB.maps_sections hα hD)
  have hvel : (⟨velocity A, (Set.ext_iff.1 coe_sectionsSubmodule _).2 (velocity_mem_sections h)⟩ :
      sectionsSubmodule e) ∈ f.ker := by
    refine LinearMap.mem_ker.2 (Subtype.ext (funext fun t => ?_))
    show D (velocity A) t = 0
    simp [D, linearizedOperator_velocity h, velocity]
  have hr : f.range = ⊤ := Submodule.eq_top_iff'.2 fun g => by
    obtain ⟨u, hu, hDu⟩ := exists_section_velocity h hα hβ hB (exists_rate_const s) hαn hβn hm hp
      hD honto g (mem_sections g)
    exact ⟨⟨u, (Set.ext_iff.1 coe_sectionsSubmodule u).2 hu⟩, Subtype.ext hDu⟩
  have hk : f.ker ≠ ⊥ := fun h0 => by
    have h1 := (Submodule.mem_bot ℝ).1 (h0.le hvel)
    exact hv (congrArg Subtype.val h1)
  have := hker
  have : Subsingleton (sectionsSubmodule e ⧸ f.range) :=
    Submodule.Quotient.subsingleton_iff.2 hr
  rw [LinearMap.index, finrank_zero_of_subsingleton (R := ℝ) (M := sectionsSubmodule e ⧸ f.range)]
  have := Submodule.one_le_finrank_iff.2 hk
  omega

include h hα hβ hαn hβn in
/-- **The flow along a regular trajectory that moves** is at most minus one for small shifts. -/
theorem exists_flow_le_neg_one (hreg : IsRegular P π A) (hv : velocity A ≠ 0) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioc 0 δ₀, ∀ γ (n : ℤ), IsPath α β γ →
      SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (γ t)) 0 1 n → n ≤ -1 := by
  obtain ⟨δa, hδa, hinja⟩ := exists_injective_shifted P π hα hαn
  obtain ⟨δb, hδb, hinjb⟩ := exists_injective_shifted P π hβ hβn
  refine ⟨min δa δb, lt_min hδa hδb, fun δ hδ γ n hγ hn => ?_⟩
  have hne : -δ ≠ 0 := neg_ne_zero.2 hδ.1.ne'
  have habs : |-δ| ≤ min δa δb := by rw [abs_neg, abs_of_pos hδ.1]; exact hδ.2
  have hu : ∀ u ∈ Icc (0 : ℝ) 1, (1 - u) * -δ + u * -δ = -δ ∧ |u * -δ| ≤ min δa δb :=
    fun u hu => ⟨by ring, by
      rw [abs_mul, abs_of_nonneg hu.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hu.2).trans habs⟩
  have h0 : |(0 : ℝ)| ≤ min δa δb := by simpa using (lt_min hδa hδb).le
  have hm := hinja (-δ) 0 hne (habs.trans (min_le_left _ _)) (h0.trans (min_le_left _ _))
  have hp := hinjb (-δ) 0 hne (habs.trans (min_le_right _ _)) (h0.trans (min_le_right _ _))
  obtain ⟨B, hB⟩ := exists_isZeroOrderPath_velocityTerm P π hα h.1
    (isBddPairPath_sub_of_isFlowLine h hα hβ hα) (p := fun _ => -δ) (q := 0)
    (fun j => isBddSmooth_const _ j) (fun j => isBddSmooth_const _ j)
  have := one_le_index_of_isRegular P π h hα hβ hαn hβn hB hm hp hreg hv
  have := hn.unique (isSpectralFlow_neg_index_shifted P π h hα hβ hαn hβn hB hm hp
    (fun u hu' => (hu u hu').1.symm ▸
      hinja _ _ hne (habs.trans (min_le_left _ _)) ((hu u hu').2.trans (min_le_left _ _)))
    (fun u hu' => (hu u hu').1.symm ▸
      hinjb _ _ hne (habs.trans (min_le_right _ _)) ((hu u hu').2.trans (min_le_right _ _))) hγ)
  omega

end

section

variable [ConnectedSpace M] {α β : Form M} {A : ℝ → Form M} {δ : ℝ}

omit [T2Space M] [ConnectedSpace M] in
/-- A shift has no kernel at a critical point, reducible or not. -/
theorem eigenCount_shiftedHessian_singleton_of_critical (hred : HasOnlyTrivialReducible P π)
    (hδ : IsShift P π δ) (hα : α ∈ criticalSet P π) :
    SpectralFlow.eigenCount (shiftedHessian P π δ α) {0} = 0 := by
  by_cases hi : IsIrreducible e α
  · exact eigenCount_shiftedHessian_singleton P π hδ hα.1 (.inr ⟨hα, hi⟩)
  obtain ⟨g, hg, rfl⟩ := hred.2.2 α hα hi
  have h0 := eigenCount_shiftedHessian_singleton P π hδ isConnection_trivial (.inl rfl)
  rw [SpectralFlow.eigenCount, SpectralFlow.spectralSubspace, iSup_singleton] at h0 ⊢
  rw [eigenspace_shiftedHessian_gaugeTransform P π δ hg isConnection_trivial,
    LinearEquiv.finrank_map_eq, h0]

variable (hred : HasOnlyTrivialReducible P π) (hδ : IsShift P π δ)
  (hα : α ∈ criticalSet P π) (hβ : β ∈ criticalSet P π) (hαn : IsNondegenerate P π α)
  (hβn : IsNondegenerate P π β) (h : IsFlowLine P π α β A) (hreg : IsRegular P π A)
  (hv : velocity A ≠ 0)

include hred hδ hα hβ hαn hβn h hreg hv

/-- **The flow along a regular trajectory that moves** between non-degenerate critical points is
at most minus one, for every shift. -/
theorem flow_le_neg_one_of_isRegular {γ : ℝ → Form M} (hγ : IsPath α β γ) {n : ℤ}
    (hn : SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (γ t)) 0 1 n) : n ≤ -1 := by
  obtain ⟨δ₀, hδ₀, hle⟩ := exists_flow_le_neg_one P π h hα.1 hβ.1 hαn hβn hreg hv
  exact hle (min δ δ₀) ⟨lt_min hδ.1 hδ₀, min_le_right _ _⟩ γ n hγ
    (isSpectralFlow_shiftedHessian_shift_of_eigenCount P π hγ
      (fun _ hc => eigenCount_shiftedHessian_singleton_of_critical P π hred hc hα)
      (fun _ hc => eigenCount_shiftedHessian_singleton_of_critical P π hred hc hβ) hδ
      (isShift_of_le P π hδ (lt_min hδ.1 hδ₀) (min_le_left _ _)) hn)

/-- **The potential falls by at least one** along a regular trajectory that moves. -/
theorem one_le_potential_drop_of_isRegular {ψ : Form M → ℝ}
    (hψ : ∀ A A' B (n : ℤ), IsPath A A' B →
      SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (B t)) 0 1 n →
        (n : ℝ) + 8 * (perturbedChernSimons P π A - perturbedChernSimons P π A') = ψ A' - ψ A) :
    1 ≤ ψ α - ψ β + 8 * (perturbedChernSimons P π α - perturbedChernSimons P π β) := by
  have hγ := isPath_segment hα.1 hβ.1
  obtain ⟨n, hn⟩ := exists_isSpectralFlow_shiftedHessian P π δ hγ
  have h1 : (n : ℝ) ≤ -1 := by
    exact_mod_cast flow_le_neg_one_of_isRegular P π hred hδ hα hβ hαn hβn h hreg hv hγ hn
  linarith [hψ α β _ n hγ hn]

end

end FarTopology.InstantonClosed

end
