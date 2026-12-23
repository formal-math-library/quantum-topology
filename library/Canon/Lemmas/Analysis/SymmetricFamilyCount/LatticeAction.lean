/-
Affine isometric actions by a lattice of translations and the phases.
-/
import Canon.Lemmas.Analysis.SymmetricFamilyCount.Phase
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Lattice actions

A group acts on a Hilbert space `H` by affine isometries with linear parts `U g`.  A finite
number of coordinates `π` is translated by a discrete set of vectors `τ g`, and the elements
which fix these coordinates act by the phases of `J`.  Then near a point two points of an orbit
differ by a phase, and the orbit relation is closed.

## Main definitions and results

* `SymmetricFamilyCount.IsLatticeAction`: the hypotheses on the action.
* `SymmetricFamilyCount.IsLatticeAction.eventually_eq_phaseRot`: orbits near a point.
* `SymmetricFamilyCount.IsLatticeAction.isClosed_orbitRel`: the orbit relation is closed.
-/

open Set Filter Topology Metric
open scoped RealInnerProductSpace

namespace SymmetricFamilyCount

variable {D H E G : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [NormedAddCommGroup E] [NormedSpace ℝ E] [Group G] [MulAction G D]
  [MulAction G H]

/-- An affine isometric action of `G` on `H`, compatible with `j`, in which the coordinates `π`
are translated by the discrete set of vectors `τ g` and only the phases fix them. -/
structure IsLatticeAction (j : D →L[ℝ] H) (J : H →L[ℝ] H) (U : G → H ≃ₗᵢ[ℝ] H)
    (π : H →L[ℝ] E) (τ : G → E) : Prop where
  skew : ∀ y y' : H, ⟪J y, y'⟫ = -⟪y, J y'⟫
  cube : ∀ y : H, J (J (J y)) = -J y
  hasFDerivAt_smul : ∀ (g : G) (y : H),
    HasFDerivAt (g • ·) ((U g).toContinuousLinearEquiv : H →L[ℝ] H) y
  incl_smul : ∀ (g : G) (x : D), j (g • x) = g • j x
  proj_smul : ∀ (g : G) (y : H), π (g • y) = π y + τ g
  finite : ∀ R : ℝ, (range τ ∩ closedBall 0 R).Finite
  phase : ∀ θ : ℝ, ∃ g : G, ∀ y : H, g • y = phaseRot J θ y
  eq_phase : ∀ g : G, τ g = 0 → ∃ θ, ∀ y : H, g • y = phaseRot J θ y

namespace IsLatticeAction

variable {j : D →L[ℝ] H} {J : H →L[ℝ] H} {U : G → H ≃ₗᵢ[ℝ] H} {π : H →L[ℝ] E} {τ : G → E}
  (h : IsLatticeAction j J U π τ)

include h

theorem smul_eq (g : G) (y : H) : g • y = U g y + g • (0 : H) := by
  have hd : ∀ y, HasFDerivAt (fun y => g • y - U g y) (0 : H →L[ℝ] H) y := fun y =>
    ((h.hasFDerivAt_smul g y).sub
      ((U g).toContinuousLinearEquiv : H →L[ℝ] H).hasFDerivAt).congr_fderiv (sub_self _)
  have e := is_const_of_fderiv_eq_zero (𝕜 := ℝ) (fun y => (hd y).differentiableAt)
    (fun y => (hd y).fderiv) y 0
  simp only [map_zero, sub_zero] at e
  rw [← e]
  abel

theorem tau_mul (g g' : G) : τ (g * g') = τ g' + τ g := by
  have e := h.proj_smul (g * g') 0
  rw [mul_smul, h.proj_smul, h.proj_smul, add_assoc] at e
  exact (add_left_cancel e).symm

theorem tau_one : τ 1 = 0 := by
  have e := h.proj_smul 1 0
  rw [one_smul] at e
  simpa using e.symm

/-- Two elements with one translation differ by a phase. -/
theorem exists_smul_eq_phaseRot {g g' : G} (e : τ g = τ g') :
    ∃ θ, ∀ y : H, g • y = phaseRot J θ (g' • y) := by
  have h0 : τ (g * g'⁻¹) = 0 := by
    have e1 := h.tau_mul g' g'⁻¹
    rw [mul_inv_cancel, h.tau_one] at e1
    rw [h.tau_mul, e, ← e1]
  obtain ⟨θ, hθ⟩ := h.eq_phase _ h0
  exact ⟨θ, fun y => by rw [← hθ, ← mul_smul, inv_mul_cancel_right]⟩

theorem exists_pos_le_norm : ∃ δ > 0, ∀ g, τ g ≠ 0 → δ ≤ ‖τ g‖ := by
  have hS : IsClosed ((range τ ∩ closedBall 0 1) \ {0}) := ((h.finite 1).sdiff).isClosed
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hS.isOpen_compl 0 fun h0 => h0.2 rfl
  refine ⟨min δ 1, lt_min hδ one_pos, fun g hg => le_of_not_gt fun hlt => ?_⟩
  exact hball (mem_ball_zero_iff.2 (hlt.trans_le (min_le_left _ _)))
    ⟨⟨mem_range_self g, mem_closedBall_zero_iff.2 (hlt.le.trans (min_le_right _ _))⟩, hg⟩

variable {JD : D →L[ℝ] D} (hlift : ∀ x, j (JD x) = J (j x)) (hj : Function.Injective j)

omit h in
include hlift in
theorem incl_phaseRot (θ : ℝ) (x : D) : j (phaseRot JD θ x) = phaseRot J θ (j x) := by
  simp [phaseRot_apply, hlift]

include hlift hj in
/-- Near a point two points of an orbit differ by a phase. -/
theorem eventually_eq_phaseRot (x : D) :
    ∀ᶠ p in 𝓝 (x, x), ∀ g : G, g • p.1 = p.2 → ∃ θ, p.2 = phaseRot JD θ p.1 := by
  obtain ⟨δ, hδ, hgap⟩ := h.exists_pos_le_norm
  have hc : Continuous fun p : D × D => π (j p.2) - π (j p.1) := by fun_prop
  filter_upwards [(hc.tendsto (x, x)).eventually (ball_mem_nhds _ hδ)] with p hp g hg
  have e : τ g = π (j p.2) - π (j p.1) := by
    rw [← hg, h.incl_smul, h.proj_smul, add_sub_cancel_left]
  rw [sub_self, dist_zero_right, ← e] at hp
  obtain ⟨θ, hθ⟩ := h.eq_phase g (by_contra fun h0 => (hgap g h0).not_gt hp)
  exact ⟨θ, hj (by rw [incl_phaseRot hlift, ← hθ, ← h.incl_smul, hg])⟩

include hj in
/-- **The orbit relation is closed.** -/
theorem isClosed_orbitRel (W : Set (ℝ × D)) :
    IsClosed {p : W × W | ∃ g : G, ((p.1.1.1, g • p.1.1.2) : ℝ × D) = p.2.1} := by
  refine isSeqClosed_iff_isClosed.1 fun u p hu hp => ?_
  choose g hg using hu
  have h1 : Tendsto (fun n => j (u n).1.1.2) atTop (𝓝 (j p.1.1.2)) :=
    ((j.continuous.comp (continuous_snd.comp
      (continuous_subtype_val.comp continuous_fst))).tendsto p).comp hp
  have h2 : Tendsto (fun n => j (u n).2.1.2) atTop (𝓝 (j p.2.1.2)) :=
    ((j.continuous.comp (continuous_snd.comp
      (continuous_subtype_val.comp continuous_snd))).tendsto p).comp hp
  have ht : Tendsto (fun n => τ (g n)) atTop (𝓝 (π (j p.2.1.2) - π (j p.1.1.2))) := by
    refine (((π.continuous.tendsto _).comp h2).sub ((π.continuous.tendsto _).comp h1)).congr
      fun n => ?_
    have e : g n • (u n).1.1.2 = (u n).2.1.2 := congrArg Prod.snd (hg n)
    simp only [Function.comp_apply, ← e, h.incl_smul, h.proj_smul, add_sub_cancel_left]
  set t := π (j p.2.1.2) - π (j p.1.1.2)
  -- the translations are eventually constant
  obtain ⟨δ, hδ, hgap⟩ := h.exists_pos_le_norm
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 ht (δ / 2) (half_pos hδ)
  have hconst : ∀ n ≥ N, τ (g n) = τ (g N) := by
    intro n hn
    have e : τ (g n) - τ (g N) = τ (g n * (g N)⁻¹) := by
      have e1 := h.tau_mul (g N) (g N)⁻¹
      rw [mul_inv_cancel, h.tau_one] at e1
      rw [h.tau_mul, sub_eq_iff_eq_add, add_right_comm, ← e1, zero_add]
    refine sub_eq_zero.1 (by_contra fun h0 => ?_)
    have hlt : dist (τ (g n)) (τ (g N)) < δ / 2 + δ / 2 :=
      (dist_triangle_right _ _ t).trans_lt (add_lt_add (hN n hn) (hN N le_rfl))
    rw [dist_eq_norm, e] at hlt
    linarith [hgap _ (e ▸ h0)]
  have hθ : ∀ n, n ≥ N → ∃ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
      j (u n).2.1.2 = phaseRot J θ (g N • j (u n).1.1.2) := by
    intro n hn
    obtain ⟨θ, hθ⟩ := h.exists_smul_eq_phaseRot (hconst n hn)
    have e : g n • (u n).1.1.2 = (u n).2.1.2 := congrArg Prod.snd (hg n)
    refine ⟨toIcoMod Real.two_pi_pos 0 θ, Ico_subset_Icc_self ?_, ?_⟩
    · simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 θ
    · rw [← e, h.incl_smul, hθ]
      simp only [phaseRot_apply, Real.sin_periodic.sub_zsmul_eq, Real.cos_periodic.sub_zsmul_eq,
        toIcoMod]
  choose! φ hφI hφ using hθ
  obtain ⟨θ, -, k, hk, hθlim⟩ :=
    isCompact_Icc.tendsto_subseq (x := fun n => φ (n + N)) fun n => hφI _ (Nat.le_add_left _ _)
  have hshift : Tendsto (fun n => k n + N) atTop atTop :=
    (tendsto_add_atTop_nat N).comp hk.tendsto_atTop
  have hsm : Continuous fun y : H => g N • y :=
    continuous_iff_continuousAt.2 fun y => (h.hasFDerivAt_smul (g N) y).continuousAt
  have hlim : Tendsto (fun n => phaseRot J (φ (k n + N)) (g N • j (u (k n + N)).1.1.2)) atTop
      (𝓝 (phaseRot J θ (g N • j p.1.1.2))) := by
    have hR : Continuous fun q : ℝ × H => phaseRot J q.1 q.2 := by
      simp only [phaseRot_apply]
      fun_prop
    have h3 : Tendsto (fun n => g N • j (u (k n + N)).1.1.2) atTop (𝓝 (g N • j p.1.1.2)) :=
      ((hsm.tendsto (j p.1.1.2)).comp h1).comp hshift
    have h4 : Tendsto (fun n => (φ (k n + N), g N • j (u (k n + N)).1.1.2)) atTop
        (𝓝 (θ, g N • j p.1.1.2)) := hθlim.prodMk_nhds h3
    have h5 := (hR.tendsto (θ, g N • j p.1.1.2)).comp h4
    simpa only [Function.comp_def] using h5
  have e2 : j p.2.1.2 = phaseRot J θ (g N • j p.1.1.2) :=
    tendsto_nhds_unique (h2.comp hshift)
      (hlim.congr fun n => (hφ _ (Nat.le_add_left _ _)).symm)
  obtain ⟨g', hg'⟩ := h.phase θ
  refine ⟨g' * g N, Prod.ext ?_ (hj (by rw [h.incl_smul, mul_smul, hg', e2]))⟩
  exact tendsto_nhds_unique
    (((continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).tendsto p).comp hp)
    ((((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).tendsto p).comp hp).congr
      fun n => (congrArg Prod.fst (hg n)).symm)

end IsLatticeAction

end SymmetricFamilyCount
