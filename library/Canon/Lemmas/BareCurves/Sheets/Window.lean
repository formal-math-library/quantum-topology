/-
Windows in the domains of bare maps.
-/
import Canon.Lemmas.BareCurves.LimitSize
import Canon.Lemmas.BareCurves.Sheets.Green

/-!
# Windows in the domains of bare maps

## Main result

* `BareCurves.Sheets.exists_forall_isWindow`: small balls off the threefold cut windows out of the
  domains of nearly holomorphic maps.
-/

open Filter Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves.Sheets

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {i : M → X} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {w : X → V} {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {J : ℝ → EndoField E X}

/-- **Small balls** off the threefold cut windows out of the domains of all limits. -/
theorem exists_forall_isWindow (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w)
    (hJ : ∀ t, IsAlmostComplexStructure (J t)) (hσ : ∀ t, (σ t).IsTamed (J t))
    (hi : ∀ t, (σ t).IsLagrangianEmbedding (𝓡 3) i) (hc : IsClosed (range i)) {x₀ : X}
    (hx₀ : x₀ ∉ range i) :
    ∃ R > 0, ∀ a b, a < b → b ≤ R → ∀ t (u : BareMap (range i)) P,
      (nearly (σ t) (J t) u P).NeBot →
        IsWindow ((fun x => 4 * (‖w x - w x₀‖ - a) / (b - a)) ∘ u.toFun) := by
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
  obtain ⟨K, hK, hKx⟩ := exists_compact_mem_nhds x₀
  obtain ⟨r, hr, hrK⟩ := exists_forall_forall_le_norm_sub hw hc hK
  have h1 := inter_mem hKx (hc.isOpen_compl.mem_nhds hx₀)
  rw [hw.isEmbedding.isInducing.nhds_eq_comap, (nhds_basis_ball.comap w).mem_iff] at h1
  obtain ⟨R, hR, hRK⟩ := h1
  refine ⟨min R (r / 2), lt_min hR (half_pos hr), fun a b hab hb t u P hu => ?_⟩
  have hab' : 0 < b - a := sub_pos.2 hab
  have hmem {x : X} (hx : ‖w x - w x₀‖ < b) : x ∈ K ∧ x ∉ range i :=
    hRK (mem_ball_iff_norm.2 (hx.trans_le (hb.trans (min_le_left _ _))))
  have hle {x : X} (hx : b ≤ ‖w x - w x₀‖) : 4 ≤ 4 * (‖w x - w x₀‖ - a) / (b - a) := by
    rw [le_div_iff₀ hab']
    linarith
  refine ⟨?_, fun p hp => hle (not_lt.1 fun h => (hmem h).2 (u.mapsTo_boundary hp)), fun p => ?_⟩
  · exact ((continuous_const.mul (((hw.isEmbedding.continuous.sub continuous_const).norm.sub
      continuous_const))).div_const _).comp u.continuous_toFun
  · rcases le_or_gt b ‖w (u.toFun p) - w x₀‖ with h | h
    · exact ⟨p, mem_connectedComponent, hle h⟩
    · obtain ⟨q, hq, hqr⟩ := hrK (σ t) (J t) (hJ t) (hσ t) (hi t) u P hu p (hmem h).1
      refine ⟨q, hq, hle ?_⟩
      have h3 := norm_sub_le_norm_sub_add_norm_sub (w (u.toFun q)) (w x₀) (w (u.toFun p))
      rw [norm_sub_rev (w x₀)] at h3
      linarith [min_le_right R (r / 2)]

end BareCurves.Sheets
