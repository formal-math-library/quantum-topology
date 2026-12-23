/-
Small windows that cover a compact set off the threefold.
-/
import Canon.Lemmas.BareCurves.Sheets.MapKernel
import Canon.Lemmas.BareCurves.Sheets.Window

/-!
# Small windows that cover a compact set

## Main result

* `BareCurves.exists_windows`: a compact set off the threefold is covered by finitely many small
  windows, with a partition of unity.
-/

open Manifold Set SkeinCount
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [ChartedSpace E X]
  [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X} {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {w : X → V}

/-- **Small windows** `a l < 0`, with weights `κ l` for the poles, cover a compact set `K` off the
threefold.  The smooth functions `ζ l` are carried by the middle parts, with sum `1` on `K`. -/
theorem exists_windows (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w)
    {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {J : ℝ → EndoField E X}
    (hJ : ∀ t, IsAlmostComplexStructure (J t)) (hσ : ∀ t, (σ t).IsTamed (J t))
    (hi : ∀ t, (σ t).IsLagrangianEmbedding (𝓡 3) i) (hc : IsClosed (range i)) {K : Set X}
    (hK : IsCompact K) (hKL : Disjoint K (range i)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (N : ℕ) (a κ ζ : Fin N → X → ℝ),
      (∀ l, Sheets.IsWeight (a l) (κ l) ∧ (∀ x, a l x < -2 → 0 < κ l x) ∧
        (∀ t (u : BareMap (range i)) P, (nearly (σ t) (J t) u P).NeBot →
          Sheets.IsWindow (a l ∘ u.toFun)) ∧
        (∀ x, a l x < 0 → ∀ y, a l y < 0 → ‖w x - w y‖ ≤ δ) ∧
        (∃ C, IsCompact C ∧ Disjoint C (range i) ∧ ∀ x, a l x ≤ 0 → x ∈ C) ∧
        ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (ζ l) ∧ (∀ x, 0 ≤ ζ l x) ∧ ∀ x, ζ l x ≠ 0 → a l x ≤ -4) ∧
      (∀ x, ∑ l, ζ l x ≤ 1) ∧ ∀ x ∈ K, ∑ l, ζ l x = 1 := by
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
  have hwc : Continuous w := hw.isEmbedding.continuous
  have key : ∀ x₀ : K, ∃ a : X → ℝ, Continuous a ∧ (∀ t (u : BareMap (range i)) P,
      (nearly (σ t) (J t) u P).NeBot → Sheets.IsWindow (a ∘ u.toFun)) ∧
      (∀ x, a x ≤ 0 → ‖w x - w x₀‖ ≤ δ / 2) ∧
      (∃ C, IsCompact C ∧ Disjoint C (range i) ∧ ∀ x, a x ≤ 0 → x ∈ C) ∧ a x₀ < -4 := by
    intro ⟨x₀, hx₀⟩
    replace hx₀ : x₀ ∉ range i := hKL.notMem_of_mem_left hx₀
    obtain ⟨R, hR, hwin⟩ := Sheets.exists_forall_isWindow hw hJ hσ hi hc hx₀
    obtain ⟨C, hC, hxC, hCi⟩ := exists_compact_subset hc.isOpen_compl hx₀
    have h1 := isOpen_interior.mem_nhds hxC
    rw [hw.isEmbedding.isInducing.nhds_eq_comap, (Metric.nhds_basis_ball.comap w).mem_iff] at h1
    obtain ⟨ρ, hρ, hρC⟩ := h1
    obtain ⟨r, hr, hrR, hrρ, hrδ⟩ : ∃ r > 0, r * 4 ≤ R ∧ r * 4 ≤ ρ ∧ r * 4 ≤ δ :=
      ⟨min R (min ρ δ) / 4, by positivity, by simp⟩
    have h2 (x : X) (hx : 4 * (‖w x - w x₀‖ - 2 * r) / (3 * r - 2 * r) ≤ 0) :
        ‖w x - w x₀‖ ≤ 2 * r := by
      rw [div_le_iff₀ (by linarith)] at hx
      linarith
    refine ⟨fun x => 4 * (‖w x - w x₀‖ - 2 * r) / (3 * r - 2 * r), by fun_prop,
      hwin (2 * r) (3 * r) (by linarith) (by linarith), fun x hx => (h2 x hx).trans (by linarith),
      ⟨C, hC, disjoint_left.2 hCi, fun x hx => interior_subset
        (hρC (mem_ball_iff_norm.2 ((h2 x hx).trans_lt (by linarith))))⟩, ?_⟩
    rw [div_lt_iff₀ (by linarith), sub_self, norm_zero]
    linarith
  choose a ha hwin hδa hC ha4 using key
  obtain ⟨T, hT⟩ := hK.elim_nhds_subcover' (fun x hx => {y | a ⟨x, hx⟩ y < -4}) fun x hx =>
    (isOpen_lt (ha ⟨x, hx⟩) continuous_const).mem_nhds (ha4 ⟨x, hx⟩)
  let e := T.equivFin.symm
  obtain ⟨ζ, hζ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E) hK.isClosed
    (fun l => {y | a (e l) y < -4}) (fun l => isOpen_lt (ha _) continuous_const) fun x hx => by
      obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hT hx)
      exact mem_iUnion.2 ⟨T.equivFin ⟨y, hy⟩, by simpa [e] using hxy⟩
  refine ⟨T.card, fun l => a (e l), fun l => Sheets.level (-2) (a (e l)), fun l => ζ l,
    fun l => ⟨⟨ha _, ?_, fun x => ⟨Sheets.level_nonneg, Sheets.level_le_one⟩, fun x hx => ?_⟩,
      fun x hx => lt_max_of_lt_right (lt_min one_pos (by linarith)), hwin _, fun x hx y hy => ?_,
      hC _, (ζ l).contMDiff, ζ.nonneg l, fun x hx => ?_⟩, fun x => ?_, fun x hx => ?_⟩
  · exact continuous_const.max (continuous_const.min (continuous_const.sub (ha _)))
  · by_contra! h
    exact hx (Sheets.level_eq_zero h.le)
  · have h1 := hδa (e l) x hx.le
    have h2 := hδa (e l) y hy.le
    rw [norm_sub_rev] at h2
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (by linarith)
  · exact (hζ l (subset_tsupport _ hx)).le
  · exact (finsum_eq_sum_of_fintype _).symm.trans_le (ζ.sum_le_one x)
  · exact (finsum_eq_sum_of_fintype _).symm.trans (ζ.sum_eq_one hx)

end BareCurves
