/-
Windows of bare maps in the doubles of their domains.
-/
import Canon.Lemmas.BareCurves.Double
import Canon.Lemmas.BareCurves.LimitSize
import Canon.Lemmas.BareCurves.Sheets.MapKernel
import Canon.Lemmas.FurtherProofs.SkeinCount.Unbordered

/-!
# Windows in the doubles of the domains of bare maps

A nonconstant holomorphic curve leaves each small ball, on each of its components.  So finitely
many functions on the target, which are small in such balls, cut windows out of the doubles of the
domains of all limits of nearly holomorphic maps, and these windows cover a given compact set.  The
double has no boundary, so the windows may meet the boundary of the domain.

## Main result

* `BareCurves.Sheets.exists_windows`: finitely many such functions.
-/

open Filter Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves.Sheets

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X} {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {w : X → V}
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {J : ℝ → EndoField E X}

/-- Each component of the double contains a copy of a component of the surface. -/
theorem exists_mem_connectedComponent_double {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] (p : Double S) {q : S}
    (hq : q ∈ connectedComponent (Double.fold p)) :
    ∃ q' ∈ connectedComponent p, Double.fold q' = q := by
  obtain ⟨s, rfl⟩ | ⟨s, rfl⟩ := Double.upper_or_lower p
  · exact ⟨Double.upper q, Double.isClosedEmbedding_upper.continuous.image_connectedComponent_subset
      s ⟨q, hq, rfl⟩, rfl⟩
  · exact ⟨Double.lower q, Double.isClosedEmbedding_lower.continuous.image_connectedComponent_subset
      s ⟨q, hq, rfl⟩, rfl⟩

/-- **Finitely many windows** cover a compact set. -/
theorem exists_windows (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w)
    (hJ : ∀ t, IsAlmostComplexStructure (J t)) (hσ : ∀ t, (σ t).IsTamed (J t))
    (hi : ∀ t, (σ t).IsLagrangianEmbedding (𝓡 3) i) (hc : IsClosed (range i)) {K : Set X}
    (hK : IsCompact K) :
    ∃ (m : ℕ) (a κ : Fin m → X → ℝ), (∀ l, IsWeight (a l) (κ l)) ∧ (∀ x ∈ K, ∃ l, κ l x ≠ 0) ∧
      ∀ l t (u : BareMap (range i)) P, (nearly (σ t) (J t) u P).NeBot →
        IsWindow fun x : Unbordered (Double u.carrier) => a l (u.toFun (Double.fold x)) := by
  have := ChartedSpace.locallyCompactSpace E X
  have hwc := hw.contMDiff.continuous
  obtain ⟨K', hK', hKK'⟩ := exists_compact_superset hK
  obtain ⟨U, hU, hUK⟩ := hw.isEmbedding.isOpen_iff.1 (isOpen_interior (s := K'))
  obtain ⟨δ, hδ, hδU⟩ := (hK.image hwc).exists_thickening_subset_open hU (by
    rintro _ ⟨x, hx, rfl⟩
    exact (hUK.symm ▸ hKK' hx : x ∈ w ⁻¹' U))
  obtain ⟨r₀, hr₀, h0⟩ := exists_forall_forall_le_norm_sub hw hc hK'
  obtain ⟨r, hr, hrδ, hrr⟩ : ∃ r > 0, r / 2 ≤ δ ∧ r ≤ r₀ :=
    ⟨min (2 * δ) r₀, lt_min (by linarith) hr₀, by linarith [min_le_left (2 * δ) r₀],
      min_le_right _ _⟩
  let a (x₀ x : X) : ℝ := 24 / r * ‖w x - w x₀‖ - 8
  have ha (x₀ : X) : Continuous (a x₀) := by fun_prop
  obtain ⟨T, hT⟩ := hK.elim_finite_subcover (fun x₀ : K => {x | a x₀ x < -2})
    (fun x₀ => isOpen_lt (ha x₀) continuous_const)
      fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, by norm_num [a]⟩
  have hκ (x₀ x : X) : level (-2) (a x₀) x ≠ 0 ↔ a x₀ x < -2 := by
    refine ⟨fun h => not_le.1 fun h' => h (level_eq_zero h'), fun h => ?_⟩
    exact (lt_max_of_lt_right (lt_min one_pos (by linarith))).ne'
  refine ⟨T.card, fun l => a (T.equivFin.symm l).1, fun l => level (-2) (a (T.equivFin.symm l).1),
    fun l => ⟨ha _, ?_, fun x => ⟨level_nonneg, level_le_one⟩, fun x hx => ((hκ _ x).1 hx).le⟩,
      fun x hx => ?_, fun l t u P hP => ?_⟩
  · exact continuous_const.max (continuous_const.min (continuous_const.sub (ha _)))
  · obtain ⟨x₀, hx₀, h1⟩ := mem_iUnion₂.1 (hT hx)
    refine ⟨T.equivFin ⟨x₀, hx₀⟩, (hκ _ x).2 ?_⟩
    rwa [Equiv.symm_apply_apply]
  · obtain ⟨⟨x₀, hx₀⟩, hl⟩ : ∃ y : K, (T.equivFin.symm l).1 = y := ⟨_, rfl⟩
    simp only [hl]
    have h1 (x : X) : 4 ≤ a x₀ x ↔ r / 2 ≤ ‖w x - w x₀‖ := by
      simp only [a]
      rw [le_sub_iff_add_le, div_mul_eq_mul_div, le_div_iff₀ hr]
      constructor <;> intro h <;> linarith
    refine ⟨(ha x₀).comp (u.continuous_toFun.comp Double.continuous_fold), ?_, fun p => ?_⟩
    · rw [Unbordered.boundary_eq_empty]
      exact fun p hp => hp.elim
    · by_cases h2 : 4 ≤ a x₀ (u.toFun (Double.fold p))
      · exact ⟨p, mem_connectedComponent, h2⟩
      · rw [h1, not_le] at h2
        have h3 : u.toFun (Double.fold p) ∈ K' := interior_subset (hUK ▸ hδU (mem_thickening_iff.2
          ⟨w x₀, mem_image_of_mem w hx₀, by rw [dist_eq_norm]; linarith⟩))
        obtain ⟨q, hq, h4⟩ := h0 (σ t) (J t) (hJ t) (hσ t) (hi t) u P hP _ h3
        obtain ⟨q', hq', rfl⟩ := exists_mem_connectedComponent_double p hq
        refine ⟨q', hq', (h1 _).2 ?_⟩
        have h5 := norm_sub_le_norm_sub_add_norm_sub (w (u.toFun (Double.fold q'))) (w x₀)
          (w (u.toFun (Double.fold p)))
        rw [norm_sub_rev (w x₀)] at h5
        linarith

end BareCurves.Sheets

end
