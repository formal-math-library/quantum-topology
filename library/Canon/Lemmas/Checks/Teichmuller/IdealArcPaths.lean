import Canon.Lemmas.Teichmuller.Penner.IsotopyEdge
import Canon.Teichmuller.IdealArc

/-!
# Ideal arcs as paths between punctures

Kashaev (p. 3) takes an ideal arc to be a path in a closed surface that runs between two punctures,
and an ideal triangulation to be a set of ideal arcs that come from disjoint simple ones. The
library describes an ideal arc inside the punctured surface, by an embedded line.

## Main results

* `Checks.isIdealArc_iff_exists_path`: ideal arcs are the simple paths of the closed surface that
  run between punctures and do not bound a disc free of punctures.
* `Checks.isIdealArc_edgeSet`: an ideal triangulation consists of ideal arcs.
-/

open Filter Set Topology unitInterval

namespace Checks

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar}

/-- The real line, put into the unit interval, is dense. -/
theorem isDenseInducing_sigmoid : IsDenseInducing unitInterval.sigmoid where
  toIsInducing := isEmbedding_sigmoid.isInducing
  dense x := by
    rw [range_sigmoid, closure_Ioo zero_ne_one]
    exact ⟨x.2.1, x.2.2⟩

/-- Real numbers whose images in the unit interval tend to `0` tend to minus infinity. -/
theorem comap_sigmoid_zero_le : comap unitInterval.sigmoid (𝓝 0) ≤ atBot :=
  atBot_basis.ge_iff.2 fun M _ => ⟨Iio (unitInterval.sigmoid M), Iio_mem_nhds (sigmoid_pos M),
    fun _ hx => (sigmoid_lt_iff.1 hx).le⟩

/-- Real numbers whose images in the unit interval tend to `1` tend to infinity. -/
theorem comap_sigmoid_one_le : comap unitInterval.sigmoid (𝓝 1) ≤ atTop :=
  atTop_basis.ge_iff.2 fun M _ => ⟨Ioi (unitInterval.sigmoid M), Ioi_mem_nhds (sigmoid_lt_one M),
    fun _ hx => (sigmoid_lt_iff.1 hx).le⟩

/-- A path that stays in the surface in between passes through the closure of this part. -/
theorem range_eq_closure_image [T2Space Sbar] {P Q : Sbar} (γ : Path P Q) :
    range γ = closure (γ '' Ioo 0 1) := by
  rw [γ.continuous.isClosedMap.closure_image_eq_of_continuous γ.continuous, closure_Ioo zero_ne_one,
    show Icc (0 : I) 1 = univ from eq_univ_of_forall fun x => ⟨x.2.1, x.2.2⟩, image_univ]

/-- **Ideal arcs as paths.** The part of a punctured surface that a simple path between punctures
sweeps out is an ideal arc if the path bounds no disc free of punctures, and all ideal arcs arise
in this way. -/
theorem isIdealArc_iff_exists_path [T3Space Sbar] (hι : IsEmbedding ι) (A : Set S) :
    Teichmuller.IsIdealArc ι A ↔ ∃ (P Q : Sbar) (γ : Path P Q), P ∉ range ι ∧ Q ∉ range ι ∧
      InjOn γ (Ioo 0 1) ∧ γ '' Ioo 0 1 = ι '' A ∧
      ¬ ∃ d : C(Metric.closedBall (0 : ℂ) 1, Sbar), IsEmbedding d ∧
        d '' {z | ‖(z : ℂ)‖ = 1} = range γ ∧ d '' {z | ‖(z : ℂ)‖ < 1} ⊆ range ι := by
  constructor
  · rintro ⟨a, ha, rfl, ⟨P, hP, hP'⟩, ⟨Q, hQ, hQ'⟩, hd⟩
    have hc : Continuous fun t => ι (a t) := hι.continuous.comp a.continuous
    let γ : Path P Q :=
      { toFun := isDenseInducing_sigmoid.extend fun t => ι (a t)
        continuous_toFun := isDenseInducing_sigmoid.continuous_extend fun x => by
          rcases eq_or_ne x 0 with rfl | h0
          · exact ⟨P, hP'.mono_left comap_sigmoid_zero_le⟩
          rcases eq_or_ne x 1 with rfl | h1
          · exact ⟨Q, hQ'.mono_left comap_sigmoid_one_le⟩
          obtain ⟨t, rfl⟩ : x ∈ range unitInterval.sigmoid := by
            rw [range_sigmoid]
            exact ⟨unitInterval.pos_iff_ne_zero.2 h0, unitInterval.lt_one_iff_ne_one.2 h1⟩
          exact ⟨ι (a t), isDenseInducing_sigmoid.nhds_eq_comap t ▸ hc.tendsto t⟩
        source' := isDenseInducing_sigmoid.extend_eq_of_tendsto
          (hP'.mono_left comap_sigmoid_zero_le)
        target' := isDenseInducing_sigmoid.extend_eq_of_tendsto
          (hQ'.mono_left comap_sigmoid_one_le) }
    have hγ (t : ℝ) : γ (unitInterval.sigmoid t) = ι (a t) :=
      isDenseInducing_sigmoid.extend_eq hc t
    have himage : γ '' Ioo 0 1 = ι '' range a := by
      rw [← range_sigmoid, ← range_comp, ← range_comp]
      exact congrArg range (funext hγ)
    refine ⟨P, Q, γ, hP, hQ, ?_, himage, ?_⟩
    · rw [← range_sigmoid]
      rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ h
      rw [hγ, hγ] at h
      rw [ha.injective (hι.injective h)]
    · rwa [range_eq_closure_image, himage]
  · rintro ⟨P, Q, γ, hP, hQ, hinj, himage, hd⟩
    have hmem (t : ℝ) : γ (unitInterval.sigmoid t) ∈ ι '' A :=
      himage ▸ mem_image_of_mem γ (range_sigmoid ▸ mem_range_self t)
    choose a haA ha using hmem
    have hpre (x : I) : x ∈ Ioo 0 1 → γ x ∈ range ι := fun hx =>
      image_subset_range _ _ (himage ▸ mem_image_of_mem γ hx)
    have hinj' : Function.Injective ((range ι).restrictPreimage γ) := fun x y h => by
      have hmem (z : γ ⁻¹' range ι) : z.1 ∈ Ioo 0 1 :=
        ⟨unitInterval.pos_iff_ne_zero.2 fun h => hP (by simpa [h] using z.2),
          unitInterval.lt_one_iff_ne_one.2 fun h => hQ (by simpa [h] using z.2)⟩
      exact Subtype.ext (hinj (hmem x) (hmem y) (congrArg Subtype.val h))
    have hemb : IsEmbedding fun t => ι (a t) := by
      have h := IsEmbedding.subtypeVal.comp ((IsClosedEmbedding.of_continuous_injective_isClosedMap
        γ.continuous.restrictPreimage hinj'
        (γ.continuous.isClosedMap.restrictPreimage _)).isEmbedding.comp
          (isEmbedding_sigmoid.codRestrict (γ ⁻¹' range ι) fun t =>
            hpre _ (range_sigmoid ▸ mem_range_self t)))
      exact (funext ha : (fun t => ι (a t)) = _) ▸ h
    have hcont : Continuous a := hι.continuous_iff.2 hemb.continuous
    refine ⟨⟨a, hcont⟩, .of_comp hcont hι.continuous hemb,
      (range_subset_iff.2 haA).antisymm fun x hx => ?_, ⟨P, hP, ?_⟩, ⟨Q, hQ, ?_⟩, ?_⟩
    · obtain ⟨y, hy, hxy⟩ : ι x ∈ γ '' Ioo 0 1 := himage ▸ mem_image_of_mem ι hx
      obtain ⟨t, rfl⟩ : y ∈ range unitInterval.sigmoid := range_sigmoid ▸ hy
      exact ⟨t, hι.injective ((ha t).trans hxy)⟩
    · simpa [ha, Function.comp_def] using (γ.continuous.tendsto 0).comp tendsto_sigmoid_atBot
    · simpa [ha, Function.comp_def] using (γ.continuous.tendsto 1).comp tendsto_sigmoid_atTop
    · rwa [← himage, ← range_eq_closure_image]

/-- **An ideal triangulation consists of ideal arcs.** -/
theorem isIdealArc_edgeSet {g n : ℕ} (hS : Surface.IsPuncturedSurface ι g n) {F E : Type*}
    (T : Surface.IdealTriangulation S F E) (e : E) : Teichmuller.IsIdealArc ι (T.edgeSet e) := by
  obtain ⟨a, ha, hr, h0, h1⟩ := T.exists_embedding_edgeSet hS e
  exact ⟨a, ha, hr, h0, h1, T.not_exists_disc_edgeSet hS e⟩

end Checks
