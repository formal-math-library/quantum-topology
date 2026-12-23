/-
The manifold structure pulled back along a local homeomorphism.
-/
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# Pulling a manifold structure back along a local homeomorphism

Let `p : E → X` be a local homeomorphism onto a space with charts in a model space `H`.  The
composites of the local inverses of `p` with the charts of `X` are charts of `E`.  If `X` is a
`C^n` manifold, so is `E` with these charts, and `p` is a `C^n` local diffeomorphism.  This is the
manifold structure of a covering space.

## Main definitions and results

* `IsLocalHomeomorph.pullbackChartedSpace`: the charts of `E`.
* `IsLocalHomeomorph.isManifold_pullbackChartedSpace`: they form a `C^n` atlas.
* `IsLocalHomeomorph.isLocalDiffeomorph_pullbackChartedSpace`: the map `p` is a local
  diffeomorphism for the pulled-back structure.
-/

open Set Function

open scoped Manifold Topology

namespace IsLocalHomeomorph

variable {H : Type*} [TopologicalSpace H] {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
  [ChartedSpace H X] {p : E → X}

/-- The charts of `X` pulled back to `E` along a local homeomorphism `p : E → X`: the atlas
consists of the composites of the local inverses of `p` with the charts of `X`.  It is a plain
definition, to be installed locally. -/
@[reducible] noncomputable def pullbackChartedSpace (hp : IsLocalHomeomorph p) :
    ChartedSpace H E where
  atlas := {φ | ∃ (e : OpenPartialHomeomorph E X) (c : OpenPartialHomeomorph X H),
    p = e ∧ c ∈ atlas H X ∧ φ = e.trans c}
  chartAt y := (Classical.choose (hp y)).trans (chartAt H (p y))
  mem_chart_source y := by
    obtain ⟨hy, he⟩ := Classical.choose_spec (hp y)
    refine ⟨hy, ?_⟩
    have h : (Classical.choose (hp y)) y = p y := (congrFun he y).symm
    show (Classical.choose (hp y)) y ∈ (chartAt H (p y)).source
    rw [h]
    exact mem_chart_source H (p y)
  chart_mem_atlas y :=
    ⟨_, _, (Classical.choose_spec (hp y)).2, chart_mem_atlas H (p y), rfl⟩

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {V : Type*} [NormedAddCommGroup V]
  [NormedSpace 𝕜 V] (I : ModelWithCorners 𝕜 V H) (n : WithTop ℕ∞)

/-- A change of pulled-back charts is a restriction of a change of charts of the base. -/
theorem contDiffOn_pullback_transition [IsManifold I n X] {e e' : OpenPartialHomeomorph E X}
    {c c' : OpenPartialHomeomorph X H} (he : p = e) (he' : p = e') (hc : c ∈ atlas H X)
    (hc' : c' ∈ atlas H X) :
    ContDiffOn 𝕜 n (I ∘ ((e.trans c).symm.trans (e'.trans c')) ∘ I.symm)
      (I.symm ⁻¹' ((e.trans c).symm.trans (e'.trans c')).source ∩ range I) := by
  have h : c.symm.trans c' ∈ contDiffGroupoid n I := HasGroupoid.compatible hc hc'
  have h1 : ContDiffOn 𝕜 n (I ∘ (c.symm.trans c') ∘ I.symm)
      (I.symm ⁻¹' (c.symm.trans c').source ∩ range I) :=
    ((mem_groupoid_of_pregroupoid (PG := contDiffPregroupoid n I)).1 h).1
  refine h1.congr_mono ?_ ?_
  · rintro z ⟨hz, -⟩
    have hz' : I.symm z ∈ ((e.trans c).symm.trans (e'.trans c')).source := hz
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      OpenPartialHomeomorph.trans_target, mem_inter_iff, mem_preimage,
      OpenPartialHomeomorph.coe_trans_symm, comp_apply] at hz'
    obtain ⟨⟨hz1, hz2⟩, hz3, hz4⟩ := hz'
    have h2 : e' (e.symm (c.symm (I.symm z))) = c.symm (I.symm z) := by
      rw [← he', he]
      exact e.right_inv hz2
    simp only [comp_apply, OpenPartialHomeomorph.coe_trans, OpenPartialHomeomorph.coe_trans_symm,
      h2]
  · rintro z ⟨hz, hzr⟩
    have hz' : I.symm z ∈ ((e.trans c).symm.trans (e'.trans c')).source := hz
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      OpenPartialHomeomorph.trans_target, mem_inter_iff, mem_preimage,
      OpenPartialHomeomorph.coe_trans_symm, comp_apply] at hz'
    obtain ⟨⟨hz1, hz2⟩, hz3, hz4⟩ := hz'
    have h2 : e' (e.symm (c.symm (I.symm z))) = c.symm (I.symm z) := by
      rw [← he', he]
      exact e.right_inv hz2
    rw [h2] at hz4
    exact ⟨⟨hz1, hz4⟩, hzr⟩

/-- **The pulled-back charts form a `C^n` atlas.**  If `X` is a `C^n` manifold and `p : E → X`
is a local homeomorphism, then `E` with the charts `IsLocalHomeomorph.pullbackChartedSpace` is a
`C^n` manifold. -/
theorem isManifold_pullbackChartedSpace [IsManifold I n X] (hp : IsLocalHomeomorph p) :
    @IsManifold 𝕜 _ V _ _ H _ I n E _ hp.pullbackChartedSpace := by
  let _ : ChartedSpace H E := hp.pullbackChartedSpace
  refine @IsManifold.mk 𝕜 _ V _ _ H _ I n E _ _ ⟨?_⟩
  rintro _ _ ⟨e, c, he, hc, rfl⟩ ⟨e', c', he', hc', rfl⟩
  refine (mem_groupoid_of_pregroupoid (PG := contDiffPregroupoid n I)).2 ⟨?_, ?_⟩
  · exact contDiffOn_pullback_transition I n he he' hc hc'
  · exact contDiffOn_pullback_transition I n he' he hc' hc

/-- **The projection is a local diffeomorphism.**  A local homeomorphism `p : E → X` onto a
`C^n` manifold is a `C^n` local diffeomorphism when `E` carries the pulled-back charts. -/
theorem isLocalDiffeomorph_pullbackChartedSpace [IsManifold I n X] (hp : IsLocalHomeomorph p) :
    @IsLocalDiffeomorph 𝕜 _ V _ _ V _ _ H _ H _ I I E _ hp.pullbackChartedSpace X _ _ n p := by
  let _ : ChartedSpace H E := hp.pullbackChartedSpace
  have : IsManifold I n E := hp.isManifold_pullbackChartedSpace I n
  intro y
  obtain ⟨e, hy, he⟩ := hp y
  -- the local inverse through `y`, cut down to the domain of the chart at `p y`
  set c := chartAt H (p y) with hc
  have hcat : c ∈ atlas H X := chart_mem_atlas H (p y)
  set χ : OpenPartialHomeomorph E X := e.trans (OpenPartialHomeomorph.ofSet c.source c.open_source)
    with hχ
  have hχp : ∀ z, χ z = p z := fun z => by
    rw [hχ, he]
    rfl
  have hsrc : χ.source = (e.trans c).source := by
    rw [hχ, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_source,
      OpenPartialHomeomorph.ofSet_source]
  have htgt : χ.target = e.target ∩ c.source := by
    rw [hχ, OpenPartialHomeomorph.trans_target]
    exact inter_comm _ _
  have hχsymm : ∀ x, χ.symm x = e.symm x := fun x => rfl
  have hmemE : e.trans c ∈ IsManifold.maximalAtlas I n E :=
    IsManifold.subset_maximalAtlas ⟨e, c, he, hcat, rfl⟩
  have hmemX : c ∈ IsManifold.maximalAtlas I n X := IsManifold.subset_maximalAtlas hcat
  have h1 : ContMDiffOn I I n χ χ.source := by
    rw [hsrc]
    refine (contMDiffOn_iff_of_mem_maximalAtlas' hmemE hmemX subset_rfl ?_).2 ?_
    · intro z hz
      rw [hχp, he]
      exact hz.2
    · refine contDiffOn_id.congr ?_
      rintro _ ⟨z, hz, rfl⟩
      simp only [comp_apply, OpenPartialHomeomorph.extend_left_inv _ hz, hχp, id_eq]
      rw [he]
      rfl
  have h2 : ContMDiffOn I I n χ.symm χ.target := by
    rw [htgt]
    refine (contMDiffOn_iff_of_mem_maximalAtlas' hmemX hmemE ?_ ?_).2 ?_
    · exact inter_subset_right
    · rintro x ⟨hx1, hx2⟩
      refine ⟨e.map_target hx1, ?_⟩
      show e (e.symm x) ∈ c.source
      rw [e.right_inv hx1]
      exact hx2
    · refine contDiffOn_id.congr ?_
      rintro _ ⟨x, ⟨hx1, hx2⟩, rfl⟩
      simp only [comp_apply, OpenPartialHomeomorph.extend_left_inv _ hx2, id_eq, hχsymm]
      show I (c (e (e.symm x))) = I (c x)
      rw [e.right_inv hx1]
  have hyχ : y ∈ χ.source := by
    rw [hsrc]
    refine ⟨hy, ?_⟩
    show e y ∈ c.source
    rw [← he]
    exact mem_chart_source H (p y)
  exact ⟨{ toPartialEquiv := χ.toPartialEquiv
           open_source := χ.open_source
           open_target := χ.open_target
           contMDiffOn_toFun := h1
           contMDiffOn_invFun := h2 }, hyχ, fun z _ => (hχp z).symm⟩

end IsLocalHomeomorph
