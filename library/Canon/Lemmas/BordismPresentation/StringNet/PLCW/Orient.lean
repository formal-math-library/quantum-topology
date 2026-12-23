/-
Polygons over the 2-cells of a PLCW decomposition that keep the orientation.
-/
import Canon.Lemmas.BordismPresentation.StringNet.Cells.EdgeSide
import Canon.Lemmas.BordismPresentation.StringNet.Cells.Germ
import Canon.Lemmas.BordismPresentation.StringNet.Cells.RimPath
import Canon.Lemmas.BordismPresentation.StringNet.Chain.Layout
import Canon.Lemmas.BordismPresentation.StringNet.Normal.RimChange
import Canon.Lemmas.BordismPresentation.StringNet.PLCW.Basic
import Canon.Lemmas.PL.SelectionSign

/-!
# Oriented polygons

A piecewise-linear map of the square to an oriented surface that is injective inside keeps the
orientation at every inner point or reverses it at every inner point. So every 2-cell of a PLCW
decomposition has a polygon that keeps the orientation.

## Main results

* `BordismPresentation.StringNets.exists_sign`: one of the two signs at all inner points.
* `BordismPresentation.StringNets.IsCellMap.exists_positive`: a polygon that keeps the orientation.
-/

namespace BordismPresentation.StringNets

open Set Filter Topology BordismPresentation.StringNet
open scoped Manifold

universe s

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] (σ : SurfaceOrientation S)

/-- The map has the sign `ε` at `z`: in every positive chart it is near `z` a selection among affine
maps of sign `ε`. -/
def HasSignAt (ε : ℤˣ) (g : ℂ → S) (z : ℂ) : Prop :=
  ∀ e ∈ σ.charts, g z ∈ e.source → PL.IsSignedAffineSelectionAt ε (id : ℂ → ℂ) (e ∘ g) z

variable {σ}

omit [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] in
/-- The sign in one positive chart is the sign. -/
theorem hasSignAt_of_chart {ε : ℤˣ} {g : ℂ → S} {z : ℂ} (hg : ContinuousAt g z)
    {e : OpenPartialHomeomorph S ℂ} (he : e ∈ σ.charts) (hz : g z ∈ e.source)
    (h : PL.IsSignedAffineSelectionAt ε (id : ℂ → ℂ) (e ∘ g) z) : HasSignAt σ ε g z := by
  classical
  intro e' he' hz'
  obtain ⟨u, hu, A, hA, hAu⟩ := h
  obtain ⟨v, hv, B, hB, hBv⟩ := σ.compatible e he e' he' (g z) ⟨hz, hz'⟩
  refine ⟨u ∩ g ⁻¹' (e.source ∩ e ⁻¹' v), inter_mem hu (hg (inter_mem (e.open_source.mem_nhds hz)
    (e.continuousAt hz hv))), Finset.image₂ (fun b a => b.comp a) B A, ?_, fun y hy => ?_⟩
  · simp only [Finset.mem_image₂]
    rintro _ ⟨b, hb, a, ha, rfl⟩
    have h1 := hA a ha
    have h2 := hB b hb
    simp only [Units.val_one, Int.cast_one, one_mul] at h2
    rw [AffineMap.comp_linear, LinearMap.det_comp, mul_left_comm]
    exact mul_pos h2 h1
  · obtain ⟨a, ha, e1⟩ := hAu y hy.1
    obtain ⟨b, hb, e2⟩ := hBv (e (g y)) hy.2.2
    refine ⟨b.comp a, Finset.mem_image₂_of_mem hb ha, ?_⟩
    simp only [Function.comp_apply, id_eq, AffineMap.coe_comp] at e1 e2 ⊢
    rw [← e1, ← e2, e.left_inv hy.2.1]

/-- A piecewise-linear map of a set read in a chart near one of its points. -/
theorem exists_selection_near {Q : Set ℂ} {g : ℂ → S}
    (hg : PL.IsPLMap 𝓘(ℝ, ℂ) (Q.domRestrict g)) {e : OpenPartialHomeomorph S ℂ}
    (he : e ∈ (PL.plGroupoid 𝓘(ℝ, ℂ)).maximalAtlas S) {z : ℂ} (hz : z ∈ Q)
    (hze : g z ∈ e.source) :
    ∃ W ∈ 𝓝 z, ∃ A : Finset (ℂ →ᵃ[ℝ] ℂ), ∀ y ∈ W ∩ Q,
      g y ∈ e.source ∧ ∃ a ∈ A, e (g y) = a y := by
  obtain ⟨N, hN, A, hA⟩ := hg.2 e he ⟨z, hz⟩ hze
  have hc : ContinuousOn g Q := continuousOn_iff_continuous_domRestrict.2 hg.1
  rw [nhds_subtype_eq_comap, mem_comap] at hN
  obtain ⟨N', hN', hNN⟩ := hN
  obtain ⟨M, hM, hMQ⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
    (hc z hz (e.open_source.mem_nhds hze))
  exact ⟨N' ∩ M, inter_mem hN' hM, A, fun y hy =>
    ⟨hMQ ⟨hy.1.2, hy.2⟩, hA ⟨y, hy.2⟩ (hNN hy.1.1)⟩⟩

omit [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] in
/-- The sign of a map is locally constant. -/
theorem HasSignAt.eventually {ε : ℤˣ} {g : ℂ → S} {O : Set ℂ} (hO : IsOpen O)
    (hg : ContinuousOn g O) {z : ℂ} (hz : z ∈ O) (h : HasSignAt σ ε g z) :
    ∀ᶠ y in 𝓝 z, HasSignAt σ ε g y := by
  obtain ⟨e, he, hze⟩ := σ.exists_chart (g z)
  obtain ⟨u, hu, A, hA, hAu⟩ := h e he hze
  filter_upwards [eventually_mem_nhds_iff.2 hu, hO.mem_nhds hz,
    (hg.continuousAt (hO.mem_nhds hz)).preimage_mem_nhds (e.open_source.mem_nhds hze)]
    with y h1 h2 h3
  exact hasSignAt_of_chart (hg.continuousAt (hO.mem_nhds h2)) he h3 ⟨u, h1, A, hA, hAu⟩

omit [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] in
/-- A map has at most one sign at a point. -/
theorem HasSignAt.unique {ε ε' : ℤˣ} {g : ℂ → S} {z : ℂ} (h : HasSignAt σ ε g z)
    (h' : HasSignAt σ ε' g z) : ε = ε' := by
  obtain ⟨e, he, hze⟩ := σ.exists_chart (g z)
  obtain ⟨u, hu, A, hA, hAu⟩ := h e he hze
  obtain ⟨v, hv, B, hB, hBv⟩ := h' e he hze
  exact PL.HasSignWithinAt.unique (f := e ∘ g) (C := univ)
    ⟨A, hA, by rw [nhdsWithin_univ]; exact mem_of_superset hu hAu⟩
    ⟨B, hB, by rw [nhdsWithin_univ]; exact mem_of_superset hv hBv⟩ (by simp)

/-- An injective piecewise-linear map has a sign at every inner point. -/
theorem exists_hasSignAt {g : ℂ → S} (hg : PL.IsPLMap 𝓘(ℝ, ℂ) (unitSquare.domRestrict g))
    (hinj : InjOn g openUnitSquare) {z : ℂ} (hz : z ∈ openUnitSquare) :
    ∃ ε, HasSignAt σ ε g z := by
  have hsub : openUnitSquare ⊆ unitSquare := fun z hz =>
    ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩
  have hc : ContinuousOn g unitSquare := continuousOn_iff_continuous_domRestrict.2 hg.1
  obtain ⟨e, he, hze⟩ := σ.exists_chart (g z)
  obtain ⟨W, hW, A, hA⟩ := exists_selection_near hg (σ.subset_maximalAtlas he) (hsub hz) hze
  have hO := isOpen_openUnitSquare.mem_nhds hz
  obtain ⟨ε, B, hB, hBe⟩ := PL.exists_hasSignWithinAt (C := univ) (f := e ∘ g) (x := z)
    convex_univ (by simp) (mem_univ z) (u := W ∩ openUnitSquare)
    (by rw [nhdsWithin_univ]; exact inter_mem hW hO)
    (e.continuousOn.comp (hc.mono fun y hy => hsub hy.2) fun y hy => (hA y ⟨hy.1, hsub hy.2⟩).1)
    (fun x hx y hy h => hinj hx.2 hy.2
      (e.injOn (hA x ⟨hx.1, hsub hx.2⟩).1 (hA y ⟨hy.1, hsub hy.2⟩).1 h)) A
    fun y hy => (hA y ⟨hy.1, hsub hy.2⟩).2
  rw [nhdsWithin_univ] at hBe
  exact ⟨ε, hasSignAt_of_chart (hc.continuousAt (mem_of_superset hO hsub)) he hze
    ⟨_, hBe, B, hB, fun y hy => hy⟩⟩

/-- **The orientation of a polygon.** It has one sign inside. -/
theorem exists_sign {g : ℂ → S} (hg : PL.IsPLMap 𝓘(ℝ, ℂ) (unitSquare.domRestrict g))
    (hinj : InjOn g openUnitSquare) :
    ∃ ε, ∀ z ∈ openUnitSquare, HasSignAt σ ε g z := by
  have hc : ContinuousOn g openUnitSquare :=
    (continuousOn_iff_continuous_domRestrict.2 hg.1).mono fun z hz =>
      ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩
  have hopen (ε : ℤˣ) : IsOpen {z | z ∈ openUnitSquare ∧ HasSignAt σ ε g z} :=
    isOpen_iff_mem_nhds.2 fun z hz => inter_mem (isOpen_openUnitSquare.mem_nhds hz.1)
      (hz.2.eventually isOpen_openUnitSquare hc hz.1)
  have hcover : openUnitSquare ⊆ {z | z ∈ openUnitSquare ∧ HasSignAt σ 1 g z} ∪
      {z | z ∈ openUnitSquare ∧ HasSignAt σ (-1) g z} := fun z hz => by
    obtain ⟨ε, hε⟩ := exists_hasSignAt (σ := σ) hg hinj hz
    rcases Int.units_eq_one_or ε with rfl | rfl
    · exact .inl ⟨hz, hε⟩
    · exact .inr ⟨hz, hε⟩
  rcases convex_openUnitSquare.isPreconnected.subset_or_subset (hopen 1) (hopen (-1))
    (disjoint_left.2 fun z h h' => absurd (h.2.unique h'.2) (by decide)) hcover with h | h
  · exact ⟨1, fun z hz => (h hz).2⟩
  · exact ⟨-1, fun z hz => (h hz).2⟩

/-- The points of the square with the coordinates exchanged. -/
noncomputable def swapPoint : ℂ →ᵃ[ℝ] ℂ :=
  (LinearMap.mulLeft ℝ Complex.I ∘ₗ Complex.conjAe.toLinearMap).toAffineMap

theorem swapPoint_apply (z : ℂ) : swapPoint z = ⟨z.im, z.re⟩ := by
  simp [swapPoint, Complex.ext_iff]

theorem det_swapPoint : LinearMap.det swapPoint.linear = -1 := by
  have : swapPoint.linear = LinearMap.mulLeft ℝ Complex.I ∘ₗ Complex.conjAe.toLinearMap := rfl
  rw [this, det_eq_cross]
  simp [cross]

theorem swapPoint_mem {z : ℂ} :
    (swapPoint z ∈ unitSquare ↔ z ∈ unitSquare) ∧
      (swapPoint z ∈ openUnitSquare ↔ z ∈ openUnitSquare) := by
  rw [swapPoint_apply]
  exact ⟨and_comm, and_comm⟩

theorem swapPoint_swapPoint (z : ℂ) : swapPoint (swapPoint z) = z := by
  simp [swapPoint_apply]

/-- The exchange of the coordinates reverses the rim. -/
theorem swapPoint_rim {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : swapPoint (rim t) = rim (1 - t) := by
  rw [swapPoint_apply]
  rcases le_total t (1 / 4) with h | h
  · rw [rim_quarter 0 (x := t) (by norm_num; exact ⟨ht.1, h⟩),
      rim_quarter 3 (x := 1 - t) (by norm_num; constructor <;> linarith [ht.1])]
    simp
    ring
  rcases le_total t (1 / 2) with h' | h'
  · rw [rim_quarter 1 (x := t) (by norm_num; exact ⟨h, h'⟩),
      rim_quarter 2 (x := 1 - t) (by norm_num; constructor <;> linarith)]
    simp
    ring
  rcases le_total t (3 / 4) with h'' | h''
  · rw [rim_quarter 2 (x := t) (by norm_num; exact ⟨h', h''⟩),
      rim_quarter 1 (x := 1 - t) (by norm_num; constructor <;> linarith)]
    simp
    ring
  · rw [rim_quarter 3 (x := t) (by norm_num; exact ⟨h'', ht.2⟩),
      rim_quarter 0 (x := 1 - t) (by norm_num; constructor <;> linarith [ht.2])]
    simp
    ring

/-- A path along an edge with the same values. -/
theorem IsEdgePath.congr {P a : Set S} {γ γ' : ℝ → S} (h : IsEdgePath P a γ)
    (he : EqOn γ' γ (Icc 0 1)) : IsEdgePath P a γ' where
  isPLPath := by
    have : (Icc (0 : ℝ) 1).domRestrict γ' = (Icc (0 : ℝ) 1).domRestrict γ :=
      funext fun t => he t.2
    rw [IsPLPath, this]
    exact h.isPLPath
  injOn := h.injOn.congr (he.mono Ioo_subset_Icc_self).symm
  image_eq := (he.mono Ioo_subset_Icc_self).image_eq.trans h.image_eq
  zero_mem := (he (left_mem_Icc.2 zero_le_one)).symm ▸ h.zero_mem
  one_mem := (he (right_mem_Icc.2 zero_le_one)).symm ▸ h.one_mem

/-- A path along an edge, backwards. -/
theorem IsEdgePath.reverse {P a : Set S} {γ : ℝ → S} (h : IsEdgePath P a γ) :
    IsEdgePath P a fun t => γ (1 - t) where
  isPLPath := isPLPath_reverse h.isPLPath
  injOn t ht u hu e := by
    have := h.injOn ⟨by linarith [ht.2], by linarith [ht.1]⟩ ⟨by linarith [hu.2],
      by linarith [hu.1]⟩ e
    linarith
  image_eq := by
    rw [← h.image_eq]
    refine Subset.antisymm ?_ ?_
    · rintro - ⟨t, ht, rfl⟩
      exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩
    · rintro - ⟨t, ht, rfl⟩
      exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by simp⟩
  zero_mem := by simpa using h.one_mem
  one_mem := by simpa using h.zero_mem

/-- **Every 2-cell has a polygon that keeps the orientation.** -/
theorem IsCellMap.exists_positive {P : Set S} {𝒜 : Set (Set S)} {c : Set S} {n : ℕ} {g : ℂ → S}
    (h : IsCellMap P 𝒜 c n g) :
    ∃ g', IsCellMap P 𝒜 c n g' ∧ ∀ z ∈ openUnitSquare, σ.IsPositiveAt g' z := by
  classical
  obtain ⟨ε, hε⟩ := exists_sign (σ := σ) h.isPLMap h.injOn
  rcases Int.units_eq_one_or ε with rfl | rfl
  · exact ⟨g, h, hε⟩
  have hn : (0 : ℝ) < n := by exact_mod_cast h.pos
  refine ⟨fun z => g (swapPoint z), ⟨h.pos, isPLMap_comp_selection h.isPLMap
    (AffineMap.continuous_of_finiteDimensional swapPoint).continuousOn
    (fun z hz => swapPoint_mem.1.2 hz) {swapPoint} fun z _ => ⟨_, Finset.mem_singleton_self _, rfl⟩,
    fun z hz w hw e => ?_, ?_, fun j => ?_⟩, fun z hz e he hze => ?_⟩
  · have := h.injOn (swapPoint_mem.2.2 hz) (swapPoint_mem.2.2 hw) e
    rw [← swapPoint_swapPoint z, this, swapPoint_swapPoint]
  · rw [← h.image_eq]
    refine Subset.antisymm ?_ ?_
    · rintro - ⟨z, hz, rfl⟩
      exact ⟨_, swapPoint_mem.2.2 hz, rfl⟩
    · rintro - ⟨z, hz, rfl⟩
      exact ⟨_, swapPoint_mem.2.2 hz, by simp only [swapPoint_swapPoint]⟩
  · obtain ⟨a, ha, hp⟩ := h.exists_edge j.rev
    refine ⟨a, ha, hp.reverse.congr fun t ht => ?_⟩
    dsimp only
    rw [swapPoint_rim (side_time_mem j ht)]
    congr 2
    have : ((j.rev : ℕ) : ℝ) = n - 1 - j := by
      rw [Fin.val_rev, Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [this]
    field_simp
    ring
  · obtain ⟨u, hu, A, hA, hAu⟩ := hε _ (swapPoint_mem.2.2 hz) e he hze
    refine ⟨swapPoint ⁻¹' u, (AffineMap.continuous_of_finiteDimensional
      swapPoint).continuousAt.preimage_mem_nhds hu, A.image fun a => a.comp swapPoint,
      fun a ha => ?_, fun y hy => ?_⟩
    · obtain ⟨a, ha', rfl⟩ := Finset.mem_image.1 ha
      have := hA a ha'
      rw [AffineMap.comp_linear, LinearMap.det_comp, det_swapPoint]
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at this ⊢
      linarith
    · obtain ⟨a, ha, e1⟩ := hAu _ hy
      exact ⟨_, Finset.mem_image_of_mem _ ha, e1⟩

end BordismPresentation.StringNets
