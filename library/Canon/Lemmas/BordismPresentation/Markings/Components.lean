/-
The pieces of a surface cut along curves of a marking, and where its curves and seams lie.
-/
import Canon.Surface.MarkingComplex
import Canon.Lemmas.BordismPresentation.GenusZero.Equivariance
import Canon.Lemmas.Surface.Curve
import Canon.Lemmas.Surface.BoundaryCount
import Canon.Lemmas.Surface.PlanarSubset
import Canon.Lemmas.Surface.HalfTwistModel

/-!
# Pieces of a marked surface

An adapted set is open and connected; a curve, a chosen point, a pair of pants and a seam of the
marking lie in it or avoid it.  A seam lies in one pair of pants and the distinguished points,
and the seams meeting an adapted set are those of the pairs of pants inside it.

## Main results

* `BordismPresentation.Markings.IsPants`: the pairs of pants of a marking.
* `BordismPresentation.Markings.IsPants.subset_or_disjoint`
* `BordismPresentation.Markings.mem_seamsIn_iff_exists_isPants`
* `BordismPresentation.Markings.exists_isPants_subset`
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter

noncomputable section

namespace BordismPresentation.Markings

open Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {X : ESurface I S} {M : Marking X}

/-- The interior of the surface off the curves in `D`. -/
def region (I : ModelWithCorners ℝ E H) (D : Set (Set S)) : Set S :=
  (I.boundary S ∪ ⋃₀ D)ᶜ

omit [IsManifold I ∞ S] in
/-- Membership in the interior off the curves. -/
theorem mem_region {D : Set (Set S)} {x : S} :
    x ∈ region I D ↔ x ∉ I.boundary S ∧ ∀ c ∈ D, x ∉ c := by
  simp [region]

omit [IsManifold I ∞ S] in
/-- More curves leave a smaller region. -/
theorem region_anti {D D' : Set (Set S)} (h : D ⊆ D') : region I D' ⊆ region I D := fun _ hx =>
  mem_region.2 ⟨(mem_region.1 hx).1, fun c hc => (mem_region.1 hx).2 c (h hc)⟩

section Components

variable {D D' : Set (Set S)} {U V : Set S}

omit [IsManifold I ∞ S] in
/-- A piece lies in the interior off the curves. -/
theorem subset_region (hU : IsCutComponent I D U) : U ⊆ region I D := by
  obtain ⟨x, -, rfl⟩ := hU
  exact connectedComponentIn_subset _ _

omit [IsManifold I ∞ S] in
/-- A piece is connected. -/
theorem isConnected_of_isCutComponent (hU : IsCutComponent I D U) : IsConnected U := by
  obtain ⟨x, hx, rfl⟩ := hU
  exact isConnected_connectedComponentIn_iff.2 hx

omit [IsManifold I ∞ S] in
/-- A piece is the component of each of its points. -/
theorem eq_connectedComponentIn_of_mem (hU : IsCutComponent I D U) {y : S} (hy : y ∈ U) :
    U = connectedComponentIn (region I D) y := by
  obtain ⟨x, -, rfl⟩ := hU
  exact connectedComponentIn_eq hy

omit [IsManifold I ∞ S] in
/-- A preconnected set off the curves which meets a piece lies in it. -/
theorem subset_of_isPreconnected (hU : IsCutComponent I D U) {s : Set S}
    (hs : IsPreconnected s) (hsD : s ⊆ region I D) (hne : (s ∩ U).Nonempty) : s ⊆ U := by
  obtain ⟨y, hys, hyU⟩ := hne
  rw [eq_connectedComponentIn_of_mem hU hyU]
  exact hs.subset_connectedComponentIn hys hsD

omit [IsManifold I ∞ S] in
/-- A piece cut by more curves lies in one cut by fewer, or is disjoint from it. -/
theorem subset_or_disjoint_of_subset (hD : D ⊆ D') (hU : IsCutComponent I D U)
    (hV : IsCutComponent I D' V) : V ⊆ U ∨ Disjoint V U := by
  rcases eq_empty_or_nonempty (V ∩ U) with h | h
  · exact Or.inr (disjoint_iff_inter_eq_empty.2 h)
  · exact Or.inl (subset_of_isPreconnected hU (isConnected_of_isCutComponent hV).isPreconnected
      ((subset_region hV).trans (region_anti hD)) h)

omit [IsManifold I ∞ S] in
/-- Two pieces cut by the same curves are equal or disjoint. -/
theorem eq_or_disjoint (hU : IsCutComponent I D U) (hV : IsCutComponent I D V) :
    V = U ∨ Disjoint V U := by
  rcases subset_or_disjoint_of_subset (Subset.refl D) hU hV with h | h
  · refine Or.inl (h.antisymm ?_)
    obtain ⟨y, hy⟩ := (isConnected_of_isCutComponent hV).nonempty
    exact subset_of_isPreconnected hV (isConnected_of_isCutComponent hU).isPreconnected
      (subset_region hU) ⟨y, h hy, hy⟩
  · exact Or.inr h

end Components

/-- A surface with charts in a convex subset of a normed space is locally connected. -/
theorem locallyConnectedSpace (I : ModelWithCorners ℝ E H) (S : Type*) [TopologicalSpace S]
    [ChartedSpace H S] : LocallyConnectedSpace S := by
  have : LocallyPathConnectedSpace (range I) := I.convex_range.locallyPathConnectedSpace
  have : LocallyConnectedSpace H :=
    I.isClosedEmbedding.isEmbedding.toHomeomorph.locallyConnectedSpace
  exact ChartedSpace.locallyConnectedSpace H S

/-- The curves of a marking are closed. -/
theorem isClosed_curve (M : Marking X) {c : Set S} (hc : c ∈ M.curves) : IsClosed c := by
  have := X.t2Space
  exact (M.isSimpleClosedCurve c hc).isCompact.isClosed

/-- The interior off curves of a marking is open. -/
theorem isOpen_region (M : Marking X) {D : Set (Set S)} (hD : D ⊆ M.curves) :
    IsOpen (region I D) := by
  refine ((ModelWithCorners.isClosed_boundary (I := I) (M := S) (n := ∞) (by simp)).union
    ?_).isOpen_compl
  rw [sUnion_eq_biUnion]
  exact (M.finite_curves.subset hD).isClosed_biUnion fun c hc => isClosed_curve M (hD hc)

/-- A piece cut by curves of a marking is open. -/
theorem isOpen_of_isCutComponent (M : Marking X) {D : Set (Set S)} {U : Set S}
    (hD : D ⊆ M.curves) (hU : IsCutComponent I D U) : IsOpen U := by
  obtain ⟨x, -, rfl⟩ := hU
  have := locallyConnectedSpace I S
  exact (isOpen_region M hD).connectedComponentIn

/-- An adapted set is open. -/
theorem isOpen_of_isAdapted {U : Set S} (h : M.IsAdapted U) : IsOpen U := by
  obtain ⟨D, hD, hU⟩ := h
  exact isOpen_of_isCutComponent M hD hU

/-- An adapted set contains no boundary point. -/
theorem notMem_boundary_of_isAdapted {U : Set S} (h : M.IsAdapted U) {x : S} (hx : x ∈ U) :
    x ∉ I.boundary S := by
  obtain ⟨D, -, hU⟩ := h
  exact (mem_region.1 (subset_region hU hx)).1

/-- A curve of a marking lies in an adapted set or avoids it. -/
theorem curve_subset_or_disjoint {U : Set S} (h : M.IsAdapted U) {c : Set S}
    (hc : c ∈ M.curves) : c ⊆ U ∨ Disjoint c U := by
  obtain ⟨D, hD, hU⟩ := h
  by_cases hcD : c ∈ D
  · exact Or.inr (disjoint_left.2 fun x hxc hxU => (mem_region.1 (subset_region hU hxU)).2
      c hcD hxc)
  rcases eq_empty_or_nonempty (c ∩ U) with he | hne
  · exact Or.inr (disjoint_iff_inter_eq_empty.2 he)
  refine Or.inl (subset_of_isPreconnected hU
    (M.isSimpleClosedCurve c hc).isConnected.isPreconnected (fun x hx => mem_region.2
      ⟨disjoint_left.1 (M.disjoint_boundary c hc) hx, fun d hd => ?_⟩) hne)
  exact disjoint_left.1 (M.pairwise_disjoint hc (hD hd) fun e => hcD (e ▸ hd)) hx

/-- A set is a pair of pants of a marking: a piece cut off by all its curves. -/
def IsPants (M : Marking X) (P : Set S) : Prop :=
  IsCutComponent I M.curves P

/-- The piece of a point off the curves and the boundary. -/
theorem exists_isPants_mem (M : Marking X) {x : S} (hx : x ∈ region I M.curves) :
    ∃ P, IsPants M P ∧ x ∈ P :=
  ⟨_, ⟨x, hx, rfl⟩, mem_connectedComponentIn hx⟩

/-- Every pair of pants carries a chart, with seams. -/
theorem IsPants.exists_chart {P : Set S} (hP : IsPants M P) :
    ∃ (φ : ℂ → S) (T : Set (Set ℂ)),
      IsPieceChart X M.curves (M.points ∪ X.markedPoints) 2 Planar.pantsHoles φ ∧
        φ '' Planar.openHoledDisc 2 Planar.pantsHoles = P ∧ Planar.IsPantsSeams T ∧
        seamsIn M.seams P = (fun s => φ '' s) '' T := by
  obtain ⟨y, hy⟩ := (isConnected_of_isCutComponent hP).nonempty
  obtain ⟨φ, T, hφ, hyφ, hT, hs⟩ := M.exists_pants y (subset_region hP hy)
  have he : φ '' Planar.openHoledDisc 2 Planar.pantsHoles = P :=
    (eq_connectedComponentIn_of_mem hφ.2.2.1 hyφ).trans
      (eq_connectedComponentIn_of_mem hP hy).symm
  exact ⟨φ, T, hφ, he, hT, he ▸ hs⟩

/-- A pair of pants is adapted. -/
theorem IsPants.isAdapted {P : Set S} (hP : IsPants M P) : M.IsAdapted P :=
  ⟨M.curves, Subset.rfl, hP⟩

/-- A pair of pants lies in an adapted set or avoids it. -/
theorem IsPants.subset_or_disjoint {P U : Set S} (hP : IsPants M P) (hU : M.IsAdapted U) :
    P ⊆ U ∨ Disjoint P U := by
  obtain ⟨D, hD, hU⟩ := hU
  exact subset_or_disjoint_of_subset hD hU hP

/-- A point of a curve has points off all curves and off the boundary arbitrarily near. -/
theorem mem_closure_region (M : Marking X) {x : S} (hx : x ∉ I.boundary S) :
    x ∈ closure (region I M.curves) := by
  have := X.t2Space
  classical
  have key : ∀ D : Set (Set S), D.Finite → D ⊆ M.curves → x ∈ closure (region I D) := by
    intro D hD
    induction D, hD using Set.Finite.induction_on with
    | empty => exact fun _ =>
      subset_closure (mem_region.2 ⟨hx, fun c hc => absurd hc (notMem_empty c)⟩)
    | @insert c D _ _ ih =>
      intro hsub
      have hD : D ⊆ M.curves := (subset_insert c D).trans hsub
      rw [mem_closure_iff_nhds]
      intro W hW
      obtain ⟨W', hW'W, hW'o, hxW'⟩ := _root_.mem_nhds_iff.1 hW
      obtain ⟨y, hyW, hy⟩ := mem_closure_iff_nhds.1 (ih hD) W' (hW'o.mem_nhds hxW')
      obtain ⟨γ, hγ, hγc⟩ := M.isSimpleClosedCurve c (hsub (mem_insert c D))
      have hyp : IsPlanarAt y := isPlanarAt_of_isInteriorPoint I X.finrank_eq_two
        ((I.isInteriorPoint_iff_not_isBoundaryPoint y).2 (mem_region.1 hy).1)
      obtain ⟨z, hz, hzc⟩ := not_subset.1 <| hyp.not_subset_range
        ((hW'o.inter (isOpen_region M hD)).mem_nhds ⟨hyW, hy⟩) hγ
      refine ⟨z, hW'W hz.1, mem_region.2 ⟨(mem_region.1 hz.2).1, ?_⟩⟩
      rintro d (rfl | hd)
      · exact hγc ▸ hzc
      · exact (mem_region.1 hz.2).2 d hd
  exact key M.curves M.finite_curves Subset.rfl

/-- An adapted set contains a pair of pants. -/
theorem exists_isPants_subset {U : Set S} (h : M.IsAdapted U) : ∃ P, IsPants M P ∧ P ⊆ U := by
  obtain ⟨D, hD, hU⟩ := h
  obtain ⟨x, hx⟩ := (isConnected_of_isCutComponent hU).nonempty
  obtain ⟨z, hzU, hz⟩ := mem_closure_iff_nhds.1
    (mem_closure_region M (mem_region.1 (subset_region hU hx)).1) U
    ((isOpen_of_isCutComponent M hD hU).mem_nhds hx)
  obtain ⟨P, hP, hzP⟩ := exists_isPants_mem M hz
  exact ⟨P, hP, (subset_or_disjoint_of_subset hD hU hP).resolve_right fun hd =>
    disjoint_left.1 hd hzP hzU⟩

/-- An arc of the standard pair of pants lies in the interior and its two ends, and both ends are
limits of its interior points. -/
theorem isPantsArc_ends {A : Set ℂ} {p q : ℂ} (h : Planar.IsPantsArc A p q) :
    A ⊆ Planar.openHoledDisc 2 Planar.pantsHoles ∪ {p, q} ∧
      A ⊆ closure (A ∩ Planar.openHoledDisc 2 Planar.pantsHoles) := by
  obtain ⟨γ, hγ, rfl, h0, h1, hi⟩ := h
  refine ⟨?_, ?_⟩
  · rintro _ ⟨t, rfl⟩
    by_cases ht0 : t = 0
    · exact Or.inr (Or.inl (ht0 ▸ h0))
    by_cases ht1 : t = 1
    · exact Or.inr (Or.inr (ht1 ▸ h1))
    exact Or.inl (hi t ht0 ht1)
  · rintro _ ⟨t, rfl⟩
    have hd : t ∈ closure {u : unitInterval | u ≠ 0 ∧ u ≠ 1} := by
      refine closure_mono (s := ({0, 1} : Set unitInterval)ᶜ) (fun u hu => ?_) ?_
      · simpa [not_or] using hu
      · have : Dense ({0, 1} : Set unitInterval)ᶜ := by
          rw [show ({0, 1} : Set unitInterval)ᶜ = ({0}ᶜ : Set unitInterval) ∩ {1}ᶜ by ext; simp]
          exact (dense_compl_singleton _).inter_of_isOpen_left (dense_compl_singleton _)
            isOpen_compl_singleton
        exact this t
    refine closure_mono ?_ (image_closure_subset_closure_image hγ.continuous ⟨t, hd, rfl⟩)
    rintro _ ⟨u, ⟨hu0, hu1⟩, rfl⟩
    exact ⟨mem_range_self u, hi u hu0 hu1⟩

/-- A seam of the standard pair of pants has interior points, lies in the interior and the
lowest points of the circles, and is the closure of its interior points. -/
theorem isPantsSeams_subset {T : Set (Set ℂ)} (hT : Planar.IsPantsSeams T) {A : Set ℂ}
    (hA : A ∈ T) :
    A ⊆ Planar.openHoledDisc 2 Planar.pantsHoles ∪ Planar.vertices 2 Planar.pantsHoles ∧
      A ⊆ closure (A ∩ Planar.openHoledDisc 2 Planar.pantsHoles) ∧ A.Nonempty := by
  obtain ⟨A₁, B₁, C₁, h1, h2, h3, -, -, -, rfl⟩ := hT
  have key : ∀ {A : Set ℂ} {p q : ℂ}, Planar.IsPantsArc A p q →
      p ∈ Planar.vertices 2 Planar.pantsHoles → q ∈ Planar.vertices 2 Planar.pantsHoles →
      A ⊆ Planar.openHoledDisc 2 Planar.pantsHoles ∪ Planar.vertices 2 Planar.pantsHoles ∧
        A ⊆ closure (A ∩ Planar.openHoledDisc 2 Planar.pantsHoles) ∧ A.Nonempty := by
    intro A p q h hp hq
    obtain ⟨ha, hb⟩ := isPantsArc_ends h
    refine ⟨ha.trans (union_subset_union_right _ ?_), hb, ?_⟩
    · rintro z (rfl | rfl)
      exacts [hp, hq]
    · obtain ⟨γ, -, rfl, -⟩ := h
      exact range_nonempty γ
  have hv : Planar.leftPoint ∈ Planar.vertices 2 Planar.pantsHoles ∧
      Planar.rightPoint ∈ Planar.vertices 2 Planar.pantsHoles ∧
      Planar.outerPoint ∈ Planar.vertices 2 Planar.pantsHoles := by
    simp [PantsModel.vertices_eq]
  rcases hA with rfl | rfl | rfl
  exacts [key h1 hv.1 hv.2.1, key h2 hv.1 hv.2.2, key h3 hv.2.1 hv.2.2]

/-- Seams read in a chart of a pair of pants lie in the pair of pants and the distinguished
points, and are in the closure of their points in the pair of pants. -/
theorem chart_seam {P : Set S} {D : Set (Set S)} {V : Set S} {φ : ℂ → S} {T : Set (Set ℂ)}
    (hφ : IsPieceChart X D V 2 Planar.pantsHoles φ)
    (hP : φ '' Planar.openHoledDisc 2 Planar.pantsHoles = P) (hT : Planar.IsPantsSeams T)
    {s : Set ℂ} (hs : s ∈ T) :
    φ '' s ⊆ P ∪ V ∧ φ '' s ⊆ closure (φ '' s ∩ P) ∧ (φ '' s ∩ P).Nonempty := by
  obtain ⟨hin, hcl, hne⟩ := isPantsSeams_subset hT hs
  have hv : Planar.vertices 2 Planar.pantsHoles ⊆ Planar.holedDisc 2 Planar.pantsHoles :=
    fun z hz => PantsModel.carrier_eq ▸ (PantsModel.vertices_subset hz).1
  have hsub : s ⊆ Planar.holedDisc 2 Planar.pantsHoles :=
    hin.trans (union_subset (openHoledDisc_subset 2 _) hv)
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    rcases hin hz with h | h
    · exact Or.inl (hP ▸ mem_image_of_mem φ h)
    · exact Or.inr (hφ.2.2.2.2.2 h)
  · rintro _ ⟨z, hz, rfl⟩
    refine ((hφ.1.mono hsub z hz).mono inter_subset_left).mem_closure_image (hcl hz) |>
      closure_mono ?_
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨mem_image_of_mem φ hw.1, hP ▸ mem_image_of_mem φ hw.2⟩
  · obtain ⟨z, hz⟩ := hne
    have h := hcl hz
    obtain ⟨w, hw⟩ : (s ∩ Planar.openHoledDisc 2 Planar.pantsHoles).Nonempty :=
      closure_nonempty_iff.1 ⟨z, h⟩
    exact ⟨φ w, mem_image_of_mem φ hw.1, hP ▸ mem_image_of_mem φ hw.2⟩

/-- The distinguished points are off the interior off the curves. -/
theorem notMem_region_of_mem_vertices (M : Marking X) {x : S}
    (hx : x ∈ M.points ∪ X.markedPoints) : x ∉ region I M.curves := by
  intro h
  rcases hx with hx | hx
  · obtain ⟨c, hc, hxc⟩ := M.points_subset hx
    exact (mem_region.1 h).2 c hc hxc
  · exact (mem_region.1 h).1 (X.markedPoints_subset hx)

/-- A seam which meets a pair of pants lies in it and the distinguished points, all in the
closure of its part inside. -/
theorem seam_pants {P : Set S} (hP : IsPants M P) {A : Set S} (hA : A ∈ seamsIn M.seams P) :
    A ⊆ P ∪ (M.points ∪ X.markedPoints) ∧ A ⊆ closure (A ∩ P) := by
  obtain ⟨φ, T, hφ, hφP, hT, hs⟩ := hP.exists_chart
  rw [hs] at hA
  obtain ⟨s, hsT, rfl⟩ := hA
  exact ⟨(chart_seam hφ hφP hT hsT).1, (chart_seam hφ hφP hT hsT).2.1⟩

/-- A seam meets exactly one pair of pants. -/
theorem existsUnique_pants_of_seam (M : Marking X) {A : Set S} (hA : A ∈ M.seams) :
    ∃! P, IsPants M P ∧ (A ∩ P).Nonempty := by
  obtain ⟨x, hxA, hx⟩ := M.seam_meets A hA
  obtain ⟨P, hP, hxP⟩ := exists_isPants_mem M (show x ∈ region I M.curves from hx)
  refine ⟨P, ⟨hP, x, hxA, hxP⟩, ?_⟩
  rintro Q ⟨hQ, y, hyA, hyQ⟩
  rcases (seam_pants hP ⟨hA, x, hxA, hxP⟩).1 hyA with h | h
  · exact (eq_or_disjoint hP hQ).resolve_right fun hd => disjoint_left.1 hd hyQ h
  · exact absurd (subset_region hQ hyQ) (notMem_region_of_mem_vertices M h)

/-- The seams which meet an adapted set are those of the pairs of pants inside it. -/
theorem mem_seamsIn_iff_exists_isPants {U : Set S} (hU : M.IsAdapted U) {A : Set S} :
    A ∈ seamsIn M.seams U ↔ ∃ P, IsPants M P ∧ P ⊆ U ∧ A ∈ seamsIn M.seams P := by
  refine ⟨fun ⟨hA, y, hyA, hyU⟩ => ?_, fun ⟨P, _, hPU, hA, y, hy⟩ => ⟨hA, y, hy.1, hPU hy.2⟩⟩
  obtain ⟨P, ⟨hP, hne⟩, -⟩ := existsUnique_pants_of_seam M hA
  refine ⟨P, hP, ?_, hA, hne⟩
  refine (hP.subset_or_disjoint hU).resolve_right fun hd => ?_
  obtain ⟨z, hzU, hz⟩ := mem_closure_iff_nhds.1 ((seam_pants hP ⟨hA, hne⟩).2 hyA) U
    ((isOpen_of_isAdapted hU).mem_nhds hyU)
  exact disjoint_left.1 hd hz.2 hzU

end BordismPresentation.Markings
