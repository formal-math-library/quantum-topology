/-
Markings made of one marking outside a piece and of another one inside it.
-/
import Canon.Lemmas.BordismPresentation.Markings.Components

/-!
# Splicing two markings along a piece

Let two markings contain the curves which cut off a piece, with the same points on them.  The
curves, points and seams of the one outside the piece and of the other inside it form a marking.
It agrees with the first outside the piece, and splicing undoes any change made inside it.

## Main results

* `BordismPresentation.Markings.Compatible`: the hypothesis on the two markings.
* `BordismPresentation.Markings.splice`: the marking.
* `BordismPresentation.Markings.agreeOutside_splice`
* `BordismPresentation.Markings.splice_eq_of_agreeOutside`
* `BordismPresentation.Markings.agreeOutside_splice_splice`: changes in disjoint pieces commute.
-/

open scoped Manifold ContDiff Topology
open Set Metric Surface

noncomputable section

namespace BordismPresentation.Markings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {X : ESurface I S} {M N : Marking X} {D : Set (Set S)} {U : Set S}

/-- A curve is not empty. -/
theorem curve_nonempty (M : Marking X) {c : Set S} (hc : c ∈ M.curves) : c.Nonempty :=
  (M.isSimpleClosedCurve c hc).isConnected.nonempty

/-- A point near a piece and off its cutting curves lies in it. -/
theorem mem_of_mem_closure (hD : D ⊆ M.curves) (hU : IsCutComponent I D U) {x : S}
    (hx : x ∈ closure U) (hr : x ∈ region I D) : x ∈ U := by
  have := locallyConnectedSpace I S
  obtain ⟨z, hz, hzU⟩ := mem_closure_iff_nhds.1 hx (connectedComponentIn (region I D) x)
    ((isOpen_region M hD).connectedComponentIn.mem_nhds (mem_connectedComponentIn hr))
  rw [eq_connectedComponentIn_of_mem hU hzU, ← connectedComponentIn_eq hz]
  exact mem_connectedComponentIn hr

/-- Curves of the cut away from the closure of a piece may be left out. -/
theorem isCutComponent_of_subset (hD : D ⊆ M.curves) {D₀ : Set (Set S)} (h₀ : D₀ ⊆ D)
    (hU : IsCutComponent I D U) (hfar : ∀ c ∈ D, c ∉ D₀ → Disjoint c (closure U)) :
    IsCutComponent I D₀ U := by
  have := locallyConnectedSpace I S
  obtain ⟨y, hy⟩ := (isConnected_of_isCutComponent hU).nonempty
  refine ⟨y, region_anti h₀ (subset_region hU hy), ?_⟩
  refine Subset.antisymm ((isConnected_of_isCutComponent hU).isPreconnected
    |>.subset_connectedComponentIn hy ((subset_region hU).trans (region_anti h₀))) ?_
  refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset
    (isOpen_of_isCutComponent M hD hU) ⟨y, mem_connectedComponentIn
      (region_anti h₀ (subset_region hU hy)), hy⟩ ?_
  rintro x ⟨hx, hxC⟩
  refine mem_of_mem_closure hD hU hx (mem_region.2 ⟨?_, fun c hc => ?_⟩)
  · exact (mem_region.1 (connectedComponentIn_subset _ _ hxC)).1
  · by_cases hc₀ : c ∈ D₀
    · exact (mem_region.1 (connectedComponentIn_subset _ _ hxC)).2 c hc₀
    · exact fun hxc => disjoint_left.1 (hfar c hc hc₀) hxc hx

/-- The curves of a marking not inside a set. -/
def outer (M : Marking X) (U : Set S) : Set (Set S) :=
  {c ∈ M.curves | ¬ c ⊆ U}

/-- An adapted set is cut off by the curves not inside it. -/
theorem isCutComponent_outer (h : M.IsAdapted U) : IsCutComponent I (outer M U) U := by
  have hdis : ∀ c ∈ outer M U, Disjoint c U := fun c hc =>
    (curve_subset_or_disjoint h hc.1).resolve_left hc.2
  obtain ⟨D, hD, hU⟩ := h
  have hsub : D ⊆ outer M U := fun c hc => ⟨hD hc, fun hcU => by
    obtain ⟨p, hp⟩ := curve_nonempty M (hD hc)
    exact (mem_region.1 (subset_region hU (hcU hp))).2 c hc hp⟩
  have hUr : U ⊆ region I (outer M U) := fun x hx => mem_region.2
    ⟨(mem_region.1 (subset_region hU hx)).1, fun c hc hxc => disjoint_left.1 (hdis c hc) hxc hx⟩
  obtain ⟨y, hy⟩ := (isConnected_of_isCutComponent hU).nonempty
  refine ⟨y, hUr hy, Subset.antisymm ?_ ?_⟩
  · exact (isConnected_of_isCutComponent hU).isPreconnected.subset_connectedComponentIn hy hUr
  · exact subset_of_isPreconnected hU isPreconnected_connectedComponentIn
      ((connectedComponentIn_subset _ _).trans (region_anti hsub))
      ⟨y, mem_connectedComponentIn (hUr hy), hy⟩

/-- The ends of seams: each lowest point is in the closure of the pair of pants of its chart. -/
theorem vertex_mem_closure_of_chart {P : Set S} {V : Set S} {φ : ℂ → S} {T : Set (Set ℂ)}
    (hφ : IsPieceChart X D V 2 Planar.pantsHoles φ)
    (hP : φ '' Planar.openHoledDisc 2 Planar.pantsHoles = P) (hT : Planar.IsPantsSeams T) {v : ℂ}
    (hv : v ∈ Planar.vertices 2 Planar.pantsHoles) : φ v ∈ closure P := by
  obtain ⟨A, B, C, ⟨α, -, rfl, a0, a1, -⟩, ⟨β, -, rfl, -, b1, -⟩, -, -, -, -, rfl⟩ := id hT
  have key : ∀ {s : Set ℂ}, s ∈ ({range α, range β, C} : Set (Set ℂ)) → v ∈ s →
      φ v ∈ closure P := fun hs hvs =>
    closure_mono inter_subset_right ((chart_seam hφ hP hT hs).2.1 (mem_image_of_mem φ hvs))
  rw [PantsModel.vertices_eq] at hv
  rcases hv with rfl | rfl | rfl
  · exact key (mem_insert_of_mem _ (mem_insert _ _)) ⟨1, b1⟩
  · exact key (mem_insert _ _) ⟨0, a0⟩
  · exact key (mem_insert _ _) ⟨1, a1⟩

/-- Each circle of the standard pair of pants has a lowest point. -/
theorem exists_vertex_mem {C : Set ℂ} (hC : C ∈ Planar.circles 2 Planar.pantsHoles) :
    ∃ v ∈ Planar.vertices 2 Planar.pantsHoles, v ∈ C := by
  rcases hC with rfl | ⟨a, ha, rfl⟩
  · exact ⟨_, mem_insert _ _, by simp [mem_sphere_iff_norm]⟩
  · exact ⟨_, mem_insert_of_mem _ ⟨a, ha, rfl⟩, by simp [mem_sphere_iff_norm]⟩

/-- On a curve bounding a pair of pants lies the point of the curve, in the closure of the pair
of pants. -/
theorem exists_point_of_circle {P : Set S} {φ : ℂ → S} {T : Set (Set ℂ)}
    (hφ : IsPieceChart X D (M.points ∪ X.markedPoints) 2 Planar.pantsHoles φ)
    (hP : φ '' Planar.openHoledDisc 2 Planar.pantsHoles = P) (hT : Planar.IsPantsSeams T)
    {C : Set ℂ} (hC : C ∈ Planar.circles 2 Planar.pantsHoles) (hc : φ '' C ∈ M.curves) :
    ∃ p ∈ φ '' C, p ∈ M.points ∧ p ∈ closure P := by
  obtain ⟨v, hv, hvC⟩ := exists_vertex_mem hC
  refine ⟨φ v, mem_image_of_mem φ hvC, (hφ.2.2.2.2.2 hv).resolve_right fun hm => ?_,
    vertex_mem_closure_of_chart hφ hP hT hv⟩
  exact disjoint_left.1 (M.disjoint_boundary _ hc) (mem_image_of_mem φ hvC)
    (X.markedPoints_subset hm)

/-- Two markings may be spliced along the piece `U` cut off by the curves of `D`: they both
contain these curves, with the same points. -/
structure Compatible (D : Set (Set S)) (U : Set S) (M N : Marking X) : Prop where
  cut : IsCutComponent I D U
  left : D ⊆ M.curves
  right : D ⊆ N.curves
  points_eq : ∀ c ∈ D, c ∩ M.points = c ∩ N.points

/-- Markings which agree outside a set are compatible along it. -/
theorem compatible_of_agreeOutside (h : Marking.AgreeOutside U M N) :
    Compatible (outer M U) U M N where
  cut := isCutComponent_outer h.1
  left := fun _ hc => hc.1
  right := fun _ hc => ((Set.ext_iff.1 h.2.2.1 _).1 hc).1
  points_eq c hc := by
    have hd : Disjoint c U := (curve_subset_or_disjoint h.1 hc.1).resolve_left hc.2
    have key : ∀ P : Set S, c ∩ P = c ∩ (P \ U) := fun P => by
      rw [← inter_sdiff_assoc]
      exact (hd.mono_left inter_subset_left).sdiff_eq_left.symm
    rw [key M.points, key N.points, h.2.2.2.1]

/-- Markings with the same curves and points are compatible along every adapted set. -/
theorem compatible_of_eq (h : M.IsAdapted U) (hc : N.curves = M.curves)
    (hp : N.points = M.points) : Compatible (outer M U) U M N where
  cut := isCutComponent_outer h
  left := fun _ hc => hc.1
  right := fun _ hd => hc ▸ hd.1
  points_eq c _ := by rw [hp]

/-- A pair of pants outside an adapted set is cut off by the curves outside, whatever curves are
added inside. -/
theorem isCutComponent_outer_union (hU : M.IsAdapted U) {F : Set (Set S)} (hF : ∀ c ∈ F, c ⊆ U)
    {P : Set S} (hP : IsPants M P) (hPU : Disjoint P U) : IsCutComponent I (outer M U ∪ F) P := by
  have hsub : P ⊆ region I (outer M U ∪ F) := fun x hx => mem_region.2
    ⟨(mem_region.1 (subset_region hP hx)).1, by
      rintro c (hc | hc) hxc
      · exact (mem_region.1 (subset_region hP hx)).2 c hc.1 hxc
      · exact disjoint_left.1 hPU hx (hF c hc hxc)⟩
  obtain ⟨y, hy⟩ := (isConnected_of_isCutComponent hP).nonempty
  refine ⟨y, hsub hy, Subset.antisymm ((isConnected_of_isCutComponent hP).isPreconnected
    |>.subset_connectedComponentIn hy hsub) ?_⟩
  refine subset_of_isPreconnected hP isPreconnected_connectedComponentIn (fun x hx => ?_)
    ⟨y, mem_connectedComponentIn (hsub hy), hy⟩
  have hxr := mem_region.1 (connectedComponentIn_subset _ _ hx)
  refine mem_region.2 ⟨hxr.1, fun c hc hxc => ?_⟩
  by_cases hcU : c ⊆ U
  · exact disjoint_left.1 hPU hy (subset_of_isPreconnected (isCutComponent_outer hU)
      isPreconnected_connectedComponentIn
      ((connectedComponentIn_subset _ _).trans (region_anti subset_union_left))
      ⟨x, hx, hcU hxc⟩ (mem_connectedComponentIn (hsub hy)))
  · exact hxr.2 c (Or.inl ⟨hc, hcU⟩) hxc

/-- A chart of a pair of pants outside an adapted set, read for the curves outside with any
curves added inside. -/
theorem isPieceChart_outer_union (hU : M.IsAdapted U) {F : Set (Set S)} (hF : ∀ c ∈ F, c ⊆ U)
    {P : Set S} (hP : IsPants M P) (hPU : Disjoint P U) {V : Set S} (hV : M.points \ U ⊆ V)
    (hVm : X.markedPoints ⊆ V) {φ : ℂ → S} {T : Set (Set ℂ)}
    (hφ : IsPieceChart X M.curves (M.points ∪ X.markedPoints) 2 Planar.pantsHoles φ)
    (hφP : φ '' Planar.openHoledDisc 2 Planar.pantsHoles = P) (hT : Planar.IsPantsSeams T) :
    IsPieceChart X (outer M U ∪ F) V 2 Planar.pantsHoles φ := by
  have key : ∀ p ∈ closure P, p ∉ U := fun p hpP hpU => by
    obtain ⟨z, hzU, hzP⟩ := mem_closure_iff_nhds.1 hpP U ((isOpen_of_isAdapted hU).mem_nhds hpU)
    exact disjoint_left.1 hPU hzP hzU
  refine ⟨hφ.1, hφ.2.1, hφP ▸ isCutComponent_outer_union hU hF hP hPU, hφ.2.2.2.1,
    fun C hC => ⟨(hφ.2.2.2.2.1 C hC).1, ?_⟩, fun v hv => ?_⟩
  · rcases (hφ.2.2.2.2.1 C hC).2 with hc | hb
    · obtain ⟨p, hp, -, hpP⟩ := exists_point_of_circle hφ hφP hT hC hc
      exact Or.inl (Or.inl ⟨hc, fun hs => key p hpP (hs hp)⟩)
    · exact Or.inr hb
  · rcases hφ.2.2.2.2.2 hv with hp | hm
    · exact hV ⟨hp, key _ (vertex_mem_closure_of_chart hφ hφP hT hv)⟩
    · exact hVm hm

namespace Compatible

variable (h : Compatible D U M N)
include h

/-- The piece is adapted to both markings. -/
theorem adapted : M.IsAdapted U ∧ N.IsAdapted U :=
  ⟨⟨D, h.left, h.cut⟩, ⟨D, h.right, h.cut⟩⟩

/-- A cutting curve avoids the piece. -/
theorem not_subset {c : Set S} (hc : c ∈ D) : ¬ c ⊆ U := fun hcU => by
  obtain ⟨p, hp⟩ := curve_nonempty M (h.left hc)
  exact (mem_region.1 (subset_region h.cut (hcU hp))).2 c hc hp

/-- Off the piece the spliced curves leave the region of the first marking. -/
theorem mem_region_iff {x : S} :
    x ∈ region I ({c ∈ M.curves | ¬ c ⊆ U} ∪ {c ∈ N.curves | c ⊆ U}) ↔
      (x ∈ U ∧ x ∈ region I N.curves) ∨ (x ∉ U ∧ x ∈ region I M.curves) := by
  simp only [mem_region]
  constructor
  · rintro ⟨hb, hc⟩
    by_cases hx : x ∈ U
    · refine Or.inl ⟨hx, hb, fun c hcN hxc => ?_⟩
      rcases curve_subset_or_disjoint h.adapted.2 hcN with hs | hd
      · exact hc c (Or.inr ⟨hcN, hs⟩) hxc
      · exact disjoint_left.1 hd hxc hx
    · exact Or.inr ⟨hx, hb, fun c hcM hxc => hc c (Or.inl ⟨hcM, fun hs => hx (hs hxc)⟩) hxc⟩
  · rintro (⟨hx, hb, hc⟩ | ⟨hx, hb, hc⟩) <;> refine ⟨hb, ?_⟩
    · rintro c (⟨hcM, hcU⟩ | ⟨hcN, -⟩) hxc
      · exact disjoint_left.1 ((curve_subset_or_disjoint h.adapted.1 hcM).resolve_left hcU) hxc hx
      · exact hc c hcN hxc
    · rintro c (⟨hcM, -⟩ | ⟨-, hcU⟩) hxc
      · exact hc c hcM hxc
      · exact hx (hcU hxc)

/-- The spliced curves contain the cutting ones. -/
theorem subset_curves : D ⊆ {c ∈ M.curves | ¬ c ⊆ U} ∪ {c ∈ N.curves | c ⊆ U} :=
  fun _ hc => Or.inl ⟨h.left hc, h.not_subset hc⟩

/-- A pair of pants of the inner marking inside the piece is one of the spliced curves. -/
theorem isCutComponent_inside {P : Set S} (hP : IsPants N P) (hPU : P ⊆ U) :
    IsCutComponent I ({c ∈ M.curves | ¬ c ⊆ U} ∪ {c ∈ N.curves | c ⊆ U}) P := by
  have hsub : P ⊆ region I ({c ∈ M.curves | ¬ c ⊆ U} ∪ {c ∈ N.curves | c ⊆ U}) :=
    fun x hx => h.mem_region_iff.2 (Or.inl ⟨hPU hx, subset_region hP hx⟩)
  obtain ⟨y, hy⟩ := (isConnected_of_isCutComponent hP).nonempty
  refine ⟨y, hsub hy, Subset.antisymm ((isConnected_of_isCutComponent hP).isPreconnected
    |>.subset_connectedComponentIn hy hsub) ?_⟩
  refine subset_of_isPreconnected hP isPreconnected_connectedComponentIn (fun x hx => ?_)
    ⟨y, mem_connectedComponentIn (hsub hy), hy⟩
  have hxU : x ∈ U := subset_of_isPreconnected h.cut isPreconnected_connectedComponentIn
    ((connectedComponentIn_subset _ _).trans (region_anti h.subset_curves))
    ⟨y, mem_connectedComponentIn (hsub hy), hPU hy⟩ hx
  exact ((h.mem_region_iff.1 (connectedComponentIn_subset _ _ hx)).resolve_right
    fun h' => h'.1 hxU).2

/-- A pair of pants of the outer marking off the piece is one of the spliced curves. -/
theorem isCutComponent_outside {P : Set S} (hP : IsPants M P) (hPU : Disjoint P U) :
    IsCutComponent I ({c ∈ M.curves | ¬ c ⊆ U} ∪ {c ∈ N.curves | c ⊆ U}) P :=
  isCutComponent_outer_union h.adapted.1 (fun _ hc => hc.2) hP hPU

/-- A chart of a pair of pants inside, read for the spliced curves and points. -/
theorem isPieceChart_inside {P : Set S} (hP : IsPants N P) (hPU : P ⊆ U) {φ : ℂ → S}
    {T : Set (Set ℂ)}
    (hφ : IsPieceChart X N.curves (N.points ∪ X.markedPoints) 2 Planar.pantsHoles φ)
    (hφP : φ '' Planar.openHoledDisc 2 Planar.pantsHoles = P) (hT : Planar.IsPantsSeams T) :
    IsPieceChart X ({c ∈ M.curves | ¬ c ⊆ U} ∪ {c ∈ N.curves | c ⊆ U})
      ((M.points \ U) ∪ (N.points ∩ U) ∪ X.markedPoints) 2 Planar.pantsHoles φ := by
  -- a point of a curve of `N` near the pants is inside, or on a cutting curve
  have key : ∀ c ∈ N.curves, ∀ p ∈ c, p ∈ closure P → c ⊆ U ∨ c ∈ D := by
    intro c hc p hpc hpP
    rcases curve_subset_or_disjoint h.adapted.2 hc with hs | hd
    · exact Or.inl hs
    refine Or.inr (by_contra fun hcD => disjoint_left.1 hd hpc ?_)
    refine mem_of_mem_closure h.right h.cut (closure_mono hPU hpP) (mem_region.2
      ⟨disjoint_left.1 (N.disjoint_boundary c hc) hpc, fun d hd' hpd => ?_⟩)
    exact disjoint_left.1 (N.pairwise_disjoint hc (h.right hd') fun e => hcD (e ▸ hd')) hpc hpd
  refine ⟨hφ.1, hφ.2.1, hφP ▸ h.isCutComponent_inside hP hPU, hφ.2.2.2.1,
    fun C hC => ⟨(hφ.2.2.2.2.1 C hC).1, ?_⟩, fun v hv => ?_⟩
  · rcases (hφ.2.2.2.2.1 C hC).2 with hc | hb
    · obtain ⟨p, hp, -, hpP⟩ := exists_point_of_circle hφ hφP hT hC hc
      rcases key _ hc p hp hpP with hs | hD
      exacts [Or.inl (Or.inr ⟨hc, hs⟩), Or.inl (h.subset_curves hD)]
    · exact Or.inr hb
  · rcases hφ.2.2.2.2.2 hv with hp | hm
    · obtain ⟨c, hc, hpc⟩ := N.points_subset hp
      rcases key c hc _ hpc (vertex_mem_closure_of_chart hφ hφP hT hv) with hs | hD
      · exact Or.inl (Or.inr ⟨hp, hs hpc⟩)
      · have hpM : φ v ∈ c ∩ M.points := h.points_eq c hD ▸ ⟨hpc, hp⟩
        refine Or.inl (Or.inl ⟨hpM.2, fun hU => ?_⟩)
        exact (mem_region.1 (subset_region h.cut hU)).2 c hD hpc
    · exact Or.inr hm

/-- A chart of a pair of pants outside, read for the spliced curves and points. -/
theorem isPieceChart_outside {P : Set S} (hP : IsPants M P) (hPU : Disjoint P U) {φ : ℂ → S}
    {T : Set (Set ℂ)}
    (hφ : IsPieceChart X M.curves (M.points ∪ X.markedPoints) 2 Planar.pantsHoles φ)
    (hφP : φ '' Planar.openHoledDisc 2 Planar.pantsHoles = P) (hT : Planar.IsPantsSeams T) :
    IsPieceChart X ({c ∈ M.curves | ¬ c ⊆ U} ∪ {c ∈ N.curves | c ⊆ U})
      ((M.points \ U) ∪ (N.points ∩ U) ∪ X.markedPoints) 2 Planar.pantsHoles φ :=
  isPieceChart_outer_union h.adapted.1 (fun _ hc => hc.2) hP hPU
    (fun _ hx => Or.inl (Or.inl hx)) subset_union_right hφ hφP hT

omit h in
/-- The spliced seams in a pair of pants inside are those of the inner marking. -/
theorem seamsIn_inside {P : Set S} (hPU : P ⊆ U) :
    seamsIn ((M.seams \ seamsIn M.seams U) ∪ seamsIn N.seams U) P = seamsIn N.seams P := by
  ext A
  constructor
  · rintro ⟨hA | hA, hne⟩
    · exact absurd ⟨hA.1, hne.mono (inter_subset_inter_right A hPU)⟩ hA.2
    · exact ⟨hA.1, hne⟩
  · exact fun hA => ⟨Or.inr ⟨hA.1, hA.2.mono (inter_subset_inter_right A hPU)⟩, hA.2⟩

/-- The spliced seams in a pair of pants outside are those of the outer marking. -/
theorem seamsIn_outside {P : Set S} (hP : IsPants M P) (hPU : Disjoint P U) :
    seamsIn ((M.seams \ seamsIn M.seams U) ∪ seamsIn N.seams U) P = seamsIn M.seams P := by
  ext A
  constructor
  · rintro ⟨hA | hA, x, hxA, hxP⟩
    · exact ⟨hA.1, x, hxA, hxP⟩
    · exfalso
      obtain ⟨Q, hQ, hQU, hAQ⟩ := (mem_seamsIn_iff_exists_isPants h.adapted.2).1 hA
      rcases (seam_pants hQ hAQ).1 hxA with hxQ | hxV
      · exact disjoint_left.1 hPU hxP (hQU hxQ)
      have hxr := mem_region.1 (subset_region hP hxP)
      rcases hxV with hxp | hxm
      · obtain ⟨c, hc, hxc⟩ := N.points_subset hxp
        have hcl : x ∈ closure U :=
          closure_mono (inter_subset_right.trans hQU) ((seam_pants hQ hAQ).2 hxA)
        exact disjoint_left.1 hPU hxP (mem_of_mem_closure h.left h.cut hcl
          (mem_region.2 ⟨hxr.1, fun d hd => hxr.2 d (h.left hd)⟩))
      · exact hxr.1 (X.markedPoints_subset hxm)
  · rintro ⟨hA, hne⟩
    refine ⟨Or.inl ⟨hA, fun hAU => ?_⟩, hne⟩
    obtain ⟨Q, hQ, hQU, hAQ⟩ := (mem_seamsIn_iff_exists_isPants h.adapted.1).1 hAU
    obtain ⟨P', -, hu⟩ := existsUnique_pants_of_seam M hA
    obtain ⟨y, hy⟩ := (isConnected_of_isCutComponent hP).nonempty
    have he : P = Q := (hu P ⟨hP, hne⟩).trans (hu Q ⟨hQ, hAQ.2⟩).symm
    exact disjoint_left.1 hPU hy (hQU (he ▸ hy))

end Compatible

/-- The marking which is `M` outside `U` and `N` inside. -/
def splice (h : Compatible D U M N) : Marking X where
  curves := {c ∈ M.curves | ¬ c ⊆ U} ∪ {c ∈ N.curves | c ⊆ U}
  points := (M.points \ U) ∪ (N.points ∩ U)
  seams := (M.seams \ seamsIn M.seams U) ∪ seamsIn N.seams U
  finite_curves := (M.finite_curves.subset fun _ hc => hc.1).union
    (N.finite_curves.subset fun _ hc => hc.1)
  isSimpleClosedCurve := by
    rintro c (hc | hc)
    exacts [M.isSimpleClosedCurve c hc.1, N.isSimpleClosedCurve c hc.1]
  pairwise_disjoint := by
    rintro c (hc | hc) d (hd | hd) hne
    · exact M.pairwise_disjoint hc.1 hd.1 hne
    · exact ((curve_subset_or_disjoint h.adapted.1 hc.1).resolve_left hc.2).mono_right hd.2
    · exact (((curve_subset_or_disjoint h.adapted.1 hd.1).resolve_left hd.2).mono_right hc.2).symm
    · exact N.pairwise_disjoint hc.1 hd.1 hne
  disjoint_boundary := by
    rintro c (hc | hc)
    exacts [M.disjoint_boundary c hc.1, N.disjoint_boundary c hc.1]
  points_subset := by
    rintro x (⟨hx, hxU⟩ | ⟨hx, hxU⟩)
    · obtain ⟨c, hc, hxc⟩ := M.points_subset hx
      exact ⟨c, Or.inl ⟨hc, fun hs => hxU (hs hxc)⟩, hxc⟩
    · obtain ⟨c, hc, hxc⟩ := N.points_subset hx
      exact ⟨c, Or.inr ⟨hc, (curve_subset_or_disjoint h.adapted.2 hc).resolve_right
        fun hd => disjoint_left.1 hd hxc hxU⟩, hxc⟩
  existsUnique_point := by
    rintro c (⟨hc, hcU⟩ | ⟨hc, hcU⟩)
    · have hd := (curve_subset_or_disjoint h.adapted.1 hc).resolve_left hcU
      obtain ⟨p, ⟨hp, hpc⟩, hu⟩ := M.existsUnique_point c hc
      refine ⟨p, ⟨Or.inl ⟨hp, disjoint_left.1 hd hpc⟩, hpc⟩, ?_⟩
      rintro q ⟨hq | hq, hqc⟩
      exacts [hu q ⟨hq.1, hqc⟩, absurd hq.2 (disjoint_left.1 hd hqc)]
    · obtain ⟨p, ⟨hp, hpc⟩, hu⟩ := N.existsUnique_point c hc
      refine ⟨p, ⟨Or.inr ⟨hp, hcU hpc⟩, hpc⟩, ?_⟩
      rintro q ⟨hq | hq, hqc⟩
      exacts [absurd (hcU hqc) hq.2, hu q ⟨hq.1, hqc⟩]
  exists_pants := by
    intro x hx
    rcases h.mem_region_iff.1 hx with ⟨hxU, hxN⟩ | ⟨hxU, hxM⟩
    · obtain ⟨P, hP, hxP⟩ := exists_isPants_mem N hxN
      have hPU : P ⊆ U := (hP.subset_or_disjoint h.adapted.2).resolve_right
        fun hd => disjoint_left.1 hd hxP hxU
      obtain ⟨φ, T, hφ, hφP, hT, hs⟩ := hP.exists_chart
      refine ⟨φ, T, h.isPieceChart_inside hP hPU hφ hφP hT, hφP.symm ▸ hxP, hT, ?_⟩
      rw [hφP, Compatible.seamsIn_inside hPU, hs]
    · obtain ⟨P, hP, hxP⟩ := exists_isPants_mem M hxM
      have hPU : Disjoint P U := (hP.subset_or_disjoint h.adapted.1).resolve_left
        fun hs => hxU (hs hxP)
      obtain ⟨φ, T, hφ, hφP, hT, hs⟩ := hP.exists_chart
      refine ⟨φ, T, h.isPieceChart_outside hP hPU hφ hφP hT, hφP.symm ▸ hxP, hT, ?_⟩
      rw [hφP, h.seamsIn_outside hP hPU, hs]
  seam_meets := by
    rintro A (hA | hA)
    · obtain ⟨P, ⟨hP, x, hxA, hxP⟩, -⟩ := existsUnique_pants_of_seam M hA.1
      refine ⟨x, hxA, h.mem_region_iff.2 (Or.inr ⟨fun hxU => hA.2 ⟨hA.1, x, hxA, hxU⟩,
        subset_region hP hxP⟩)⟩
    · obtain ⟨P, hP, hPU, -, x, hxA, hxP⟩ := (mem_seamsIn_iff_exists_isPants h.adapted.2).1 hA
      exact ⟨x, hxA, h.mem_region_iff.2 (Or.inl ⟨hPU hxP, subset_region hP hxP⟩)⟩

variable (h : Compatible D U M N)
include h

/-- The spliced marking agrees with the first one outside the piece. -/
theorem agreeOutside_splice : Marking.AgreeOutside U M (splice h) := by
  refine ⟨h.adapted.1, ⟨D, h.subset_curves, h.cut⟩, ?_, ?_, ?_⟩
  · ext c
    constructor
    · exact fun hc => ⟨Or.inl hc, hc.2⟩
    · rintro ⟨hc | hc, hcU⟩
      exacts [hc, absurd hc.2 hcU]
  · show M.points \ U = ((M.points \ U) ∪ (N.points ∩ U)) \ U
    rw [union_sdiff_distrib, inter_sdiff_right_comm, sdiff_sdiff, union_self]
    ext x
    simp
  · show M.seams \ seamsIn M.seams U =
      ((M.seams \ seamsIn M.seams U) ∪ seamsIn N.seams U) \
        seamsIn ((M.seams \ seamsIn M.seams U) ∪ seamsIn N.seams U) U
    ext A
    constructor
    · exact fun hA => ⟨Or.inl hA, fun hA' => hA.2 ⟨hA.1, hA'.2⟩⟩
    · rintro ⟨hA | hA, hA'⟩
      exacts [hA, absurd ⟨Or.inr hA, hA.2⟩ hA']

/-- Inside the piece the spliced marking has the data of the second one. -/
theorem splice_inside :
    {c ∈ (splice h).curves | c ⊆ U} = {c ∈ N.curves | c ⊆ U} ∧
      (splice h).points ∩ U = N.points ∩ U ∧
      seamsIn (splice h).seams U = seamsIn N.seams U := by
  refine ⟨?_, ?_, ?_⟩
  · ext c
    constructor
    · rintro ⟨hc | hc, hcU⟩
      exacts [absurd hcU hc.2, hc]
    · exact fun hc => ⟨Or.inr hc, hc.2⟩
  · ext x
    show x ∈ ((M.points \ U) ∪ (N.points ∩ U)) ∩ U ↔ x ∈ N.points ∩ U
    simp only [mem_inter_iff, mem_union, mem_sdiff]
    tauto
  · ext A
    constructor
    · rintro ⟨hA | hA, hne⟩
      exacts [absurd ⟨hA.1, hne⟩ hA.2, hA]
    · exact fun hA => ⟨Or.inr hA, hA.2⟩

/-- Splicing with a marking which already agrees outside gives that marking. -/
theorem splice_eq_of_agreeOutside {M' : Marking X} (hM : Marking.AgreeOutside U M M')
    (hc : {c ∈ N.curves | c ⊆ U} = {c ∈ M'.curves | c ⊆ U})
    (hp : N.points ∩ U = M'.points ∩ U) (hs : seamsIn N.seams U = seamsIn M'.seams U) :
    splice h = M' := by
  obtain ⟨-, -, a, b, c⟩ := hM
  refine Marking.ext ?_ ?_ ?_
  · show {c ∈ M.curves | ¬ c ⊆ U} ∪ {c ∈ N.curves | c ⊆ U} = M'.curves
    rw [a, hc]
    ext d
    simp only [mem_union, mem_ofPred_eq]
    tauto
  · show (M.points \ U) ∪ (N.points ∩ U) = M'.points
    rw [b, hp, union_comm, inter_union_sdiff]
  · show (M.seams \ seamsIn M.seams U) ∪ seamsIn N.seams U = M'.seams
    rw [c, hs, sdiff_union_of_subset fun A hA => hA.1]

omit h in
/-- Changes inside a piece commute with a change outside it: splicing one marking into two
markings which agree outside a disjoint piece gives markings which agree outside that piece. -/
theorem agreeOutside_splice_splice {U' : Set S} {M₁ M₂ : Marking X} {D₁ D₂ : Set (Set S)}
    (hd : Disjoint U U') (h₁ : Compatible D₁ U M₁ N) (h₂ : Compatible D₂ U M₂ N)
    (hM : Marking.AgreeOutside U' M₁ M₂) :
    Marking.AgreeOutside U' (splice h₁) (splice h₂) := by
  have hcl : ∀ x ∈ closure U', x ∉ U := fun x hx hxU => by
    obtain ⟨z, hzU, hzU'⟩ := mem_closure_iff_nhds.1 hx U
      ((isOpen_of_isAdapted h₁.adapted.1).mem_nhds hxU)
    exact disjoint_left.1 hd hzU hzU'
  have had : ∀ {M' : Marking X} {D' : Set (Set S)} (h' : Compatible D' U M' N),
      M'.IsAdapted U' → (splice h').IsAdapted U' := fun {M' D'} h' hU' =>
    ⟨{c ∈ outer M' U' | ¬ c ⊆ U}, fun c hc => Or.inl ⟨hc.1.1, hc.2⟩,
      isCutComponent_of_subset (M := M') (fun c hc => hc.1) (fun c hc => hc.1)
        (isCutComponent_outer hU') fun c hc hc' => disjoint_left.2 fun x hxc hx =>
          hcl x hx (not_not.1 (fun hcU => hc' ⟨hc, hcU⟩) hxc)⟩
  refine ⟨had h₁ hM.1, had h₂ hM.2.1, ?_, ?_, ?_⟩
  · ext c
    have e := Set.ext_iff.1 hM.2.2.1 c
    simp only [mem_ofPred_eq] at e
    show (c ∈ _ ∪ _ ∧ ¬ c ⊆ U') ↔ (c ∈ _ ∪ _ ∧ ¬ c ⊆ U')
    simp only [mem_union, mem_ofPred_eq]
    tauto
  · ext x
    have e := Set.ext_iff.1 hM.2.2.2.1 x
    simp only [mem_sdiff] at e
    show (x ∈ (_ \ U) ∪ (_ ∩ U) ∧ x ∉ U') ↔ (x ∈ (_ \ U) ∪ (_ ∩ U) ∧ x ∉ U')
    simp only [mem_union, mem_sdiff, mem_inter_iff]
    tauto
  · ext A
    have e := Set.ext_iff.1 hM.2.2.2.2 A
    simp only [mem_sdiff, seamsIn, mem_ofPred_eq] at e
    show (A ∈ (_ \ seamsIn _ U) ∪ seamsIn _ U ∧ A ∉ seamsIn ((_ \ seamsIn _ U) ∪ seamsIn _ U) U') ↔
      (A ∈ (_ \ seamsIn _ U) ∪ seamsIn _ U ∧ A ∉ seamsIn ((_ \ seamsIn _ U) ∪ seamsIn _ U) U')
    simp only [mem_union, mem_sdiff, seamsIn, mem_ofPred_eq]
    tauto

end BordismPresentation.Markings
