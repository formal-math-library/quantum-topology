/-
The coverings and marked sides of the map of a stage.
-/
import Canon.Bridge.Proofs.Sutured.Nice.LineIso
import Canon.Bridge.Proofs.Sutured.Nice.PairCovering
import Canon.Bridge.Proofs.Sutured.Nice.Stage

/-!
# The hypotheses of the algorithm at a stage

The completed edges have their fixed points outside the surface and the diagram has no part cut
off from the boundary by one family of circles.  So every part of the closed surface cut along one
family, or along the completed edges, leaves the surface.  With disc regions this gives the
coverings of the map of the stage.

## Main results

* `Sutured.Nice.Stage.exists_marked`: a marked point in every part off one family.
* `Sutured.Nice.Stage.IsPolygonal.isCovered`, `isCovered_swap`, `isCoveredAcross`: the coverings.
* `Sutured.Nice.Stage.exists_marked_side`: each side of a completed edge meets a marked corner.
-/

noncomputable section

open Set Filter Metric Topology FloerAnalysis.Cells Canon.Floer.Heegaard.SquareMap
open scoped Manifold ContDiff

namespace Sutured.Nice.Stage

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {F : Frame M} {Q : DecomposingSurface γ → Prop} (s : Stage F Q)

/-- The completed edges of one family. -/
def addedUnion (_s : Stage F Q) (c : Bool) : Set F.Closed := ⋃ i, range (F.added c i)

/-- The circles of the diagram of one family. -/
def circles (c : Bool) : Set s.diagram.Surface :=
  Manifold3.circleSet (if c then s.diagram.upper else s.diagram.lower)

/-- The inclusion is an open embedding. -/
theorem isOpenEmbedding_inclusion : IsOpenEmbedding s.inclusion :=
  .of_continuous_injective_isOpenMap s.isLocalDiffeomorph.isLocalHomeomorph.continuous s.injective
    s.isLocalDiffeomorph.isLocalHomeomorph.isOpenMap

/-- The fine families are the circles and the completed edges. -/
theorem union_eq (c : Bool) :
    s.fine.union c = s.inclusion '' s.circles c ∪ s.addedUnion c := by
  ext q
  simp only [CurvePair.union, FloerAnalysis.curveUnion, mem_iUnion, mem_range, mem_union,
    mem_image, circles, Manifold3.circleSet, addedUnion]
  constructor
  · rintro ⟨i, t, rfl⟩
    refine Fin.addCases (fun i => Or.inl ?_) (fun i => Or.inr ?_) i
    · cases c
      · exact ⟨_, ⟨i, t, rfl⟩, (s.fine_lower i t).symm⟩
      · exact ⟨_, ⟨i, t, rfl⟩, (s.fine_upper i t).symm⟩
    · exact ⟨i, t, congrFun (s.fine_added c i).symm t⟩
  · rintro (⟨p, ⟨i, t, rfl⟩, rfl⟩ | ⟨i, t, rfl⟩)
    · refine ⟨Fin.castAdd _ i, t, ?_⟩
      cases c
      exacts [s.fine_lower i t, s.fine_upper i t]
    · exact ⟨Fin.natAdd _ i, t, congrFun (s.fine_added c i) t⟩

/-- A fine curve of a completed edge. -/
theorem range_natAdd (c : Bool) (i : Fin F.num) :
    range (s.fine.curve c (Fin.natAdd s.diagram.size i)) = range (F.added c i) := by
  rw [s.fine_added]

/-- A completed edge lies in its family. -/
theorem added_subset_union (c : Bool) (i : Fin F.num) : range (F.added c i) ⊆ s.fine.union c :=
  (subset_iUnion (fun i => range (F.added c i)) i).trans (s.union_eq c ▸ subset_union_right)

/-- The completed edges of one family are closed. -/
theorem isClosed_addedUnion (c : Bool) : IsClosed (s.addedUnion c) :=
  isClosed_iUnion_of_finite fun i => by
    rw [← s.range_natAdd c i]
    exact (isCompact_range ((s.fine.isCurveFamily c).continuous _)).isClosed

/-- The circles of the diagram lie in the surface. -/
theorem image_subset_surface (A : Set s.diagram.Surface) : s.inclusion '' A ⊆ F.surface :=
  s.range_inclusion ▸ image_subset_range _ _

/-- A crossing is on a completed edge of a family when its curve of that family is one. -/
theorem isAdded_iff {c : Bool} {p : s.fine.Crossing} :
    s.IsAdded c p ↔ (p : F.Closed) ∈ s.addedUnion c := by
  have hp := (s.fine.frame p).path_angle c
  constructor
  · intro h
    unfold IsAdded at h
    refine mem_iUnion.2 ⟨⟨_, Nat.sub_lt_left_of_lt_add h ((s.fine.frame p).index c).2⟩, ?_⟩
    rw [← s.range_natAdd]
    exact ⟨Circle.exp ((s.fine.frame p).angle c),
      (congrArg (fun k => s.fine.path c k ((s.fine.frame p).angle c))
        (Fin.ext (Nat.add_sub_cancel' h))).trans hp⟩
  · intro h
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    rw [← s.range_natAdd] at hi
    obtain ⟨t, ht⟩ := hi
    obtain ⟨φ, rfl⟩ := Circle.exp_surjective t
    obtain ⟨hidx, -⟩ := s.fine.eq_of_path_eq (hp.trans ht.symm)
    rw [IsAdded, hidx]
    simp

/-- Near a point of a completed edge its family is that edge alone. -/
theorem eventually_notMem_union (c : Bool) (i : Fin F.num) (θ : ℝ) :
    ∀ᶠ r in 𝓝 (s.fine.path c (Fin.natAdd s.diagram.size i) θ),
      r ∉ range (F.added c i) → r ∉ s.fine.union c := by
  obtain ⟨N, hN, harc⟩ := s.fine.exists_nhd_arc c (Fin.natAdd s.diagram.size i) θ one_pos
  filter_upwards [hN] with r hr hne hu
  obtain ⟨u, -, rfl⟩ := harc r ⟨hr, hu⟩
  exact hne (s.range_natAdd c i ▸ mem_range_self _)

/-- A part off a cut leaves the surface if the cut consists, in the surface, of circles of one
family of the diagram and of completed edges alone near their points. -/
theorem exists_notMem_surface {O : Set F.Closed} (hO : IsOpen O) {q : F.Closed} (hq : q ∈ O)
    (c : Bool) (hcut : ∀ y ∈ F.surface, y ∉ O → y ∈ s.inclusion '' s.circles c ∨
      ∃ c' i, y ∈ range (F.added c' i) ∧ Disjoint O (range (F.added c' i)) ∧
        ∀ θ, s.fine.path c' (Fin.natAdd s.diagram.size i) θ ∈ F.surface →
          ∀ᶠ r in 𝓝 (s.fine.path c' (Fin.natAdd s.diagram.size i) θ),
            r ∉ range (F.added c' i) → r ∈ O) :
    ∃ y ∈ closure (connectedComponentIn O q), y ∉ F.surface := by
  by_contra! hcon
  have := ChartedSpace.locallyConnectedSpace ℂ F.Closed
  have := ChartedSpace.locallyConnectedSpace ℂ s.diagram.Surface
  set K := connectedComponentIn O q
  have hKo : IsOpen K := hO.connectedComponentIn
  have hfr : ∀ y ∈ closure K, y ∉ K → y ∈ s.inclusion '' s.circles c := by
    intro y hy hyK
    have hyO : y ∉ O := fun hyO => hyK <| by
      obtain ⟨r, hr, hrK⟩ := mem_closure_iff.1 hy _ hO.connectedComponentIn
        (mem_connectedComponentIn hyO)
      show y ∈ connectedComponentIn O q
      rw [connectedComponentIn_eq hrK, ← connectedComponentIn_eq hr]
      exact mem_connectedComponentIn hyO
    refine (hcut y (hcon y hy) hyO).resolve_right ?_
    rintro ⟨c', i, hyi, hdis, hnear⟩
    rw [← s.range_natAdd] at hyi hdis
    obtain ⟨t, ht⟩ := hyi
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective t
    have hall := range_subset_closure s.fine hdis (fun φ hφ => by
      rw [s.range_natAdd]
      exact hnear φ (hcon _ hφ)) (θ := θ) (by rw [CurvePair.path, ht]; exact hy)
    exact F.pad_notMem i (hcon _ (hall (s.range_natAdd c' i ▸ F.pad_mem c' i)))
  have he := s.isOpenEmbedding_inclusion
  -- a point of the part off all curves, and its part off the circles
  obtain ⟨r, hrK, hroff⟩ := s.fine.dense_off.inter_open_nonempty K hKo
    ⟨q, mem_connectedComponentIn hq⟩
  obtain ⟨p, hp⟩ : r ∈ range s.inclusion := s.range_inclusion ▸ hcon r (subset_closure hrK)
  have hpc : p ∉ s.circles c := fun h => (s.fine.mem_off_iff.1 hroff) c
    (s.union_eq c ▸ Or.inl ⟨p, h, hp⟩)
  set K₀ := connectedComponentIn (s.circles c)ᶜ p
  have hK₀ : K₀ ⊆ s.inclusion ⁻¹' K := by
    refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset
      (hKo.preimage he.continuous) ⟨p, mem_connectedComponentIn hpc, ?_⟩ ?_
    · rwa [mem_preimage, hp]
    · rintro z ⟨hz, hzK₀⟩
      by_contra hzK
      obtain ⟨z', hz', hzz⟩ := hfr _ (he.continuous.closure_preimage_subset K hz) hzK
      exact connectedComponentIn_subset _ _ hzK₀ (s.injective hzz ▸ hz')
  have hcomp : IsCompact (closure K₀) := by
    refine IsCompact.of_isClosed_subset ?_ isClosed_closure
      ((closure_mono hK₀).trans (he.continuous.closure_preimage_subset K))
    exact he.isInducing.isCompact_preimage' isClosed_closure.isCompact
      (fun y hy => s.range_inclusion ▸ hcon y hy)
  have hsub : closure (s.diagram.inclusion '' K₀) ⊆ range s.diagram.inclusion :=
    (closure_minimal (image_mono subset_closure)
      (hcomp.image s.diagram.isEmbedding.continuous).isClosed).trans (image_subset_range _ _)
  have hreach : (closure (s.diagram.inclusion '' K₀) ∩ (𝓡∂ 3).boundary M).Nonempty := by
    cases c
    exacts [s.diagram.lower_reaches p hpc, s.diagram.upper_reaches p hpc]
  obtain ⟨y, hy, hyb⟩ := hreach
  have hyi := (s.diagram.range_inclusion.subset (hsub hy)).1
  rw [← (𝓡∂ 3).compl_boundary] at hyi
  exact hyi hyb

/-- Every part off one family leaves the surface. -/
theorem exists_notMem_of_union (c : Bool) {q : F.Closed} (hq : q ∉ s.fine.union c) :
    ∃ y ∈ closure (connectedComponentIn (s.fine.union c)ᶜ q), y ∉ F.surface := by
  refine s.exists_notMem_surface (s.fine.isClosed_union c).isOpen_compl hq c fun y _ hy => ?_
  rw [notMem_compl_iff, s.union_eq] at hy
  refine hy.imp_right fun h => ?_
  obtain ⟨i, hi⟩ := mem_iUnion.1 h
  exact ⟨c, i, hi, disjoint_compl_left_iff_subset.2 (s.added_subset_union c i),
    fun θ _ => (s.eventually_notMem_union c i θ).mono fun r hr => hr⟩

/-- Every part off the completed edges leaves the surface. -/
theorem exists_notMem_of_added {q : F.Closed}
    (hq : q ∉ s.addedUnion false ∪ s.addedUnion true) :
    ∃ y ∈ closure (connectedComponentIn (s.addedUnion false ∪ s.addedUnion true)ᶜ q),
      y ∉ F.surface := by
  refine s.exists_notMem_surface
    ((s.isClosed_addedUnion false).union (s.isClosed_addedUnion true)).isOpen_compl hq false
    fun y _ hy => Or.inr ?_
  obtain ⟨c, i, hi⟩ : ∃ c i, y ∈ range (F.added c i) := by
    rcases notMem_compl_iff.1 hy with h | h <;> obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exacts [⟨false, i, hi⟩, ⟨true, i, hi⟩]
  refine ⟨c, i, hi, disjoint_compl_left_iff_subset.2 ((subset_iUnion (fun i => range (F.added c i))
    i).trans (by cases c; exacts [subset_union_left, subset_union_right])), fun θ hθ => ?_⟩
  have hother : s.fine.path c (Fin.natAdd s.diagram.size i) θ ∉ s.addedUnion (!c) := by
    intro h
    obtain ⟨j, hj⟩ := mem_iUnion.1 h
    have hmem : s.fine.path c (Fin.natAdd s.diagram.size i) θ ∈ range (F.added c i) :=
      s.range_natAdd c i ▸ mem_range_self _
    cases c
    exacts [F.crossing_notMem i j _ ⟨hmem, hj⟩ hθ, F.crossing_notMem j i _ ⟨hj, hmem⟩ hθ]
  filter_upwards [s.eventually_notMem_union c i θ,
    (s.isClosed_addedUnion (!c)).isOpen_compl.mem_nhds hother] with r hr hr' hne
  have hc : r ∉ s.addedUnion c := fun h => hr hne (s.union_eq c ▸ Or.inr h)
  cases c
  exacts [not_or.2 ⟨hc, hr'⟩, not_or.2 ⟨hr', hc⟩]

/-- Every part off one family has a marked point. -/
theorem exists_marked (c : Bool) {q : F.Closed} (hq : q ∉ s.fine.union c) :
    ∃ w ∈ s.marked, w ∈ connectedComponentIn (s.fine.union c)ᶜ q := by
  obtain ⟨y, hy, hys⟩ := s.exists_notMem_of_union c hq
  have := ChartedSpace.locallyConnectedSpace ℂ F.Closed
  obtain ⟨W, hW, hWo, hyW⟩ := eventually_nhds_iff.1 (eventually_mem_closure_regionOf s.fine y)
  obtain ⟨r, hrW, hrK⟩ := mem_closure_iff.1 hy W hWo hyW
  obtain ⟨w, ⟨hwW, hwK⟩, hwoff⟩ := s.fine.dense_off.inter_open_nonempty _
    (hWo.inter (s.fine.isClosed_union c).isOpen_compl.connectedComponentIn) ⟨r, hrW, hrK⟩
  exact ⟨w, ⟨hwoff, fun h => hys (h (hW w hwW hwoff))⟩, hwK⟩

/-- An unmarked corner has its region, with the closure, in the surface. -/
theorem closure_cornerRegion_subset {e : s.fine.Dart} (he : ¬ s.fine.IsMarked s.marked e) :
    closure (s.fine.cornerRegion e) ⊆ F.surface := by
  by_contra h
  exact he (not_disjoint_iff.2 ⟨_, mem_connectedComponentIn (s.fine.cornerPoint_mem_off e),
    s.fine.cornerPoint_mem_off e, h⟩)

/-- A corner at a crossing outside the surface is marked. -/
theorem isMarked_of_notMem {e : s.fine.Dart} (he : (e.1 : F.Closed) ∉ F.surface) :
    s.fine.IsMarked s.marked e := by
  by_contra h
  exact he (s.closure_cornerRegion_subset h (mem_closure_cornerRegion s.fine e))

/-- Along a completed edge the map reaches a marked corner. -/
theorem exists_east_isMarked {e : s.fine.Dart} (he : s.IsAdded (s.fine.family e) e.1) :
    ∃ m : ℕ, s.fine.IsMarked s.marked (s.fine.dartMap.east^[m] e) := by
  set c := s.fine.family e
  obtain ⟨i, hi⟩ : ∃ i, s.fine.curveIndex e = Fin.natAdd s.diagram.size i :=
    ⟨⟨_, Nat.sub_lt_left_of_lt_add he (s.fine.curveIndex e).2⟩,
      Fin.ext (Nat.add_sub_cancel' he).symm⟩
  obtain ⟨φ, hφ⟩ : ∃ φ, s.fine.path c (s.fine.curveIndex e) φ = F.pad i := by
    obtain ⟨t, ht⟩ := F.pad_mem c i
    obtain ⟨φ, rfl⟩ := Circle.exp_surjective t
    exact ⟨φ, by rw [CurvePair.path, hi, s.fine_added, ht]⟩
  obtain ⟨m, hm⟩ := s.fine.exists_east_iterate e (φ := φ) (hφ ▸
    ⟨s.added_subset_union false i (F.pad_mem false i),
      s.added_subset_union true i (F.pad_mem true i)⟩)
  exact ⟨m, s.isMarked_of_notMem (hm ▸ hφ.symm ▸ F.pad_notMem i)⟩

/-- The faces of the map of a stage are the orbits of the regions. -/
theorem sameFace_iff {e a : s.fine.Dart} :
    s.lineMap.toMap.SameFace e a ↔ a ∈ s.fine.face e :=
  sameFace_dartSquares_iff s.fine.dartMap _ (s.fine.isMarked_next_iff s.marked)

/-- Across the edge of a dart, seen from the corner before it. -/
theorem sameFace_flipDart (e : s.fine.Dart) :
    s.lineMap.toMap.SameFace (s.fine.dartMap.rot.symm e) (s.fine.flipDart e) :=
  s.sameFace_iff.2 ⟨-1, by
    rw [zpow_neg_one, Equiv.Perm.inv_def, next_symm_eq, Equiv.apply_symm_apply]; rfl⟩

/-- Along an edge the next corner is at a crossing on the same circle. -/
theorem isAdded_next (e : s.fine.Dart) :
    s.IsAdded (s.fine.family e) (s.fine.dartMap.next e).1 ↔ s.IsAdded (s.fine.family e) e.1 := by
  obtain ⟨g1, -, g2, -⟩ := s.fine.east_spec e
  have h : (s.fine.frame (s.fine.dartMap.east e).1).index (s.fine.family e) =
      (s.fine.frame e.1).index (s.fine.family e) := by
    unfold CurvePair.curveIndex at g2
    rwa [g1] at g2
  rw [s.fine.dartMap.next_eq_rot_east]
  show s.IsAdded _ (s.fine.dartMap.east e).1 ↔ _
  rw [IsAdded, IsAdded, h]

/-- Turning by a right angle stays at the crossing. -/
theorem fst_rot_symm (e : s.fine.Dart) : (s.fine.dartMap.rot.symm e).1 = e.1 := by
  conv_rhs => rw [← Equiv.apply_symm_apply s.fine.dartMap.rot e]
  rfl

/-- Along a completed edge, steps that lead east lead to a marked corner. -/
theorem exists_marked_of_steps {c : Bool} {R : s.fine.Dart → s.fine.Dart → Prop}
    (hR : ∀ e, s.fine.family e = c → Relation.ReflTransGen R e (s.fine.dartMap.east e))
    {e : s.fine.Dart} (hc : s.fine.family e = c) (he : s.IsAdded c e.1) :
    ∃ y, Relation.ReflTransGen R e y ∧ s.fine.IsMarked s.marked y := by
  obtain ⟨m, hm⟩ := s.exists_east_isMarked (hc.symm ▸ he : s.IsAdded (s.fine.family e) e.1)
  refine ⟨_, ?_, hm⟩
  clear hm he
  induction m generalizing e with
  | zero => exact .refl
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    exact (hR e hc).trans (ih ((s.fine.east_spec e).1.trans hc))

/-- Each side of a completed edge of either family meets a marked corner. -/
theorem exists_marked_side (c : Bool) (x : (s.lineMapOf c).toMap.Dart)
    (hx : (s.lineMapOf c).fixedB x) :
    ∃ y ∈ (s.lineMapOf c).toMap.side x, (s.lineMapOf c).toMap.marked y := by
  cases c
  · obtain ⟨z, hxz, hzc, hza⟩ : ∃ z : s.fine.Dart,
        z ∈ (s.lineMapOf false).toMap.side x ∧ s.fine.family z = false ∧ s.IsAdded false z.1 := by
      cases hc : s.fine.family x
      · exact ⟨x, .refl, hc, hx⟩
      · refine ⟨s.fine.dartMap.rot.symm x, Relation.ReflTransGen.single (Or.inr ?_),
          (colour_rot_symm s.fine.dartMap x).trans (congrArg not hc),
          (s.fst_rot_symm x).symm ▸ hx⟩
        show _ = bif s.fine.family x then _ else _
        rw [hc]; rfl
    have hstep : ∀ e : s.fine.Dart, s.fine.family e = false → Relation.ReflTransGen
        (fun a b : s.fine.Dart => b = (s.lineMapOf false).toMap.sB a ∨
          b = (s.lineMapOf false).toMap.fA a) e (s.fine.dartMap.east e) := fun e he => by
      refine (Relation.ReflTransGen.single (b := s.fine.dartMap.next e) (Or.inl ?_)).tail
        (Or.inr ?_)
      · show _ = bif s.fine.family e then _ else _
        rw [he]; rfl
      · show _ = bif s.fine.family (s.fine.dartMap.next e) then _ else _
        rw [show s.fine.family (s.fine.dartMap.next e) = true from
          (s.fine.dartMap.colour_next e).trans (congrArg not he), s.fine.dartMap.next_eq_rot_east]
        exact ((Equiv.symm_apply_apply _ _).symm : _)
    obtain ⟨y, hy, hm⟩ := s.exists_marked_of_steps hstep hzc hza
    exact ⟨y, hxz.trans hy, hm⟩
  · obtain ⟨z, hxz, hzc, hza⟩ : ∃ z : s.fine.Dart,
        z ∈ (s.lineMapOf true).toMap.side x ∧ s.fine.family z = true ∧ s.IsAdded true z.1 := by
      cases hc : s.fine.family x
      · refine ⟨s.fine.dartMap.rot.symm x, Relation.ReflTransGen.single (Or.inr ?_),
          (colour_rot_symm s.fine.dartMap x).trans (congrArg not hc),
          (s.fst_rot_symm x).symm ▸ hx⟩
        show _ = bif s.fine.family x then _ else _
        rw [hc]; rfl
      · exact ⟨x, .refl, hc, hx⟩
    have hstep : ∀ e : s.fine.Dart, s.fine.family e = true → Relation.ReflTransGen
        (fun a b : s.fine.Dart => b = (s.lineMapOf true).toMap.sB a ∨
          b = (s.lineMapOf true).toMap.fA a) e (s.fine.dartMap.east e) := fun e he => by
      refine (Relation.ReflTransGen.single (b := s.fine.dartMap.next e) (Or.inl ?_)).tail
        (Or.inr ?_)
      · show _ = bif s.fine.family e then _ else _
        rw [he]; rfl
      · show _ = bif s.fine.family (s.fine.dartMap.next e) then _ else _
        rw [show s.fine.family (s.fine.dartMap.next e) = false from
          (s.fine.dartMap.colour_next e).trans (congrArg not he), s.fine.dartMap.next_eq_rot_east]
        exact ((Equiv.symm_apply_apply _ _).symm : _)
    obtain ⟨y, hy, hm⟩ := s.exists_marked_of_steps hstep hzc hza
    exact ⟨y, hxz.trans hy, hm⟩

variable {s}

/-- A non-empty set of unmarked corners that is closed along the regions and off the cut does not
exist if every part off the cut leaves the surface. -/
theorem IsPolygonal.eq_empty (hs : s.IsPolygonal) {O : Set F.Closed} (hoff : s.fine.off ⊆ O)
    (hleave : ∀ q ∈ O, ∃ y ∈ closure (connectedComponentIn O q), y ∉ F.surface)
    {T : Set s.fine.Dart} (hmark : ∀ e ∈ T, ¬ s.fine.IsMarked s.marked e)
    (hface : ∀ e ∈ T, ∀ a ∈ s.fine.face e, a ∈ T)
    (hedge : ∀ e ∈ T, ∀ c i θ v, s.fine.Covers e c i θ v → s.fine.path c i θ ∈ O →
      s.fine.flipDart e ∈ T)
    (hvert : ∀ e ∈ T, (e.1 : F.Closed) ∈ O → ∀ j, (e.1, j) ∈ T) : T = ∅ := by
  refine eq_empty_of_forall_notMem fun e he => ?_
  have heO := hoff (s.fine.cornerPoint_mem_off e)
  obtain ⟨y, hy, hys⟩ := hleave _ heO
  refine hys ?_
  obtain ⟨a, ha, hya⟩ := mem_iUnion₂.1 (closure_minimal
    (subset_closure_of_closed s.fine (fun a ha => hs.disc _ (s.fine.cornerPoint_mem_off a)
      (s.closure_cornerRegion_subset (hmark a ha))) hface hedge hvert he heO)
    ((Set.toFinite T).isClosed_biUnion fun _ _ => isClosed_closure) hy)
  exact s.closure_cornerRegion_subset (hmark a ha) hya

/-- The map is covered across the edges of the second family. -/
theorem IsPolygonal.isCovered (hs : s.IsPolygonal) : s.lineMap.toMap.IsCovered := by
  set T : Set s.fine.Dart := {x | ¬ ∃ k, s.lineMap.toMap.Reach k x}
  suffices h : T = ∅ from fun x => not_not.1 fun hx => eq_empty_iff_forall_notMem.1 h x hx
  have hT : ∀ {a b : s.fine.Dart}, s.lineMap.toMap.SameFace b a → a ∈ T → b ∈ T :=
    fun hba ha ⟨k, hk⟩ => ha ⟨k, hk.of_sameFace hba⟩
  refine hs.eq_empty (O := (s.fine.union false)ᶜ) (fun q hq => s.fine.mem_off_iff.1 hq false)
    (fun q hq => s.exists_notMem_of_union false hq) (fun e he hm => he ⟨0, .marked hm⟩)
    (fun e he a ha => hT (s.sameFace_iff.2 ha).symm he)
    (fun e he c i θ v hcov hO => ?_)
    fun e _ hO => absurd e.1.2.1 hO
  obtain rfl : c = true := by
    by_contra hc
    rw [Bool.not_eq_true] at hc
    exact hO (hc ▸ s.fine.path_mem_union c i θ)
  refine hT (s.sameFace_flipDart e).symm fun ⟨k, hk⟩ => he ⟨k + 1, ?_⟩
  have h1 := hk.cross
  have h2 : s.lineMap.toMap.fB (s.fine.dartMap.rot.symm e) = e := by
    have : s.lineMap.toMap.fB e = s.fine.dartMap.rot.symm e := by
      show (bif s.fine.family e then _ else _) = _
      rw [hcov.1]; rfl
    rw [← this]
    exact s.lineMap.toMap.fB_fB e
  rwa [h2] at h1

/-- The map is covered across the edges of the first family. -/
theorem IsPolygonal.isCovered_swap (hs : s.IsPolygonal) :
    (swapMap s.lineMap.toMap).IsCovered := by
  set T : Set s.fine.Dart := {x | ¬ ∃ k, (swapMap s.lineMap.toMap).Reach k x}
  suffices h : T = ∅ from fun x => not_not.1 fun hx => eq_empty_iff_forall_notMem.1 h x hx
  have hT : ∀ {a b : s.fine.Dart}, s.lineMap.toMap.SameFace b a → a ∈ T → b ∈ T :=
    fun hba ha ⟨k, hk⟩ => ha ⟨k, hk.of_sameFace (sameFace_swapMap.2 hba)⟩
  refine hs.eq_empty (O := (s.fine.union true)ᶜ) (fun q hq => s.fine.mem_off_iff.1 hq true)
    (fun q hq => s.exists_notMem_of_union true hq) (fun e he hm => he ⟨0, .marked hm⟩)
    (fun e he a ha => hT (s.sameFace_iff.2 ha).symm he)
    (fun e he c i θ v hcov hO => ?_)
    fun e _ hO => absurd e.1.2.2 hO
  obtain rfl : c = false := by
    by_contra hc
    rw [Bool.not_eq_false] at hc
    exact hO (hc ▸ s.fine.path_mem_union c i θ)
  refine hT (s.sameFace_flipDart e).symm fun ⟨k, hk⟩ => he ⟨k + 1, ?_⟩
  have h1 := hk.cross
  have h2 : (swapMap s.lineMap.toMap).fB (s.fine.dartMap.rot.symm e) = e := by
    have : s.lineMap.toMap.fA e = s.fine.dartMap.rot.symm e := by
      show (bif s.fine.family e then _ else _) = _
      rw [hcov.1]; rfl
    rw [← this]
    exact s.lineMap.toMap.fA_fA e
  rwa [h2] at h1

/-- The map is covered across the free edges of both families. -/
theorem IsPolygonal.isCoveredAcross (hs : s.IsPolygonal) : s.lineMap.IsCoveredAcross := by
  set L := s.lineMap
  set T : Set s.fine.Dart := {x | ¬ ∃ k, L.ReachAcross k x}
  suffices h : T = ∅ from fun x => not_not.1 fun hx => eq_empty_iff_forall_notMem.1 h x hx
  have hT : ∀ {a b : s.fine.Dart}, L.toMap.SameFace b a → a ∈ T → b ∈ T :=
    fun hba ha ⟨k, hk⟩ => ha ⟨k, hk.face hba⟩
  -- across the axis of a family that is free at the crossing
  have hA : ∀ {a : s.fine.Dart}, a ∈ T → ¬ L.fixedA a → L.toMap.fA a ∈ T :=
    fun {a} ha hf ⟨k, hk⟩ => ha ⟨k + 1, L.toMap.fA_fA a ▸ hk.crossA (by
      intro h
      apply hf
      change s.IsAdded false (L.toMap.fA a : s.fine.Dart).1 at h
      simp only [L, lineMap, dartSquares] at h
      cases hc : s.fine.family a <;>
        simp [hc] at h <;> exact h)⟩
  have hB : ∀ {a : s.fine.Dart}, a ∈ T → ¬ L.fixedB a → L.toMap.fB a ∈ T :=
    fun {a} ha hf ⟨k, hk⟩ => ha ⟨k + 1, L.toMap.fB_fB a ▸ hk.crossB (by
      intro h
      apply hf
      change s.IsAdded true (L.toMap.fB a : s.fine.Dart).1 at h
      simp only [L, lineMap, dartSquares] at h
      cases hc : s.fine.family a <;>
        simp [hc] at h <;> exact h)⟩
  refine hs.eq_empty (O := (s.addedUnion false ∪ s.addedUnion true)ᶜ)
    (fun q hq h => ?_) (fun q hq => s.exists_notMem_of_added hq)
    (fun e he hm => he ⟨0, .marked hm⟩)
    (fun e he a ha => hT (s.sameFace_iff.2 ha).symm he)
    (fun e he c i θ v hcov hO => ?_)
    (fun e he hO => ?_)
  · rcases h with h | h
    exacts [s.fine.mem_off_iff.1 hq false (s.union_eq false ▸ Or.inr h),
      s.fine.mem_off_iff.1 hq true (s.union_eq true ▸ Or.inr h)]
  · refine hT (s.sameFace_flipDart e).symm ?_
    have hfree : ¬ s.IsAdded c e.1 := by
      intro h
      have hle : s.diagram.size ≤ (i : ℕ) := by
        rw [← hcov.2.2.1]
        unfold CurvePair.curveIndex
        rw [hcov.1]
        exact h
      refine hO ?_
      have hmem : s.fine.path c i θ ∈ s.addedUnion c := by
        refine mem_iUnion.2 ⟨⟨_, Nat.sub_lt_left_of_lt_add hle i.2⟩, ?_⟩
        rw [← s.range_natAdd]
        exact ⟨Circle.exp θ, by rw [CurvePair.path]; congr 1; ext; simp [Nat.add_sub_cancel' hle]⟩
      cases c
      exacts [Or.inl hmem, Or.inr hmem]
    cases c
    · refine (?_ : L.toMap.fA e = s.fine.dartMap.rot.symm e) ▸ hA he hfree
      show (bif s.fine.family e then _ else _) = _
      rw [hcov.1]; rfl
    · refine (?_ : L.toMap.fB e = s.fine.dartMap.rot.symm e) ▸ hB he hfree
      show (bif s.fine.family e then _ else _) = _
      rw [hcov.1]; rfl
  · have hfree : ∀ c, ¬ s.IsAdded c e.1 := fun c h => hO (by
      have h' := s.isAdded_iff.1 h
      cases c
      exacts [Or.inl h', Or.inr h'])
    have hstep : ∀ k : ZMod 4, (e.1, k) ∈ T → (e.1, k + 1) ∈ T := fun k hk => by
      cases hc : s.fine.family ((e.1, k) : s.fine.Dart)
      · refine (?_ : L.toMap.fB ((e.1, k) : s.fine.Dart) = (e.1, k + 1)) ▸ hB hk (hfree true)
        show (bif s.fine.family _ then _ else _) = _
        rw [hc]; rfl
      · refine (?_ : L.toMap.fA ((e.1, k) : s.fine.Dart) = (e.1, k + 1)) ▸ hA hk (hfree false)
        show (bif s.fine.family _ then _ else _) = _
        rw [hc]; rfl
    intro j
    have h0 : (e.1, e.2) ∈ T := he
    have h1 := hstep _ h0
    have h2 := hstep _ h1
    have h3 := hstep _ h2
    have hj : ∀ a b : ZMod 4, b = a ∨ b = a + 1 ∨ b = a + 1 + 1 ∨ b = a + 1 + 1 + 1 := by decide
    rcases hj e.2 j with rfl | rfl | rfl | rfl
    exacts [h0, h1, h2, h3]

end Sutured.Nice.Stage
