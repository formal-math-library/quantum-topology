/-
Paired chords of one region join the same faces.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Realisation.CellPoints
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Realisation.FaceChords
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Realisation.Shape

/-!
# Planarity round the chords of a region

Two chords of gaps of one region whose ends in a face are joined there, apart from the middle
points of the intervals, have their other ends in one face too, and in that face these ends do
not separate middle points of two members.  Both times the sphere of a ball would otherwise carry
two disjoint connections that cross outside a disc: a side of the region, or the further face.

## Main results

* `SkeinStructure.Guts.DiscSystem.exists_edge_of_mem_region`: a member has an edge in the faces
  at the ends of a chord of its region.
* `SkeinStructure.Guts.DiscSystem.face_gapSide_eq_of_joined`: the other ends are in one face.
* `SkeinStructure.Guts.DiscSystem.false_of_separated_mids`: they do not separate middle points.
-/

open Set Metric Topology
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts.DiscSystem

variable {X : Type*} [TopologicalSpace X] {P : Set X} {m : ℕ} {D : DiscSystem P m}

/-- The angle of a point at an edge of a cell, counted on from another of its edges. -/
theorem cellPoint_eq_rimPoint {V : Set (Σ i, Fin (D.sides i))} (hV : V ∈ D.cells)
    {s x : Σ i, Fin (D.sides i)} (hs : s ∈ V) (hx : x ∈ V) (t r : ℝ) :
    D.cellPoint V x t r = rimPoint (Real.pi * (2 * ((s.2 : ℕ) + (D.slotSteps s x : ℝ)) +
      D.cellPos V x + r * D.cellWidth s.1 t) / D.sides s.1) := by
  obtain ⟨i, f⟩ := s
  obtain ⟨i', g⟩ := x
  obtain rfl : i = i' := fst_eq_of_mem_cells hV hs hx
  obtain ⟨l, hl⟩ := exists_steps_cast (D := D) (s := ⟨i, f⟩) (x := ⟨i, g⟩) rfl
  refine Subtype.ext ?_
  show D.rimAt i _ = D.rimAt i _
  rw [← rimAt_add_period i _ (-l)]
  congr 1
  simp only at hl
  rw [hl]
  push_cast
  ring

/-- The point at an edge of a cell is in the face of that edge. -/
theorem face_side_cellPoint (hD : D.IsPrime) {i : Fin m} {b : Bool}
    {V : Set (Σ i, Fin (D.sides i))} (hV : V ∈ D.cellsOn i) {x : Σ i, Fin (D.sides i)}
    (hx : x ∈ V) {t r : ℝ} (ht : |t| ≤ 1) (hr : |r| ≤ 1) :
    D.face (D.side i b (D.cellPoint V x t r)) = D.edgeFace x.1 b x.2 := by
  rw [← hV.2 x hx]
  exact (connectedComponentIn_eq (side_cellPoint_mem hD hV.1 hx b ht hr)).symm

/-- The face at an end of the chord of a gap is that of the edge beside it. -/
theorem exists_edge_gapSide (hD : D.IsPrime) (q : D.gaps) (e : Bool) :
    ∃ x ∈ q.1.2.1, x = (bif e then D.cellNext q.1.2.1 q.1.2.2 else q.1.2.2) ∧
      D.edgeFace x.1 q.1.1.2 x.2 = D.face (D.gapSide q 1 (endPoint e)) := by
  cases e
  · refine ⟨_, q.2.2.1, rfl, ?_⟩
    rw [gapSide, show endPoint false = 0 from rfl, gapPoint_zero,
      face_side_cellPoint hD q.2.1 q.2.2.1 abs_one.le abs_one.le]
  · refine ⟨_, (cellNext_spec hD q.2.1.1 q.1.2.2).1, rfl, ?_⟩
    rw [gapSide, show endPoint true = 1 from rfl, gapPoint_one hD,
      face_side_cellPoint hD q.2.1 (cellNext_spec hD q.2.1.1 q.1.2.2).1 abs_one.le (by simp)]

/-- The ends of the chord of a gap are in different faces. -/
theorem face_gapSide_endPoint_ne (hD : D.IsPrime) (q : D.gaps) (e : Bool) :
    D.face (D.gapSide q 1 (endPoint !e)) ≠ D.face (D.gapSide q 1 (endPoint e)) := by
  intro h
  obtain ⟨x, hx, hxe, hxF⟩ := exists_edge_gapSide hD q e
  obtain ⟨y, hy, hye, hyF⟩ := exists_edge_gapSide hD q (!e)
  have he := eq_of_edgeFace_eq hD q.2.1.1 hy hx (hyF.trans (h.trans hxF.symm))
  cases e
  · exact (cellNext_spec hD q.2.1.1 q.1.2.2).2.1 (hye.symm.trans (he.trans hxe))
  · exact (cellNext_spec hD q.2.1.1 q.1.2.2).2.1 (hxe.symm.trans (he.symm.trans hye))

/-- The chord of a gap on its side is closed and connected and runs through its ends. -/
theorem isClosed_range_gapSide [T2Space X] (q : D.gaps) :
    IsClosed (range (D.gapSide q 1)) ∧ IsPreconnected (range (D.gapSide q 1)) :=
  have h : Continuous (D.gapSide q 1) := (continuous_side _ _).comp
    (continuous_gapPoint q continuous_const continuous_id)
  ⟨(isCompact_range h).isClosed, isPreconnected_range h⟩

/-- The chord of a gap meets the faces at its ends only. -/
theorem exists_face_eq_of_gapSide_mem (q : D.gaps) {u : I} {a : X}
    (h : D.gapSide q 1 u ∈ D.face a) :
    ∃ e, D.face a = D.face (D.gapSide q 1 (endPoint e)) := by
  have hn : ‖(D.gapPoint q 1 u : ℂ)‖ = 1 :=
    ((D.slab_mem_iff _ _).1 (connectedComponentIn_subset _ _ h).1).1
  have hu : D.gapPoint q 1 u ∈ chordSet (D.gapPoint q 1 0) (D.gapPoint q 1 1) := by
    simp only [chordSet, mem_preimage, gapPoint, Icc.coe_zero, Icc.coe_one,
      AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one, segment_eq_image_lineMap]
    exact mem_image_of_mem _ u.2
  rw [show D.face a = D.face (D.gapSide q 1 u) from connectedComponentIn_eq h, gapSide]
  rcases eq_or_eq_of_mem_chordSet hu hn with e | e <;> rw [e]
  exacts [⟨false, rfl⟩, ⟨true, rfl⟩]

/-- A segment between middle points of a cell meets the faces at its ends only. -/
theorem face_eq_of_mem_chordSet (hD : D.IsPrime) {i : Fin m} {b : Bool}
    {V : Set (Σ i, Fin (D.sides i))} (hV : V ∈ D.cellsOn i) {x y : Σ i, Fin (D.sides i)}
    (hx : x ∈ V) (hy : y ∈ V) {v : closedBall (0 : ℂ) 1}
    (hv : v ∈ chordSet (D.cellPoint V x 1 0) (D.cellPoint V y 1 0)) {a : X}
    (h : D.side i b v ∈ D.face a) :
    D.face a = D.edgeFace x.1 b x.2 ∨ D.face a = D.edgeFace y.1 b y.2 := by
  have hn := ((D.slab_mem_iff _ _).1 (connectedComponentIn_subset _ _ h).1).1
  rw [show D.face a = D.face (D.side i b v) from connectedComponentIn_eq h]
  rcases eq_or_eq_of_mem_chordSet hv hn with rfl | rfl
  exacts [Or.inl (face_side_cellPoint hD hV hx abs_one.le (by simp)),
    Or.inr (face_side_cellPoint hD hV hy abs_one.le (by simp))]

/-- A segment between middle points of a member of a region misses the chord of its gap. -/
theorem gapSide_notMem_segment (hD : D.IsPrime) (q : D.gaps) {w : Fin m × Bool}
    {V : Set (Σ i, Fin (D.sides i))} (hV : V ∈ D.cellsOn w.1)
    (hVΦ : D.cellFaces w.2 V = D.gapRegion q) {x y : Σ i, Fin (D.sides i)} (hx : x ∈ V)
    (hy : y ∈ V) (u : I) : D.gapSide q 1 u ∉
      D.side w.1 w.2 '' chordSet (D.cellPoint V x 1 0) (D.cellPoint V y 1 0) := by
  rintro ⟨v, hv, he⟩
  obtain ⟨hw, rfl⟩ := side_inj he
  obtain ⟨i, b⟩ := w
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hw
  simp only at hV hVΦ h1 h2
  subst h1 h2
  obtain rfl : V = q.1.2.1 := eq_of_cellFaces_eq hD hV q.2.1 hVΦ
  have hs := q.2.2.1
  have hsi := q.2.1.2 _ hs
  obtain ⟨w₁, -⟩ := cellWidth_bounds (D := D) (t := (1 : ℝ)) _ q.1.2.2.2.pos abs_one.le
  have hpos : ∀ z ∈ q.1.2.1, 0 < chordMap (D.rimAt q.1.1.1 (D.gapStart q.1.2.1 1 q.1.2.2))
      (D.rimAt q.1.1.1 (D.gapStop q.1.2.1 1 q.1.2.2)) (D.cellPoint q.1.2.1 z 1 0 : ℂ) := by
    intro z hz
    have hd : ¬ ((z = q.1.2.2 ∧ (0 : ℝ) = D.cellWidth q.1.2.2.1 1) ∨
        (z = D.cellNext q.1.2.1 q.1.2.2 ∧ (0 : ℝ) = -D.cellWidth q.1.2.2.1 1)) := by
      rintro (⟨-, h⟩ | ⟨-, h⟩) <;> linarith
    have := (chordMap_edge hD q.2.1.1 hs hz abs_one.le (by simpa using w₁.le)).2 hd
    simpa [cellPoint, hsi, q.2.1.2 _ hz] using this
  have hzero : chordMap (D.rimAt q.1.1.1 (D.gapStart q.1.2.1 1 q.1.2.2))
      (D.rimAt q.1.1.1 (D.gapStop q.1.2.1 1 q.1.2.2)) (D.gapPoint q 1 u : ℂ) = 0 :=
    ((setOf_chordMap_eq_zero (norm_rimAt _ _) (norm_rimAt _ _)
      (rimAt_gapStart_ne hD q.2.1.1 hs hsi abs_one.le)).ge
        ((range_gapPoint q 1).subset ⟨_, mem_range_self u, rfl⟩)).2
  set L := chordMap (D.rimAt q.1.1.1 (D.gapStart q.1.2.1 1 q.1.2.2))
    (D.rimAt q.1.1.1 (D.gapStop q.1.2.1 1 q.1.2.2))
  have hv' : L (D.gapPoint q 1 u : ℂ) ∈ Ioi (0 : ℝ) :=
    ((convex_Ioi (0 : ℝ)).affine_preimage L).segment_subset (hpos x hx) (hpos y hy) hv
  exact (mem_Ioi.1 hv').ne' hzero

/-- **A member of a region has an edge in the face at an end of a chord of the region.** -/
theorem exists_edge_of_mem_region {q : D.gaps} {w : Fin m × Bool}
    {V : Set (Σ i, Fin (D.sides i))} (hV : V ∈ D.cellsOn w.1)
    (he : D.cellFaces w.2 V = D.gapRegion q) (e : Bool) (hD : D.IsPrime) :
    ∃ x ∈ V, x.1 = w.1 ∧ D.edgeFace x.1 w.2 x.2 = D.face (D.gapSide q 1 (endPoint e)) := by
  obtain ⟨x, hx, -, hxF⟩ := exists_edge_gapSide hD q e
  obtain ⟨y, hy, hyF⟩ := he.superset ⟨x, hx, rfl⟩
  exact ⟨y, hy, hV.2 y hy, hyF.trans hxF⟩

/-- **Chords of one region joined in a face have their other ends in one face.** -/
theorem face_gapSide_eq_of_joined (hX : IsPared P) (hD : D.IsPrime) (q q' : D.gaps) (e e' : Bool)
    (hne : q'.1.1 ≠ q.1.1) (hΦ : D.gapRegion q' = D.gapRegion q)
    (he : D.face (D.gapSide q' 1 (endPoint e')) = D.face (D.gapSide q 1 (endPoint e)))
    {S : Set X} (hSc : IsClosed S) (hSp : IsPreconnected S)
    (hSF : S ⊆ D.face (D.gapSide q 1 (endPoint e)))
    (ha : D.gapSide q 1 (endPoint e) ∈ S) (ha' : D.gapSide q' 1 (endPoint e') ∈ S)
    (hSs : ∀ i b z, D.side i b z ∈ S →
      D.side i b z = D.gapSide q 1 (endPoint e) ∨ D.side i b z = D.gapSide q' 1 (endPoint e'))
    (hK : ∀ (w w' : Fin m × Bool) (V V' : Set (Σ i, Fin (D.sides i)))
      (x x' : Σ i, Fin (D.sides i)), V ∈ D.cellsOn w.1 → V' ∈ D.cellsOn w'.1 →
      D.cellFaces w.2 V = D.gapRegion q → D.cellFaces w'.2 V' = D.gapRegion q →
      x ∈ V → x' ∈ V' → D.edgeFace x.1 w.2 x.2 = D.face (D.gapSide q 1 (endPoint e)) →
      D.edgeFace x'.1 w'.2 x'.2 = D.face (D.gapSide q 1 (endPoint e)) →
      ∃ K ⊆ D.face (D.gapSide q 1 (endPoint e)), IsClosed K ∧ IsPreconnected K ∧ Disjoint K S ∧
        D.side x.1 w.2 (D.cellPoint V x 1 0) ∈ K ∧ D.side x'.1 w'.2 (D.cellPoint V' x' 1 0) ∈ K ∧
        ∀ i b z, D.side i b z ∈ K → D.side i b z = D.side x.1 w.2 (D.cellPoint V x 1 0) ∨
          D.side i b z = D.side x'.1 w'.2 (D.cellPoint V' x' 1 0)) :
    D.face (D.gapSide q' 1 (endPoint !e')) = D.face (D.gapSide q 1 (endPoint !e)) := by
  have := hX.t2Space
  by_contra hG
  set V := q.1.2.1
  set V' := q'.1.2.1
  set s' := q'.1.2.2
  obtain ⟨x, hx, -, hxF⟩ := exists_edge_gapSide hD q e
  obtain ⟨x', hx', hx'e, hx'F⟩ := exists_edge_gapSide hD q' e'
  obtain ⟨z', hz', hz'e, hz'F⟩ := exists_edge_gapSide hD q' (!e')
  obtain ⟨y, hy, -, hyF⟩ := exists_edge_of_mem_region (q := q') q.2.1 hΦ.symm (!e') hD
  obtain ⟨y', hy', -, hy'F⟩ := exists_edge_of_mem_region (q := q) q'.2.1 hΦ (!e) hD
  obtain ⟨K, hKF, hKc, hKp, hKS, hKx, hKx', hKs⟩ := hK q.1.1 q'.1.1 V V' x x' q.2.1 q'.2.1 rfl hΦ
    hx hx' hxF (hx'F.trans he)
  rw [q.2.1.2 x hx] at hKx
  rw [q'.2.1.2 x' hx'] at hKx'
  have hFG := face_gapSide_endPoint_ne hD q e
  have hFG' : D.face (D.gapSide q' 1 (endPoint !e')) ≠ D.face (D.gapSide q 1 (endPoint e)) :=
    he ▸ face_gapSide_endPoint_ne hD q' e'
  set F := D.face (D.gapSide q 1 (endPoint e)) with hFdef
  set G := D.face (D.gapSide q 1 (endPoint !e)) with hGdef
  set G' := D.face (D.gapSide q' 1 (endPoint !e')) with hG'def
  have one : ∀ {v a c : X}, v ∈ D.face a → v ∈ D.face c → D.face a = D.face c := fun h h' =>
    (connectedComponentIn_eq h).trans (connectedComponentIn_eq h').symm
  -- the two connections
  set seg := D.side q.1.1.1 q.1.1.2 '' chordSet (D.cellPoint V x 1 0) (D.cellPoint V y 1 0)
  set A := range (D.gapSide q 1) ∪ S ∪ G
  set B := G' ∪ seg ∪ K
  have hmid : ∀ {w : Fin m × Bool} {V : Set (Σ i, Fin (D.sides i))} {z : Σ i, Fin (D.sides i)},
      V ∈ D.cellsOn w.1 → z ∈ V →
      D.side w.1 w.2 (D.cellPoint V z 1 0) ∈ D.edgeFace z.1 w.2 z.2 := fun {w V z} hV hz => by
    rw [← hV.2 z hz]
    exact side_cellPoint_mem hD hV.1 hz w.2 abs_one.le (by simp)
  have hyG' : D.side q.1.1.1 q.1.1.2 (D.cellPoint V y 1 0) ∈ G' := hyF ▸ hmid q.2.1 hy
  have hend : ∀ a ∈ P ∩ D.cut, a ∈ D.face a := fun a h => mem_connectedComponentIn h
  have haP : ∀ q : D.gaps, ∀ e, D.gapSide q 1 (endPoint e) ∈ P ∩ D.cut := fun q e => by
    obtain ⟨x, hx, -, hxF⟩ := exists_edge_gapSide hD q e
    exact connectedComponentIn_nonempty_iff.1 ⟨_, hxF ▸ hmid q.2.1 hx⟩
  have hGq : D.gapSide q 1 (endPoint !e) ∈ G := hend _ (haP q _)
  have hS' : ∀ v ∈ seg, v ∉ S := by
    rintro _ ⟨v, hv, rfl⟩ h
    rcases hSs _ _ _ h with h' | h'
    · exact gapSide_notMem_segment hD q q.2.1 rfl hx hy _ ⟨v, hv, h'⟩
    · exact gapSide_notMem_segment hD q' q.2.1 hΦ.symm hx hy _ ⟨v, hv, h'⟩
  have hd : Disjoint B A := by
    rw [disjoint_left]
    rintro v ((hv | hv) | hv) ((⟨u, rfl⟩ | hv') | hv')
    · obtain ⟨c, hc⟩ := exists_face_eq_of_gapSide_mem q hv
      rcases eq_or_ne c e with rfl | hce
      · exact hFG' hc
      · exact hG (by rwa [Bool.eq_not.2 hce] at hc)
    · exact hFG' (one hv (hSF hv'))
    · exact hG (one hv hv')
    · exact gapSide_notMem_segment hD q q.2.1 rfl hx hy u hv
    · exact hS' v hv hv'
    · obtain ⟨v, hv, rfl⟩ := hv
      rcases face_eq_of_mem_chordSet hD q.2.1 hx hy hv hv' with h | h
      · exact hFG (h.trans hxF)
      · exact hG (h.trans hyF).symm
    · rcases hKs _ _ _ hv with h | h
      · refine gapSide_notMem_segment hD q q.2.1 rfl hx hy u ⟨_, left_mem_chordSet _ _, ?_⟩
        rw [gapSide, h, q.2.1.2 x hx]
      · rw [q'.2.1.2 x' hx'] at h
        exact hne (side_inj h).1.symm
    · exact disjoint_left.1 hKS hv hv'
    · exact hFG (one hv' (hKF hv))
  have hAp : IsPreconnected A :=
    IsPreconnected.union _ (Or.inl ⟨endPoint !e, rfl⟩) hGq
      (IsPreconnected.union _ ⟨endPoint e, rfl⟩ ha (isClosed_range_gapSide q).2 hSp)
      isPreconnected_connectedComponentIn
  have hBp : IsPreconnected B :=
    IsPreconnected.union _ (Or.inr ⟨_, left_mem_chordSet _ _, rfl⟩) hKx
      (IsPreconnected.union _ hyG' ⟨_, right_mem_chordSet _ _, rfl⟩
        isPreconnected_connectedComponentIn
        ((isPreconnected_chordSet _ _).image _ (continuous_side _ _).continuousOn)) hKp
  have hAc : IsClosed A :=
    ((isClosed_range_gapSide q).1.union hSc).union (isClosed_face hX.isClosed _)
  have hBc : IsClosed B := ((isClosed_face hX.isClosed _).union
    ((isClosed_chordSet _ _).isCompact.image (continuous_side _ _)).isClosed).union hKc
  -- their places on the sphere of the side of the second chord
  obtain ⟨ι, ε, hι, hεc, hεi, hε, hsph⟩ := exists_sphere_of_side (D := D) hX q'.1.1.1 q'.1.1.2
  obtain ⟨hAι, hAoff⟩ := hsph A hAp (by
    rintro v ((⟨u, rfl⟩ | hv) | hv)
    exacts [Or.inr ⟨q.1.1, hne.symm, mem_range_self _⟩,
      Or.inl (connectedComponentIn_subset _ _ (hSF hv)),
      Or.inl (connectedComponentIn_subset _ _ hv)])
    ⟨_, Or.inl (Or.inr ha')⟩
  obtain ⟨hBι, hBoff⟩ := hsph B hBp (by
    rintro v ((hv | ⟨u, -, rfl⟩) | hv)
    exacts [Or.inl (connectedComponentIn_subset _ _ hv),
      Or.inr ⟨q.1.1, hne.symm, mem_range_self _⟩,
      Or.inl (connectedComponentIn_subset _ _ (hKF hv))])
    ⟨_, Or.inr hKx'⟩
  have hpre : ∀ {U : Set X}, IsPreconnected U → U ⊆ range ι → IsPreconnected (ι ⁻¹' U) :=
    fun {U} h h' => hι.isInducing.isPreconnected_image.1 (by rwa [image_preimage_eq_of_subset h'])
  -- the order round the rim
  have hV' : V' ∈ D.cells := q'.2.1.1
  have hs' : s' ∈ V' := q'.2.2.1
  obtain ⟨hn, hns, hnn⟩ := cellNext_spec hD hV' s'
  have hy'x : y' ≠ x' := fun h => by
    subst h
    exact hFG (hy'F.symm.trans (hx'F.trans he))
  have hy'z : y' ≠ z' := fun h => by
    subst h
    exact hG (hz'F.symm.trans hy'F)
  have hys : y' ≠ s' ∧ y' ≠ D.cellNext V' s' := by
    cases e' <;> simp only [Bool.not_false, Bool.not_true, cond_true, cond_false] at hx'e hz'e
    exacts [⟨fun h => hy'x (h.trans hx'e.symm), fun h => hy'z (h.trans hz'e.symm)⟩,
      ⟨fun h => hy'z (h.trans hz'e.symm), fun h => hy'x (h.trans hx'e.symm)⟩]
  have hstep : D.firstStep V' s' < D.slotSteps s' y' :=
    lt_of_le_of_ne (firstStep_le hy' hys.1) fun h =>
      hys.2 (eq_cellNext hD hV' hs' (fst_eq_of_mem_cells hV' hy' hs') h.symm)
  set n := D.firstStep V' s'
  have hn₁ := (firstStep_bounds hD hV' hs').1
  have hr₁ : (n : ℝ) + 1 ≤ D.slotSteps s' y' := by exact_mod_cast hstep
  have hr₂ : (D.slotSteps s' y' : ℝ) + 1 ≤ D.sides s'.1 := by
    exact_mod_cast Nat.succ_le_of_lt (slotSteps_lt s' y')
  have hp : ∀ z ∈ V', 0 < D.cellPos V' z - D.cellWidth s'.1 1 ∧
      D.cellPos V' z + D.cellWidth s'.1 1 < 1 := fun z hz => by
    obtain ⟨p₁, p₂⟩ := cellPos_bounds hD hV' hz
    obtain ⟨-, w₂⟩ := cellWidth_bounds (D := D) (t := (1 : ℝ)) s'.1 s'.2.pos abs_one.le
    rw [← fst_eq_of_mem_cells hV' hs' hz] at p₁ p₂
    have e3 : 3 / (16 * (D.sides s'.1 : ℝ)) = 3 / 16 * (1 / D.sides s'.1) := by ring
    have hk : (0 : ℝ) < 1 / D.sides s'.1 := div_pos one_pos (Nat.cast_pos.2 s'.2.pos)
    constructor <;> linarith
  obtain ⟨hw, -⟩ := cellWidth_bounds (D := D) (t := (1 : ℝ)) s'.1 s'.2.pos abs_one.le
  obtain ⟨a₁, a₂⟩ := hp s' hs'
  obtain ⟨b₁, b₂⟩ := hp _ hn
  obtain ⟨c₁, c₂⟩ := hp y' hy'
  have hk : (0 : ℝ) < D.sides s'.1 := Nat.cast_pos.2 s'.2.pos
  have hzero : D.slotSteps s' s' = 0 := by simp [slotSteps]
  let U : (Σ i, Fin (D.sides i)) → ℝ → ℝ := fun z r =>
    2 * ((s'.2 : ℕ) + (D.slotSteps s' z : ℝ)) + D.cellPos V' z + r * D.cellWidth s'.1 1
  have hU : ∀ z ∈ V', ∀ r, ι (ε (rimPoint (Real.pi * U z r / D.sides s'.1))) =
      D.side q'.1.1.1 q'.1.1.2 (D.cellPoint V' z 1 r) := fun z hz r => by
    rw [hε, cellPoint_eq_rimPoint hV' hs' hz]
  have hzG' : D.side q'.1.1.1 q'.1.1.2 (D.cellPoint V' z' 1 0) ∈ G' := hz'F ▸ hmid q'.2.1 hz'
  have hyG : D.side q'.1.1.1 q'.1.1.2 (D.cellPoint V' y' 1 0) ∈ G := hy'F ▸ hmid q'.2.1 hy'
  obtain ⟨u₁, h01, h12, hu₁⟩ : ∃ u₁, U s' 0 < u₁ ∧ u₁ < U (D.cellNext V' s') 0 ∧
      ι (ε (rimPoint (Real.pi * u₁ / D.sides s'.1))) = D.gapSide q' 1 (endPoint e') := by
    cases e'
    · refine ⟨U s' 1, ?_, ?_, ?_⟩
      · simp only [U]
        linarith
      · simp only [U, hzero, hnn, Nat.cast_zero]
        linarith
      · rw [hU _ hs', gapSide, show endPoint false = 0 from rfl, gapPoint_zero]
    · refine ⟨U (D.cellNext V' s') (-1), ?_, ?_, ?_⟩
      · simp only [U, hzero, hnn, Nat.cast_zero]
        linarith
      · simp only [U]
        linarith
      · rw [hU _ hn, gapSide, show endPoint true = 1 from rfl, gapPoint_one hD]
  have hmids : ι (ε (rimPoint (Real.pi * U s' 0 / D.sides s'.1))) ∈ B ∧
      ι (ε (rimPoint (Real.pi * U (D.cellNext V' s') 0 / D.sides s'.1))) ∈ B := by
    rw [hU _ hs', hU _ hn]
    cases e' <;> simp only [Bool.not_false, Bool.not_true, cond_true, cond_false] at hx'e hz'e <;>
      rw [hx'e] at hKx' <;> rw [hz'e] at hzG'
    exacts [⟨Or.inr hKx', Or.inl (Or.inl hzG')⟩, ⟨Or.inl (Or.inl hzG'), Or.inr hKx'⟩]
  have mono : ∀ {a b : ℝ}, a < b → Real.pi * a / D.sides s'.1 < Real.pi * b / D.sides s'.1 :=
    fun h => div_lt_div_of_pos_right (mul_lt_mul_of_pos_left h Real.pi_pos) hk
  have eturn : Real.pi * U s' 0 / D.sides s'.1 + 2 * Real.pi =
      Real.pi * (U s' 0 + 2 * D.sides s'.1) / D.sides s'.1 := by field_simp
  refine false_of_crossing_spans hεc hεi (mono h01) (mono h12)
    (θ₃ := Real.pi * U y' 0 / D.sides s'.1) (mono ?_) (eturn ▸ mono ?_)
    (hpre hBp hBι) (hBc.preimage hι.continuous) (hpre hAp hAι) (hAc.preimage hι.continuous)
    (hd.preimage ι) (fun v hv => ?_) hmids.1 hmids.2 ?_ ?_
  · simp only [U, hnn]
    linarith
  · simp only [U, hzero, Nat.cast_zero]
    linarith
  · simp only [mem_preimage, hε]
    exact ⟨hBoff v hv, hAoff v hv⟩
  · rw [mem_preimage, hu₁]
    exact Or.inl (Or.inr ha')
  · rw [mem_preimage, hU _ hy']
    exact Or.inr hyG

/-- **In the further face the ends of two joined chords do not separate middle points of two
members of the region.** -/
theorem false_of_separated_mids (hX : IsPared P) (hD : D.IsPrime) (q q' : D.gaps) (e e' : Bool)
    (hΦ : D.gapRegion q' = D.gapRegion q)
    {S : Set X} (hSc : IsClosed S) (hSp : IsPreconnected S)
    (hSF : S ⊆ D.face (D.gapSide q 1 (endPoint e)))
    (ha : D.gapSide q 1 (endPoint e) ∈ S) (ha' : D.gapSide q' 1 (endPoint e') ∈ S)
    (hSs : ∀ i b z, D.side i b z ∈ S →
      D.side i b z = D.gapSide q 1 (endPoint e) ∨ D.side i b z = D.gapSide q' 1 (endPoint e'))
    {w w' : Fin m × Bool} {V V' : Set (Σ i, Fin (D.sides i))}
    (hV : V ∈ D.cellsOn w.1) (hV' : V' ∈ D.cellsOn w'.1)
    (hVΦ : D.cellFaces w.2 V = D.gapRegion q) (hV'Φ : D.cellFaces w'.2 V' = D.gapRegion q)
    {x x' y y' : Σ i, Fin (D.sides i)} (hx : x ∈ V) (hx' : x' ∈ V') (hy : y ∈ V) (hy' : y' ∈ V')
    {K : Set X} (hKF : K ⊆ D.face (D.gapSide q 1 (endPoint e))) (hKc : IsClosed K)
    (hKp : IsPreconnected K) (hKS : Disjoint K S)
    (hK : D.side x.1 w.2 (D.cellPoint V x 1 0) ∈ K)
    (hK' : D.side x'.1 w'.2 (D.cellPoint V' x' 1 0) ∈ K)
    (hKs : ∀ i b z, D.side i b z ∈ K → D.side i b z = D.side x.1 w.2 (D.cellPoint V x 1 0) ∨
      D.side i b z = D.side x'.1 w'.2 (D.cellPoint V' x' 1 0))
    {φ : ℂ → X} (hφ : ContinuousOn φ (closedBall 0 1)) (hφi : InjOn φ (closedBall 0 1))
    (himg : φ '' closedBall 0 1 = D.face (D.gapSide q 1 (endPoint !e)))
    (hφs : ∀ v ∈ ball (0 : ℂ) 1, ∀ i b z, φ v ≠ D.side i b z)
    {θ : Fin 4 → ℝ} (hθ : StrictMono θ) (hθ' : θ 3 < θ 0 + 2 * Real.pi)
    (h0 : φ (Circle.exp (θ 0)) = D.gapSide q 1 (endPoint !e))
    (h2 : φ (Circle.exp (θ 2)) = D.gapSide q' 1 (endPoint !e'))
    (h1 : φ (Circle.exp (θ 1)) = D.side y.1 w.2 (D.cellPoint V y 1 0))
    (h3 : φ (Circle.exp (θ 3)) = D.side y'.1 w'.2 (D.cellPoint V' y' 1 0)) : False := by
  have := hX.t2Space
  rw [hV.2 x hx] at hK hKs
  rw [hV'.2 x' hx'] at hK' hKs
  rw [hV.2 y hy] at h1
  rw [hV'.2 y' hy'] at h3
  have hFG := face_gapSide_endPoint_ne hD q e
  set F := D.face (D.gapSide q 1 (endPoint e)) with hFdef
  set G := D.face (D.gapSide q 1 (endPoint !e)) with hGdef
  set seg := D.side w.1 w.2 '' chordSet (D.cellPoint V x 1 0) (D.cellPoint V y 1 0)
  set seg' := D.side w'.1 w'.2 '' chordSet (D.cellPoint V' x' 1 0) (D.cellPoint V' y' 1 0)
  set A := range (D.gapSide q 1) ∪ S ∪ range (D.gapSide q' 1)
  set B := seg ∪ K ∪ seg'
  have hsegs : ∀ u, (D.gapSide q 1 u ∉ seg ∪ seg') ∧ D.gapSide q' 1 u ∉ seg ∪ seg' := fun u => by
    simp only [mem_union, not_or]
    exact ⟨⟨gapSide_notMem_segment hD q hV hVΦ hx hy u,
      gapSide_notMem_segment hD q hV' hV'Φ hx' hy' u⟩,
      gapSide_notMem_segment hD q' hV (hVΦ.trans hΦ.symm) hx hy u,
      gapSide_notMem_segment hD q' hV' (hV'Φ.trans hΦ.symm) hx' hy' u⟩
  have hKseg : ∀ i b z, D.side i b z ∈ K → D.side i b z ∈ seg ∪ seg' := fun i b z h =>
    (hKs i b z h).imp (fun h' => ⟨_, left_mem_chordSet _ _, h'.symm⟩)
      fun h' => ⟨_, left_mem_chordSet _ _, h'.symm⟩
  have hSseg : ∀ v ∈ seg ∪ seg', v ∉ S := by
    intro v hv h
    obtain ⟨i, b, z, rfl⟩ : ∃ i b z, D.side i b z = v :=
      hv.elim (fun ⟨z, _, h⟩ => ⟨_, _, z, h⟩) fun ⟨z, _, h⟩ => ⟨_, _, z, h⟩
    rcases hSs _ _ _ h with h' | h' <;> rw [h'] at hv
    exacts [(hsegs _).1 hv, (hsegs _).2 hv]
  have hd : Disjoint A B := by
    rw [disjoint_left]
    rintro v ((⟨u, rfl⟩ | hv) | ⟨u, rfl⟩) ((hv' | hv') | hv')
    exacts [(hsegs u).1 (Or.inl hv'), (hsegs u).1 (hKseg _ _ _ hv'), (hsegs u).1 (Or.inr hv'),
      hSseg v (Or.inl hv') hv, disjoint_left.1 hKS hv' hv, hSseg v (Or.inr hv') hv,
      (hsegs u).2 (Or.inl hv'), (hsegs u).2 (hKseg _ _ _ hv'), (hsegs u).2 (Or.inr hv')]
  -- the sphere round the further face
  obtain ⟨⟨i₀, f₀⟩, hg, -, hgF⟩ := exists_edge_gapSide hD q (!e)
  obtain ⟨⟨i₁, f₁⟩, hf, -, hfF⟩ := exists_edge_gapSide hD q e
  obtain rfl : i₀ = q.1.1.1 := q.2.1.2 _ hg
  obtain rfl : i₁ = q.1.1.1 := q.2.1.2 _ hf
  obtain ⟨ι, ε, hι, hεc, hεi, hε, hsph⟩ :=
    exists_sphere_of_face hX hφ hφi (himg.trans hgF.symm)
  obtain ⟨hq, hqF⟩ := hsph q.1.1 f₀ rfl
  have hFι : F ⊆ range ι := hfF.symm.subset.trans (hqF f₁)
  have hmemφ : ∀ {t : ℝ}, φ (Circle.exp t) ∈ G := fun {t} =>
    himg ▸ mem_image_of_mem φ (mem_closedBall_zero_iff.2 (Circle.norm_coe _).le)
  have hside : ∀ {i : Fin m} {b : Bool} {z : closedBall (0 : ℂ) 1},
      D.side i b z ∈ G → range (D.side i b) ⊆ range ι := fun {i b z} h => by
    obtain ⟨j, -, hj⟩ := exists_edge_of_side_mem hgF h (Nat.ne_zero_of_lt (hD.two_le_sides i))
    exact (hsph (i, b) j (hj.trans hgF.symm)).1
  have hrange : ∀ q : D.gaps, range (D.gapSide q 1) ⊆ range (D.side q.1.1.1 q.1.1.2) := fun q => by
    rintro _ ⟨u, rfl⟩
    exact mem_range_self _
  have hAι : A ⊆ range ι := union_subset (union_subset ((hrange q).trans hq) (hSF.trans hFι))
    ((hrange q').trans (hside (h2 ▸ hmemφ :)))
  have hBι : B ⊆ range ι := union_subset
    (union_subset ((image_subset_range _ _).trans (hside (h1 ▸ hmemφ :))) (hKF.trans hFι))
    ((image_subset_range _ _).trans (hside (h3 ▸ hmemφ :)))
  have hAp : IsPreconnected A :=
    IsPreconnected.union _ (Or.inr ha') ⟨endPoint e', rfl⟩
      (IsPreconnected.union _ ⟨endPoint e, rfl⟩ ha (isClosed_range_gapSide q).2 hSp)
      (isClosed_range_gapSide q').2
  have hsp : ∀ (w : Fin m × Bool) (u v : closedBall (0 : ℂ) 1),
      IsClosed (D.side w.1 w.2 '' chordSet u v) ∧ IsPreconnected (D.side w.1 w.2 '' chordSet u v) :=
    fun w u v => ⟨((isClosed_chordSet _ _).isCompact.image (continuous_side _ _)).isClosed,
      (isPreconnected_chordSet _ _).image _ (continuous_side _ _).continuousOn⟩
  have hBp : IsPreconnected B :=
    IsPreconnected.union _ (Or.inr hK') ⟨_, left_mem_chordSet _ _, rfl⟩
      (IsPreconnected.union _ ⟨_, left_mem_chordSet _ _, rfl⟩ hK (hsp _ _ _).2 hKp) (hsp _ _ _).2
  have hAc : IsClosed A :=
    ((isClosed_range_gapSide q).1.union hSc).union (isClosed_range_gapSide q').1
  have hBc : IsClosed B := ((hsp _ _ _).1.union hKc).union (hsp _ _ _).1
  have hpre : ∀ {U : Set X}, IsPreconnected U → U ⊆ range ι → IsPreconnected (ι ⁻¹' U) :=
    fun {U} h h' => hι.isInducing.isPreconnected_image.1 (by rwa [image_preimage_eq_of_subset h'])
  refine false_of_crossing_spans hεc hεi (hθ (show (0 : Fin 4) < 1 by decide))
    (hθ (show (1 : Fin 4) < 2 by decide)) (hθ (show (2 : Fin 4) < 3 by decide)) hθ'
    (hpre hAp hAι) (hAc.preimage hι.continuous) (hpre hBp hBι) (hBc.preimage hι.continuous)
    (hd.preimage ι) (fun v hv => ?_) ?_ ?_ ?_ ?_
  · have hG' : φ v ∈ G := himg ▸ mem_image_of_mem φ v.2
    have hF' : φ v ∉ F := fun h => hFG
      ((connectedComponentIn_eq hG').trans (connectedComponentIn_eq h).symm)
    have hs := hφs v (mem_ball_zero_iff.2 hv)
    simp only [mem_preimage, hε]
    refine ⟨?_, ?_⟩
    · rintro ((⟨u, hu⟩ | h) | ⟨u, hu⟩)
      exacts [hs _ _ _ hu.symm, hF' (hSF h), hs _ _ _ hu.symm]
    · rintro ((⟨u, -, hu⟩ | h) | ⟨u, -, hu⟩)
      exacts [hs _ _ _ hu.symm, hF' (hKF h), hs _ _ _ hu.symm]
  all_goals rw [mem_preimage, hε]
  exacts [Or.inl (Or.inl ⟨_, h0.symm⟩), Or.inr ⟨_, h2.symm⟩,
    Or.inl (Or.inl ⟨_, right_mem_chordSet _ _, h1.symm⟩),
    Or.inr ⟨_, right_mem_chordSet _ _, h3.symm⟩]

end SkeinStructure.Guts.DiscSystem

end
