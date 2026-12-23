/-
The components of a placed surface.
-/
import Canon.Lemmas.BarNatan.ArcDrawing.HoleCylinder
import Canon.Lemmas.BarNatan.ArcDrawing.Strand
import Canon.Lemmas.BarNatan.DegreeEuler
import Canon.Lemmas.BarNatan.PlanarCrossingless
import Canon.Lemmas.BarNatan.PlanarGenus
import Canon.Lemmas.BarNatan.Underlying.Stack

/-!
# The components of a placed surface

If surfaces are placed into the cylinders over the holes of a picture, the resulting surface
consists of cells: the walls over the strands, and the components of the surfaces in the holes. Two
cells lie on one component exactly if the wiring diagram says so.

## Main definitions and results

* `RefinedNotions.ArcPicture.cell`, `RefinedNotions.ArcPicture.isCellUnion_surface`: the cells.
* `RefinedNotions.ArcPicture.component_cell_eq_iff`: cells on one component.
-/

open Set Metric Function FurtherNotions BarNatan CylinderCobordism Underlying

noncomputable section

namespace RefinedNotions.ArcPicture

variable {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} {p : Fin k → ℂ} {P : ArcPicture ks p}
  {D : ArcDiagram (Fin d) ks k} {S S' : Fin d → Set ℂ} {C : Fin d → Set (ℂ × ℝ)}
  (hP : P.IsPictureOf D) (hS : ∀ i, IsSmoothing (range (markedPoint (ks i))) (S i))
  (hS' : ∀ i, IsSmoothing (range (markedPoint (ks i))) (S' i))

/-- The smoothing that a curve in a hole is. -/
abbrev holeSmoothing (i : Fin d) : Smoothing (ks i) :=
  smoothing (strictMono_arg_markedPoint (ks i)) (hS i)

/-- The places of the cells: strands, and ports of the surfaces in the holes. -/
abbrev Cell (D : ArcDiagram (Fin d) ks k) (O O' : ∀ i, Smoothing (ks i)) : Type :=
  (ArcEnd (Fin d) ks k ⊕ Fin D.loops) ⊕ Σ i, Port (O i) (O' i)

/-- The place of the surface at a cell. -/
def cellVertex (D : ArcDiagram (Fin d) ks k) (O O' : ∀ i, Smoothing (ks i)) :
    Cell D O O' → D.MapVertex O O' :=
  Sum.elim (Sum.elim (D.endVertex O O') fun l => D.botLoop O O' (Sum.inl l))
    fun s => D.holePort O O' s.1 s.2

/-- The component of the surface in a hole at a port. -/
abbrev holePiece (C : Fin d → Set (ℂ × ℝ))
    (s : Σ i, Port (holeSmoothing hS i) (holeSmoothing hS' i)) : Set (ℂ × ℝ) :=
  component (C s.1) (edge _ (hS s.1) (hS' s.1) s.2)

/-- The cells of a placed surface: the walls over the strands, and the components of the surfaces in
the holes. -/
def cell (C : Fin d → Set (ℂ × ℝ)) :
    Cell D (holeSmoothing hS) (holeSmoothing hS') → Set (ℂ × ℝ) :=
  Sum.elim (fun a => hP.strand a ×ˢ Icc 0 1) fun s => P.place s.1 '' holePiece hS hS' C s

variable {hS hS'} (hC : ∀ i, IsCobordism (range (markedPoint (ks i))) (S' i) (S i) (C i))

include hC in
/-- The components of the surfaces in the holes. -/
theorem holePiece_mem_pieces (s : Σ i, Port (holeSmoothing hS i) (holeSmoothing hS' i)) :
    holePiece hS hS' C s ∈ pieces (C s.1) :=
  component_edge_mem_pieces _ (hS s.1) (hC s.1) s.2

include hC in
/-- The components of the surfaces in the holes lie in the cylinder. -/
theorem holePiece_subset (s : Σ i, Port (holeSmoothing hS i) (holeSmoothing hS' i)) :
    holePiece hS hS' C s ⊆ solidCylinder :=
  (subset_of_mem_pieces (holePiece_mem_pieces hC s)).trans (hC s.1).2.2.2.1

include hC in
/-- **A placed surface consists of its cells and of the closed components** of the surfaces in the
holes. -/
theorem isCellUnion_surface :
    IsCellUnion (fun a b => (cell hP hS hS' C a ∩ cell hP hS hS' C b).Nonempty)
      (cell hP hS hS' C) (P.surface C) (⋃ i, P.place i '' ⋃₀ closedPieces (C i)) := by
  have := fun i => locallyConnectedSpace_of_isCobordism (hC i)
  have hCs := fun i => (hC i).2.2.2.1
  have hp := holePiece_mem_pieces (hS := hS) (hS' := hS') hC
  have hcl : ∀ i A, A ⊆ C i → IsClosed A → IsClosed (P.place i '' A) := fun i A hA hA' =>
    (((hC i).2.2.1.of_isClosed_subset hA' hA).image_of_continuousOn
      ((P.continuousOn_place i).mono (hA.trans (hCs i)))).isClosed
  have hsub : ∀ i, ⋃₀ closedPieces (C i) ⊆ C i := fun i =>
    sUnion_subset fun Q hQ => subset_of_mem_pieces hQ.1
  refine ⟨fun a => ?_, fun a => ?_, fun a b h => h, fun a b h => .rel _ _ h,
    isClosed_iUnion_of_finite fun i => hcl i _ (hsub i)
      (isClosed_sUnion_of_subset_pieces (hC i).2.2.1 fun _ h => h.1).1, fun a => ?_, ?_⟩
  · rcases a with a | s
    · exact (hP.isConnected_strand a).prod (isConnected_Icc zero_le_one)
    · refine IsConnected.image ?_ _ ((P.continuousOn_place s.1).mono (holePiece_subset hC s))
      obtain ⟨x, hx, h⟩ := hp s
      rw [← h]
      exact isConnected_connectedComponentIn_iff.2 hx
  · rcases a with a | s
    · exact ((hP.isCompact_strand a).prod isCompact_Icc).isClosed
    · exact hcl s.1 _ (subset_of_mem_pieces (hp s))
        (isClosed_of_mem_pieces (hC s.1).2.2.1.isClosed (hp s))
  · refine disjoint_left.2 fun y hy hy' => ?_
    obtain ⟨i, q, ⟨Q, hQ, hq⟩, rfl⟩ := mem_iUnion.1 hy'
    have hqC := hCs i (subset_of_mem_pieces hQ.1 hq)
    rcases a with a | s
    · obtain ⟨j, hj⟩ := P.exists_eq_of_place_mem_strands hqC
        (subset_of_mem_pieces (hP.strand_mem_pieces a) hy.1)
      have h := mem_ball_zero_iff.1 (hQ.2 hq).1
      rw [hj, norm_markedPoint] at h
      exact lt_irrefl _ h
    · obtain ⟨q', hq', h⟩ := hy
      obtain ⟨i', x⟩ := s
      obtain ⟨rfl, rfl⟩ := P.eq_of_place_eq (holePiece_subset hC ⟨i', x⟩ hq') hqC h
      exact component_edge_notMem_closedPieces _ (hS i') (hC i') x
        (mem_of_eq_of_mem (eq_of_mem_pieces (hp ⟨i', x⟩) hQ.1 hq' hq) hQ)
  · rw [P.surface_eq hCs]
    refine Subset.antisymm (union_subset ?_ (iUnion_subset fun i => ?_))
      (union_subset (iUnion_subset fun a => ?_) (iUnion_subset fun i => ?_))
    · rintro ⟨z, t⟩ ⟨hz, ht⟩
      obtain ⟨a, ha⟩ := hP.exists_mem_strand hz
      exact Or.inl (mem_iUnion.2 ⟨Sum.inl a, ha, ht⟩)
    · rintro _ ⟨q, hq, rfl⟩
      rcases (eq_iUnion_component_union _ (hS i) (hS' := hS' i) (hC i)).subset hq with h | h
      · obtain ⟨x, hx⟩ := mem_iUnion.1 h
        exact Or.inl (mem_iUnion.2 ⟨Sum.inr ⟨i, x⟩, mem_image_of_mem _ hx⟩)
      · exact Or.inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ h⟩)
    · rcases a with a | s
      · exact subset_union_of_subset_left
          (prod_mono (subset_of_mem_pieces (hP.strand_mem_pieces a)) subset_rfl) _
      · exact subset_union_of_subset_right (subset_iUnion_of_subset s.1
          (image_mono (subset_of_mem_pieces (hp s)))) _
    · exact subset_union_of_subset_right (subset_iUnion_of_subset i (image_mono (hsub i))) _

/-! ### Cells on one component -/

/-- The cell at a side of the pieces of the surface. -/
def sideCell {O O' : ∀ i, Smoothing (ks i)} : D.Side O O' → Cell D O O'
  | Sum.inl (Sum.inl x) => Sum.inl (Sum.inl x)
  | Sum.inl (Sum.inr ⟨i, Sum.inl j⟩) => Sum.inr ⟨i, Sum.inl j⟩
  | Sum.inl (Sum.inr ⟨_, Sum.inr y⟩) => y.1.elim0
  | Sum.inr (Sum.inl ⟨i, l⟩) => Sum.inr ⟨i, Sum.inr l⟩
  | Sum.inr (Sum.inr l) => Sum.inl (Sum.inr l)

/-- Every cell is the cell at a side. -/
theorem exists_sideCell_eq {O O' : ∀ i, Smoothing (ks i)} (a : Cell D O O') :
    ∃ s : D.Side O O', sideCell s = a ∧ D.sideVertex O O' s = cellVertex D O O' a := by
  rcases a with (x | l) | ⟨i, (j | l)⟩
  exacts [⟨Sum.inl (Sum.inl x), rfl, rfl⟩, ⟨Sum.inr (Sum.inr l), rfl, rfl⟩,
    ⟨Sum.inl (Sum.inr ⟨i, Sum.inl j⟩), rfl, rfl⟩, ⟨Sum.inr (Sum.inl ⟨i, l⟩), rfl, rfl⟩]

variable {X : ∀ i, Cobordism (holeSmoothing hS i) (holeSmoothing hS' i)}
  (hX : ∀ i, IsUnderlying _ (hS i) (hS' i) (C i) (X i)) (hD : D.IsDrawable)

include hC hX in
/-- Two components of the surfaces in the holes that meet are one component. -/
theorem rel_of_mem_holePiece {i : Fin d}
    {x y : Port (holeSmoothing hS i) (holeSmoothing hS' i)} {q : ℂ × ℝ}
    (hx : q ∈ holePiece hS hS' C ⟨i, x⟩) (hy : q ∈ holePiece hS hS' C ⟨i, y⟩) : (X i).rel.r x y :=
  ((hX i).rel_iff x y).2
    (eq_of_mem_pieces (holePiece_mem_pieces hC ⟨i, x⟩) (holePiece_mem_pieces hC ⟨i, y⟩) hx hy)

include hC hX in
/-- A component of a surface in a hole meets the walls over the strands in vertical lines over
marked points. -/
theorem exists_markedPoint_of_mem_strands {i : Fin d}
    {x : Port (holeSmoothing hS i) (holeSmoothing hS' i)} {q : ℂ × ℝ}
    (hq : q ∈ holePiece hS hS' C ⟨i, x⟩) (h : (P.place i q).1 ∈ P.strands) :
    ∃ j, P.place i q = (P.point (Sum.inr ⟨i, j⟩), q.2) ∧ (X i).rel.r (Sum.inl j) x := by
  have hqc := holePiece_subset hC ⟨i, x⟩ hq
  obtain ⟨j, hj⟩ := P.exists_eq_of_place_mem_strands hqc h
  exact ⟨j, (congrArg (P.place i) hj).trans (P.place_markedPoint i j q.2),
    rel_of_mem_holePiece hC hX (subset_component (edge_subset _ (hS i) (hC i) _)
      ⟨congrArg Prod.fst hj, hqc.2⟩) hq⟩

include hC hX in
/-- Cells that meet are places of one component. -/
theorem mapGlue_of_nonempty_inter {a b : Cell D (holeSmoothing hS) (holeSmoothing hS')}
    (h : (cell hP hS hS' C a ∩ cell hP hS hS' C b).Nonempty) :
    (D.mapGlue X).r (cellVertex D _ _ a) (cellVertex D _ _ b) := by
  have key : ∀ a s, (cell hP hS hS' C (Sum.inl a) ∩ cell hP hS hS' C (Sum.inr s)).Nonempty →
      (D.mapGlue X).r (cellVertex D _ _ (Sum.inl a)) (cellVertex D _ _ (Sum.inr s)) := by
    rintro a ⟨i, x⟩ ⟨_, ha, q, hq, rfl⟩
    obtain ⟨j, hj, hjx⟩ := exists_markedPoint_of_mem_strands hC hX hq
      (subset_of_mem_pieces (hP.strand_mem_pieces a) ha.1)
    have hz : P.point (Sum.inr ⟨i, j⟩) ∈ hP.strand a := by
      have h := ha.1
      rwa [hj] at h
    refine (D.mapGlue X).trans (b := D.holePort _ _ i (Sum.inl j)) ?_
      (.rel _ _ (Or.inl ⟨i, _, _, rfl, rfl, hjx⟩))
    rcases hP.eq_or_of_mem_strand hz (hP.point_mem_strand (Sum.inr ⟨i, j⟩)) with rfl | ⟨x, rfl, h⟩
    · exact (D.mapGlue X).refl _
    · exact .rel _ _ (Or.inr (Or.inl ⟨x, rfl, by rw [← Sum.inl_injective h]; rfl⟩))
  rcases a with a | ⟨i, x⟩ <;> rcases b with b | ⟨i', x'⟩
  · obtain ⟨y, ha, hb⟩ := h
    rcases hP.eq_or_of_mem_strand ha.1 hb.1 with rfl | ⟨x, rfl, rfl⟩
    · exact (D.mapGlue X).refl _
    · exact .rel _ _ (Or.inr (Or.inl ⟨x, rfl, rfl⟩))
  · exact key a ⟨i', x'⟩ h
  · exact (D.mapGlue X).symm (key b ⟨i, x⟩ (inter_comm _ _ ▸ h))
  · obtain ⟨_, ⟨q, hq, rfl⟩, q', hq', h⟩ := h
    obtain ⟨rfl, rfl⟩ := P.eq_of_place_eq (holePiece_subset hC ⟨i', x'⟩ hq')
      (holePiece_subset hC ⟨i, x⟩ hq) h
    exact .rel _ _ (Or.inl ⟨i', x, x', rfl, rfl, rel_of_mem_holePiece hC hX hq hq'⟩)

include hC hX hD in
/-- **Two cells are on one component** of the placed surface exactly if they are places of one
component of the abstract surface. -/
theorem component_cell_eq_iff {a b : Cell D (holeSmoothing hS) (holeSmoothing hS')} :
    component (P.surface C) (cell hP hS hS' C a) = component (P.surface C) (cell hP hS hS' C b) ↔
      (D.mapGlue X).r (cellVertex D _ _ a) (cellVertex D _ _ b) := by
  have hcells := isCellUnion_surface hP hC (hS := hS) (hS' := hS')
  constructor
  · intro h
    exact Setoid.eqvGen_le (s := Setoid.comap (cellVertex D _ _) (D.mapGlue X))
      (fun a b h => mapGlue_of_nonempty_inter hP hC hX h) (hcells.component_eq_iff.1 h)
  intro h
  obtain ⟨t, ht⟩ := hD.exists_isCheckerboard fun i => (holeSmoothing hS i).even
  obtain ⟨s, rfl, hs⟩ := exists_sideCell_eq a
  obtain ⟨s', rfl, hs'⟩ := exists_sideCell_eq b
  rw [← hs, ← hs', ← ArcDiagram.sideGlue_iff ht (hD.smoothing_pair _) (hD.smoothing_pair _)] at h
  -- the piece with a label
  let F : (Σ i, Finset (Port (holeSmoothing hS i) (holeSmoothing hS' i))) ⊕
      (ArcEnd (Fin d) ks k ⊕ Fin D.loops) → Set (ℂ × ℝ) :=
    Sum.elim (fun r => P.place r.1 '' ⋃ x ∈ r.2, holePiece hS hS' C ⟨r.1, x⟩)
      fun a => hP.strand a ×ˢ Icc 0 1
  have hcls : ∀ i x, ⋃ y ∈ (X i).cls x, holePiece hS hS' C ⟨i, y⟩ = holePiece hS hS' C ⟨i, x⟩ :=
    fun i x => Subset.antisymm
      (iUnion₂_subset fun y hy => (((hX i).rel_iff x y).1 ((X i).mem_cls.1 hy)).ge)
      (subset_iUnion₂_of_subset x ((X i).mem_cls.2 ((X i).rel.refl x)) subset_rfl)
  have hF : ∀ s, cell hP hS hS' C (sideCell s) = F (D.pieceLabel t X s) := by
    rintro ((x | ⟨i, (j | y)⟩) | (⟨i, l⟩ | l))
    · refine congrArg (· ×ˢ Icc (0 : ℝ) 1) ?_
      show hP.strand (Sum.inl x) = hP.strand (Sum.inl (D.arcBase t x))
      unfold ArcDiagram.arcBase
      split_ifs
      exacts [rfl, (hP.strand_pair x).symm]
    · exact congrArg (image _) (hcls i (Sum.inl j)).symm
    · exact y.1.elim0
    · exact congrArg (image _) (hcls i (Sum.inr l)).symm
    · rfl
  have hle : D.sideGlue t X ≤
      Setoid.ker fun s => component (P.surface C) (cell hP hS hS' C (sideCell s)) := by
    refine sup_le (fun s s' h => ?_) (Equiv.Perm.sameCycle_setoid_le_of_step _ _ fun s => ?_)
    · show component _ _ = component _ _
      rw [hF, hF, show D.pieceLabel t X s = D.pieceLabel t X s' from h]
    · have hmeet : ∀ i j, (cell hP hS hS' C (Sum.inl (Sum.inl (Sum.inr ⟨i, j⟩))) ∩
          cell hP hS hS' C (Sum.inr ⟨i, Sum.inl j⟩)).Nonempty := fun i j =>
        ⟨(P.point (Sum.inr ⟨i, j⟩), 0), ⟨hP.point_mem_strand _, by simp⟩, (markedPoint (ks i) j, 0),
          subset_component (edge_subset _ (hS i) (hC i) _) ⟨rfl, by simp⟩,
          P.place_markedPoint i j 0⟩
      rcases s with ((q | ⟨i, j⟩) | ⟨i, (j | y)⟩) | l
      · rfl
      · exact hcells.component_eq_component (.rel _ _ (hmeet i j))
      · exact (hcells.component_eq_component (.rel _ _ (hmeet i j))).symm
      · exact y.1.elim0
      · rfl
  exact hle h

end RefinedNotions.ArcPicture

end
