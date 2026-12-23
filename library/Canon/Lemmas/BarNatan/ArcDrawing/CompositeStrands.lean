/-
The strands of a picture with pictures in its holes.
-/
import Canon.Lemmas.BarNatan.ArcDrawing.Composite
import Canon.Lemmas.BarNatan.ArcDrawing.HoleCylinder
import Canon.Lemmas.BarNatan.ArcDrawing.Strand
import Canon.Lemmas.BarNatan.ThroughClass
import Canon.Lemmas.BarNatan.Underlying.Cells

/-!
# The strands of a picture with pictures in its holes

If pictures of wiring diagrams are placed into the holes of a picture of a wiring diagram, then a
picture of the composition of these diagrams arises.

## Main results

* `RefinedNotions.ArcPicture.isPictureOf_comp`: the wiring diagram of the new picture.
* `RefinedNotions.ArcPicture.closedStrands_comp`: the closed strands of the new picture.
-/

open Set Metric Function FurtherNotions BarNatan CylinderCobordism Underlying

noncomputable section

namespace RefinedNotions

/-- Two free ends of one curve are equal or its two ends. -/
theorem eq_or_eq_through {Z : Type*} [Fintype Z] [DecidableEq Z] {a b : Z → Z}
    (ha : Involutive a) (hb : Involutive b) {x y : Z} (hx : b x = x) (hy : b y = y)
    (h : (curveSetoid ha hb).r x y) : y = x ∨ y = through a b x := by
  obtain ⟨z, hza, hzb, hz, -⟩ := exists_curve_extension ha hb
    (fun e => ({e, through a b e} : Set Z)) (fun e he => by
      rw [through_through ha hb he, pair_comm]) fun _ => ∅
  have h' := apply_eq_of_curveSetoid ha hb z hza hzb h
  rw [hz x hx, hz y hy] at h'
  exact h'.symm.subset (mem_insert y _)

namespace ArcPicture

variable {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} {p : Fin k → ℂ} {P : ArcPicture ks p} {e : Fin d → ℕ}
  {ls : ∀ i, Fin (e i) → ℕ} {Q : ∀ i, ArcPicture (ls i) (markedPoint (ks i))}
  {D : ArcDiagram (Fin d) ks k} {E : ∀ i, ArcDiagram (Fin (e i)) (ls i) (ks i)}

/-- The closed strands of a picture. -/
def closedStrands (P : ArcPicture ks p) : Set (Set ℂ) :=
  {K ∈ connectedComponentIn P.strands '' P.strands | ∀ x, P.point x ∉ K}

/-- The names of the strands of a picture with pictures in its holes, before they are joined. -/
abbrev Part (D : ArcDiagram (Fin d) ks k) (E : ∀ i, ArcDiagram (Fin (e i)) (ls i) (ks i)) : Type :=
  (ArcEnd (Fin d) ks k ⊕ Fin D.loops) ⊕ Σ i, ArcEnd (Fin (e i)) (ls i) (ks i) ⊕ Fin (E i).loops

/-- The curves of a composition of wiring diagrams. -/
abbrev Curve (D : ArcDiagram (Fin d) ks k) (E : ∀ i, ArcDiagram (Fin (e i)) (ls i) (ks i)) : Type :=
  Quotient (curveSetoid (ArcDiagram.substArc_involutive D E) ArcDiagram.substSeam_involutive) ⊕
    (Fin D.loops ⊕ Σ i, Fin (E i).loops)

/-- The curve of the composition on which a strand lies. -/
def curveOf : Part D E → Curve D E
  | Sum.inl (Sum.inl x) => Sum.inl (Quotient.mk _ (Sum.inl x))
  | Sum.inl (Sum.inr l) => Sum.inr (Sum.inl l)
  | Sum.inr ⟨i, Sum.inl y⟩ => Sum.inl (Quotient.mk _ (Sum.inr ⟨i, y⟩))
  | Sum.inr ⟨i, Sum.inr l⟩ => Sum.inr (Sum.inr ⟨i, l⟩)

/-- The strand with a marked point. -/
def partAt (D : ArcDiagram (Fin d) ks k) (E : ∀ i, ArcDiagram (Fin (e i)) (ls i) (ks i)) :
    ArcDiagram.SubstEnd (Fin d) ks k (fun i => Fin (e i)) ls → Part D E
  | Sum.inl x => Sum.inl (Sum.inl x)
  | Sum.inr ⟨i, y⟩ => Sum.inr ⟨i, Sum.inl y⟩

variable (hP : P.IsPictureOf D) (hE : ∀ i, (Q i).IsPictureOf (E i))

/-- The strands of the picture and of the pictures in its holes. -/
def part : Part D E → Set ℂ :=
  Sum.elim hP.strand fun s => P.hole s.1 '' (closedBall 0 2 ∩ shrink ⁻¹' (hE s.1).strand s.2)

/-- A part of the disc, placed into a hole. -/
theorem hole_image_eq (P : ArcPicture ks p) (i : Fin d) {A : Set ℂ} (hA : A ⊆ closedBall 0 1) :
    P.hole i '' (closedBall 0 2 ∩ shrink ⁻¹' A) = (fun z => P.hole i (expand z)) '' A := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨w, ⟨hw, hw'⟩, rfl⟩
    exact ⟨_, hw', congrArg (P.hole i) (expand_shrink (mem_closedBall_zero_iff.1 hw))⟩
  · rintro _ ⟨z, hz, rfl⟩
    have h := expand_spec (mem_closedBall_zero_iff.1 (hA hz))
    exact ⟨_, ⟨mem_closedBall_zero_iff.2 h.1, mem_preimage.2 (h.2.symm ▸ hz)⟩, rfl⟩

/-- A strand in a hole lies in the unit disc. -/
theorem strand_subset_closedBall (s : Σ i, ArcEnd (Fin (e i)) (ls i) (ks i) ⊕ Fin (E i).loops) :
    (hE s.1).strand s.2 ⊆ closedBall 0 1 :=
  (subset_of_mem_pieces ((hE s.1).strand_mem_pieces s.2)).trans (Q s.1).strands_subset

/-- The names of a strand of the outer picture lie on one curve. -/
theorem curveOf_inl {a b : ArcEnd (Fin d) ks k ⊕ Fin D.loops} {z : ℂ} (ha : z ∈ hP.strand a)
    (hb : z ∈ hP.strand b) : curveOf (E := E) (Sum.inl a) = curveOf (Sum.inl b) := by
  rcases hP.eq_or_of_mem_strand ha hb with rfl | ⟨x, rfl, rfl⟩
  · rfl
  · exact congrArg Sum.inl (Quotient.sound (Setoid.symm' _ (curveSetoid_arc
      (ArcDiagram.substArc_involutive D E) ArcDiagram.substSeam_involutive (Sum.inl x))))

/-- The names of a strand in a hole lie on one curve. -/
theorem curveOf_inr {i : Fin d} {a b : ArcEnd (Fin (e i)) (ls i) (ks i) ⊕ Fin (E i).loops} {z : ℂ}
    (ha : z ∈ (hE i).strand a) (hb : z ∈ (hE i).strand b) :
    curveOf (D := D) (E := E) (Sum.inr ⟨i, a⟩) = curveOf (Sum.inr ⟨i, b⟩) := by
  rcases (hE i).eq_or_of_mem_strand ha hb with rfl | ⟨x, rfl, rfl⟩
  · rfl
  · exact congrArg Sum.inl (Quotient.sound (Setoid.symm' _ (curveSetoid_arc
      (ArcDiagram.substArc_involutive D E) ArcDiagram.substSeam_involutive (Sum.inr ⟨i, x⟩))))

/-- The two sides of a seam point lie on one curve. -/
theorem curveOf_seam (i : Fin d) (j : Fin (ks i)) :
    curveOf (D := D) (E := E) (Sum.inl (Sum.inl (Sum.inr ⟨i, j⟩))) =
      curveOf (Sum.inr ⟨i, Sum.inl (Sum.inl j)⟩) :=
  congrArg Sum.inl (Quotient.sound (curveSetoid_seam (ArcDiagram.substArc_involutive D E)
    ArcDiagram.substSeam_involutive (Sum.inr ⟨i, Sum.inl j⟩)))

/-- The marked points of the hole `i`. -/
theorem hole_expand_markedPoint (P : ArcPicture ks p) (i : Fin d) (j : Fin (ks i)) :
    P.hole i (expand (markedPoint (ks i) j)) = P.point (Sum.inr ⟨i, j⟩) :=
  congrArg Prod.fst (P.place_markedPoint i j 0)

/-- Strands that meet lie on one curve. -/
theorem curveOf_eq {a b : Part D E} {z : ℂ} (ha : z ∈ part hP hE a) (hb : z ∈ part hP hE b) :
    curveOf a = curveOf b := by
  have key : ∀ a s, z ∈ part hP hE (Sum.inl a) → z ∈ part hP hE (Sum.inr s) →
      curveOf (E := E) (Sum.inl a) = curveOf (Sum.inr s) := by
    rintro a ⟨i, b⟩ ha ⟨w, ⟨hw, hw'⟩, rfl⟩
    have hw2 := mem_closedBall_zero_iff.1 hw
    have hs := (P.hole_mem_strands_iff i (hw2.trans (by norm_num))).1
      (subset_of_mem_pieces (hP.strand_mem_pieces a) ha)
    obtain ⟨j, hj⟩ := (mem_spokes_iff (two_le_norm_of_mem_spokes hs)).1 hs
    have hz : P.hole i w = P.point (Sum.inr ⟨i, j⟩) := by
      rw [← hole_expand_markedPoint, hj, expand_shrink hw2]
    exact (curveOf_inl hP ha (hz.symm ▸ hP.point_mem_strand _)).trans ((curveOf_seam i j).trans
      (curveOf_inr hE ((hE i).point_mem_strand (Sum.inl j)) (mem_of_eq_of_mem hj hw')))
  rcases a with a | ⟨i, a⟩ <;> rcases b with b | ⟨j, b⟩
  · exact curveOf_inl hP ha hb
  · exact key a _ ha hb
  · exact (key b _ hb ha).symm
  · obtain ⟨w, ⟨hw, hw'⟩, rfl⟩ := ha
    obtain ⟨v, ⟨hv, hv'⟩, h⟩ := hb
    obtain rfl : j = i := P.eq_of_hole_eq ((mem_closedBall_zero_iff.1 hv).trans (by norm_num))
      ((mem_closedBall_zero_iff.1 hw).trans (by norm_num)) h
    obtain rfl := P.hole_injective j h
    exact curveOf_inr hE hw' hv'

/-- **The new picture consists of the strands** of the picture and of the pictures in its holes. -/
theorem isCellUnion_part : IsCellUnion (fun a b => (part hP hE a ∩ part hP hE b).Nonempty)
    (part hP hE) (P.curve fun i => (Q i).strands) ∅ := by
  have hi : ∀ s, part hP hE (Sum.inr s) = (fun z => P.hole s.1 (expand z)) '' (hE s.1).strand s.2 :=
    fun s => P.hole_image_eq s.1 (strand_subset_closedBall hE s)
  have hc : ∀ s : Σ i, ArcEnd (Fin (e i)) (ls i) (ks i) ⊕ Fin (E i).loops,
      ContinuousOn (fun z => P.hole s.1 (expand z)) ((hE s.1).strand s.2) := fun s =>
    (P.contDiff_hole s.1).continuous.comp_continuousOn
      (continuousOn_expand.mono (strand_subset_closedBall hE s))
  refine ⟨fun a => ?_, fun a => ?_, fun a b h => h, fun a b h => .rel _ _ h, isClosed_empty,
    fun a => disjoint_empty _, ?_⟩
  · rcases a with a | s
    · exact hP.isConnected_strand a
    · exact hi s ▸ ((hE s.1).isConnected_strand s.2).image _ (hc s)
  · rcases a with a | s
    · exact (hP.isCompact_strand a).isClosed
    · exact hi s ▸ (((hE s.1).isCompact_strand s.2).image_of_continuousOn (hc s)).isClosed
  · rw [union_empty]
    refine Subset.antisymm (union_subset (fun z hz => ?_) (iUnion_subset fun i => ?_))
      (iUnion_subset fun a => ?_)
    · obtain ⟨a, ha⟩ := hP.exists_mem_strand hz
      exact mem_iUnion.2 ⟨Sum.inl a, ha⟩
    · rintro _ ⟨w, ⟨hw, hw'⟩, rfl⟩
      obtain ⟨a, ha⟩ := (hE i).exists_mem_strand hw'
      exact mem_iUnion.2 ⟨Sum.inr ⟨i, a⟩, w, ⟨hw, ha⟩, rfl⟩
    · rcases a with a | ⟨i, a⟩
      · exact subset_union_of_subset_left (subset_of_mem_pieces (hP.strand_mem_pieces a)) _
      · exact subset_union_of_subset_right (subset_iUnion_of_subset i (image_mono
          (inter_subset_inter_right _ (preimage_mono
            (subset_of_mem_pieces ((hE i).strand_mem_pieces a)))))) _

/-- The strands at the two ends of an arc, or on the two sides of a seam, are in one component. -/
theorem component_partAt_eq {x y : ArcDiagram.SubstEnd (Fin d) ks k (fun i => Fin (e i)) ls}
    (h : (curveSetoid (ArcDiagram.substArc_involutive D E) ArcDiagram.substSeam_involutive).r x y) :
    component (P.curve fun i => (Q i).strands) (part hP hE (partAt D E x)) =
      component (P.curve fun i => (Q i).strands) (part hP hE (partAt D E y)) := by
  refine apply_eq_of_curveSetoid _ _ (fun z => component _ (part hP hE (partAt D E z)))
    (fun z => ?_) (fun z => ?_) h
  · rcases z with x | ⟨i, y⟩
    · exact congrArg (component _) (hP.strand_pair x)
    · exact congrArg (fun A => component _ (P.hole i '' (closedBall 0 2 ∩ shrink ⁻¹' A)))
        ((hE i).strand_pair y)
  · have key : ∀ i j, component (P.curve fun i => (Q i).strands)
        (part hP hE (partAt D E (Sum.inl (Sum.inr ⟨i, j⟩)))) =
        component _ (part hP hE (partAt D E (Sum.inr ⟨i, Sum.inl j⟩))) := fun i j =>
      (isCellUnion_part hP hE).component_eq_component (.rel _ _
        ⟨P.point (Sum.inr ⟨i, j⟩), hP.point_mem_strand _,
          (P.hole_image_eq i (strand_subset_closedBall hE ⟨i, Sum.inl (Sum.inl j)⟩)).symm.subset
            ⟨_, (hE i).point_mem_strand (Sum.inl j), P.hole_expand_markedPoint i j⟩⟩)
    rcases z with (q | ⟨i, j⟩) | ⟨i, (j | y)⟩
    · rfl
    · exact (key i j).symm
    · exact key i j
    · rfl

/-- The strand of the new picture that is a curve of the composition. -/
def wire : Curve D E → Set ℂ :=
  Sum.elim (Quotient.lift (fun z => component (P.curve fun i => (Q i).strands)
    (part hP hE (partAt D E z))) fun _ _ => component_partAt_eq hP hE)
    (Sum.elim (fun l => hP.strand (Sum.inr l)) fun s =>
      P.hole s.1 '' (closedBall 0 2 ∩ shrink ⁻¹' (hE s.1).strand (Sum.inr s.2)))

/-- Strands in one component lie on one curve. -/
theorem curveOf_eq_of_eqvGen {a b : Part D E}
    (h : Relation.EqvGen (fun a b => (part hP hE a ∩ part hP hE b).Nonempty) a b) :
    curveOf a = curveOf b :=
  Setoid.eqvGen_le (s := Setoid.ker curveOf) (fun _ _ ⟨_, ha, hb⟩ => curveOf_eq hP hE ha hb) h

/-- **The component through a strand** is the curve of the composition on which it lies. -/
theorem component_part (a : Part D E) :
    component (P.curve fun i => (Q i).strands) (part hP hE a) = wire hP hE (curveOf a) := by
  have key : ∀ a : Part D E, (∀ b, curveOf a = curveOf b → b = a) →
      component (P.curve fun i => (Q i).strands) (part hP hE a) = part hP hE a := fun a h => by
    rw [(isCellUnion_part hP hE).component_cell]
    refine Subset.antisymm (iUnion₂_subset fun b hb => ?_)
      (subset_iUnion₂_of_subset a (.refl a) subset_rfl)
    rw [h b (curveOf_eq_of_eqvGen hP hE hb)]
  rcases a with (x | l) | ⟨i, (x | l)⟩
  · rfl
  · refine key _ fun b h => ?_
    rcases b with (y | m) | ⟨j, (y | m)⟩ <;> cases h
    rfl
  · rfl
  · refine key _ fun b h => ?_
    rcases b with (y | m) | ⟨j, (y | m)⟩ <;> cases h
    rfl

/-- Every marked point lies on the curve with its name. -/
theorem curveOf_partAt (z : ArcDiagram.SubstEnd (Fin d) ks k (fun i => Fin (e i)) ls) :
    curveOf (partAt D E z) = Sum.inl (Quotient.mk _ z) := by
  rcases z with x | ⟨i, y⟩ <;> rfl

/-- Every curve of the composition consists of strands. -/
theorem curveOf_surjective : Surjective (curveOf (D := D) (E := E)) := by
  rintro (c | l | ⟨i, l⟩)
  · obtain ⟨z, rfl⟩ := Quotient.exists_rep c
    exact ⟨_, curveOf_partAt z⟩
  · exact ⟨Sum.inl (Sum.inr l), rfl⟩
  · exact ⟨Sum.inr ⟨i, Sum.inr l⟩, rfl⟩

/-- Different curves of the composition are different strands of the new picture. -/
theorem wire_injective : Injective (wire hP hE) := by
  intro c c' h
  obtain ⟨a, rfl⟩ := curveOf_surjective c
  obtain ⟨b, rfl⟩ := curveOf_surjective c'
  rw [← component_part, ← component_part] at h
  exact curveOf_eq_of_eqvGen hP hE ((isCellUnion_part hP hE).component_eq_iff.1 h)

/-- **The strands of the new picture** are the curves of the composition. -/
theorem range_wire : range (wire hP hE) = pieces (P.curve fun i => (Q i).strands) := by
  rw [(isCellUnion_part hP hE).pieces_eq, show pieces (∅ : Set ℂ) = ∅ from image_empty _,
    union_empty, ← curveOf_surjective.range_comp]
  exact congrArg range (funext fun a => (component_part hP hE a).symm)

/-- The marked points depend on their number only. -/
theorem markedPoint_cast {m n : ℕ} (h : m = n) (j : Fin m) :
    markedPoint n (Fin.cast h j) = markedPoint m j := by
  subst h
  rfl

/-- The marked points of the new picture are marked points of the pictures. -/
theorem exists_reindexEnd_eq (x : ArcEnd (Fin (∑ i, e i))
    (fun c => ls (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) k) :
    ∃ y : ArcEnd (Σ i, Fin (e i)) (fun s => ls s.1 s.2) k,
      ArcDiagram.reindexEnd finSigmaFinEquiv y = x :=
  ⟨_, ArcDiagram.reindexEnd_reindexEndSymm (ks := fun s : Σ i, Fin (e i) => ls s.1 s.2) _ x⟩

variable (hQ : ∀ i, (Q i).IsSmall)

/-- The marked points of the new picture lie on the strands with their names. -/
theorem point_comp_mem (x : ArcEnd (Σ i, Fin (e i)) (fun s => ls s.1 s.2) k) :
    (P.comp Q hQ).point (ArcDiagram.reindexEnd finSigmaFinEquiv x) ∈
      part hP hE (partAt D E (ArcDiagram.substIncl x)) := by
  rcases x with q | ⟨⟨i, j⟩, q⟩
  · exact hP.point_mem_strand (Sum.inl q)
  · have h1 : ‖(2 * markedPoint (ls i j) q : ℂ)‖ = 2 := by simp [norm_markedPoint]
    have h2 := (hQ i j _ (h1.le.trans (by norm_num))).le
    refine ⟨2 * (Q i).hole j (2 * markedPoint (ls i j) q), ⟨mem_closedBall_zero_iff.2
      ((norm_two_mul_le h2).trans (by norm_num)), ?_⟩, ?_⟩
    · rw [mem_preimage, shrink_two_mul h2]
      exact (hE i).point_mem_strand (Sum.inr ⟨j, q⟩)
    · rw [← hole_comp P Q hQ]
      exact congrArg (fun z => (P.comp Q hQ).hole (finSigmaFinEquiv ⟨i, j⟩) (2 * z))
        (markedPoint_cast (congrArg (fun s : Σ i, Fin (e i) => ls s.1 s.2)
          (finSigmaFinEquiv.symm_apply_apply ⟨i, j⟩).symm) q).symm

/-- The component of the new picture with a marked point. -/
theorem connectedComponentIn_point_comp (x : ArcEnd (Σ i, Fin (e i)) (fun s => ls s.1 s.2) k) :
    connectedComponentIn (P.comp Q hQ).strands
        ((P.comp Q hQ).point (ArcDiagram.reindexEnd finSigmaFinEquiv x)) =
      wire hP hE (Sum.inl (Quotient.mk _ (ArcDiagram.substIncl x))) := by
  have h := isCellUnion_part hP hE
  rw [← curveOf_partAt, ← component_part]
  exact (component_eq (h.isConnected _).isPreconnected (h.cell_subset _)
    (point_comp_mem hP hE hQ x)).symm

/-- Marked points on one curve of the composition. -/
theorem mk_substIncl_eq_iff (x y : ArcEnd (Σ i, Fin (e i)) (fun s => ls s.1 s.2) k) :
    Quotient.mk (curveSetoid (ArcDiagram.substArc_involutive D E) ArcDiagram.substSeam_involutive)
        (ArcDiagram.substIncl x) = Quotient.mk _ (ArcDiagram.substIncl y) ↔
      y = x ∨ y = (D.subst E).pair x := by
  have ha := ArcDiagram.substArc_involutive D E
  have hb := ArcDiagram.substSeam_involutive (ι := Fin d) (ks := ks) (k := k)
    (κ := fun i => Fin (e i)) (ls := ls)
  have hinj : Injective (ArcDiagram.substIncl (ks := ks) (k := k) (ls := ls)) := fun u v h => by
    rw [← ArcDiagram.substProj_substIncl (ks := ks) u u, h, ArcDiagram.substProj_substIncl]
  rw [Quotient.eq, ← hinj.eq_iff (a := y), ← hinj.eq_iff (a := y),
    ArcDiagram.substIncl_subst_pair]
  refine ⟨eq_or_eq_through ha hb (ArcDiagram.substSeam_substIncl x)
    (ArcDiagram.substSeam_substIncl y), ?_⟩
  rintro (h | h)
  · rw [h]
  · rw [h]
    exact Setoid.symm' _ (Setoid.trans' _ (curveSetoid_iterate_throughStep ha hb _ _)
      (curveSetoid_arc ha hb _))

/-- The marked points on a strand of the new picture. -/
theorem point_comp_mem_wire_iff (x : ArcEnd (Σ i, Fin (e i)) (fun s => ls s.1 s.2) k)
    (c : Curve D E) : (P.comp Q hQ).point (ArcDiagram.reindexEnd finSigmaFinEquiv x) ∈
      wire hP hE c ↔ c = Sum.inl (Quotient.mk _ (ArcDiagram.substIncl x)) := by
  have hx := (P.comp Q hQ).point_mem (ArcDiagram.reindexEnd finSigmaFinEquiv x)
  rw [← (wire_injective hP hE).eq_iff, ← connectedComponentIn_point_comp hP hE hQ]
  refine ⟨fun h => eq_of_mem_pieces ((range_wire hP hE).subset (mem_range_self c)) ⟨_, hx, rfl⟩ h
    (mem_connectedComponentIn hx), fun h => h.symm.subset (mem_connectedComponentIn hx)⟩

/-- **The closed strands of the new picture** are the closed curves of the composition. -/
theorem closedStrands_comp_eq : (P.comp Q hQ).closedStrands =
    range fun c : ArcDiagram.SubstLoop D E ⊕ (Fin D.loops ⊕ Σ i, Fin (E i).loops) =>
      wire hP hE (Sum.map Subtype.val id c) := by
  ext K
  constructor
  · rintro ⟨hK, hx⟩
    obtain ⟨c | l, rfl⟩ := (range_wire hP hE).symm.subset hK
    · refine ⟨Sum.inl ⟨c, fun z hz hb => ?_⟩, rfl⟩
      obtain ⟨x, rfl⟩ := ArcDiagram.exists_substIncl_eq hb
      exact hx _ ((point_comp_mem_wire_iff hP hE hQ x _).2 (congrArg Sum.inl hz.symm))
    · exact ⟨Sum.inr l, rfl⟩
  · rintro ⟨c, rfl⟩
    refine ⟨(range_wire hP hE).subset (mem_range_self _), fun x hx => ?_⟩
    obtain ⟨x, rfl⟩ := exists_reindexEnd_eq x
    rw [point_comp_mem_wire_iff] at hx
    rcases c with c | l
    · exact c.2 _ (Sum.inl_injective hx).symm (ArcDiagram.substSeam_substIncl _)
    · exact Sum.inr_ne_inl hx

include hP hE in
/-- **The wiring diagram of the new picture** is the composition of the wiring diagrams. -/
theorem isPictureOf_comp :
    (P.comp Q hQ).IsPictureOf ((D.subst E).reindex finSigmaFinEquiv) := by
  refine ⟨fun x y => ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := exists_reindexEnd_eq x
    obtain ⟨y, rfl⟩ := exists_reindexEnd_eq y
    have hinj : Injective (ArcDiagram.reindexEnd (ks := fun s : Σ i, Fin (e i) => ls s.1 s.2)
      (k := k) finSigmaFinEquiv) := LeftInverse.injective (ArcDiagram.reindexEndSymm_reindexEnd _)
    rw [connectedComponentIn_point_comp hP hE hQ, point_comp_mem_wire_iff, Sum.inl.injEq,
      mk_substIncl_eq_iff, hinj.eq_iff]
    exact or_congr_right (hinj.eq_iff.symm.trans (iff_of_eq (congrArg (fun z =>
      ArcDiagram.reindexEnd _ y = ArcDiagram.reindexEnd _ ((D.subst E).pair z))
      (ArcDiagram.reindexEndSymm_reindexEnd _ x).symm)))
  · have hinj : Injective fun c : ArcDiagram.SubstLoop D E ⊕ (Fin D.loops ⊕ Σ i, Fin (E i).loops) =>
        wire hP hE (Sum.map Subtype.val id c) :=
      (wire_injective hP hE).comp (Sum.map_injective.2 ⟨Subtype.val_injective, injective_id⟩)
    refine (congrArg encard (closedStrands_comp_eq hP hE hQ)).trans ?_
    rw [← image_univ, hinj.encard_image, encard_univ, ENat.card_eq_coe_fintype_card,
      Fintype.card_sum, Fintype.card_sum, Fintype.card_sigma, add_comm]
    simp only [Fintype.card_fin]
    rfl

include hP hE in
/-- **The closed strands of the new picture**: those of the picture, those of the pictures in its
holes, and those that are composed of several strands. -/
theorem closedStrands_comp (K : Set ℂ) : K ∈ (P.comp Q hQ).closedStrands ↔
    K ∈ P.closedStrands ∨
    (∃ i, ∃ K' ∈ (Q i).closedStrands, K = P.hole i '' (closedBall 0 2 ∩ shrink ⁻¹' K')) ∨
    ∃ i j, PlanarArcCode.OnSubstLoop D E i j ∧
      K = connectedComponentIn (P.comp Q hQ).strands (P.hole i (2 * markedPoint (ks i) j)) := by
  have key : ∀ i j, connectedComponentIn (P.comp Q hQ).strands
      (P.hole i (2 * markedPoint (ks i) j)) =
        wire hP hE (Sum.inl (Quotient.mk _ (Sum.inl (Sum.inr ⟨i, j⟩)))) := fun i j =>
    (component_eq ((isCellUnion_part hP hE).isConnected _).isPreconnected
      ((isCellUnion_part hP hE).cell_subset (Sum.inl (Sum.inl (Sum.inr ⟨i, j⟩))))
      (hP.point_mem_strand (Sum.inr ⟨i, j⟩))).symm
  rw [closedStrands_comp_eq hP hE hQ]
  constructor
  · rintro ⟨⟨c, hc⟩ | l | ⟨i, l⟩, rfl⟩
    · obtain ⟨i, j, rfl⟩ : ∃ i j, Quotient.mk _ (Sum.inl (Sum.inr ⟨i, j⟩)) = c := by
        obtain ⟨z, rfl⟩ := Quotient.exists_rep c
        have hz := hc z rfl
        rcases z with (q | ⟨i, j⟩) | ⟨i, (j | y)⟩
        · exact absurd rfl hz
        · exact ⟨i, j, rfl⟩
        · exact ⟨i, j, Quotient.sound (curveSetoid_seam (ArcDiagram.substArc_involutive D E)
            ArcDiagram.substSeam_involutive (Sum.inr ⟨i, Sum.inl j⟩))⟩
        · exact absurd rfl hz
      exact Or.inr (Or.inr ⟨i, j, fun x hx => hc x (Quotient.sound hx).symm, (key i j).symm⟩)
    · exact Or.inl (hP.nonempty_equiv.some l).2
    · exact Or.inr (Or.inl ⟨i, _, ((hE i).nonempty_equiv.some l).2, rfl⟩)
  · rintro (hK | ⟨i, K', hK', rfl⟩ | ⟨i, j, hij, rfl⟩)
    · obtain ⟨l, hl⟩ := hP.nonempty_equiv.some.surjective ⟨K, hK⟩
      exact ⟨Sum.inr (Sum.inl l), congrArg Subtype.val hl⟩
    · obtain ⟨l, hl⟩ := (hE i).nonempty_equiv.some.surjective ⟨K', hK'⟩
      exact ⟨Sum.inr (Sum.inr ⟨i, l⟩), congrArg (fun A =>
        P.hole i '' (closedBall 0 2 ∩ shrink ⁻¹' A)) (congrArg Subtype.val hl)⟩
    · exact ⟨Sum.inl ⟨_, fun x hx => hij x (Quotient.exact hx.symm)⟩, (key i j).symm⟩

end ArcPicture

end RefinedNotions

end
