/-
The nodes of a cut complex and their places.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.DiscPattern.CutPlacing
import Canon.Lemmas.LowDimensionalTopology.Tower.ClosedComponents.Basic
import Canon.Lemmas.LowDimensionalTopology.Tower.CollapsedCells
import Canon.Lemmas.LowDimensionalTopology.Tower.PlacedOrder
import Canon.Lemmas.LowDimensionalTopology.Tower.SimplicialPattern
import Canon.Lemmas.LowDimensionalTopology.Tower.SplitGraph

/-!
# Nodes and their places

A tail of the cut complex is the side of a point of the pattern or a vertex, that is, a node of
the split graph, and the steps round a cell of the cut complex are steps of that graph at the
vertices of one tetrahedron.  A side of a point is placed beside the point, a quarter of a gap off.
Points at one place are joined along the surface at the two ends of their edge.

## Main definitions

* `LowDimensionalTopology.Tower.cutNode`, `LowDimensionalTopology.Tower.nodePlace`, `LowDimensionalTopology.Tower.midPlace`.

## Main results

* `LowDimensionalTopology.Tower.eqvGen_of_cutCell_eq`: the nodes of a cell are joined in its tetrahedron.
* `LowDimensionalTopology.Tower.eqvGen_of_midPlace_eq`: points at one place are joined.
-/

open Set Function NormalSurface NormalSurfaces NormalSurfaces.Retriangulate
open NormalSurfaces.Knottedness NormalSurfaces.Knottedness.PatternedComplex
open NormalSurfaces.Knottedness.PatternedComplex.Pattern
open NormalSurfaces.Knottedness.Simplicial (apex far)

noncomputable section

namespace LowDimensionalTopology.Tower

variable {n N : ℕ} {V : Fin n → Fin 4 → Fin N} {x : Fin n × Fin 10 → ℕ} {h : IsStageData V}
  {P : h.simplicialComplex.Pattern} {s : Point P.count → Bool}

/-- The node at the tail of a dart of the cut complex. -/
def cutNode (s : Point P.count → Bool) : P.CutDart → P.SplitNode
  | .seg y => segTail s y
  | .along p => .inl (p, !s p)
  | .beside p => .inl (P.arc p, s (P.arc p))

/-- The quarters of a gap passed at a side of a point. -/
def sideQuarter (s : Point P.count → Bool) (u : Point P.count × Bool) : ℕ :=
  if u.2 = s u.1 then 4 * u.1.2.1 + 5 else 4 * u.1.2.1 + 3

/-- The place of a node: at its vertex, or beside its point. -/
def nodePlace (x : Fin n × Fin 10 → ℕ) (s : Point P.count → Bool) : P.SplitNode → Fin N → ℝ :=
  Sum.elim (fun u => placeMap V (dartEquiv h u.1.1).1 (dartPoint x u.1.1 (sideQuarter s u)))
    fun a => Pi.single (h.vertexLabel a) 1

/-- The place of a point. -/
def midPlace (x : Fin n × Fin 10 → ℕ) (p : Point P.count) : Fin N → ℝ :=
  placeMap V (dartEquiv h p.1).1 (dartPoint x p.1 (4 * p.2.1 + 4))

/-- A step of the split graph at vertices with labels in `S`. -/
def NodeStep (s : Point P.count → Bool) (S : Set (Fin N)) (u w : P.SplitNode) : Prop :=
  P.SplitStep s u w ∧ h.vertexLabel (P.nodeVertex u) ∈ S ∧ h.vertexLabel (P.nodeVertex w) ∈ S

/-- A step along the surface at vertices with labels in `S`. -/
def PointStep (S : Set (Fin N)) (p q : Point P.count) : Prop :=
  P.SurfaceStep p q ∧ h.vertexLabel (pointVertex p) ∈ S ∧ h.vertexLabel (pointVertex q) ∈ S

/-- Steps of the split graph go both ways. -/
theorem NodeStep.symm {S : Set (Fin N)} {u w : P.SplitNode} (hu : NodeStep s S u w) :
    NodeStep s S w u :=
  ⟨hu.1.symm, hu.2.2, hu.2.1⟩

/-- Steps along the surface go both ways. -/
theorem PointStep.symm {S : Set (Fin N)} {p q : Point P.count} (hp : PointStep S p q) :
    PointStep S q p :=
  ⟨hp.1.symm, hp.2.2, hp.2.1⟩

/-- A walk along the surface is one on each side of it. -/
theorem eqvGen_inl {S : Set (Fin N)} {p q : Point P.count} (b : Bool)
    (hpq : Relation.EqvGen (PointStep S) p q) :
    Relation.EqvGen (NodeStep s S) (.inl (p, b)) (.inl (q, b)) := by
  induction hpq with
  | rel p q e => exact .rel _ _ ⟨Or.inl ⟨p, q, b, e.1, rfl, rfl⟩, e.2.1, e.2.2⟩
  | refl p => exact .refl _
  | symm p q _ ih => exact .symm _ _ ih
  | trans p q r _ _ i₁ i₂ => exact .trans _ _ _ i₁ i₂

/-- The node at a tail has its vertex in the tetrahedron. -/
theorem vertexLabel_cutNode_mem (u : P.CutDart) :
    h.vertexLabel (P.nodeVertex (cutNode s u)) ∈ range (V (cutTet u)) := by
  rcases u with y | p | p
  · rw [cutNode, segTail]
    split_ifs <;> exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-- The head of a segment has its vertex in the tetrahedron. -/
theorem vertexLabel_segHead_mem (y : Place P.count) :
    h.vertexLabel (P.nodeVertex (segHead s y)) ∈ range (V (dartEquiv h y.1).1) := by
  rw [segHead]
  split_ifs with hi
  · exact ⟨_, rfl⟩
  · exact ⟨far (dartEquiv h y.1).2, (h.vertexLabel_vertexOf_flip y.1).symm⟩

/-- The vertices with labels among those of one tetrahedron make a face. -/
theorem cellFill_of_range (hinj : Injective h.vertexLabel) (t : Fin n)
    {a b c : h.simplicialComplex.Vertex} (ha : h.vertexLabel a ∈ range (V t))
    (hb : h.vertexLabel b ∈ range (V t)) (hc : h.vertexLabel c ∈ range (V t)) :
    h.simplicialComplex.CellFill a b c := by
  obtain ⟨z₀, hz₀, -⟩ := exists_edgeDart 0 1 (by decide)
  set d := (dartEquiv h).symm (t, z₀)
  have hd : dartEquiv h d = (t, z₀) := (dartEquiv h).apply_symm_apply _
  have hmem : ∀ a, h.vertexLabel a ∈ range (V t) → a ∈ h.simplicialComplex.cellVertices d := by
    rintro a ⟨i, hi⟩
    rcases eq_or_ne i 0 with rfl | hne
    · obtain rfl : a = h.simplicialComplex.vertexOf d := hinj (by
        rw [← hi]
        show _ = V (dartEquiv h d).1 (dartEquiv h d).2.1
        rw [hd, hz₀])
      exact vertexOf_mem_cellVertices (Setoid.refl' _ d)
    obtain ⟨z, hz, hzf⟩ := exists_edgeDart 0 i hne.symm
    obtain ⟨k, hk⟩ : ∃ k : ℕ, (⇑Simplicial.rot)^[k] z₀ = z :=
      (Simplicial.exists_rot_pow_eq _ _ (hz₀.trans hz.symm)).imp' Fin.val fun _ e => e
    have hrot : ∀ k : ℕ, ∃ e, h.simplicialComplex.cellSetoid d e ∧
        dartEquiv h e = (t, (⇑Simplicial.rot)^[k] z₀) := by
      intro k
      induction k with
      | zero => exact ⟨d, Setoid.refl' _ _, hd⟩
      | succ k ih =>
        obtain ⟨e, he, hee⟩ := ih
        refine ⟨h.simplicialComplex.rot e,
          Setoid.trans' _ he (StateCircles.circleSetoid_left _ _ e), ?_⟩
        rw [iterate_succ_apply', show dartEquiv h (h.simplicialComplex.rot e) =
          ((dartEquiv h e).1, Simplicial.rot (dartEquiv h e).2) from
            Simplicial.edgeDartEquiv_lift _ e, hee]
    obtain ⟨e, he, hee⟩ := hrot k
    obtain rfl : a = h.simplicialComplex.vertexOf (h.simplicialComplex.flip e) := hinj (by
      rw [h.vertexLabel_vertexOf_flip, ← hi]
      show _ = V (dartEquiv h e).1 (far (dartEquiv h e).2)
      rw [hee, hk, hzf])
    exact vertexOf_flip_mem_cellVertices he
  exact ⟨d, hmem a ha, hmem b hb, hmem c hc⟩

section Steps

variable (hs : P.IsCoorientation s)
include hs

/-- The flipped dart is a step or two away. -/
theorem eqvGen_cutFlip (hcount : ∀ d, P.count d + 1 = dartGaps x d) (u : P.CutDart) :
    Relation.EqvGen (NodeStep s (range (V (cutTet u)))) (cutNode s u)
      (cutNode s (P.cutFlip u)) := by
  have hflip : cutTet (P.cutFlip u) = cutTet u := (cutBary_next (x := x) hcount u).2.2
  have hm := vertexLabel_cutNode_mem (s := s) (P.cutFlip u)
  rw [hflip] at hm
  have hu := vertexLabel_cutNode_mem (s := s) u
  rcases u with y | p | p
  · have hh := vertexLabel_segHead_mem (s := s) y
    refine .trans _ _ _ (.rel _ _ ⟨Or.inr ⟨y, Or.inl ⟨rfl, rfl⟩⟩, hu, hh⟩) ?_
    by_cases hi : y.2.1 < P.count y.1
    · set p : Point P.count := ⟨y.1, ⟨y.2.1, hi⟩⟩ with hp
      have e₁ : segHead s y = .inl (p, !s p) := by rw [segHead, dif_pos hi]
      have e₂ : cutNode s (P.cutFlip (.seg y)) = .inl (P.flipPoint p, !s p) := by
        simp only [Pattern.cutFlip, cutNode, segTail]
        rw [dif_neg (show ¬ P.count y.1 - y.2.1 = 0 by omega)]
        have e : (⟨h.simplicialComplex.flip y.1, ⟨P.count y.1 - y.2.1 - 1,
            by rw [P.count_flip]; omega⟩⟩ : Point P.count) = P.flipPoint p :=
          Point.ext_val (P.fst_flipPoint p).symm (by
            rw [P.val_flipPoint]
            show P.count y.1 - y.2.1 - 1 = P.count y.1 - 1 - y.2.1
            omega)
        simp only [e, hs.flip]
      rw [e₂] at hm ⊢
      rw [e₁] at hh ⊢
      exact .rel _ _ ⟨Or.inl ⟨p, P.flipPoint p, !s p, Or.inr (Or.inl rfl), rfl, rfl⟩, hh, hm⟩
    · have hi' : y.2.1 = P.count y.1 := by have := y.2.2; omega
      have e : segHead s y = cutNode s (P.cutFlip (.seg y)) := by
        simp only [Pattern.cutFlip, cutNode, segTail, segHead]
        rw [dif_neg hi, dif_pos (by simp [hi'])]
      rw [e]
      exact .refl _
  · refine .rel _ _ ⟨Or.inl ⟨p, P.arc p, !s p, Or.inl rfl, rfl, ?_⟩, hu, hm⟩
    simp [Pattern.cutFlip, cutNode, hs.arc]
  · refine .rel _ _ ⟨Or.inl ⟨P.arc p, p, !s p, Or.inl (P.arc_arc p).symm, ?_, rfl⟩, hu, hm⟩
    simp [cutNode, hs.arc]

/-- The darts at one tail are a step apart. -/
theorem eqvGen_cutRot (hcount : ∀ d, P.count d + 1 = dartGaps x d) (u : P.CutDart) :
    Relation.EqvGen (NodeStep s (range (V (cutTet u)))) (cutNode s u)
      (cutNode s (P.cutNext (P.cutFlip u))) := by
  have hr : cutTet (P.cutNext (P.cutFlip u)) = cutTet u := (cutBary_rot (x := x) hcount u).2
  have hm := vertexLabel_cutNode_mem (s := s) (P.cutNext (P.cutFlip u))
  rw [hr] at hm
  have hu := vertexLabel_cutNode_mem (s := s) u
  rcases u with y | p | p
  · by_cases hi : y.2.1 = 0
    · have e : P.cutNext (P.cutFlip (.seg y)) = .seg ⟨h.simplicialComplex.rot y.1, 0⟩ :=
        P.cutNext_seg_eq_seg (by simp [P.count_flip, hi])
          (h.simplicialComplex.next_flip y.1).symm rfl
      have e' : segTail s y = segTail s (⟨h.simplicialComplex.rot y.1, 0⟩ : Place P.count) := by
        rw [segTail, segTail, dif_pos hi, dif_pos (by simp)]
        exact congrArg Sum.inr (Quotient.sound (Relation.EqvGen.rel _ _ (Or.inl rfl)))
      rw [e]
      simp only [cutNode, e']
      exact .refl _
    · set p : Point P.count := ⟨y.1, ⟨y.2.1 - 1, by omega⟩⟩ with hp
      have hpl : y = p.place := Place.ext_val rfl (show y.2.1 = y.2.1 - 1 + 1 by omega)
      have e : P.cutNext (P.cutFlip (.seg y)) = .along (P.flipPoint p) := by
        rw [hpl]
        refine P.cutNext_seg_eq_along (P.fst_flipPoint p) ?_
        rw [P.val_flipPoint]
        simp [Point.place]
        omega
      have e₁ : segTail s y = .inl (p, s p) := by rw [segTail, dif_neg hi]
      rw [e] at hm ⊢
      simp only [cutNode, e₁] at hu hm ⊢
      rw [hs.flip, Bool.not_not] at hm ⊢
      exact .rel _ _ ⟨Or.inl ⟨p, P.flipPoint p, s p, Or.inr (Or.inl rfl), rfl, rfl⟩, hu, hm⟩
  · refine .rel _ _ ⟨Or.inl ⟨p, P.flipPoint p, !s p, Or.inr (Or.inl rfl), rfl, ?_⟩, hu, hm⟩
    simp [Pattern.cutFlip, Pattern.cutNext, cutNode, P.arc_arc, hs.flip]
  · have e : cutNode s (.beside p : P.CutDart) =
        cutNode s (P.cutNext (P.cutFlip (.beside p))) := by
      simp only [Pattern.cutFlip, Pattern.cutNext, cutNode, segTail]
      rw [dif_neg (by simp [Point.place])]
      simp [Point.place]
    rw [← e]
    exact .refl _

/-- **The nodes of one cell are joined in its tetrahedron.** -/
theorem eqvGen_of_cutCell_eq (hx : IsLabelledNumbers V x)
    (hcount : ∀ d, P.count d + 1 = dartGaps x d)
    (harc : ∀ p : Point P.count, ∃ (k : Fin 7) (j : ℕ),
      j < x ((dartEquiv h p.1).1, k.castLE (by norm_num)) ∧
      ∀ q ∈ [p, P.arc p], discLevel x (dartEquiv h p.1).1 k
        (edgePoint (dartEquiv h q.1).2.1 (far (dartEquiv h q.1).2)
          ((q.2.1 + 1 : ℕ) / (P.count q.1 + 1 : ℕ))) = j + 1)
    {u u' : P.CutDart} (hc : cutCell x u = cutCell x u') :
    Relation.EqvGen (NodeStep s (range (V (cutTet u)))) (cutNode s u) (cutNode s u') := by
  have H := isCornerDarts_cut hx hcount harc
  let R : Setoid (Fin (h.simplicialComplex.cut P).size) :=
    { r := fun d e => cutTet ((cutEquiv P).symm d) = cutTet ((cutEquiv P).symm e) ∧
        Relation.EqvGen (NodeStep s (range (V (cutTet ((cutEquiv P).symm d)))))
          (cutNode s ((cutEquiv P).symm d)) (cutNode s ((cutEquiv P).symm e))
      iseqv := ⟨fun _ => ⟨rfl, .refl _⟩, fun h₁ => ⟨h₁.1.symm, h₁.1 ▸ .symm _ _ h₁.2⟩,
        fun h₁ h₂ => ⟨h₁.1.trans h₂.1, .trans _ _ _ h₁.2 (h₁.1.symm ▸ h₂.2)⟩⟩ }
  have hle : (h.simplicialComplex.cut P).cellSetoid ≤ R := by
    refine StateCircles.circleSetoid_le (fun d => ?_) fun d => ?_
    · refine ⟨?_, ?_⟩ <;> rw [(cutEquiv_symm_apply d).1]
      · exact ((cutBary_rot (x := x) hcount _).2).symm
      · exact eqvGen_cutRot hs hcount _
    · refine ⟨?_, ?_⟩ <;> rw [(cutEquiv_symm_apply d).2.1]
      · exact ((cutBary_next (x := x) hcount _).2.2).symm
      · exact eqvGen_cutFlip hs hcount _
  have hcell : (h.simplicialComplex.cut P).cellSetoid (cutEquiv P u) (cutEquiv P u') :=
    H.cellSetoid_iff.2 (by simpa only [Equiv.symm_apply_apply] using hc)
  have := hle hcell
  simpa only [Equiv.symm_apply_apply] using this.2

end Steps

section Places

variable (hcount : ∀ d, P.count d + 1 = dartGaps x d)

/-- The place of a node at a tail is the tail. -/
theorem nodePlace_cutNode (u : P.CutDart) :
    nodePlace x s (cutNode s u) = placeMap V (cutTet u) (cutBary x u) := by
  rcases u with y | p | p
  · by_cases hi : y.2.1 = 0
    · simp only [cutNode, segTail, dif_pos hi, cutTet, cutBary, cutStep, if_pos hi, nodePlace,
        Sum.elim_inr]
      rw [dartPoint_zero, ← show edgePoint (dartEquiv h y.1).2.1 (far (dartEquiv h y.1).2) 0 =
        Pi.single (dartEquiv h y.1).2.1 1 by simp [edgePoint], placeMap_edgePoint]
      simp [h.vertexLabel_vertexOf]
      rfl
    · simp only [cutNode, segTail, dif_neg hi, cutTet, cutBary, cutStep, if_neg hi, nodePlace,
        Sum.elim_inl, sideQuarter, if_pos]
      rw [show 4 * (y.2.1 - 1) + 5 = 4 * y.2.1 + 1 by omega]
  · simp [cutNode, cutTet, cutBary, cutStep, nodePlace, sideQuarter]
  · simp [cutNode, cutTet, cutBary, cutStep, nodePlace, sideQuarter]

include hcount

/-- A side of a point is inside its edge. -/
theorem sideQuarter_bound (u : Point P.count × Bool) :
    0 < sideQuarter s u ∧ sideQuarter s u < 4 * dartGaps x u.1.1 := by
  have := u.1.2.2
  have := hcount u.1.1
  rw [sideQuarter]
  split_ifs <;> omega

omit hcount in
/-- A place on the edge of a dart in weights on the labels. -/
theorem placeMap_dartPoint (d : Fin h.simplicialComplex.size) (m : ℕ) :
    placeMap V (dartEquiv h d).1 (dartPoint x d m) =
      Pi.single (h.vertexLabel (h.simplicialComplex.vertexOf d))
        (1 - (m : ℝ) / (4 * dartGaps x d)) +
      Pi.single (h.vertexLabel (h.simplicialComplex.vertexOf (h.simplicialComplex.flip d)))
        ((m : ℝ) / (4 * dartGaps x d)) := by
  rw [h.vertexLabel_vertexOf, h.vertexLabel_vertexOf_flip]
  exact placeMap_edgePoint _ _ _ _ _

omit hcount in
/-- The two ends of a dart have different labels. -/
theorem vertexLabel_ne_flip (d : Fin h.simplicialComplex.size) :
    h.vertexLabel (h.simplicialComplex.vertexOf d) ≠
      h.vertexLabel (h.simplicialComplex.vertexOf (h.simplicialComplex.flip d)) := by
  rw [h.vertexLabel_vertexOf, h.vertexLabel_vertexOf_flip]
  exact (h.injective _).ne (Simplicial.ends_ne _).1

omit hcount in
/-- Inside an edge both ends carry weight. -/
theorem placeMap_dartPoint_ne_zero_iff (d : Fin h.simplicialComplex.size) {m : ℕ} (hm₀ : 0 < m)
    (hm : m < 4 * dartGaps x d) (i : Fin N) :
    placeMap V (dartEquiv h d).1 (dartPoint x d m) i ≠ 0 ↔
      i = h.vertexLabel (h.simplicialComplex.vertexOf d) ∨
        i = h.vertexLabel (h.simplicialComplex.vertexOf (h.simplicialComplex.flip d)) := by
  have hne := vertexLabel_ne_flip (h := h) d
  have hN : (0 : ℝ) < dartGaps x d := Nat.cast_pos.2 (dartGaps_pos d)
  have h₁ : (0 : ℝ) < m / (4 * dartGaps x d) := by positivity
  have h₂ : (m : ℝ) / (4 * dartGaps x d) < 1 := by
    rw [div_lt_one (by positivity)]
    exact_mod_cast hm
  rw [placeMap_dartPoint, Pi.add_apply]
  constructor
  · intro hi
    by_contra hcon
    push Not at hcon
    exact hi (by simp [hcon.1, hcon.2])
  · rintro (rfl | rfl)
    · rw [Pi.single_eq_same, Pi.single_eq_of_ne hne, add_zero]
      linarith
    · rw [Pi.single_eq_of_ne hne.symm, Pi.single_eq_same, zero_add]
      exact h₁.ne'

/-- The label of the vertex of a node carries weight at its place. -/
theorem nodePlace_vertex_pos (u : P.SplitNode) :
    0 < nodePlace x s u (h.vertexLabel (P.nodeVertex u)) := by
  rcases u with ⟨p, b⟩ | a
  · obtain ⟨h₀, h₁⟩ := sideQuarter_bound (s := s) hcount (p, b)
    have hm := dartPoint_mem p.1 h₁.le
    exact (((placeMap_mem_stdSimplex _ hm).1 _).lt_of_ne'
      ((placeMap_dartPoint_ne_zero_iff p.1 h₀ h₁ _).2 (Or.inl rfl)))
  · simp [nodePlace, nodeVertex]

omit hcount in
/-- The quarters passed at a place are read from the weight at the head. -/
theorem quarters_eq_of_placeMap_eq (d : Fin h.simplicialComplex.size) {m m' : ℕ}
    (e : placeMap V (dartEquiv h d).1 (dartPoint x d m) =
      placeMap V (dartEquiv h d).1 (dartPoint x d m')) : m = m' := by
  rw [placeMap_dartPoint, placeMap_dartPoint] at e
  have e' := congrFun e (h.vertexLabel (h.simplicialComplex.vertexOf (h.simplicialComplex.flip d)))
  simp only [Pi.add_apply, Pi.single_eq_same,
    Pi.single_eq_of_ne (M := fun _ => ℝ) (vertexLabel_ne_flip (h := h) d).symm, zero_add] at e'
  rw [div_left_inj' (by have := dartGaps_pos (x := x) d; positivity)] at e'
  exact_mod_cast e'

variable (hs : P.IsCoorientation s)
include hs

/-- The other end of the edge names the same places. -/
theorem place_flipPoint (p : Point P.count) :
    midPlace x (P.flipPoint p) = midPlace x p ∧
      ∀ b, nodePlace x s (.inl (P.flipPoint p, b)) = nodePlace x s (.inl (p, b)) := by
  have key : ∀ m m', m + m' = 4 * dartGaps x p.1 →
      placeMap V (dartEquiv h (P.flipPoint p).1).1 (dartPoint x (P.flipPoint p).1 m') =
        placeMap V (dartEquiv h p.1).1 (dartPoint x p.1 m) := fun m m' e => by
    rw [P.fst_flipPoint, dartEquiv_flip, dartPoint_flip _ e]
  have := p.2.2
  have := hcount p.1
  refine ⟨key _ _ (by rw [P.val_flipPoint]; omega), fun b => ?_⟩
  simp only [nodePlace, Sum.elim_inl]
  refine key _ _ ?_
  simp only [sideQuarter, hs.flip, P.val_flipPoint]
  cases b <;> cases s p <;> simp <;> omega

omit hcount in
/-- **A point is seen from every dart joined to its own round the edge.** -/
theorem exists_linked_point {d e : Fin h.simplicialComplex.size}
    (hde : Relation.EqvGen (fun a b => h.simplicialComplex.kind a = .glued ∧
      b = h.simplicialComplex.flip (h.simplicialComplex.glue a)) d e) :
    h.simplicialComplex.vertexOf e = h.simplicialComplex.vertexOf d ∧
      h.simplicialComplex.vertexOf (h.simplicialComplex.flip e) =
        h.simplicialComplex.vertexOf (h.simplicialComplex.flip d) ∧
      P.count e = P.count d ∧
      ∀ (i : Fin (P.count d)) (i' : Fin (P.count e)), i.1 = i'.1 →
        s ⟨e, i'⟩ = s ⟨d, i⟩ ∧ ∀ S : Set (Fin N),
          h.vertexLabel (h.simplicialComplex.vertexOf d) ∈ S →
          h.vertexLabel (h.simplicialComplex.vertexOf (h.simplicialComplex.flip d)) ∈ S →
          Relation.EqvGen (PointStep S) (⟨d, i⟩ : Point P.count) ⟨e, i'⟩ := by
  induction hde with
  | rel a b hab =>
    obtain ⟨hk, rfl⟩ := hab
    have hk' : h.simplicialComplex.kind (h.simplicialComplex.glue a) = .glued :=
      (h.simplicialComplex.kind_glue a).trans hk
    have h₁ : h.simplicialComplex.vertexOf (h.simplicialComplex.flip
        (h.simplicialComplex.glue a)) = h.simplicialComplex.vertexOf a := by
      rw [← vertexOf_glue hk', h.simplicialComplex.glue_glue]
    refine ⟨h₁, by rw [h.simplicialComplex.flip_flip, vertexOf_glue hk],
      by rw [P.count_flip, P.count_glue], fun i i' hi => ?_⟩
    have e : P.flipPoint (P.gluePoint ⟨a, i⟩) =
        (⟨h.simplicialComplex.flip (h.simplicialComplex.glue a), i'⟩ : Point P.count) := by
      refine Point.ext_val (by rw [P.fst_flipPoint, P.fst_gluePoint]) ?_
      rw [P.val_flipPoint, P.val_gluePoint (p := ⟨a, i⟩) hk, P.fst_gluePoint, P.count_glue]
      show P.count a - 1 - (P.count a - 1 - i.1) = i'.1
      omega
    refine ⟨by rw [← e, hs.flip, hs.glue _ hk, Bool.not_not], fun S hd hh => ?_⟩
    have hmid : h.vertexLabel (pointVertex (P.gluePoint ⟨a, i⟩)) ∈ S := by
      rw [pointVertex, P.fst_gluePoint, vertexOf_glue hk]
      exact hh
    rw [← e]
    refine .trans _ (P.gluePoint ⟨a, i⟩) _ (.rel _ _ ⟨Or.inr (Or.inr rfl), hd, hmid⟩)
      (.rel _ _ ⟨Or.inr (Or.inl rfl), hmid, ?_⟩)
    rw [pointVertex, P.fst_flipPoint, P.fst_gluePoint, h₁]
    exact hd
  | refl a =>
    exact ⟨rfl, rfl, rfl, fun i i' hi => by
      obtain rfl := Fin.ext hi
      exact ⟨rfl, fun S _ _ => .refl _⟩⟩
  | symm a b _ ih =>
    obtain ⟨h₁, h₂, h₃, h₄⟩ := ih
    refine ⟨h₁.symm, h₂.symm, h₃.symm, fun i i' hi => ?_⟩
    obtain ⟨h₅, h₆⟩ := h₄ i' i hi.symm
    exact ⟨h₅.symm, fun S hd hh => .symm _ _ (h₆ S (by rwa [← h₁]) (by rwa [← h₂]))⟩
  | trans a b c _ _ ih₁ ih₂ =>
    obtain ⟨a₁, a₂, a₃, a₄⟩ := ih₁
    obtain ⟨b₁, b₂, b₃, b₄⟩ := ih₂
    refine ⟨b₁.trans a₁, b₂.trans a₂, b₃.trans a₃, fun i i' hi => ?_⟩
    obtain ⟨c₁, c₂⟩ := a₄ i ⟨i.1, by rw [a₃]; exact i.2⟩ rfl
    obtain ⟨d₁, d₂⟩ := b₄ ⟨i.1, by rw [a₃]; exact i.2⟩ i' hi
    exact ⟨d₁.trans c₁, fun S hd hh =>
      .trans _ _ _ (c₂ S hd hh) (d₂ S (by rwa [a₁]) (by rwa [a₂]))⟩

variable (hinj : Injective h.vertexLabel) (hC : IsTriangular h.simplicialComplex)
include hinj hC

/-- A dart between the ends of the edge of a point has the point. -/
theorem exists_point_of_ends (p : Point P.count) {e : Fin h.simplicialComplex.size}
    (he : ∀ i, (i = h.vertexLabel (h.simplicialComplex.vertexOf e) ∨
      i = h.vertexLabel (h.simplicialComplex.vertexOf (h.simplicialComplex.flip e))) ↔
      (i = h.vertexLabel (h.simplicialComplex.vertexOf p.1) ∨
        i = h.vertexLabel (h.simplicialComplex.vertexOf (h.simplicialComplex.flip p.1)))) :
    ∃ q : Point P.count, q.1 = e ∧ midPlace x q = midPlace x p ∧
      (∀ b, nodePlace x s (.inl (q, b)) = nodePlace x s (.inl (p, b))) ∧
      ∀ S : Set (Fin N), h.vertexLabel (h.simplicialComplex.vertexOf p.1) ∈ S →
        h.vertexLabel (h.simplicialComplex.vertexOf (h.simplicialComplex.flip p.1)) ∈ S →
        Relation.EqvGen (PointStep S) p q := by
  have main : ∀ e', h.simplicialComplex.vertexOf p.1 = h.simplicialComplex.vertexOf e' →
      h.simplicialComplex.vertexOf (h.simplicialComplex.flip p.1) =
        h.simplicialComplex.vertexOf (h.simplicialComplex.flip e') →
      ∃ q : Point P.count, q.1 = e' ∧ midPlace x q = midPlace x p ∧
        (∀ b, nodePlace x s (.inl (q, b)) = nodePlace x s (.inl (p, b))) ∧
        ∀ S : Set (Fin N), h.vertexLabel (h.simplicialComplex.vertexOf p.1) ∈ S →
          h.vertexLabel (h.simplicialComplex.vertexOf (h.simplicialComplex.flip p.1)) ∈ S →
          Relation.EqvGen (PointStep S) p q := by
    intro e' h₁ h₂
    obtain ⟨a₁, a₂, a₃, a₄⟩ := exists_linked_point hs (hC.linked _ _ h₁ h₂)
    obtain ⟨b₁, b₂⟩ := a₄ p.2 ⟨p.2.1, a₃.symm ▸ p.2.2⟩ rfl
    have hg : dartGaps x e' = dartGaps x p.1 := by rw [← hcount, ← hcount, a₃]
    have hpl : ∀ m, placeMap V (dartEquiv h e').1 (dartPoint x e' m) =
        placeMap V (dartEquiv h p.1).1 (dartPoint x p.1 m) := fun m => by
      rw [placeMap_dartPoint, placeMap_dartPoint, hg, a₁, a₂]
    refine ⟨⟨e', ⟨p.2.1, a₃.symm ▸ p.2.2⟩⟩, rfl, hpl _, fun b => ?_, b₂⟩
    simp only [nodePlace, Sum.elim_inl, sideQuarter, b₁]
    exact hpl _
  have ha := (he _).1 (Or.inl rfl)
  have hb := (he _).1 (Or.inr rfl)
  have hne := vertexLabel_ne_flip (h := h) e
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact absurd (ha.trans hb.symm) hne
  · exact main e (hinj ha.symm) (hinj hb.symm)
  · obtain ⟨q, hq, hm, hn, hS⟩ := main (h.simplicialComplex.flip e) (hinj hb.symm)
      (by rw [h.simplicialComplex.flip_flip]; exact hinj ha.symm)
    obtain ⟨f₁, f₂⟩ := place_flipPoint hcount hs q
    refine ⟨P.flipPoint q, by rw [P.fst_flipPoint, hq, h.simplicialComplex.flip_flip],
      f₁.trans hm, fun b => (f₂ b).trans (hn b), fun S hd hh => ?_⟩
    refine .trans _ _ _ (hS S hd hh) (.rel _ _ ⟨Or.inr (Or.inl rfl), ?_, ?_⟩)
    · rw [pointVertex, hq, hb]; exact hd
    · rw [pointVertex, P.fst_flipPoint, hq, h.simplicialComplex.flip_flip, ha]; exact hh
  · exact absurd (ha.trans hb.symm) hne

/-- **Points at one place are joined along the surface at the ends of their edge.** -/
theorem eqvGen_of_midPlace_eq {p q : Point P.count} (e : midPlace x p = midPlace x q) :
    (∀ b, nodePlace x s (.inl (q, b)) = nodePlace x s (.inl (p, b))) ∧
      ∀ S : Set (Fin N), h.vertexLabel (h.simplicialComplex.vertexOf p.1) ∈ S →
        h.vertexLabel (h.simplicialComplex.vertexOf (h.simplicialComplex.flip p.1)) ∈ S →
        Relation.EqvGen (PointStep S) p q := by
  have hb : ∀ r : Point P.count, 0 < 4 * r.2.1 + 4 ∧ 4 * r.2.1 + 4 < 4 * dartGaps x r.1 :=
    fun r => by
      have := r.2.2
      have := hcount r.1
      omega
  obtain ⟨q', hq', hm, hn, hS⟩ := exists_point_of_ends hcount hs hinj hC p (e := q.1) fun i => by
    rw [← placeMap_dartPoint_ne_zero_iff q.1 (hb q).1 (hb q).2 i,
      ← placeMap_dartPoint_ne_zero_iff p.1 (hb p).1 (hb p).2 i]
    exact iff_of_eq (congrArg (· i ≠ 0) e.symm)
  obtain rfl : q' = q := by
    refine Point.ext_val hq' ?_
    obtain ⟨q₁, q₂⟩ := q
    obtain ⟨r₁, r₂⟩ := q'
    obtain rfl : r₁ = q₁ := hq'
    have := quarters_eq_of_placeMap_eq r₁ (m := 4 * r₂.1 + 4) (m' := 4 * q₂.1 + 4)
      (hm.trans e)
    show r₂.1 = q₂.1
    omega
  exact ⟨hn, hS⟩

end Places

end LowDimensionalTopology.Tower
