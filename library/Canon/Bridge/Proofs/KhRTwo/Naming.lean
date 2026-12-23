/-
The circles of the resolutions of a drawn diagram named in a code of its mirror image.
-/
import Canon.Bridge.Proofs.KhRTwo.ArcDictionary
import Canon.Bridge.Proofs.KhRTwo.Over
import Canon.Bridge.Proofs.KhRTwo.States
import Canon.Lemmas.FloerLinks.TraceMatching.Ladders
import Canon.Lemmas.LinkPoly.FoamEvaluation.CodeArcs
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceSecondAntiCycle

/-!
# Circles of resolutions and of states

Let the segments of a drawn diagram be named by marked points of a code with the same crossings,
of the other sign.  Then the thin segments of a resolution of the diagram form circles, and these
are the circles of the state of the code that smoothes the crossings in the same way.

## Main definitions

* `KhRTwo.IsNaming`: names of the segments.
* `KhRTwo.IsNaming.pieceCircle`: the circle of a piece of a resolution.

## Main results

* `KhRTwo.IsNaming.isCircleMap`: the circles of a resolution are those of a state.
-/

noncomputable section

open Canon.LinkHomology GlFoam Set Function
open FloerLinks.TraceMatching (pieceThickness_inr state_eq_zero_or_one)

namespace KhRTwo

open scoped Classical in
/-- The segments of `D` are named by marked points of the code `E`, whose crossings are those of
`D` with the other sign: each segment by the slot from which the edge comes on which it starts, or
by its free circle. -/
structure IsNaming (D : GlFoam.DrawnDiagram) (E : Canon.LinkDiagram)
    (σ : Fin D.numCrossings ≃ Fin E.numCrossings)
    (m : Fin D.numEdges → MarkedPoint E.toUnorientedDiagram) : Prop where
  /-- The signs are turned round. -/
  positive : ∀ c, E.isPositive (σ c) = true ↔ ¬D.IsPositive c
  /-- Edges are named by the slots from which they come. -/
  outgoing : ∀ e z, m e = .inl z → E.isOutgoing z = true
  /-- The name is kept along plain segments. -/
  plain : ∀ e, D.IsPlain e → m (D.succEdge e) = m e
  /-- After a strand comes the edge by which it leaves. -/
  leave : ∀ c l, m (D.succEdge (D.strand (c, l))) =
    .inl (σ c, cornerSlot (D.IsPositive c) (bif l then 2 else 3))
  /-- A strand starts on the edge by which it enters. -/
  enter : ∀ c l, ∃ z, m (D.strand (c, l)) = .inl z ∧
    E.edge z = (σ c, cornerSlot (D.IsPositive c) (bif l then 0 else 1))
  /-- An edge leads to a crossing. -/
  arc : ∀ e z, m e = .inl z → ∃ n, ¬D.IsPlain (D.succEdge^[n] e)
  /-- Every free circle has a segment. -/
  free : ∀ k, ∃ e, m e = .inr k
  /-- The segments of a free circle follow each other. -/
  joined : ∀ e f k, m e = .inr k → m f = .inr k → ∃ n, D.succEdge^[n] e = f

/-- The corner nearest to a point of a ladder. -/
def nodeCorner : Fin 8 → Fin 4 :=
  ![0, 1, 2, 3, 0, 1, 2, 3]

namespace IsNaming

variable {D : GlFoam.DrawnDiagram} {E : Canon.LinkDiagram}
  {σ : Fin D.numCrossings ≃ Fin E.numCrossings}
  {m : Fin D.numEdges → MarkedPoint E.toUnorientedDiagram} {r : D.State}
  {B : Finset (Fin E.numCrossings)}

open scoped Classical in
/-- The smoothing of the code at a crossing joins the corners as the ladder does. -/
theorem smoothPartner_corner (hB : ∀ c, σ c ∈ B ↔ ((r c : ℕ) = 0 ↔ D.IsPositive c))
    (c : Fin D.numCrossings) (k : Fin 4) :
    E.smoothPartner B (σ c, cornerSlot (D.IsPositive c) k) =
      (σ c, cornerSlot (D.IsPositive c)
        (if (r c : ℕ) = 0 then ![3, 2, 1, 0] k else ![1, 0, 3, 2] k)) := by
  refine Prod.ext rfl ?_
  by_cases h : D.IsPositive c <;> by_cases h₀ : (r c : ℕ) = 0 <;>
    simp only [Canon.UnorientedDiagram.smoothPartner, hB, cornerSlot, h, h₀, if_true, if_false,
      iff_true, iff_false, not_true_eq_false] <;>
    revert k <;> decide

/-- The segment that starts at a corner of a crossing. -/
def cornerEdge (D : GlFoam.DrawnDiagram) (c : Fin D.numCrossings) : Fin 4 → Fin D.numEdges :=
  ![D.strand (c, true), D.strand (c, false), D.succEdge (D.strand (c, true)),
    D.succEdge (D.strand (c, false))]

/-- It starts there. -/
theorem tail_cornerEdge (c : Fin D.numCrossings) (k : Fin 4) :
    D.tail (cornerEdge D c k) = D.node c (Fin.castLE (by omega) k) := by
  fin_cases k
  · rfl
  · rfl
  · exact D.tail_succEdge _
  · exact D.tail_succEdge _

variable (N : IsNaming D E σ m)
include N

open scoped Classical in
/-- It is named by the slot at the corner. -/
theorem samePlace_cornerEdge (c : Fin D.numCrossings) (k : Fin 4) :
    E.SamePlace (m (cornerEdge D c k)) (.inl (σ c, cornerSlot (D.IsPositive c) k)) := by
  fin_cases k
  · obtain ⟨z, hz, he⟩ := N.enter c true
    exact .inr ⟨_, rfl, hz.trans (congrArg Sum.inl ((E.edge_edge z).symm.trans (congrArg _ he)))⟩
  · obtain ⟨z, hz, he⟩ := N.enter c false
    exact .inr ⟨_, rfl, hz.trans (congrArg Sum.inl ((E.edge_edge z).symm.trans (congrArg _ he)))⟩
  · exact .inl (N.leave c true)
  · exact .inl (N.leave c false)

/-- Names of one place are equal. -/
theorem eq_of_samePlace {e f : Fin D.numEdges} (h : E.SamePlace (m e) (m f)) : m e = m f := by
  rcases h with h | ⟨z, hf, he⟩
  · exact h
  · have h₁ : E.isOutgoing (E.edge z) = !E.isOutgoing z := E.edge_outgoing z
    rw [N.outgoing e _ he, N.outgoing f _ hf] at h₁
    exact absurd h₁ (by decide)

/-! ### Circles of pieces -/

omit N in
open scoped Classical in
/-- The circle of a piece: that of its name, or of the corner nearest to its start. -/
def pieceCircle (σ : Fin D.numCrossings ≃ Fin E.numCrossings)
    (m : Fin D.numEdges → MarkedPoint E.toUnorientedDiagram) (B : Finset (Fin E.numCrossings)) :
    D.Piece → E.toUnorientedDiagram.Circle B :=
  Sum.elim (fun e => markedCircle (m e) B) fun x => E.circleThrough B
    (σ x.1, cornerSlot (D.IsPositive x.1) (nodeCorner (ladderSource x.2)))

omit N in
open scoped Classical in
/-- The circle through a point at which pieces end. -/
def IsAtPoint (σ : Fin D.numCrossings ≃ Fin E.numCrossings)
    (m : Fin D.numEdges → MarkedPoint E.toUnorientedDiagram) {B : Finset (Fin E.numCrossings)}
    (p : ℝ × ℝ) (C : E.toUnorientedDiagram.Circle B) : Prop :=
  (∃ e, D.tail e = p ∧ C = markedCircle (m e) B) ∨ ∃ c k, 4 ≤ k ∧ D.node c k = p ∧
    C = E.circleThrough B (σ c, cornerSlot (D.IsPositive c) (nodeCorner k))

omit N in
/-- A point is on one circle. -/
theorem IsAtPoint.unique {p : ℝ × ℝ} {C C' : E.toUnorientedDiagram.Circle B}
    (h : IsAtPoint σ m p C) (h' : IsAtPoint σ m p C') : C = C' := by
  rcases h with ⟨e, he, rfl⟩ | ⟨c, k, hk, he, rfl⟩ <;>
    rcases h' with ⟨e', he', rfl⟩ | ⟨c', k', hk', he', rfl⟩
  · rw [D.tail_injective (he.trans he'.symm)]
  · exact absurd (he'.trans he.symm) (D.inner_ne_end c' hk' e).1
  · exact absurd (he.trans he'.symm) (D.inner_ne_end c hk e').1
  · obtain ⟨rfl, rfl⟩ := D.inner_inj hk (he.trans he'.symm)
    rfl

open scoped Classical in
/-- The circle through a point of a ladder is that of the nearest corner. -/
theorem isAtPoint_node (c : Fin D.numCrossings) (k : Fin 8) : IsAtPoint σ m (D.node c k)
    (E.circleThrough B (σ c, cornerSlot (D.IsPositive c) (nodeCorner k))) := by
  by_cases hk : 4 ≤ k
  · exact .inr ⟨c, k, hk, rfl, rfl⟩
  · have hk' : Fin.castLE (by omega) (nodeCorner k) = k := by revert k; decide
    refine .inl ⟨cornerEdge D c (nodeCorner k), (tail_cornerEdge c _).trans (by rw [hk']), ?_⟩
    exact (markedCircle_eq_of_samePlace (N.samePlace_cornerEdge c _) B).symm

omit N in
/-- The ends of a thin piece of a ladder are at one corner or at corners that are joined. -/
theorem nodeCorner_target {j : ℕ} (hj : j = 0 ∨ j = 1) {i : Fin 8} (h : ladderLabel 1 1 j i = 1) :
    nodeCorner (ladderTarget i) = nodeCorner (ladderSource i) ∨ nodeCorner (ladderTarget i) =
      if j = 0 then ![3, 2, 1, 0] (nodeCorner (ladderSource i))
      else ![1, 0, 3, 2] (nodeCorner (ladderSource i)) := by
  rcases hj with rfl | rfl <;> revert i <;> decide

/-- A thin piece is on the circle through its ends. -/
theorem isAtPoint_piece (hu : D.IsUncoloured)
    (hB : ∀ c, σ c ∈ B ↔ ((r c : ℕ) = 0 ↔ D.IsPositive c)) {x : D.Piece}
    (hx : D.pieceThickness r x = 1) : IsAtPoint σ m (D.pieceTail x) (pieceCircle σ m B x) ∧
      IsAtPoint σ m (D.pieceHead x) (pieceCircle σ m B x) := by
  classical
  rcases x with e | ⟨c, i⟩
  · have he := D.isPlain_of_present r (e := e) (by rw [hx]; exact one_ne_zero)
    exact ⟨.inl ⟨e, rfl, rfl⟩, .inl ⟨D.succEdge e, D.tail_succEdge e, by rw [N.plain e he]; rfl⟩⟩
  · refine ⟨N.isAtPoint_node c (ladderSource i), ?_⟩
    rw [pieceThickness_inr hu] at hx
    have key : pieceCircle σ m B (.inr (c, i)) = E.circleThrough B
        (σ c, cornerSlot (D.IsPositive c) (nodeCorner (ladderTarget i))) := by
      rcases nodeCorner_target (state_eq_zero_or_one hu) hx with h | h
      · rw [h]; rfl
      · rw [h, ← smoothPartner_corner hB]
        exact (circleThrough_eq_iff B).2 (.rel _ _ (.inr rfl))
    rw [key]
    exact N.isAtPoint_node c (ladderTarget i)

/-! ### Circles are connected -/

omit N in
/-- Two points are linked by thin segments of the resolution. -/
def Linked (r : D.State) : ℝ × ℝ → ℝ × ℝ → Prop :=
  Relation.ReflTransGen fun p q => ∃ e, (D.resolution r).thickness e = 1 ∧
    ((D.resolution r).tail e = p ∧ (D.resolution r).head e = q ∨
      (D.resolution r).tail e = q ∧ (D.resolution r).head e = p)

omit N in
theorem Linked.symm {p q : ℝ × ℝ} (h : Linked r p q) : Linked r q p := by
  have : Std.Symm fun p q => ∃ e, (D.resolution r).thickness e = 1 ∧
      ((D.resolution r).tail e = p ∧ (D.resolution r).head e = q ∨
        (D.resolution r).tail e = q ∧ (D.resolution r).head e = p) :=
    ⟨fun _ _ ⟨e, he, h⟩ => ⟨e, he, h.symm⟩⟩
  exact Std.Symm.symm (r := Relation.ReflTransGen _) _ _ h

omit N in
theorem Linked.trans {p q s : ℝ × ℝ} (h : Linked r p q) (h' : Linked r q s) : Linked r p s :=
  Relation.ReflTransGen.trans h h'

omit N in
/-- The ends of a thin piece are linked. -/
theorem linked_piece {x : D.Piece} (hx : D.pieceThickness r x = 1) :
    Linked r (D.pieceTail x) (D.pieceHead x) := by
  obtain ⟨e, h₁, h₂, h₃⟩ := ResolutionPieces.exists_segment D r x (by rw [hx]; exact one_ne_zero)
  exact .single ⟨e, h₃.trans hx, .inl ⟨h₁, h₂⟩⟩

omit N in
open FoamCat.KhRTwo in
/-- Thin segments at linked points are on one circle. -/
theorem eqvGen_of_linked {p q : ℝ × ℝ} (h : Linked r p q)
    {e f : {e : Fin (D.resolution r).numEdges // (D.resolution r).thickness e = 1}}
    (he : e.1 ∈ (D.resolution r).segmentsThrough p)
    (hf : f.1 ∈ (D.resolution r).segmentsThrough q) : Relation.EqvGen Touches e f := by
  induction h using Relation.ReflTransGen.head_induction_on generalizing e with
  | refl => exact .rel _ _ ⟨_, he, hf⟩
  | head h _ ih =>
    obtain ⟨g, hg, h⟩ := h
    refine .trans _ ⟨g, hg⟩ _ (.rel _ _ ⟨_, he, ?_⟩) (ih ?_) <;>
      rw [PlaneWeb.mem_segmentsThrough] <;> tauto

omit N in
/-- Points of a ladder are linked to the nearest corner, and corners as the ladder joins them. -/
theorem linked_node (hu : D.IsUncoloured) (c : Fin D.numCrossings) :
    (∀ k : Fin 8, Linked r (D.node c k) (D.node c (Fin.castLE (by omega) (nodeCorner k)))) ∧
      ∀ k : Fin 4, Linked r (D.node c (Fin.castLE (by omega) k))
        (D.node c (Fin.castLE (by omega)
          (if (r c : ℕ) = 0 then ![3, 2, 1, 0] k else ![1, 0, 3, 2] k : Fin 4))) := by
  have key : ∀ i : Fin 8, ladderLabel 1 1 (r c) i = 1 →
      Linked r (D.node c (ladderSource i)) (D.node c (ladderTarget i)) := fun i hi =>
    linked_piece (x := .inr (c, i)) (by rw [pieceThickness_inr hu]; exact hi)
  have h₀ : Linked r (D.node c 0) (D.node c 4) := key 0 rfl
  have h₁ : Linked r (D.node c 1) (D.node c 5) := key 1 rfl
  have h₆ : Linked r (D.node c 6) (D.node c 2) := key 6 rfl
  have h₇ : Linked r (D.node c 7) (D.node c 3) := key 7 rfl
  refine ⟨fun k => ?_, fun k => ?_⟩
  · fin_cases k
    exacts [.refl, .refl, .refl, .refl, h₀.symm, h₁.symm, h₆, h₇]
  · rcases state_eq_zero_or_one (r := r) (c := c) hu with h | h
    · have h₂ : Linked r (D.node c 4) (D.node c 7) := key 2 (by rw [h]; rfl)
      have h₃ : Linked r (D.node c 5) (D.node c 6) := key 3 (by rw [h]; rfl)
      have a := (h₀.trans h₂).trans h₇
      have b := (h₁.trans h₃).trans h₆
      simp only [h, if_true]
      fin_cases k
      exacts [a, b, b.symm, a.symm]
    · have h₄ : Linked r (D.node c 5) (D.node c 4) := key 4 (by rw [h]; rfl)
      have h₅ : Linked r (D.node c 7) (D.node c 6) := key 5 (by rw [h]; rfl)
      have a := (h₀.trans h₄.symm).trans h₁.symm
      have b := (h₆.symm.trans h₅.symm).trans h₇
      simp only [h, one_ne_zero, if_false]
      fin_cases k
      exacts [a, a.symm, b, b.symm]

omit N in
/-- The ends of a plain segment are linked. -/
theorem linked_succEdge (hu : D.IsUncoloured) {e : Fin D.numEdges} (he : D.IsPlain e) :
    Linked r (D.tail e) (D.tail (D.succEdge e)) := by
  rw [D.tail_succEdge]
  exact linked_piece (x := .inl e) (by simp [DrawnDiagram.pieceThickness, he, hu e])

/-- Every edge leads to a strand. -/
theorem exists_strand_linked (hu : D.IsUncoloured) {e : Fin D.numEdges}
    {z : Fin E.numCrossings × Fin 4} (h : m e = .inl z) :
    ∃ x, Linked r (D.tail e) (D.tail (D.strand x)) ∧ m (D.strand x) = m e := by
  obtain ⟨n, hn⟩ := N.arc e z h
  clear h
  induction n generalizing e with
  | zero =>
    obtain ⟨x, rfl⟩ := D.not_isPlain_iff.1 hn
    exact ⟨x, .refl, rfl⟩
  | succ n ih =>
    by_cases he : D.IsPlain e
    · obtain ⟨x, hx, hm⟩ := ih hn
      exact ⟨x, (linked_succEdge hu he).trans hx, hm.trans (N.plain e he)⟩
    · obtain ⟨x, rfl⟩ := D.not_isPlain_iff.1 he
      exact ⟨x, .refl, rfl⟩

/-- A strand is determined by the edge on which it starts. -/
theorem strand_eq_of_name {x y : Fin D.numCrossings × Bool} (h : m (D.strand x) = m (D.strand y)) :
    x = y := by
  classical
  obtain ⟨c, l⟩ := x
  obtain ⟨d, k⟩ := y
  obtain ⟨z, hz, he⟩ := N.enter c l
  obtain ⟨w, hw, he'⟩ := N.enter d k
  obtain rfl := Sum.inl_injective (hz.symm.trans (h.trans hw))
  obtain ⟨hc, hs⟩ := Prod.ext_iff.1 (he.symm.trans he')
  obtain rfl := σ.injective hc
  refine Prod.ext rfl ?_
  revert hs
  by_cases hp : D.IsPositive c <;> simp only [cornerSlot, hp, if_true, if_false] <;>
    cases l <;> cases k <;> decide

/-- **Segments of one name are linked.** -/
theorem linked_of_eq (hu : D.IsUncoloured) {e f : Fin D.numEdges} (h : m e = m f) :
    Linked r (D.tail e) (D.tail f) := by
  rcases he : m e with z | k
  · obtain ⟨x, hx, hm⟩ := N.exists_strand_linked (r := r) hu he
    obtain ⟨y, hy, hm'⟩ := N.exists_strand_linked (r := r) hu (h ▸ he)
    obtain rfl := N.strand_eq_of_name (hm.trans (h.trans hm'.symm))
    exact hx.trans hy.symm
  · obtain ⟨n, rfl⟩ := N.joined e f k he (h ▸ he)
    clear h
    induction n generalizing e with
    | zero => exact .refl
    | succ n ih =>
      have hp : D.IsPlain e := by
        by_contra hp
        obtain ⟨x, rfl⟩ := D.not_isPlain_iff.1 hp
        obtain ⟨z, hz, -⟩ := N.enter x.1 x.2
        exact absurd (he.symm.trans hz) Sum.inr_ne_inl
      exact (linked_succEdge hu hp).trans (ih ((N.plain e hp).trans he))

open scoped Classical in
/-- Segments on one circle of a state are linked. -/
theorem linked_of_markedCircle_eq (hu : D.IsUncoloured)
    (hB : ∀ c, σ c ∈ B ↔ ((r c : ℕ) = 0 ↔ D.IsPositive c)) {e f : Fin D.numEdges}
    (h : markedCircle (m e) B = markedCircle (m f) B) : Linked r (D.tail e) (D.tail f) := by
  have hcorner : ∀ x : Fin E.numCrossings × Fin 4, ∃ c k,
      x = (σ c, cornerSlot (D.IsPositive c) k) := by
    rintro ⟨c', s⟩
    obtain ⟨c, rfl⟩ := σ.surjective c'
    refine ⟨c, if D.IsPositive c then s else s + 1, Prod.ext rfl ?_⟩
    by_cases hp : D.IsPositive c <;> simp [cornerSlot, hp]
  rcases he : m e with z | k
  · rcases hf : m f with w | k
    · rw [he, hf] at h
      suffices key : ∀ {x y},
          Relation.EqvGen (fun a b => E.edge a = b ∨ E.smoothPartner B a = b) x y →
            ∀ {e f}, E.SamePlace (m e) (.inl x) → E.SamePlace (m f) (.inl y) →
              Linked r (D.tail e) (D.tail f) from
        key ((circleThrough_eq_iff B).1 h) (.inl he) (.inl hf)
      intro x y hxy
      induction hxy with
      | rel x y h =>
        intro e f he hf
        rcases h with rfl | rfl
        · exact N.linked_of_eq hu
            (N.eq_of_samePlace (he.trans (hf.trans (.inr ⟨x, rfl, rfl⟩)).symm))
        · obtain ⟨c, k, rfl⟩ := hcorner x
          rw [smoothPartner_corner hB] at hf
          have h₁ := N.linked_of_eq (r := r) hu
            (N.eq_of_samePlace (he.trans (N.samePlace_cornerEdge c k).symm))
          have h₂ := N.linked_of_eq (r := r) hu
            (N.eq_of_samePlace ((N.samePlace_cornerEdge c _).trans hf.symm))
          rw [tail_cornerEdge] at h₁ h₂
          exact h₁.trans (((linked_node hu c).2 k).trans h₂)
      | refl x => exact fun he hf => N.linked_of_eq hu (N.eq_of_samePlace (he.trans hf.symm))
      | symm x y _ ih => exact fun he hf => (ih hf he).symm
      | trans x y z _ _ ih ih' =>
        intro e f he hf
        obtain ⟨c, k, rfl⟩ := hcorner y
        exact (ih he (N.samePlace_cornerEdge c k)).trans (ih' (N.samePlace_cornerEdge c k) hf)
    · rw [he, hf] at h
      exact absurd ((markedCircle_eq_inr_iff B).1 h) Sum.inl_ne_inr
  · rw [he] at h
    exact N.linked_of_eq hu (he.trans ((markedCircle_eq_inr_iff B).1 h.symm).symm)

omit N in
/-- A thin segment of the resolution starts where a segment of the diagram does. -/
theorem exists_thin (hu : D.IsUncoloured) (e : Fin D.numEdges) :
    ∃ i, (D.resolution r).thickness i = 1 ∧ (D.resolution r).tail i = D.tail e := by
  have key : ∀ x, D.pieceThickness r x = 1 → D.pieceTail x = D.tail e →
      ∃ i, (D.resolution r).thickness i = 1 ∧ (D.resolution r).tail i = D.tail e := fun x hx h => by
    obtain ⟨i, h₁, -, h₃⟩ := ResolutionPieces.exists_segment D r x (by rw [hx]; exact one_ne_zero)
    exact ⟨i, h₃.trans hx, h₁.trans h⟩
  by_cases he : D.IsPlain e
  · exact key (.inl e) (by simp [DrawnDiagram.pieceThickness, he, hu e]) rfl
  · obtain ⟨⟨c, l⟩, rfl⟩ := D.not_isPlain_iff.1 he
    cases l
    · exact key (.inr (c, 1)) (by rw [pieceThickness_inr hu]; rfl) rfl
    · exact key (.inr (c, 0)) (by rw [pieceThickness_inr hu]; rfl) rfl

open FoamCat.KhRTwo in
/-- **The circles of a resolution are those of the state** that smoothes the crossings in the same
way. -/
theorem isCircleMap (hu : D.IsUncoloured)
    (hB : ∀ c, σ c ∈ B ↔ ((r c : ℕ) = 0 ↔ D.IsPositive c)) :
    IsCircleMap (Γ := D.resolution r) fun e => pieceCircle σ m B (D.pieceAt r e.1) := by
  classical
  have hat : ∀ (e : {e : Fin (D.resolution r).numEdges // (D.resolution r).thickness e = 1})
      {p : ℝ × ℝ}, e.1 ∈ (D.resolution r).segmentsThrough p →
        IsAtPoint σ m p (pieceCircle σ m B (D.pieceAt r e.1)) := fun e p hp => by
    obtain ⟨h₁, h₂⟩ := N.isAtPoint_piece hu hB (x := D.pieceAt r e.1) e.2
    rcases PlaneWeb.mem_segmentsThrough.1 hp with rfl | rfl
    exacts [h₁, h₂]
  refine ⟨fun C => ?_, fun e f => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨e, he⟩ : ∃ e, markedCircle (m e) B = C := by
      obtain ⟨q, rfl⟩ := markedCircle_surjective B C
      rcases q with ⟨c', s⟩ | k
      · obtain ⟨c, rfl⟩ := σ.surjective c'
        refine ⟨cornerEdge D c (if D.IsPositive c then s else s + 1),
          (markedCircle_eq_of_samePlace (N.samePlace_cornerEdge c _) B).trans ?_⟩
        by_cases hp : D.IsPositive c <;> simp [cornerSlot, hp]
      · obtain ⟨e, he⟩ := N.free k
        exact ⟨e, by rw [he]⟩
    obtain ⟨i, hi, hie⟩ := exists_thin (r := r) hu e
    exact ⟨⟨i, hi⟩, (hat ⟨i, hi⟩ (PlaneWeb.mem_segmentsThrough.2 (.inl hie))).unique
      (.inl ⟨e, rfl, he.symm⟩)⟩
  · have key : ∀ e : {e : Fin (D.resolution r).numEdges // (D.resolution r).thickness e = 1},
        ∃ e₀, Linked r ((D.resolution r).tail e.1) (D.tail e₀) ∧
          pieceCircle σ m B (D.pieceAt r e.1) = markedCircle (m e₀) B := fun e => by
      change ∃ e₀, Linked r (D.pieceTail (D.pieceAt r e.1)) (D.tail e₀) ∧ _
      rcases D.pieceAt r e.1 with e₀ | ⟨c, j⟩
      · exact ⟨e₀, .refl, rfl⟩
      · refine ⟨cornerEdge D c (nodeCorner (ladderSource j)), ?_,
          (markedCircle_eq_of_samePlace (N.samePlace_cornerEdge c _) B).symm⟩
        rw [tail_cornerEdge]
        exact (linked_node hu c).1 _
    obtain ⟨e₀, he, he'⟩ := key e
    obtain ⟨f₀, hf, hf'⟩ := key f
    exact eqvGen_of_linked ((he.trans (N.linked_of_markedCircle_eq hu hB
      (he'.symm.trans (h.trans hf')))).trans hf.symm) (PlaneWeb.mem_segmentsThrough.2 (.inl rfl))
      (PlaneWeb.mem_segmentsThrough.2 (.inl rfl))
  · induction h with
    | rel e f h =>
      obtain ⟨p, he, hf⟩ := h
      exact (hat e he).unique (hat f hf)
    | refl e => rfl
    | symm e f _ ih => exact ih.symm
    | trans e f g _ _ ih ih' => exact ih.trans ih'

end IsNaming

end KhRTwo

end
