/-
A faster check of two integer polygons that do not link.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.RegularEmbedded
import Canon.Lemmas.Knot.PolygonChain.BoolCheck

/-!
# Long polygons checked block by block

Most pairs of edges of a long polygon have shadows with disjoint boxes.  The coordinates are
translated once to natural numbers and the edges are cut into blocks of eight with their boxes.
Each edge looks only at the later edges whose boxes meet its box.  For most of these pairs the
signs of two or four turns say that the shadows are separated or cross, and few pairs are put to
the conditions of a regular projection.

## Main definitions and results

* `Knot.PolygonChain.unlinkedB`.
* `Knot.PolygonChain.of_unlinkedB`.
-/

namespace Knot.PolygonChain

open Diagram.IntPolygon (SegmentsApart cross Corner)

/-- An edge with natural coordinates. -/
abbrev NatEdge : Type := NatPoint × NatPoint

/-- A box in the plane by its lower and upper corners. -/
abbrev ShadowBox : Type := (ℕ × ℕ) × (ℕ × ℕ)

/-- An edge with the box of its shadow. -/
abbrev BoxedEdge : Type := ShadowBox × NatEdge

/-- A continuation applied to a natural number once its value is known. -/
def forcedNat {α : Type} (n : ℕ) (k : ℕ → α) : α :=
  Nat.casesOn n (k 0) fun m => k (Nat.succ m)

/-- The translation of the coordinates. -/
abbrev shadowShift : ℕ := 1152921504606846976

/-- A coordinate translated and cut off at zero. -/
def shifted (x : ℤ) : ℕ := (x + Int.ofNat shadowShift).toNat

/-- The edge of integer coordinates with the translate `e`. -/
def NatEdge.toEdge (e : NatEdge) : Point × Point :=
  (fromNat shadowShift e.1, fromNat shadowShift e.2)

/-- The translates of the vertices, with known values. -/
noncomputable def natVertices (l : List Point) : List NatPoint :=
  List.rec [] (fun p _ r => forcedNat (shifted p.1) fun a => forcedNat (shifted p.2.1) fun b =>
    forcedNat (shifted p.2.2) fun c => (a, b, c) :: r) l

/-- No coordinate was cut off. -/
noncomputable def inShiftRangeB (l : List NatPoint) : Bool :=
  List.rec true (fun p _ r => Bool.rec false (Bool.rec false (Bool.rec false r (Nat.ble 1 p.2.2))
    (Nat.ble 1 p.2.1)) (Nat.ble 1 p.1)) l

/-- The smaller of two numbers. -/
def lowerB (a b : ℕ) : ℕ := bif Nat.ble a b then a else b

/-- The larger of two numbers. -/
def upperB (a b : ℕ) : ℕ := bif Nat.ble a b then b else a

/-- An edge with the box of its shadow. -/
def withShadow (e : NatEdge) : BoxedEdge :=
  forcedNat (lowerB e.1.1 e.2.1) fun a => forcedNat (lowerB e.1.2.1 e.2.2.1) fun b =>
    forcedNat (upperB e.1.1 e.2.1) fun c => forcedNat (upperB e.1.2.1 e.2.2.1) fun d =>
      (((a, b), (c, d)), e)

/-- The least box holding two boxes. -/
def joinShadow (a b : ShadowBox) : ShadowBox :=
  forcedNat (lowerB a.1.1 b.1.1) fun x => forcedNat (lowerB a.1.2 b.1.2) fun y =>
    forcedNat (upperB a.2.1 b.2.1) fun z => forcedNat (upperB a.2.2 b.2.2) fun w => ((x, y), (z, w))

/-- Two boxes are disjoint. -/
noncomputable def shadowsApartB (a b : ShadowBox) : Bool :=
  Bool.rec (Bool.rec (Bool.rec (Nat.blt b.2.2 a.1.2) true (Nat.blt a.2.2 b.1.2)) true
    (Nat.blt b.2.1 a.1.1)) true (Nat.blt a.2.1 b.1.1)

/-- Puts an edge in front of the blocks, into the first one if it is not full. -/
def addEdge (e : BoxedEdge) :
    List (ShadowBox × List BoxedEdge) → List (ShadowBox × List BoxedEdge)
  | [] => [(e.1, [e])]
  | (B, l) :: rest =>
    bif Nat.blt l.length 8 then (joinShadow e.1 B, e :: l) :: rest
    else (e.1, [e]) :: (B, l) :: rest

/-- The edges in blocks with their boxes. -/
noncomputable def shadowBlocks (es : List NatEdge) : List (ShadowBox × List BoxedEdge) :=
  List.rec [] (fun e _ r => addEdge (withShadow e) r) es

/-- The edges of a list whose boxes meet the box `b`, folded for the kernel. -/
noncomputable def meetingEdges (b : ShadowBox) (l : List BoxedEdge) : List BoxedEdge :=
  List.rec [] (fun f _ r => Bool.rec (f :: r) r (shadowsApartB b f.1)) l

/-- The edges of the blocks whose boxes meet the box `b`. -/
noncomputable def nearbyEdges (b : ShadowBox) (Bs : List (ShadowBox × List BoxedEdge)) :
    List BoxedEdge :=
  List.rec [] (fun B _ r => Bool.rec (meetingEdges b B.2 ++ r) r (shadowsApartB b B.1)) Bs

/-- The positive part of the turn from `q - p` to `r - p` in the shadow. -/
def turnPlus (p q r : NatPoint) : ℕ :=
  Nat.add (Nat.add (Nat.mul q.1 r.2.1) (Nat.mul q.2.1 p.1)) (Nat.mul p.2.1 r.1)

/-- The negative part of the turn from `q - p` to `r - p` in the shadow. -/
def turnMinus (p q r : NatPoint) : ℕ :=
  Nat.add (Nat.add (Nat.mul q.1 p.2.1) (Nat.mul p.1 r.2.1)) (Nat.mul q.2.1 r.1)

/-- The case of two edges: a line has the other edge on one side, they cross, or neither. -/
noncomputable def pairCase {α : Type} (e f : NatEdge) (apart crossing other : α) : α :=
  forcedNat (turnPlus e.1 e.2 f.1) fun a => forcedNat (turnMinus e.1 e.2 f.1) fun a' =>
  forcedNat (turnPlus e.1 e.2 f.2) fun b => forcedNat (turnMinus e.1 e.2 f.2) fun b' =>
    Bool.rec
      (forcedNat (turnPlus f.1 f.2 e.1) fun c => forcedNat (turnMinus f.1 f.2 e.1) fun c' =>
      forcedNat (turnPlus f.1 f.2 e.2) fun d => forcedNat (turnMinus f.1 f.2 e.2) fun d' =>
        Bool.rec
          (Bool.rec other
            (Bool.rec other crossing
              (orCase (andCase (Nat.blt c' c) (Nat.blt d d'))
                (andCase (Nat.blt c c') (Nat.blt d' d))))
            (orCase (andCase (Nat.blt a' a) (Nat.blt b b'))
              (andCase (Nat.blt a a') (Nat.blt b' b))))
          apart
          (orCase (andCase (Nat.blt c' c) (Nat.blt d' d)) (andCase (Nat.blt c c') (Nat.blt d d'))))
      apart (orCase (andCase (Nat.blt a' a) (Nat.blt b' b)) (andCase (Nat.blt a a') (Nat.blt b b')))

/-- The edge `f` starts at the end of `e` and turns. -/
def turnsB (e f : NatEdge) : Bool :=
  andCase (sameCoords e.2.1 e.2.2.1 e.2.2.2 f.1.1 f.1.2.1 f.1.2.2)
    (!Nat.beq (turnPlus e.1 e.2 f.2) (turnMinus e.1 e.2 f.2))

/-- The edges of `fs` that cross `e`, if each of the others meets it as it should. -/
noncomputable def crossingEdges (e : NatEdge) (fs : List BoxedEdge) : Option (List NatEdge) :=
  List.rec (some []) (fun f _ r => pairCase e f.2 r (r.map (f.2 :: ·))
    (Bool.rec none r (orCase (turnsB e f.2) (orCase (turnsB f.2 e)
      (decide (Meets e.toEdge f.2.toEdge)))))) fs

/-- The edges `cs` cross `e` at other heights and at different places. -/
def crossingsRegularB (e : Point × Point) (cs : List (Point × Point)) : Bool :=
  cs.all (fun f => decide (heightGap e f ≠ 0)) && decide (cs.Pairwise (CrossesApart e))

/-- The signs with which `e` passes over the edges of `gs`, if `e` and the edges `fs` and `gs`
form a regular part. -/
noncomputable def edgeValue (e : NatEdge) (fs gs : List BoxedEdge) : Option ℤ :=
  Option.rec none (fun cf => Option.rec none (fun cg =>
    bif andCase (!andCase (Nat.beq e.1.1 e.2.1) (Nat.beq e.1.2.1 e.2.2.1))
      (crossingsRegularB e.toEdge ((cf ++ cg).map NatEdge.toEdge))
    then some ((cg.map fun g => overSign e.toEdge g.toEdge).sum) else none)
    (crossingEdges e gs)) (crossingEdges e fs)

/-- The sum of the values of `p` over the edges of the blocks, each with the later edges and the
edges of the other blocks near it. -/
noncomputable def laterSum (p : NatEdge → List BoxedEdge → List BoxedEdge → Option ℤ)
    (bs os : List (ShadowBox × List BoxedEdge)) : Option ℤ :=
  List.rec (some 0) (fun A rest r =>
    let cs := nearbyEdges A.1 rest
    let ds := nearbyEdges A.1 os
    List.rec r (fun x xs r' => Option.rec none (fun v => Option.map (v + ·) r')
      (p x.2 (meetingEdges x.1 (xs ++ cs)) (meetingEdges x.1 ds))) A.2) bs

/-- Two polygons form a regular link and do not link. -/
noncomputable def unlinkedB (A B : List Point) : Bool :=
  let P := natVertices A
  let Q := natVertices B
  let bs := shadowBlocks (natEdges [Q])
  Nat.ble 3 A.length && Nat.ble 3 B.length && inShiftRangeB P && inShiftRangeB Q &&
    (laterSum edgeValue bs []).isSome &&
      decide (laterSum edgeValue (shadowBlocks (natEdges [P])) bs = some 0)

theorem forcedNat_eq {α : Type} (n : ℕ) (k : ℕ → α) : forcedNat n k = k n := by
  cases n <;> rfl

theorem lowerB_eq_min (a b : ℕ) : lowerB a b = min a b := by
  simp only [lowerB, Bool.cond_eq_ite, Nat.ble_eq]
  split_ifs <;> omega

theorem upperB_eq_max (a b : ℕ) : upperB a b = max a b := by
  simp only [upperB, Bool.cond_eq_ite, Nat.ble_eq]
  split_ifs <;> omega

theorem withShadow_eq (e : NatEdge) : withShadow e =
    (((min e.1.1 e.2.1, min e.1.2.1 e.2.2.1), (max e.1.1 e.2.1, max e.1.2.1 e.2.2.1)), e) := by
  simp [withShadow, forcedNat_eq, lowerB_eq_min, upperB_eq_max]

theorem joinShadow_eq (a b : ShadowBox) : joinShadow a b =
    ((min a.1.1 b.1.1, min a.1.2 b.1.2), (max a.2.1 b.2.1, max a.2.2 b.2.2)) := by
  simp [joinShadow, forcedNat_eq, lowerB_eq_min, upperB_eq_max]

theorem shadowsApartB_iff (a b : ShadowBox) : shadowsApartB a b = true ↔
    a.2.1 < b.1.1 ∨ b.2.1 < a.1.1 ∨ a.2.2 < b.1.2 ∨ b.2.2 < a.1.2 := by
  simp only [shadowsApartB, ← Nat.blt_eq]
  cases Nat.blt a.2.1 b.1.1 <;> cases Nat.blt b.2.1 a.1.1 <;> cases Nat.blt a.2.2 b.1.2 <;> simp

/-- The box `a` lies in the box `b`. -/
def InShadow (a b : ShadowBox) : Prop :=
  (b.1.1 ≤ a.1.1 ∧ b.1.2 ≤ a.1.2) ∧ a.2.1 ≤ b.2.1 ∧ a.2.2 ≤ b.2.2

/-- What is apart from a box is apart from the boxes in it. -/
theorem InShadow.apart {a b c : ShadowBox} (h : InShadow a b) :
    (shadowsApartB b c = true → shadowsApartB a c = true) ∧
      (shadowsApartB c b = true → shadowsApartB c a = true) := by
  obtain ⟨⟨_, _⟩, _, _⟩ := h
  simp only [shadowsApartB_iff]
  omega

theorem shadowBlocks_cons (e : NatEdge) (es : List NatEdge) :
    shadowBlocks (e :: es) = addEdge (withShadow e) (shadowBlocks es) := rfl

/-- Each block lies in its box. -/
theorem inShadow_of_mem_shadowBlocks : ∀ {es : List NatEdge}, ∀ B ∈ shadowBlocks es,
    ∀ x ∈ B.2, InShadow x.1 B.1
  | [], B, h => by simp [shadowBlocks] at h
  | e :: es, B, h => by
    have ih := @inShadow_of_mem_shadowBlocks es
    have self : InShadow (withShadow e).1 (withShadow e).1 := ⟨⟨le_rfl, le_rfl⟩, le_rfl, le_rfl⟩
    rw [shadowBlocks_cons] at h
    rcases hb : shadowBlocks es with _ | ⟨⟨C, l⟩, rest⟩ <;> rw [hb] at h ih
    · obtain rfl := List.mem_singleton.1 h
      exact fun f hf => (List.mem_singleton.1 hf).symm ▸ self
    simp only [addEdge] at h
    cases hl : Nat.blt l.length 8 <;> simp only [hl, cond_true, cond_false, List.mem_cons] at h
    · rcases h with rfl | h
      · exact fun f hf => (List.mem_singleton.1 hf).symm ▸ self
      · exact ih B (List.mem_cons.2 h)
    · rcases h with rfl | h
      · intro f hf
        have : InShadow f.1 (withShadow e).1 ∨ InShadow f.1 C := by
          rcases List.mem_cons.1 hf with rfl | hf
          · exact Or.inl self
          · exact Or.inr (ih _ List.mem_cons_self f hf)
        simp only [InShadow, joinShadow_eq] at this ⊢
        omega
      · exact ih B (List.mem_cons_of_mem _ h)

/-- The blocks hold the edges in their order, with their boxes. -/
theorem flatMap_shadowBlocks : ∀ es : List NatEdge,
    (shadowBlocks es).flatMap Prod.snd = es.map withShadow
  | [] => rfl
  | e :: es => by
    rw [shadowBlocks_cons, List.map_cons, ← flatMap_shadowBlocks es]
    rcases shadowBlocks es with _ | ⟨⟨C, l⟩, rest⟩
    · rfl
    cases hl : Nat.blt l.length 8 <;> simp [addEdge, hl]

theorem meetingEdges_eq (b : ShadowBox) :
    ∀ l : List BoxedEdge, meetingEdges b l = l.filter fun f => !shadowsApartB b f.1
  | [] => rfl
  | f :: l => by
    have h : meetingEdges b (f :: l) =
        Bool.rec (f :: meetingEdges b l) (meetingEdges b l) (shadowsApartB b f.1) := rfl
    rw [h, meetingEdges_eq b l]
    cases hb : shadowsApartB b f.1 <;> simp [hb]

/-- A box finds the edges whose boxes meet it. -/
theorem nearbyEdges_eq_filter (b : ShadowBox) :
    ∀ {Bs : List (ShadowBox × List BoxedEdge)},
      (∀ B ∈ Bs, ∀ f ∈ B.2, InShadow f.1 B.1) → nearbyEdges b Bs =
        (Bs.flatMap Prod.snd).filter fun f => !shadowsApartB b f.1
  | [], _ => rfl
  | (B, l) :: rest, h => by
    have h' : nearbyEdges b ((B, l) :: rest) =
        Bool.rec (meetingEdges b l ++ nearbyEdges b rest) (nearbyEdges b rest)
          (shadowsApartB b B) :=
      rfl
    rw [h', meetingEdges_eq, List.flatMap_cons, List.filter_append,
      nearbyEdges_eq_filter b fun C hC => h C (List.mem_cons_of_mem _ hC)]
    cases hb : shadowsApartB b B
    · rfl
    · have : l.filter (fun f => !shadowsApartB b f.1) = [] := by
        rw [List.filter_eq_nil_iff]
        intro f hf
        simp [(h _ List.mem_cons_self f hf).apart.2 hb]
      simp [this]


/-- The value of `laterSum` on the edges without blocks. -/
noncomputable def laterTotal (p : NatEdge → List BoxedEdge → List BoxedEdge → Option ℤ) :
    List BoxedEdge → List BoxedEdge → Option ℤ
  | [], _ => some 0
  | x :: xs, os => Option.rec none (fun v => Option.map (v + ·) (laterTotal p xs os))
      (p x.2 (xs.filter fun f => !shadowsApartB x.1 f.1)
        (os.filter fun f => !shadowsApartB x.1 f.1))

/-- The blocks give each edge the later edges and the other edges near it. -/
theorem laterSum_eq (p : NatEdge → List BoxedEdge → List BoxedEdge → Option ℤ)
    {os : List (ShadowBox × List BoxedEdge)} (ho : ∀ B ∈ os, ∀ f ∈ B.2, InShadow f.1 B.1) :
    ∀ {bs : List (ShadowBox × List BoxedEdge)}, (∀ B ∈ bs, ∀ f ∈ B.2, InShadow f.1 B.1) →
      laterSum p bs os = laterTotal p (bs.flatMap Prod.snd) (os.flatMap Prod.snd)
  | [], _ => rfl
  | (A, l) :: rest, h => by
    have hr : ∀ B ∈ rest, ∀ f ∈ B.2, InShadow f.1 B.1 := fun B hB =>
      h B (List.mem_cons_of_mem _ hB)
    suffices H : ∀ k : List BoxedEdge, (∀ f ∈ k, InShadow f.1 A) →
        List.rec (laterSum p rest os) (fun x xs r => Option.rec none (fun v => Option.map (v + ·) r)
          (p x.2 (meetingEdges x.1 (xs ++ nearbyEdges A rest))
            (meetingEdges x.1 (nearbyEdges A os)))) k =
          laterTotal p (k ++ rest.flatMap Prod.snd) (os.flatMap Prod.snd) from
      H l (h _ List.mem_cons_self)
    intro k hk
    induction k with
    | nil => exact laterSum_eq p ho hr
    | cons x k ih =>
      obtain ⟨hx, hk⟩ := List.forall_mem_cons.1 hk
      have key : ∀ fs : List BoxedEdge,
          (fs.filter fun f => !shadowsApartB A f.1).filter (fun f => !shadowsApartB x.1 f.1) =
            fs.filter fun f => !shadowsApartB x.1 f.1 := fun fs => by
        rw [List.filter_filter]
        refine List.filter_congr fun f _ => ?_
        cases hf : shadowsApartB A f.1
        · simp
        · simp [hx.apart.1 hf]
      simp only [List.cons_append, laterTotal, ← ih hk, meetingEdges_eq, List.filter_append,
        nearbyEdges_eq_filter A hr, nearbyEdges_eq_filter A ho, key]

/-- The difference of the two parts of a turn. -/
theorem turn_sub_turn (p q r : NatPoint) : (turnPlus p q r : ℤ) - turnMinus p q r =
    cross (fromNat shadowShift p) (fromNat shadowShift q) (fromNat shadowShift p)
      (fromNat shadowShift r) := by
  simp only [turnPlus, turnMinus, Nat.add_eq, Nat.mul_eq, cross, fromNat]
  push_cast
  ring

/-- The comparisons of the two parts of a turn give its sign. -/
theorem turn_sign (p q r : NatPoint) :
    (Nat.blt (turnMinus p q r) (turnPlus p q r) = true ↔ 0 < cross (fromNat shadowShift p)
      (fromNat shadowShift q) (fromNat shadowShift p) (fromNat shadowShift r)) ∧
    (Nat.blt (turnPlus p q r) (turnMinus p q r) = true ↔ cross (fromNat shadowShift p)
      (fromNat shadowShift q) (fromNat shadowShift p) (fromNat shadowShift r) < 0) := by
  rw [← turn_sub_turn, Nat.blt_eq, Nat.blt_eq]
  omega

/-- The line of the shadow of one edge has the other on one side. -/
def LineApart (e f : Point × Point) : Prop :=
  (0 < cross e.1 e.2 e.1 f.1 ∧ 0 < cross e.1 e.2 e.1 f.2) ∨
    (cross e.1 e.2 e.1 f.1 < 0 ∧ cross e.1 e.2 e.1 f.2 < 0)

instance (e f : Point × Point) : Decidable (LineApart e f) :=
  inferInstanceAs (Decidable (_ ∨ _))

theorem LineApart.not_crosses {e f : Point × Point} (h : LineApart e f ∨ LineApart f e) :
    ¬Crosses e f := by
  rintro ⟨h1, h2⟩
  rcases h with (⟨u, v⟩ | ⟨u, v⟩) | (⟨u, v⟩ | ⟨u, v⟩)
  exacts [(mul_pos u v).not_gt h1, (mul_pos_of_neg_of_neg u v).not_gt h1, (mul_pos u v).not_gt h2,
    (mul_pos_of_neg_of_neg u v).not_gt h2]

/-- The signs of two turns about the same line, read from the comparisons of their parts. -/
theorem turn_signs (p q r t : NatPoint) :
    (orCase (andCase (Nat.blt (turnMinus p q r) (turnPlus p q r))
        (Nat.blt (turnMinus p q t) (turnPlus p q t)))
      (andCase (Nat.blt (turnPlus p q r) (turnMinus p q r))
        (Nat.blt (turnPlus p q t) (turnMinus p q t))) = true ↔
      LineApart (NatEdge.toEdge (p, q)) (NatEdge.toEdge (r, t))) ∧
    (orCase (andCase (Nat.blt (turnMinus p q r) (turnPlus p q r))
        (Nat.blt (turnPlus p q t) (turnMinus p q t)))
      (andCase (Nat.blt (turnPlus p q r) (turnMinus p q r))
        (Nat.blt (turnMinus p q t) (turnPlus p q t))) = true ↔
      cross (fromNat shadowShift p) (fromNat shadowShift q) (fromNat shadowShift p)
        (fromNat shadowShift r) * cross (fromNat shadowShift p) (fromNat shadowShift q)
          (fromNat shadowShift p) (fromNat shadowShift t) < 0) := by
  constructor <;>
    simp only [orCase_eq, andCase_eq, Bool.or_eq_true, Bool.and_eq_true, turn_sign, mul_neg_iff,
      LineApart, NatEdge.toEdge]

/-- The cases of two edges. -/
theorem pairCase_eq {α : Type} (e f : NatEdge) (a c o : α) : pairCase e f a c o =
    if LineApart e.toEdge f.toEdge ∨ LineApart f.toEdge e.toEdge then a
    else if Crosses e.toEdge f.toEdge then c else o := by
  have cases4 : ∀ {P P' Q Q' : Prop} [Decidable (P ∨ P')] [Decidable (Q ∧ Q')] {s s' t t' : Bool},
      (s = true ↔ P) → (s' = true ↔ P') → (t = true ↔ Q) → (t' = true ↔ Q') →
      (Bool.rec (Bool.rec (Bool.rec o (Bool.rec o c t') t) a s') a s : α) =
        if P ∨ P' then a else if Q ∧ Q' then c else o := by
    intro P P' Q Q' _ _ s s' t t' hs hs' ht ht'
    cases s <;> cases s' <;> cases t <;> cases t' <;> simp_all
  obtain ⟨e₁, e₂⟩ := e
  obtain ⟨f₁, f₂⟩ := f
  simp only [pairCase, forcedNat_eq]
  exact cases4 (turn_signs e₁ e₂ f₁ f₂).1 (turn_signs f₁ f₂ e₁ e₂).1 (turn_signs e₁ e₂ f₁ f₂).2
    (turn_signs f₁ f₂ e₁ e₂).2

/-- A turn at the common end makes `f` follow `e`. -/
theorem follows_of_turnsB {e f : NatEdge} (h : turnsB e f = true) :
    Follows e.toEdge f.toEdge := by
  simp only [turnsB, andCase_eq, sameCoords, Bool.and_eq_true, Bool.not_eq_true',
    ← Bool.not_eq_true, Nat.beq_eq] at h
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h
  have he : e.2 = f.1 := Prod.ext h1 (Prod.ext h2 h3)
  refine ⟨congrArg (fromNat shadowShift) he, Or.inl ?_⟩
  have h5 := turn_sub_turn e.1 e.2 f.2
  simp only [cross, NatEdge.toEdge, Fin.isValue] at h5 ⊢
  simp
  intro h6
  apply h4
  exact_mod_cast sub_eq_zero.1 (h5.trans (by linear_combination h6))

/-- Edges with disjoint boxes have separated shadows and do not cross. -/
theorem segmentsApart_of_shadowsApartB {e f : NatEdge}
    (h : shadowsApartB (withShadow e).1 (withShadow f).1 = true) :
    SegmentsApart e.toEdge.1 e.toEdge.2 f.toEdge.1 f.toEdge.2 ∧
      ¬Crosses e.toEdge f.toEdge := by
  have ha : SegmentsApart e.toEdge.1 e.toEdge.2 f.toEdge.1 f.toEdge.2 := by
    have hlt : ∀ {a b c d : ℕ} {K : ℤ}, max a b < min c d →
        max ((a : ℤ) - K) (b - K) < min ((c : ℤ) - K) (d - K) := fun h => by
      rw [max_sub_sub_right, min_sub_sub_right, sub_lt_sub_iff_right]
      exact_mod_cast h
    simp only [shadowsApartB_iff, withShadow_eq] at h
    rcases h with h | h | h | h
    exacts [Or.inl (hlt h), Or.inr (Or.inl (hlt h)), Or.inr (Or.inr (Or.inl (hlt h))),
      Or.inr (Or.inr (Or.inr (Or.inl (hlt h))))]
  exact ⟨ha, fun hc => ha.not_eq (Set.Ioo_subset_Ico_self hc.crossingParam_mem)
    (Set.Ioo_subset_Ico_self hc.symm.crossingParam_mem) hc.shadow_eq.1 hc.shadow_eq.2⟩

/-- The list of crossings of an edge that passes. -/
theorem of_crossingEdges {e : NatEdge} : ∀ {fs : List BoxedEdge} {cs : List NatEdge},
    crossingEdges e fs = some cs → (∀ f ∈ fs, Meets e.toEdge f.2.toEdge) ∧
      cs = (fs.map Prod.snd).filter fun f => decide (Crosses e.toEdge f.toEdge)
  | [], cs, h => by
    obtain rfl : [] = cs := Option.some.inj h
    simp
  | f :: fs, cs, h => by
    have h' : crossingEdges e (f :: fs) = pairCase e f.2 (crossingEdges e fs)
        ((crossingEdges e fs).map (f.2 :: ·)) (Bool.rec none (crossingEdges e fs)
          (orCase (turnsB e f.2) (orCase (turnsB f.2 e)
            (decide (Meets e.toEdge f.2.toEdge))))) := rfl
    rw [h', pairCase_eq] at h
    split_ifs at h with ha hc
    · obtain ⟨h1, rfl⟩ := of_crossingEdges h
      refine ⟨List.forall_mem_cons.2 ⟨Or.inl ?_, h1⟩, by simp [LineApart.not_crosses ha]⟩
      unfold LineApart at ha
      unfold SegmentsApart
      tauto
    · obtain ⟨ds, hd, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨h1, rfl⟩ := of_crossingEdges hd
      exact ⟨List.forall_mem_cons.2 ⟨Or.inr (Or.inr (Or.inr hc)), h1⟩, by simp [hc]⟩
    · rcases hb : orCase (turnsB e f.2) (orCase (turnsB f.2 e)
        (decide (Meets e.toEdge f.2.toEdge))) with _ | _ <;> rw [hb] at h
      · cases h
      obtain ⟨h1, rfl⟩ := of_crossingEdges h
      refine ⟨List.forall_mem_cons.2 ⟨?_, h1⟩, by simp [hc]⟩
      simp only [orCase_eq, Bool.or_eq_true, decide_eq_true_iff] at hb
      rcases hb with hb | hb | hb
      exacts [Or.inr (Or.inl (follows_of_turnsB hb)),
        Or.inr (Or.inr (Or.inl (follows_of_turnsB hb))), hb]

/-- The edges of a list of boxed edges. -/
abbrev boxedToEdges (es : List BoxedEdge) : List (Point × Point) :=
  es.map fun x => x.2.toEdge

/-- What a passed edge says. -/
theorem of_edgeValue {e : NatEdge} {fs gs : List BoxedEdge} {v : ℤ}
    (h : edgeValue e fs gs = some v) :
    (e.toEdge.1.1 ≠ e.toEdge.2.1 ∨ e.toEdge.1.2.1 ≠ e.toEdge.2.2.1) ∧
      (∀ f ∈ boxedToEdges (fs ++ gs),
        Meets e.toEdge f ∧ (Crosses e.toEdge f → heightGap e.toEdge f ≠ 0)) ∧
      ((boxedToEdges (fs ++ gs)).filter fun f => decide (Crosses e.toEdge f)).Pairwise
        (CrossesApart e.toEdge) ∧
      v = ((boxedToEdges gs).map fun g => overSign e.toEdge g).sum := by
  unfold edgeValue at h
  rcases hf : crossingEdges e fs with _ | cf <;> rw [hf] at h
  · cases h
  rcases hg : crossingEdges e gs with _ | cg <;> rw [hg] at h
  · cases h
  obtain ⟨f1, rfl⟩ := of_crossingEdges hf
  obtain ⟨g1, rfl⟩ := of_crossingEdges hg
  simp only [Bool.cond_eq_ite] at h
  split_ifs at h with hb
  obtain ⟨h0, hr⟩ : (!andCase (Nat.beq e.1.1 e.2.1) (Nat.beq e.1.2.1 e.2.2.1)) = true ∧ _ :=
    Bool.and_eq_true_iff.1 (andCase_eq _ _ ▸ hb)
  simp only [crossingsRegularB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_iff] at hr
  have heq : ((fs.map Prod.snd).filter (fun f => decide (Crosses e.toEdge f.toEdge)) ++
      (gs.map Prod.snd).filter fun f => decide (Crosses e.toEdge f.toEdge)).map NatEdge.toEdge =
      (boxedToEdges (fs ++ gs)).filter fun f => decide (Crosses e.toEdge f) := by
    simp [boxedToEdges, List.filter_map, Function.comp_def]
  rw [heq] at hr
  refine ⟨?_, fun f hf' => ⟨?_, fun hc => hr.1 f (List.mem_filter.2 ⟨hf', by simp [hc]⟩)⟩, hr.2,
    ?_⟩
  · simp only [andCase_eq, Bool.not_eq_true', ← Bool.not_eq_true] at h0
    simp only [Bool.and_eq_true, not_and_or, Nat.beq_eq] at h0
    simp only [NatEdge.toEdge, fromNat, ne_eq, sub_left_inj, Nat.cast_inj]
    exact h0
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hf'
    rcases List.mem_append.1 hx with hx | hx
    exacts [f1 x hx, g1 x hx]
  · rw [← Option.some.inj h]
    clear g1 hg hr heq h hb
    induction gs with
    | nil => rfl
    | cons g gs ih =>
      by_cases hc : Crosses e.toEdge g.2.toEdge
      · simp [hc, ih]
      · have : overSign e.toEdge g.2.toEdge = 0 := if_neg fun h => hc h.1
        simp [hc, ih, this]

/-- The edges of a passed total. -/
theorem of_laterTotal : ∀ {es os : List NatEdge} {v : ℤ},
    laterTotal edgeValue (es.map withShadow) (os.map withShadow) = some v →
    RegularTail (os.map NatEdge.toEdge) →
      RegularTail ((es ++ os).map NatEdge.toEdge) ∧ v = ((es.map NatEdge.toEdge).map fun e =>
        ((os.map NatEdge.toEdge).map fun f => overSign e f).sum).sum
  | [], os, v, h, ho => by
    obtain rfl : 0 = v := Option.some.inj h
    simpa using ho
  | e :: es, os, v, h, ho => by
    simp only [List.map_cons, laterTotal] at h
    rcases hv : edgeValue (withShadow e).2
      ((es.map withShadow).filter fun f => !shadowsApartB (withShadow e).1 f.1)
      ((os.map withShadow).filter fun f => !shadowsApartB (withShadow e).1 f.1) with _ | w <;>
      rw [hv] at h
    · cases h
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨hT, rfl⟩ := of_laterTotal ht ho
    obtain ⟨hv0, hm, hd, rfl⟩ := of_edgeValue hv
    have h2 : (withShadow e).2 = e := by rw [withShadow_eq]
    rw [h2] at hv0 hm hd ⊢
    have hnear : ∀ fs : List NatEdge,
        boxedToEdges ((fs.map withShadow).filter fun f => !shadowsApartB (withShadow e).1 f.1) =
          (fs.filter fun f => !shadowsApartB (withShadow e).1 (withShadow f).1).map
            NatEdge.toEdge :=
      fun fs => by simp [List.filter_map, withShadow_eq, Function.comp_def]
    have happ : ∀ a b : List BoxedEdge,
        boxedToEdges (a ++ b) = boxedToEdges a ++ boxedToEdges b := fun a b => List.map_append
    rw [happ, hnear, hnear, ← List.map_append, ← List.filter_append] at hm hd
    rw [hnear]
    refine ⟨⟨hv0, ?_, ?_, hT⟩, ?_⟩
    · intro f hf
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
      cases hb : shadowsApartB (withShadow e).1 (withShadow g).1
      · exact hm _ (List.mem_map.2 ⟨g, List.mem_filter.2 ⟨hg, by simp [hb]⟩, rfl⟩)
      · exact ⟨Or.inl (segmentsApart_of_shadowsApartB hb).1,
          fun hc => absurd hc (segmentsApart_of_shadowsApartB hb).2⟩
    · rw [List.filter_map, List.filter_filter] at hd
      rw [List.filter_map, List.filter_congr fun g _ => ?_]
      · exact hd
      cases hb : shadowsApartB (withShadow e).1 (withShadow g).1
      · simp
      · simp [(segmentsApart_of_shadowsApartB hb).2]
    · simp only [List.map_cons, List.sum_cons]
      congr 1
      clear hd hm hT hv ht h ho
      induction os with
      | nil => rfl
      | cons g os ih =>
        cases hb : shadowsApartB (withShadow e).1 (withShadow g).1
        · simpa [hb] using ih
        · have : overSign e.toEdge g.toEdge = 0 :=
            if_neg fun h => (segmentsApart_of_shadowsApartB hb).2 h.1
          simpa [hb, this] using ih

/-- Vertices in range are recovered from their translates. -/
theorem map_fromNat_natVertices : ∀ {l : List Point}, inShiftRangeB (natVertices l) = true →
    (natVertices l).map (fromNat shadowShift) = l
  | [], _ => rfl
  | p :: l, h => by
    have hn : natVertices (p :: l) =
        (shifted p.1, shifted p.2.1, shifted p.2.2) :: natVertices l := by
      simp only [natVertices, forcedNat_eq]
    rw [hn] at h ⊢
    have hr : ∀ (a b c : ℕ) (t : List NatPoint), inShiftRangeB ((a, b, c) :: t) =
        (Nat.ble 1 a && Nat.ble 1 b && Nat.ble 1 c && inShiftRangeB t) := fun a b c t => by
      simp only [inShiftRangeB]
      cases Nat.ble 1 a <;> cases Nat.ble 1 b <;> cases Nat.ble 1 c <;> simp
    simp only [hr, Bool.and_eq_true, Nat.ble_eq, shifted] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    rw [List.map_cons, map_fromNat_natVertices h4]
    obtain ⟨a, b, c⟩ := p
    simp only [fromNat, shifted, Int.ofNat_eq_natCast] at h1 h2 h3 ⊢
    refine congrArg₂ List.cons (Prod.ext ?_ (Prod.ext ?_ ?_)) rfl <;> simp [shadowShift] at * <;>
      omega

/-- **A passed check makes the projection regular and the linking sum zero.** -/
theorem of_unlinkedB {A B : List Point} (h : unlinkedB A B = true) :
    (∀ l ∈ [A, B], 3 ≤ l.length) ∧ RegularTail (allEdges [A, B]) ∧ crossingSum A B = 0 := by
  simp only [unlinkedB, Bool.and_eq_true, decide_eq_true_iff, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨hA, hB⟩, rA⟩, rB⟩, h1⟩, h2⟩ := h
  obtain ⟨w, h1⟩ := Option.isSome_iff_exists.1 h1
  rw [laterSum_eq _ (by simp) inShadow_of_mem_shadowBlocks, flatMap_shadowBlocks] at h1
  rw [laterSum_eq _ inShadow_of_mem_shadowBlocks inShadow_of_mem_shadowBlocks, flatMap_shadowBlocks,
    flatMap_shadowBlocks] at h2
  have lift : ∀ {l : List Point}, inShiftRangeB (natVertices l) = true →
      (natEdges [natVertices l]).map NatEdge.toEdge = edgesOf l := fun {l} hl => by
    have := allEdges_fromNatState shadowShift [natVertices l]
    rw [fromNatState, List.map_singleton, map_fromNat_natVertices hl] at this
    simp only [allEdges, List.flatMap_cons, List.flatMap_nil, List.append_nil] at this
    exact this.symm
  obtain ⟨hT, -⟩ := of_laterTotal (os := []) h1 trivial
  rw [List.append_nil] at hT
  obtain ⟨hT2, hs⟩ := of_laterTotal h2 hT
  rw [List.map_append, lift rA, lift rB] at hT2
  rw [lift rA, lift rB] at hs
  refine ⟨by simp [hA, hB], ?_, hs.symm⟩
  simpa [allEdges] using hT2

end Knot.PolygonChain
