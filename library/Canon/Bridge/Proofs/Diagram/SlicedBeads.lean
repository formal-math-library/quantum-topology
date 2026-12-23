import Canon.Bridge.Proofs.Diagram.SlicedStrands
import Canon.Other.Proofs.Lemmas.QuantumInvariant.BeadCalculus

/-!
# The beads on the numbered pieces of a bottom tangle word

When every crossing of the word carries a pair of elements, every entrance of a strand has a
bead: a leg at a crossing, the balanced element or its antipode at an extremum run from left to
right. Along each slice the formal word of a numbered piece stays the product of the beads of
its segment, later beads to the left.

## Main definitions

* `Diagram.Sliced.BeadData`: the beads of a calculus in any algebra.
* `Diagram.Sliced.BeadData.lit`: the bead of an entrance.
* `Diagram.Sliced.BeadData.Agree`: the words of the pieces are the products along their segments.

## Main results

* `Diagram.Sliced.strands_id`, `Diagram.Sliced.strands_crossing`, `Diagram.Sliced.strands_cup`,
  `Diagram.Sliced.strands_cap`: one piece read.
-/

noncomputable section

namespace Diagram

namespace Sliced

open Canon Canon.BeadCalculus Canon.SlicedTangle Canon.SlicedTangle.StrandTrace
open scoped TensorProduct

/-- The data of a bead calculus in an algebra: the linear map applied on strands that point up
and the elements at a minimum and at a maximum run from left to right. -/
structure BeadData (k H : Type*) [CommRing k] [Ring H] [Algebra k H] where
  /-- The map applied on strands that point up. -/
  twist : H →ₗ[k] H
  /-- The bead of a minimum run from left to right. -/
  minBead : H
  /-- The bead of a maximum run from left to right. -/
  maxBead : H

namespace BeadData

section Algebra

variable {k H : Type*} [CommRing k] [Ring H] [Algebra k H] (D : BeadData k H)

/-- The bead of a leg on a strand: the map acts on a strand that points up. -/
def leg (upward : Bool) : H →ₗ[k] TensorAlgebra k H :=
  TensorAlgebra.ι k ∘ₗ if upward then D.twist else LinearMap.id

/-- The bead on a minimum. -/
def cup (a : TangleEnd Unit) : TensorAlgebra k H :=
  if a.2 then 1 else TensorAlgebra.ι k D.minBead

/-- The bead on a maximum. -/
def cap (a : TangleEnd Unit) : TensorAlgebra k H :=
  if a.2 then TensorAlgebra.ι k D.maxBead else 1

/-- The bead of an entrance, when the crossing in row `i` at place `p` carries `φ (i, p)`, first
the leg of the lower strand: the map acts on a strand that enters from below. -/
def lit (T : List (List Elementary)) (φ : ℕ × ℕ → H × H) (x : ℕ × Bool × ℕ) :
    TensorAlgebra k H :=
  match pieceAt T x with
  | some (p, Elementary.crossPos, l) => D.leg (!x.2.1)
      (if Elementary.crossPos.over (x.2.1, l) then (φ (x.1, p)).2 else (φ (x.1, p)).1)
  | some (p, Elementary.crossNeg, l) => D.leg (!x.2.1)
      (if Elementary.crossNeg.over (x.2.1, l) then (φ (x.1, p)).2 else (φ (x.1, p)).1)
  | some (_, Elementary.max, 0) => TensorAlgebra.ι k D.maxBead
  | some (_, Elementary.min, 0) => TensorAlgebra.ι k D.minBead
  | _ => 1

/-- The product of the beads along a list of entrances, later ones to the left. -/
def word (T : List (List Elementary)) (φ : ℕ × ℕ → H × H)
    (l : List (ℕ × Bool × ℕ)) : TensorAlgebra k H :=
  (l.reverse.map (D.lit T φ)).prod

/-- The words `f` of the pieces are the products of the beads along their segments. -/
def Agree (T : List (List Elementary)) (φ : ℕ × ℕ → H × H) {n : ℕ}
    (σ : Fin n → Strand) (f : Fin n → TensorAlgebra k H) : Prop :=
  ∀ i, f i = D.word T φ (σ i).seg

end Algebra

/-- The data of the bead calculus of a ribbon Hopf algebra. -/
def ofRibbon {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] {R : H ⊗[k] H} {v : H}
    (hv : IsRibbonElement R v) : BeadData k H :=
  ⟨HopfAlgebra.antipode k, balancedElement hv, HopfAlgebra.antipode k (balancedElement hv)⟩

end BeadData

section Ribbon

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] {R : H ⊗[k] H} {v : H}

/-- The product of the beads along a list of entrances in a ribbon Hopf algebra. -/
abbrev beadWord (hv : IsRibbonElement R v) (T : List (List Elementary)) (φ : ℕ × ℕ → H × H)
    (l : List (ℕ × Bool × ℕ)) : TensorAlgebra k H :=
  (BeadData.ofRibbon hv).word T φ l

end Ribbon

variable {k H : Type*} [CommRing k] [Ring H] [Algebra k H]

variable {T : List (List Elementary)} {m : ℕ} {P : Piece} {n : ℕ} {σ : Fin n → Strand}

/-- The beads of two lists one after the other. -/
theorem BeadData.word_append (D : BeadData k H) (φ : ℕ × ℕ → H × H)
    (l l' : List (ℕ × Bool × ℕ)) :
    D.word T φ (l ++ l') = D.word T φ l' * D.word T φ l := by
  simp [BeadData.word]

/-- The beads of one entrance. -/
theorem BeadData.word_singleton (D : BeadData k H) (φ : ℕ × ℕ → H × H) (x : ℕ × Bool × ℕ) :
    D.word T φ [x] = D.lit T φ x := by
  simp [BeadData.word]

/-- The beads after an extension of one piece. -/
theorem BeadData.Agree.extend {D : BeadData k H} {φ : ℕ × ℕ → H × H}
    {f : Fin n → TensorAlgebra k H} (h : D.Agree T φ σ f) (i : Fin n) (d : Bool)
    (x e : ℕ × Bool × ℕ) :
    D.Agree T φ (Function.update σ i ((σ i).extend d x e))
      (Function.update f i (if d then D.lit T φ x * f i else f i * D.lit T φ x)) := by
  intro j
  by_cases hj : j = i
  · subst hj
    cases d <;> simp [Strand.extend, h j, BeadData.word]
  · simp [Function.update_of_ne hj, h j]

/-- The bead of an end of a piece of the word. -/
theorem BeadData.lit_endOf (D : BeadData k H) (φ : ℕ × ℕ → H × H) (h : P.Mem T) {side : Bool}
    {loc : ℕ} (hl : loc < P.kind.ends side) :
    D.lit T φ (P.endOf side loc) =
      match P.kind, loc with
      | Elementary.crossPos, l => D.leg (!side)
          (if Elementary.crossPos.over (side, l) then (φ P.key).2 else (φ P.key).1)
      | Elementary.crossNeg, l => D.leg (!side)
          (if Elementary.crossNeg.over (side, l) then (φ P.key).2 else (φ P.key).1)
      | Elementary.max, 0 => TensorAlgebra.ι k D.maxBead
      | Elementary.min, 0 => TensorAlgebra.ι k D.minBead
      | _, _ => 1 := by
  simp only [BeadData.lit, h.pieceAt_endOf hl]
  obtain ⟨j, l, e, r⟩ := P
  cases e <;> cases loc <;> rfl

namespace IsBottomTangle

variable (hT : IsBottomTangle T m)

include hT

/-- The strand between a lower point and the opposite upper point of a crossing or a vertical
strand, as a segment in its direction. -/
theorem isSegment_transversal (h : P.Mem T) {a b : ℕ} (ha : a < P.kind.ends false)
    (hab : P.kind.through (false, a) = (true, b)) (hba : P.kind.through (true, b) = (false, a))
    (hb : b < P.kind.ends true) :
    if (pointDir T m (P.lowerPoint a)).2 then
      IsSegment T (pointEnt T m (P.lowerPoint a))
        [if (pointDir T m (P.lowerPoint a)).2 then P.endOf false a else P.endOf true b]
        (pointEnt T m (P.upperPoint b))
    else
      IsSegment T (pointEnt T m (P.upperPoint b))
        [if (pointDir T m (P.lowerPoint a)).2 then P.endOf false a else P.endOf true b]
        (pointEnt T m (P.lowerPoint a)) := by
  cases hd : (pointDir T m (P.lowerPoint a)).2
  · have hu : (pointDir T m (P.pointOf true b)).2 = !true := by
      have := hT.dir_through h ha
      simpa [hab, Piece.pointOf, hd] using this
    have := hT.isSegment_through h hb hu
    simpa [hba, Piece.pointOf] using this
  · have := hT.isSegment_through h ha (by simpa [Piece.pointOf] using hd)
    simpa [hab, Piece.pointOf] using this

end IsBottomTangle

/-- A vertical strand extends a piece by a bead `1`. -/
theorem strands_id (hT : IsBottomTangle T m) (hP : P.Mem T) (hk : P.kind = Elementary.id)
    {E : List (Fin n × Bool)} {bp : List (ℕ × ℕ)} {i : Fin n} {A B : List (Fin n × Bool)}
    (hE : E = A ++ (i, (pointDir T m (P.lowerPoint 0)).2) :: B)
    (hA : A.length = P.leftPoints.length) (hs : Strands T m E (P.below ++ bp) σ) :
    ∃ σ', Strands T m E (P.above ++ bp) σ' ∧
      ∀ {k H : Type*} [CommRing k] [Ring H] [Algebra k H]
        (D : BeadData k H) (φ : ℕ × ℕ → H × H) (f : Fin n → TensorAlgebra k H),
        D.Agree T φ σ f → D.Agree T φ σ' f := by
  subst hE
  simp only [Piece.below, Piece.above, hk, Elementary.ends, List.range_one, List.map_cons,
    List.map_nil, List.cons_append, List.nil_append, List.append_assoc] at hs ⊢
  set d := (pointDir T m (P.lowerPoint 0)).2 with hd
  have hseg := hT.isSegment_transversal hP (a := 0) (b := 0) (by simp [hk, Elementary.ends])
    (by simp [hk, Elementary.through]) (by simp [hk, Elementary.through])
    (by simp [hk, Elementary.ends])
  rw [← hd] at hseg
  refine ⟨_, hs.extend hA hseg, fun {k H} _ _ _ D φ f hf => ?_⟩
  have hone : D.lit T φ (if d then P.endOf false 0 else P.endOf true 0) = 1 := by
    obtain ⟨j, l, e, r⟩ := P
    subst hk
    cases d <;>
      simp [D.lit_endOf φ hP (side := true) (loc := 0) Nat.one_pos,
        D.lit_endOf φ hP (side := false) (loc := 0) Nat.one_pos]
  have := hf.extend i d (if d then P.endOf false 0 else P.endOf true 0)
    (pointEnt T m (P.upperPoint 0))
  rw [hone] at this
  simpa using this

/-- The line ends split at one point. -/
theorem lineEnds_eq_cons {κ : Type*} {s : List (TangleEnd κ)} (l r : List (TangleEnd κ))
    (a : TangleEnd κ) (p : StrandTrace s (l ++ ([a] ++ r))) :
    ∃ i, lineEnds p = (lineEnds p).take l.length ++ (i, a.2) :: (lineEnds p).drop (l.length + 1) := by
  refine ⟨p.top (middle l [a] r ⟨0, by simp⟩), ?_⟩
  have h : l.length < (lineEnds p).length := by simp [length_lineEnds]
  conv_lhs => rw [← List.take_append_drop l.length (lineEnds p), List.drop_eq_getElem_cons h,
    getElem_lineEnds]
  simp [middle, List.getElem_append_right]

/-- A crossing extends two pieces by its two legs. -/
theorem strands_crossing (hT : IsBottomTangle T m) (hP : P.Mem T) (o : Bool)
    (hk : P.kind = if o then Elementary.crossPos else Elementary.crossNeg)
    {s : List (TangleEnd Unit)} {bp : List (ℕ × ℕ)} :
    ∀ (p : StrandTrace s (P.leftPoints.map (pointDir T m) ++
      ([pointDir T m (P.lowerPoint 0), pointDir T m (P.lowerPoint 1)] ++
        P.rightPoints.map (pointDir T m))))
    {σ : Fin p.numPieces → Strand},
    Strands T m (lineEnds p ++ lineBottom p) (P.below ++ bp) σ →
    ∃ σ' : Fin p.numPieces → Strand,
      Strands T m (List.append (α := Fin p.numPieces × Bool)
        (lineEnds (p.addCrossing (P.leftPoints.map (pointDir T m))
          (P.rightPoints.map (pointDir T m))
          (pointDir T m (P.lowerPoint 0)) (pointDir T m (P.lowerPoint 1))))
        (lineBottom (p.addCrossing (P.leftPoints.map (pointDir T m))
          (P.rightPoints.map (pointDir T m))
          (pointDir T m (P.lowerPoint 0)) (pointDir T m (P.lowerPoint 1)))))
        (P.above ++ bp) σ' ∧
      ∀ {k H : Type*} [CommRing k] [Ring H] [Algebra k H]
        (D : BeadData k H) (φ : ℕ × ℕ → H × H)
        (f : Fin p.numPieces → TensorAlgebra k H), D.Agree T φ σ f →
          D.Agree T φ σ' (legWords D.leg (P.leftPoints.map (pointDir T m))
            (P.rightPoints.map (pointDir T m))
            (pointDir T m (P.lowerPoint 0)) (pointDir T m (P.lowerPoint 1)) o
            (φ P.key).1 (φ P.key).2 p f) := by
  obtain ⟨e0, e1, ez, ea⟩ : P.kind.ends false = 2 ∧ P.kind.ends true = 2 ∧
      P.kind.through (false, 0) = (true, 1) ∧ P.kind.through (false, 1) = (true, 0) := by
    cases o <;> simp [hk, Elementary.ends, Elementary.through]
  obtain ⟨tz, ta⟩ : P.kind.through (true, 1) = (false, 0) ∧
      P.kind.through (true, 0) = (false, 1) := by
    cases o <;> simp [hk, Elementary.through]
  set l := P.leftPoints.map (pointDir T m) with hl
  set r := P.rightPoints.map (pointDir T m) with hr
  set a := pointDir T m (P.lowerPoint 0) with ha
  set b := pointDir T m (P.lowerPoint 1) with hb
  intro p σ hs
  set i := p.top (middle l [a, b] r ⟨0, by simp⟩) with hi
  set j := p.top (middle l [a, b] r ⟨1, by simp⟩) with hj
  set A := (lineEnds p).take l.length with hA
  set B := (lineEnds p).drop (l.length + 2) ++ lineBottom p with hB
  have hlen : A.length = P.leftPoints.length := by simp [hA, hl, length_lineEnds]
  have hE : lineEnds p ++ lineBottom p = A ++ (i, a.2) :: (j, b.2) :: B :=
    (congrArg (· ++ lineBottom p) (lineEnds_eq_cons_cons l r a b p)).trans
      (List.append_assoc _ _ _)
  rw [show List.append (α := Fin p.numPieces × Bool) (lineEnds (p.addCrossing l r a b))
      (lineBottom (p.addCrossing l r a b)) = A ++ (j, b.2) :: (i, a.2) :: B from
    (congrArg (fun T => List.append T (lineBottom p)) (lineEnds_addCrossing l r a b p)).trans
      (List.append_assoc _ _ _)]
  have hbelow : P.below ++ bp =
      P.leftPoints ++ P.lowerPoint 0 :: P.lowerPoint 1 :: (P.rightPoints ++ bp) := by
    simp [Piece.below, e0, List.range_succ]
  have habove : P.above ++ bp =
      P.leftPoints ++ P.upperPoint 0 :: P.upperPoint 1 :: (P.rightPoints ++ bp) := by
    simp [Piece.above, e1, List.range_succ]
  rw [hE, hbelow] at hs
  rw [habove]
  have si := hT.isSegment_transversal hP (a := 0) (b := 1) (by omega) ez tz (by omega)
  have sj := hT.isSegment_transversal hP (a := 1) (b := 0) (by omega) ea ta (by omega)
  rw [← ha] at si
  rw [← hb] at sj
  set xi := (if a.2 then P.endOf false 0 else P.endOf true 1) with hxi
  set xj := (if b.2 then P.endOf false 1 else P.endOf true 0) with hxj
  have hlen' : (A ++ [(i, a.2)]).length = (P.leftPoints ++ [P.upperPoint 1]).length := by
    simp [hlen]
  have hlen'' : (A ++ [(i, a.2)]).length = (P.leftPoints ++ [P.lowerPoint 0]).length := by
    simp [hlen]
  cases o
  · -- first the upper strand, at the lower right
    have h₁ := Strands.extend (A := A ++ [(i, a.2)]) (A' := P.leftPoints ++ [P.lowerPoint 0])
      (i := j) (d := b.2) (B := B) (B' := P.rightPoints ++ bp) (pt := P.lowerPoint 1)
      (σ := σ) (by simpa using hs) hlen'' sj
    have h₂ := Strands.extend (A := A) (A' := P.leftPoints) (i := i) (d := a.2)
      (B := (j, b.2) :: B) (B' := P.upperPoint 0 :: (P.rightPoints ++ bp))
      (pt := P.lowerPoint 0) (by simpa using h₁) hlen si
    refine ⟨_, h₂.swap hlen, fun {k H} _ _ _ D φ f hf => ?_⟩
    have hf₂ := (hf.extend j b.2 xj (pointEnt T m (P.upperPoint 0))).extend i a.2 xi
      (pointEnt T m (P.upperPoint 1))
    have li : D.lit T φ xi = D.leg a.2 (φ P.key).1 := by
      rw [hxi]
      cases a.2 <;> simp [D.lit_endOf φ hP (side := true) (loc := 1) (by omega),
        D.lit_endOf φ hP (side := false) (loc := 0) (by omega), hk, Elementary.over]
    have lj : D.lit T φ xj = D.leg b.2 (φ P.key).2 := by
      rw [hxj]
      cases b.2 <;> simp [D.lit_endOf φ hP (side := true) (loc := 0) (by omega),
        D.lit_endOf φ hP (side := false) (loc := 1) (by omega), hk, Elementary.over]
    rw [li, lj] at hf₂
    exact hf₂
  · -- first the upper strand, at the lower left
    have h₁ := Strands.extend (A := A) (A' := P.leftPoints) (i := i) (d := a.2)
      (B := (j, b.2) :: B) (B' := P.lowerPoint 1 :: (P.rightPoints ++ bp))
      (pt := P.lowerPoint 0) hs hlen si
    have h₂ := Strands.extend (A := A ++ [(i, a.2)]) (A' := P.leftPoints ++ [P.upperPoint 1])
      (i := j) (d := b.2) (B := B) (B' := P.rightPoints ++ bp) (pt := P.lowerPoint 1)
      (by simpa using h₁) hlen' sj
    refine ⟨_, Strands.swap (pt := P.upperPoint 1) (pt' := P.upperPoint 0) (by simpa using h₂)
      hlen, fun {k H} _ _ _ D φ f hf => ?_⟩
    have hf₂ := (hf.extend i a.2 xi (pointEnt T m (P.upperPoint 1))).extend j b.2 xj
      (pointEnt T m (P.upperPoint 0))
    have li : D.lit T φ xi = D.leg a.2 (φ P.key).2 := by
      rw [hxi]
      cases a.2 <;> simp [D.lit_endOf φ hP (side := true) (loc := 1) (by omega),
        D.lit_endOf φ hP (side := false) (loc := 0) (by omega), hk, Elementary.over]
    have lj : D.lit T φ xj = D.leg b.2 (φ P.key).1 := by
      rw [hxj]
      cases b.2 <;> simp [D.lit_endOf φ hP (side := true) (loc := 0) (by omega),
        D.lit_endOf φ hP (side := false) (loc := 1) (by omega), hk, Elementary.over]
    rw [li, lj] at hf₂
    exact hf₂

/-- A minimum starts a piece with its bead. -/
theorem strands_cup (hT : IsBottomTangle T m) (hP : P.Mem T) (hk : P.kind = Elementary.min)
    {s : List (TangleEnd Unit)} {bp : List (ℕ × ℕ)} :
    ∀ (p : StrandTrace s (P.leftPoints.map (pointDir T m) ++
      ([] ++ P.rightPoints.map (pointDir T m))))
    {σ : Fin p.numPieces → Strand},
    Strands T m (lineEnds p ++ lineBottom p) (P.below ++ bp) σ →
    ∃ σ' : Fin (p.numPieces + 1) → Strand,
      Strands T m (List.append (α := Fin (p.numPieces + 1) × Bool)
        (lineEnds (p.addCup (P.leftPoints.map (pointDir T m)) (P.rightPoints.map (pointDir T m))
          (pointDir T m (P.upperPoint 0))))
        (lineBottom (p.addCup (P.leftPoints.map (pointDir T m)) (P.rightPoints.map (pointDir T m))
          (pointDir T m (P.upperPoint 0)))))
        (P.above ++ bp) σ' ∧
      ∀ {k H : Type*} [CommRing k] [Ring H] [Algebra k H]
        (D : BeadData k H) (φ : ℕ × ℕ → H × H)
        (f : Fin p.numPieces → TensorAlgebra k H), D.Agree T φ σ f →
          D.Agree T φ σ'
            (Fin.snoc f (D.cup (pointDir T m (P.upperPoint 0))) :
              Fin (p.numPieces + 1) → TensorAlgebra k H) := by
  have e0 : P.kind.ends false = 0 := by simp [hk, Elementary.ends]
  have e1 : P.kind.ends true = 2 := by simp [hk, Elementary.ends]
  set l := P.leftPoints.map (pointDir T m) with hl
  set r := P.rightPoints.map (pointDir T m) with hr
  set a := pointDir T m (P.upperPoint 0) with ha
  intro p σ hs
  set A := (lineEnds p).take l.length with hA
  set B := (lineEnds p).drop l.length ++ lineBottom p with hB
  have hlen : A.length = P.leftPoints.length := by simp [hA, hl, length_lineEnds]
  have hE : lineEnds p ++ lineBottom p = A ++ B :=
    (congrArg (· ++ lineBottom p) (List.take_append_drop _ _).symm).trans (List.append_assoc _ _ _)
  rw [show List.append (α := Fin (p.numPieces + 1) × Bool) (lineEnds (p.addCup l r a))
      (lineBottom (p.addCup l r a)) = A.map (Prod.map Fin.castSucc _root_.id) ++
        (Fin.last _, a.2) :: (Fin.last _, !a.2) :: B.map (Prod.map Fin.castSucc _root_.id) from
    (congrArg₂ List.append (lineEnds_addCup l r a p) (lineBottom_addCup l r a p)).trans
      ((List.append_assoc _ _ _).trans (by simp [A, B]; rfl))]
  have hbelow : P.below ++ bp = P.leftPoints ++ (P.rightPoints ++ bp) := by
    simp [Piece.below, e0]
  have habove : P.above ++ bp =
      P.leftPoints ++ P.upperPoint 0 :: P.upperPoint 1 :: (P.rightPoints ++ bp) := by
    simp [Piece.above, e1, List.range_succ]
  rw [hE, hbelow] at hs
  rw [habove]
  cases hd : a.2
  · have h0 : (pointDir T m (P.pointOf true 0)).2 = !true := by simpa [Piece.pointOf, ← ha] using hd
    have hseg := hT.isSegment_through hP (side := true) (loc := 0) (by omega) h0
    rw [show P.kind.through (true, 0) = (true, 1) by simp [hk, Elementary.through]] at hseg
    refine ⟨_, hs.cup hlen false
      ⟨pointEnt T m (P.upperPoint 0), pointEnt T m (P.upperPoint 1), [P.endOf true 0]⟩ rfl rfl
      hseg, fun {k H} _ _ _ D φ f hf => ?_⟩
    intro i
    induction i using Fin.lastCases with
    | last =>
      simp [BeadData.word_singleton, BeadData.cup, hd, D.lit_endOf φ hP (side := true) (loc := 0)
        (by omega), hk]
    | cast i => simpa using hf i
  · have h1 : (pointDir T m (P.pointOf true 1)).2 = !true := by
      have := hT.dir_through hP (side := true) (loc := 0) (by omega)
      simpa [hk, Elementary.through, Piece.pointOf, ← ha, hd] using this
    have hseg := hT.isSegment_through hP (side := true) (loc := 1) (by omega) h1
    rw [show P.kind.through (true, 1) = (true, 0) by simp [hk, Elementary.through]] at hseg
    refine ⟨_, hs.cup hlen true
      ⟨pointEnt T m (P.upperPoint 1), pointEnt T m (P.upperPoint 0), [P.endOf true 1]⟩ rfl rfl
      hseg, fun {k H} _ _ _ D φ f hf => ?_⟩
    intro i
    induction i using Fin.lastCases with
    | last =>
      simp [BeadData.word_singleton, BeadData.cup, hd, D.lit_endOf φ hP (side := true) (loc := 1)
        (by omega), hk]
    | cast i => simpa using hf i

/-- A maximum joins two different pieces through its bead. -/
theorem strands_cap (hT : IsBottomTangle T m) (hP : P.Mem T) (hk : P.kind = Elementary.max)
    {s : List (TangleEnd Unit)} {bp : List (ℕ × ℕ)} :
    ∀ (p : StrandTrace s (P.leftPoints.map (pointDir T m) ++
      ([pointDir T m (P.lowerPoint 0), (pointDir T m (P.lowerPoint 0)).flip] ++
        P.rightPoints.map (pointDir T m))))
    {σ : Fin p.numPieces → Strand},
    Strands T m (lineEnds p ++ lineBottom p) (P.below ++ bp) σ →
    ∃ σ' : Fin (p.addCap (P.leftPoints.map (pointDir T m)) (P.rightPoints.map (pointDir T m))
          (pointDir T m (P.lowerPoint 0))).numPieces → Strand,
      Strands T m
        (lineEnds (p.addCap (P.leftPoints.map (pointDir T m)) (P.rightPoints.map (pointDir T m))
            (pointDir T m (P.lowerPoint 0))) ++
          lineBottom (p.addCap (P.leftPoints.map (pointDir T m)) (P.rightPoints.map (pointDir T m))
            (pointDir T m (P.lowerPoint 0))))
        (P.above ++ bp) σ' ∧
      ∀ {k H : Type*} [CommRing k] [Ring H] [Algebra k H]
        (D : BeadData k H) (φ : ℕ × ℕ → H × H)
        (f : Fin p.numPieces → TensorAlgebra k H), D.Agree T φ σ f →
          D.Agree T φ σ' (capWords (P.leftPoints.map (pointDir T m))
            (P.rightPoints.map (pointDir T m)) (pointDir T m (P.lowerPoint 0))
            (D.cap (pointDir T m (P.lowerPoint 0))) p f) := by
  have e0 : P.kind.ends false = 2 := by simp [hk, Elementary.ends]
  have e1 : P.kind.ends true = 0 := by simp [hk, Elementary.ends]
  set l := P.leftPoints.map (pointDir T m) with hl
  set r := P.rightPoints.map (pointDir T m) with hr
  set a := pointDir T m (P.lowerPoint 0) with ha
  rintro ⟨_ | n, top, bot⟩
  · exact (top (middle l [a, a.flip] r ⟨0, by simp⟩)).elim0
  set p : StrandTrace s (l ++ ([a, a.flip] ++ r)) := ⟨n + 1, top, bot⟩ with hp
  intro σ hs
  set A := (lineEnds p).take l.length with hA
  set B := (lineEnds p).drop (l.length + 2) ++ lineBottom p with hB
  set i := top (middle l [a, a.flip] r ⟨0, by simp⟩) with hi
  set j := top (middle l [a, a.flip] r ⟨1, by simp⟩) with hj
  have hlen : A.length = P.leftPoints.length := by simp [hA, hl, length_lineEnds]
  have hE : lineEnds p ++ lineBottom p = A ++ (i, a.2) :: (j, !a.2) :: B :=
    (congrArg (· ++ lineBottom p) (lineEnds_eq_cons_cons l r a a.flip p)).trans
      (List.append_assoc _ _ _)
  have hbelow : P.below ++ bp =
      P.leftPoints ++ P.lowerPoint 0 :: P.lowerPoint 1 :: (P.rightPoints ++ bp) := by
    simp [Piece.below, e0, List.range_succ]
  have habove : P.above ++ bp = P.leftPoints ++ (P.rightPoints ++ bp) := by
    simp [Piece.above, e1]
  rw [hE, hbelow] at hs
  rw [habove]
  set x := (if a.2 then P.endOf false 0 else P.endOf false 1) with hx
  have hseg : if a.2 then
      IsSegment T (pointEnt T m (P.lowerPoint 0)) [x] (pointEnt T m (P.lowerPoint 1))
      else IsSegment T (pointEnt T m (P.lowerPoint 1)) [x] (pointEnt T m (P.lowerPoint 0)) := by
    cases hd : a.2
    · have h1 : (pointDir T m (P.pointOf false 1)).2 = !false := by
        have := hT.dir_through hP (side := false) (loc := 0) (by omega)
        simpa [hk, Elementary.through, Piece.pointOf, ← ha, hd] using this
      have := hT.isSegment_through hP (side := false) (loc := 1) (by omega) h1
      simpa [hk, Elementary.through, Piece.pointOf, hx, hd] using this
    · have h0 : (pointDir T m (P.pointOf false 0)).2 = !false := by
        simpa [Piece.pointOf, ← ha] using hd
      have := hT.isSegment_through hP (side := false) (loc := 0) (by omega) h0
      simpa [hk, Elementary.through, Piece.pointOf, hx, hd] using this
  by_cases hij : i = j
  · -- the piece would close up
    exfalso
    obtain ⟨-, hB'⟩ := (forall₂_append_iff_and hlen).1 hs.ends
    cases hB' with
    | cons h₁ hB' =>
      cases hB' with
      | cons h₂ _ =>
        rw [← hij] at h₂
        have hxF : x ∈ forwardEnds T m := by
          rw [hx]
          cases hd : a.2
          · refine (hT.mem_forwardEnds_iff (hP.isEnd (side := false) (loc := 1) (by omega))).2 ?_
            have := hT.dir_through hP (side := false) (loc := 0) (by omega)
            have hd' : lineUp T m (P.row + 1) (simpleEnds P.left false) = false := by
              simpa [ha, pointDir, Piece.lowerPoint] using hd
            simpa [hk, Elementary.through, Piece.pointOf, Piece.endOf, pointDir, Piece.lowerPoint,
              hd'] using this
          · refine (hT.mem_forwardEnds_iff (hP.isEnd (side := false) (loc := 0) (by omega))).2 ?_
            exact hd
        have hxl : x.1 < T.length := by
          rw [hx]; cases a.2 <;> exact hP.row_lt
        have hloop : IsSegment T (σ i).start ((σ i).seg ++ [x]) (σ i).start := by
          refine (hs.segs i).append ?_
          cases hd : a.2 <;> simp only [hd, Strand.endAt, Bool.not_true, Bool.not_false, if_true,
            Bool.false_eq_true, if_false] at h₁ h₂ hseg
          · rw [h₁, h₂]; exact hseg
          · rw [h₁, h₂]; exact hseg
        have hnext : next T x = (σ i).start := by
          have hlast : IsSegment T x [x] (σ i).start := by
            cases hd : a.2 <;> simp only [hd, Strand.endAt, Bool.not_true, Bool.not_false, if_true,
              Bool.false_eq_true, if_false] at h₁ h₂ hseg
            · rw [h₁]; exact ⟨rfl, hxl, hseg.2.2⟩
            · rw [h₂]; exact ⟨rfl, hxl, hseg.2.2⟩
          exact hlast.2.2
        have hsF : (σ i).start ∈ forwardEnds T m := by
          rw [← hnext, ← next_closure_of_lt T m hxl]
          exact hT.next_mem_forwardEnds hxF
        cases hsg : (σ i).seg with
        | nil =>
          rw [hsg] at hloop
          exact hT.not_isSegment_loop (l := []) hsF ⟨rfl, hloop.1 ▸ hloop.2.1,
            hloop.1 ▸ hloop.2.2⟩
        | cons y t =>
          rw [hsg] at hloop
          exact hT.not_isSegment_loop (l := t ++ [x]) hsF
            (hloop.1 ▸ hloop : IsSegment T (σ i).start ((σ i).start :: (t ++ [x])) (σ i).start)
  · obtain ⟨e, he⟩ := lineEnds_addCap_ne l r a top bot hij
    have hjoin := Strands.join (x := x) hs hlen hij hseg
    refine ⟨_, hjoin.cast e he, fun {k H} _ _ _ D φ f hf => ?_⟩
    have hlit : D.lit T φ x = D.cap a := by
      rw [hx]
      cases hd : a.2 <;> simp [BeadData.cap, hd, D.lit_endOf φ hP (side := false) (loc := 0)
        (by omega), D.lit_endOf φ hP (side := false) (loc := 1) (by omega), hk]
    rw [capWords, dif_neg hij]
    intro y
    simp only [Function.comp_apply]
    set y' := Fin.cast e y
    by_cases hy : y' = absorb i j hij i
    · rw [hy, Function.update_self, Function.update_self, absorb_of_ne i j hij hij]
      cases hd : a.2 <;>
        simp [Strand.join, Strands.joinFst, Strands.joinSnd, BeadData.word, hf _, hlit, mul_assoc] <;> rfl
    · rw [Function.update_of_ne hy, Function.update_of_ne hy]
      exact hf _

end Sliced

end Diagram

end
