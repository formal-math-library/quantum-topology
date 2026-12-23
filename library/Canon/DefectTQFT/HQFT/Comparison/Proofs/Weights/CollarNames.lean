/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Collar.Middles
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Weights.CollarLayers

/-!
# The named middles of a collar as layers

Labels and states at the named middles of the collar of a segment are the same as the two sides to
the private vertices and two layers: cells in the middle and at the outer end, the states beside
their sides and at the ends of the slits.

## Main definitions

* `FieldTheoryResults.PinchCollar.Segment.gapAt`, `innerGap`: the sides from the bottom to the top in order.
* `FieldTheoryResults.PinchCollar.Segment.innerCells`: the cells on the inner end.
* `FieldTheoryResults.PinchCollar.Segment.bottomLayer`, `topLayer`: the layers.

## Main results

* `FieldTheoryResults.PinchCollar.Segment.layers_injective`: they say all.
* `FieldTheoryResults.PinchCollar.Segment.layers_of_joins`: which layers come from named middles.
* `FieldTheoryResults.PinchCollar.Segment.stateSet_facePoint`: the states of the named faces.
-/

open Set Function DefectTQFT DefectTQFT.TetraSystem
open FieldTheoryResults.CouponRows FieldTheoryResults.CouponWeights
open DefectTQFT.SurgeryHQFT (colourDeg stateSet PathDegree)

noncomputable section

namespace FieldTheoryResults.PinchCollar

namespace Segment

variable {n : ℕ} (w : List (Fin (n - 1) × Bool)) (s : Segment n)

/-- The side from the bottom to the top in the copy `e` at a position. -/
def gapAt (e : Bool) (i : Fin (s.size + 1)) : s.GapSide :=
  if hin : 0 < (i : ℕ) ∧ (i : ℕ) < s.size then ⟨(i, e), Or.inr hin⟩ else ⟨(i, true), Or.inl rfl⟩

theorem gapSideOf_eq_gapAt (j : Fin s.size) (b e : Bool) :
    s.gapSideOf (j, b, e) = s.gapAt e (bif b then j.succ else j.castSucc) :=
  rfl

theorem gapAt_end (e e' : Bool) {i : Fin (s.size + 1)} (h : ¬(0 < (i : ℕ) ∧ (i : ℕ) < s.size)) :
    s.gapAt e i = s.gapAt e' i := by
  unfold gapAt
  rw [dif_neg h, dif_neg h]

theorem gapAt_self (g : s.GapSide) : s.gapAt g.1.2 g.1.1 = g := by
  obtain ⟨⟨i, c⟩, hg⟩ := g
  unfold gapAt
  split_ifs with h
  · rfl
  · rcases hg with hg | hg
    · exact Subtype.ext (Prod.ext rfl hg.symm)
    · exact absurd hg h

/-- The first side, `gapAt` after a slot in one copy or before it in the other, each once. -/
theorem prod_gapSide {M : Type*} [CommMonoid M] (φ : s.GapSide → M) :
    ∏ g, φ g = ∏ j : Fin s.size, φ (s.gapAt false j.succ) * φ (s.gapAt true j.castSucc) := by
  rw [Finset.prod_mul_distrib]
  let f : Fin s.size ⊕ Fin s.size → s.GapSide :=
    Sum.elim (fun j => s.gapAt false j.succ) fun j => s.gapAt true j.castSucc
  have hf : Bijective f := by
    constructor
    · rintro (j | j) (j' | j') h <;>
        simp only [f, gapAt, Sum.elim_inl, Sum.elim_inr, Fin.val_succ, Fin.val_castSucc] at h <;>
        split_ifs at h <;>
        simp only [Subtype.mk.injEq, Prod.mk.injEq, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc,
          Bool.false_eq_true, Bool.true_eq_false, and_false, and_true] at h ⊢ <;>
        first
          | exact congrArg _ (Fin.ext (by omega))
          | (exfalso; have := j.isLt; have := j'.isLt; omega)
    · rintro g
      obtain ⟨⟨i, c⟩, hg⟩ := g
      rw [← s.gapAt_self ⟨(i, c), hg⟩]
      cases c
      · have hi : 0 < (i : ℕ) ∧ (i : ℕ) < s.size := hg.resolve_left (by simp)
        exact ⟨.inl ⟨i - 1, by omega⟩, congrArg (s.gapAt false)
          (Fin.ext (Nat.sub_add_cancel hi.1))⟩
      · by_cases hi : (i : ℕ) < s.size
        · exact ⟨.inr ⟨i, hi⟩, rfl⟩
        · have := i.isLt
          have := s.size_pos
          refine ⟨.inl ⟨s.size - 1, by omega⟩, ?_⟩
          refine (congrArg (s.gapAt false) (Fin.ext ?_)).trans
            (s.gapAt_end false true fun h => hi h.2)
          simp only [Fin.val_succ]
          omega
  rw [← (Equiv.ofBijective f hf).prod_comp, Fintype.prod_sum_type]
  rfl

/-- The middle of the side from the bottom to the top on the inner end at a position. -/
def innerGap (e : Bool) : Fin (s.size + 1) → (s.doublePattern w).Space :=
  Fin.cases (s.innerSide w (s.halfCell (⟨0, s.size_pos⟩, false, e)) 1)
    fun j => s.innerSide w (s.halfCell (j, true, e)) 1

/-- Glued sides on the inner end. -/
theorem innerSide_glue {d d' : s.Cell × Bool} {p p' : Fin 3}
    (h : s.glueEdge d p = some (d', p')) : s.innerSide w d p = s.innerSide w d' p' :=
  congrArg (s.doublePattern w).inner (s.doubleTri_edge w h _)

theorem innerSide_across (j : Fin s.size) (b e : Bool) :
    s.innerSide w (s.halfCell (j, b, e)) 1 = s.innerSide w (s.across j b e) 1 :=
  s.innerSide_glue w rfl

theorem innerGap_castSucc (j : Fin s.size) (e : Bool) :
    s.innerGap w e j.castSucc = s.innerSide w (s.halfCell (j, false, e)) 1 := by
  have hz := s.size_pos
  obtain ⟨j, hj⟩ := j
  cases j with
  | zero => rfl
  | succ j =>
    refine Eq.trans ?_ (s.innerSide_across w ⟨j + 1, hj⟩ false e).symm
    simp only [across]
    rw [if_pos (Nat.succ_pos j)]
    rfl

theorem innerGap_zero (e e' : Bool) : s.innerGap w e 0 = s.innerGap w e' 0 := by
  have h : ∀ e, s.innerGap w e 0 = s.innerGap w (!e) 0 := fun e =>
    (s.innerSide_across w ⟨0, s.size_pos⟩ false e).trans (by simp [across, innerGap, halfCell])
  cases e <;> cases e' <;> first | rfl | exact h _

theorem innerGap_last (e e' : Bool) :
    s.innerGap w e (Fin.last s.size) = s.innerGap w e' (Fin.last s.size) := by
  have hl : Fin.last s.size = (⟨s.size - 1, Nat.sub_lt s.size_pos one_pos⟩ : Fin s.size).succ :=
    Fin.ext (Nat.succ_pred_eq_of_pos s.size_pos).symm
  have h : ∀ e, s.innerGap w e (Fin.last s.size) = s.innerGap w (!e) (Fin.last s.size) :=
      fun e => by
    rw [hl]
    simp only [innerGap, Fin.cases_succ]
    refine (s.innerSide_across w _ true e).trans ?_
    have := s.size_pos
    exact congrArg (fun d => s.innerSide w d 1) (dif_neg (by simp only; omega))
  cases e <;> cases e' <;> first | rfl | exact h _

/-- A triangle of a slot left of, above, below or right of its slit. -/
def slotCell (j : Fin s.size) (e : Bool) : Fin 4 → s.Cell × Bool :=
  ![((j, .inr false), e), ((j, .inl true), e), ((j, .inl false), e), ((j, .inr true), e)]

variable {J I₀ : Type*}

/-- The cells on the inner end of a sheet. -/
def innerCells (χ : (s.doublePattern w).Space → J) (σ : (s.doublePattern w).Space → I₀) (e : Bool)
    (j : Fin s.size) : CouponRows.Cell J I₀ :=
  ⟨χ (s.innerSide w (s.halfCell (j, false, e)) 0), χ (s.innerSide w (s.halfCell (j, false, e)) 2),
    χ (s.innerSide w (s.halfCell (j, true, e)) 0), χ (s.innerSide w (s.halfCell (j, true, e)) 2),
    χ (s.innerSide w (s.halfCell (j, true, e)) 1), fun m => σ (s.innerMiddle w (s.slotCell j e m))⟩

/-- The side before the first slot on the inner end. -/
def innerFirst (χ : (s.doublePattern w).Space → J) : J :=
  χ (s.innerGap w true 0)

theorem leftSide_innerCells (χ : (s.doublePattern w).Space → J)
    (σ : (s.doublePattern w).Space → I₀) (e : Bool) (i : Fin (s.size + 1)) :
    leftSide (s.innerFirst w χ) (s.innerCells w χ σ e) i = χ (s.innerGap w e i) := by
  cases i using Fin.cases with
  | zero => exact congrArg χ (s.innerGap_zero w true e)
  | succ j => rfl

/-- The degree of the cut, and the upper and lower side of the slit, on the inner end. -/
def innerRow {G : Type*} (deg : J → G) (χ : (s.doublePattern w).Space → J) (e : Bool)
    (j : Fin s.size) : G × J × J :=
  (deg (χ (s.innerSide w (s.halfCell (j, true, e)) 2)),
    χ (s.innerSide w ((j, .inl true), e) 2), χ (s.innerSide w ((j, .inl false), e) 0))

variable (χ : (s.doublePattern w).Space → J) (σ : (s.doublePattern w).Space → I₀)
  (l : s.EdgeName → J) (r : s.FaceName → I₀)

/-- The cells in the middle. -/
def middleCells (e : Bool) (j : Fin s.size) : CouponRows.Cell J I₀ :=
  ⟨χ (s.innerSide w (s.halfCell (j, false, e)) 0), l (.inr (.inl ((j, false, e), false))),
    χ (s.innerSide w (s.halfCell (j, true, e)) 0), l (.inr (.inl ((j, true, e), false))),
    l (.inr (.inr (s.gapAt e j.succ, false))),
    ![r (.inl ((j, .inr false), e)), σ (s.innerMiddle w ((j, .inl true), e)),
      r (.inl ((j, .inl false), e)), r (.inl ((j, .inr true), e))]⟩

/-- The cells on the outer end. -/
def outerCells (e : Bool) (j : Fin s.size) : CouponRows.Cell J I₀ :=
  ⟨l (.inr (.inl ((j, false, e), true))), l (.inr (.inl ((j, false, e), false))),
    l (.inr (.inl ((j, true, e), true))), l (.inr (.inl ((j, true, e), false))),
    l (.inr (.inr (s.gapAt e j.succ, true))),
    ![r (.inr (.inl (j, false, e))), r (.inl ((j, .inl true), e)),
      r (.inl ((j, .inl false), e)), r (.inr (.inl (j, true, e)))]⟩

/-- The layer at the bottom. -/
def bottomLayer : Layer J I₀ s.size where
  first := l (.inr (.inr (s.gapAt true 0, false)))
  cells := s.middleCells w χ σ l r
  beside e i := r (.inr (.inr (.inr (s.gapAt e i, false))))
  corner e j b := r (.inr (.inr (.inl ((j, b, e), false))))

/-- The layer at the top. -/
def topLayer : Layer J I₀ s.size where
  first := l (.inr (.inr (s.gapAt true 0, true)))
  cells := s.outerCells l r
  beside e i := r (.inr (.inr (.inr (s.gapAt e i, true))))
  corner e j b := r (.inr (.inr (.inl ((j, b, e), true))))

theorem sides_bottomLayer (e : Bool) (i : Fin (s.size + 1)) :
    (s.bottomLayer w χ σ l r).sides e i = l (.inr (.inr (s.gapAt e i, false))) := by
  cases i using Fin.cases with
  | zero => exact congrArg (fun g => l (.inr (.inr (g, false)))) (s.gapAt_end true e (by simp))
  | succ j => rfl

theorem sides_topLayer (e : Bool) (i : Fin (s.size + 1)) :
    (s.topLayer l r).sides e i = l (.inr (.inr (s.gapAt e i, true))) := by
  cases i using Fin.cases with
  | zero => exact congrArg (fun g => l (.inr (.inr (g, true)))) (s.gapAt_end true e (by simp))
  | succ j => rfl

theorem joins_bottomLayer : (s.bottomLayer w χ σ l r).Joins := by
  refine ⟨?_, ?_, ?_⟩
  · exact congrArg (fun g => r (.inr (.inr (.inr (g, false))))) (s.gapAt_end true false (by simp))
  · exact congrArg (fun g => r (.inr (.inr (.inr (g, false))))) (s.gapAt_end true false (by simp))
  · rw [sides_bottomLayer, sides_bottomLayer]
    exact congrArg (fun g => l (.inr (.inr (g, false)))) (s.gapAt_end true false (by simp))

theorem joins_topLayer : (s.topLayer l r).Joins := by
  refine ⟨?_, ?_, ?_⟩
  · exact congrArg (fun g => r (.inr (.inr (.inr (g, true))))) (s.gapAt_end true false (by simp))
  · exact congrArg (fun g => r (.inr (.inr (.inr (g, true))))) (s.gapAt_end true false (by simp))
  · rw [sides_topLayer, sides_topLayer]
    exact congrArg (fun g => l (.inr (.inr (g, true)))) (s.gapAt_end true false (by simp))

/-- The labels of the named edges in two sides and two layers. -/
def edgeLabels (zb zt : J) (L₁ L₂ : Layer J I₀ s.size) : s.EdgeName → J
  | .inl v => bif v then zt else zb
  | .inr (.inl ((j, b, e), u)) =>
    bif u then (bif b then (L₂.cells e j).upRight else (L₂.cells e j).upLeft)
    else (bif b then (L₁.cells e j).cut else (L₁.cells e j).downLeft)
  | .inr (.inr (g, u)) => (bif u then L₂ else L₁).sides g.1.2 g.1.1

/-- The states of the named faces in two layers. -/
def faceStates (L₁ L₂ : Layer J I₀ s.size) : s.FaceName → I₀
  | .inl ((j, .inr b), e) => (L₁.cells e j).state (bif b then 3 else 0)
  | .inl ((j, .inl b), e) => bif b then (L₂.cells e j).state 1 else (L₁.cells e j).state 2
  | .inr (.inl (j, b, e)) => (L₂.cells e j).state (bif b then 3 else 0)
  | .inr (.inr (.inl ((j, b, e), u))) => (bif u then L₂ else L₁).corner e j b
  | .inr (.inr (.inr (g, u))) => (bif u then L₂ else L₁).beside g.1.2 g.1.1

/-- **The sides and layers say all of the labels and states.** -/
theorem layers_injective : Injective fun p : (s.EdgeName → J) × (s.FaceName → I₀) =>
    (p.1 (.inl false), p.1 (.inl true), s.bottomLayer w χ σ p.1 p.2, s.topLayer p.1 p.2) := by
  refine LeftInverse.injective
    (g := fun q => (s.edgeLabels q.1 q.2.1 q.2.2.1 q.2.2.2, s.faceStates q.2.2.1 q.2.2.2))
    fun p => Prod.ext (funext fun x => ?_) (funext fun x => ?_)
  · rcases x with (_ | _) | ⟨⟨j, (_ | _), e⟩, (_ | _)⟩ | ⟨g, (_ | _)⟩ <;>
      simp only [edgeLabels, cond_true, cond_false, sides_bottomLayer, sides_topLayer,
        gapAt_self] <;>
      rfl
  · rcases x with ⟨⟨j, (_ | _) | (_ | _)⟩, e⟩ | ⟨j, (_ | _), e⟩ | ⟨⟨j, b, e⟩, (_ | _)⟩ |
      ⟨g, (_ | _)⟩ <;>
      simp [faceStates, bottomLayer, topLayer, middleCells, outerCells, gapAt_self]

/-- The layers keep what no named middle changes. -/
theorem eq_at_gapAt {L : Layer J I₀ s.size} (hL : L.Joins) (e : Bool) (i : Fin (s.size + 1)) :
    L.beside (s.gapAt e i).1.2 (s.gapAt e i).1.1 = L.beside e i ∧
      L.sides (s.gapAt e i).1.2 (s.gapAt e i).1.1 = L.sides e i := by
  unfold gapAt
  split_ifs with h
  · exact ⟨rfl, rfl⟩
  · have hi : i = 0 ∨ i = Fin.last s.size := by
      have := i.isLt
      by_contra hi
      simp only [not_or, Fin.ext_iff, Fin.val_zero, Fin.val_last] at hi
      omega
    cases e
    · rcases hi with rfl | rfl
      exacts [⟨hL.1, rfl⟩, ⟨hL.2.1, hL.2.2⟩]
    · exact ⟨rfl, rfl⟩

/-- **The layers that come from named middles**: the middle keeps what lies above the slits on the
inner end, the outer end what lies below them in the middle. -/
theorem layers_of_joins (zb zt : J) {L₁ L₂ : Layer J I₀ s.size} (h₁ : L₁.Joins) (h₂ : L₂.Joins)
    (hm : ∀ e j, (L₁.cells e j).upLeft = (s.innerCells w χ σ e j).upLeft ∧
      (L₁.cells e j).upRight = (s.innerCells w χ σ e j).upRight ∧
      (L₁.cells e j).state 1 = (s.innerCells w χ σ e j).state 1)
    (ho : ∀ e j, (L₂.cells e j).downLeft = (L₁.cells e j).downLeft ∧
      (L₂.cells e j).cut = (L₁.cells e j).cut ∧ (L₂.cells e j).state 2 = (L₁.cells e j).state 2) :
    s.bottomLayer w χ σ (s.edgeLabels zb zt L₁ L₂) (s.faceStates L₁ L₂) = L₁ ∧
      s.topLayer (s.edgeLabels zb zt L₁ L₂) (s.faceStates L₁ L₂) = L₂ := by
  have hc : ∀ {c c' : CouponRows.Cell J I₀}, c.upLeft = c'.upLeft → c.downLeft = c'.downLeft →
      c.upRight = c'.upRight → c.cut = c'.cut → c.side = c'.side →
      (∀ m, c.state m = c'.state m) → c = c' := by
    rintro ⟨_, _, _, _, _, _⟩ ⟨_, _, _, _, _, _⟩ rfl rfl rfl rfl rfl hm
    exact congrArg _ (funext hm)
  obtain ⟨f₁, c₁, b₁, k₁⟩ := L₁
  obtain ⟨f₂, c₂, b₂, k₂⟩ := L₂
  constructor
  · simp only [bottomLayer, Layer.mk.injEq, edgeLabels, faceStates, cond_false]
    refine ⟨?_, funext fun e => funext fun j => ?_, funext fun e => funext fun i => ?_, trivial⟩
    · exact (s.eq_at_gapAt h₁ true 0).2
    · obtain ⟨hu, hv, hs⟩ := hm e j
      refine hc hu.symm rfl hv.symm rfl ((s.eq_at_gapAt h₁ e j.succ).2) fun m => ?_
      fin_cases m <;> first | rfl | exact hs.symm
    · exact (s.eq_at_gapAt h₁ e i).1
  · simp only [topLayer, Layer.mk.injEq, edgeLabels, faceStates, cond_true]
    refine ⟨?_, funext fun e => funext fun j => ?_, funext fun e => funext fun i => ?_, trivial⟩
    · exact (s.eq_at_gapAt h₂ true 0).2
    · obtain ⟨hu, hv, hs⟩ := ho e j
      refine hc rfl hu.symm rfl hv.symm ((s.eq_at_gapAt h₂ e j.succ).2) fun m => ?_
      fin_cases m <;> first | rfl | exact hs.symm
    · exact (s.eq_at_gapAt h₂ e i).1

/-- The three sides of a named face. -/
def faceSides : s.FaceName → (s.doublePattern w).Space × (s.doublePattern w).Space ×
    (s.doublePattern w).Space
  | .inl ((j, .inr b), e) => (s.innerSide w (s.halfCell (j, b, e)) 0,
      s.edgePoint w (.inr (.inr (s.gapSideOf (j, b, e), false))),
      s.edgePoint w (.inr (.inl ((j, b, e), false))))
  | .inl ((j, .inl false), e) => (s.innerSide w ((j, .inl false), e) 0,
      s.edgePoint w (.inr (.inl ((j, true, e), false))),
      s.edgePoint w (.inr (.inl ((j, false, e), false))))
  | .inl ((j, .inl true), e) => (s.edgePoint w (.inr (.inl ((j, true, e), true))),
      s.edgePoint w (.inr (.inl ((j, false, e), true))), s.innerSide w ((j, .inl true), e) 2)
  | .inr (.inl h) => (s.edgePoint w (.inr (.inl (h, true))),
      s.edgePoint w (.inr (.inr (s.gapSideOf h, true))), s.edgePoint w (.inr (.inl (h, false))))
  | .inr (.inr (.inl (h, false))) => (s.innerSide w (s.halfCell h) 2,
      s.edgePoint w (.inr (.inl (h, false))), s.edgePoint w (.inl false))
  | .inr (.inr (.inl (h, true))) => (s.edgePoint w (.inl true),
      s.edgePoint w (.inr (.inl (h, true))), s.innerSide w (s.halfCell h) 0)
  | .inr (.inr (.inr (g, false))) => (s.innerSide w (s.halfCell (s.gapHalf g)) 1,
      s.edgePoint w (.inr (.inr (g, false))), s.edgePoint w (.inl false))
  | .inr (.inr (.inr (g, true))) => (s.edgePoint w (.inl true),
      s.edgePoint w (.inr (.inr (g, true))), s.edgePoint w (.inr (.inr (g, false))))

variable (st : J → J → J → Finset I₀) (κ : (s.doublePattern w).Space → J)

/-- **The states of a named face.** -/
theorem stateSet_facePoint (x : s.FaceName) :
    stateSet ((s.doublePattern w).collarSystem id) st κ (s.facePoint w x) =
      st (κ (s.faceSides w x).1) (κ (s.faceSides w x).2.1) (κ (s.faceSides w x).2.2) := by
  rcases x with ⟨⟨j, (_ | _) | b⟩, e⟩ | h | ⟨h, (_ | _)⟩ | ⟨g, (_ | _)⟩
  · obtain ⟨-, h2, -, h4, -, h6, -, f1, -⟩ := s.centres_slitCorner_false w j e
    simp only [faceSides, ← h2, ← h4, ← h6, ← f1]
    exact SurgeryHQFT.stateSet_faceCentre _ _ _ _ _
  · obtain ⟨h1, -, -, -, h5, h6, -, -, f2, -⟩ := s.centres_slitCorner_true w j e
    simp only [faceSides, ← h1, ← h5, ← h6, ← f2]
    exact SurgeryHQFT.stateSet_faceCentre _ _ _ _ _
  · obtain ⟨-, h2, -, h4, -, h6, -, f1, -⟩ := s.centres_halfCorner_false w (j, b, e)
    simp only [faceSides, ← h2, ← h4, ← h6, ← f1]
    exact SurgeryHQFT.stateSet_faceCentre _ _ _ _ _
  · obtain ⟨h1, -, -, -, h5, h6, -, -, f2, -⟩ := s.centres_halfCorner_true w h
    simp only [faceSides, ← h1, ← h5, ← h6, ← f2]
    exact SurgeryHQFT.stateSet_faceCentre _ _ _ _ _
  · obtain ⟨h1, h2, h3, -, -, -, -, -, -, f3⟩ := s.centres_halfCorner_false w h
    simp only [faceSides, ← h1, ← h2, ← h3, ← f3]
    exact SurgeryHQFT.stateSet_faceCentre _ _ _ _ _
  · obtain ⟨-, -, h3, h4, h5, -, f0, -⟩ := s.centres_halfCorner_true w h
    simp only [faceSides, ← h3, ← h4, ← h5, ← f0]
    exact SurgeryHQFT.stateSet_faceCentre _ _ _ _ _
  · obtain ⟨h1, -, -, -, h5, h6, -, -, f2, -⟩ := s.centres_halfCorner_false w (s.gapHalf g)
    rw [s.gapSideOf_gapHalf] at h6 f2
    simp only [faceSides, ← h1, ← h5, ← h6, ← f2]
    exact SurgeryHQFT.stateSet_faceCentre _ _ _ _ _
  · obtain ⟨-, h2, -, h4, -, h6, -, f1, -⟩ := s.centres_halfCorner_true w (s.gapHalf g)
    rw [s.gapSideOf_gapHalf] at h2 h6 f1
    simp only [faceSides, ← h2, ← h4, ← h6, ← f1]
    exact SurgeryHQFT.stateSet_faceCentre _ _ _ _ _

end Segment

end FieldTheoryResults.PinchCollar

end
