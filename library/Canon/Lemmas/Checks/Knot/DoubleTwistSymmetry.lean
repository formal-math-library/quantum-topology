/-
The two boxes of half twists of a double twist link may be exchanged.
-/
import Canon.Knot.DoubleTwist
import Canon.Lemmas.Diagram.PresentsIso

/-!
# The symmetry of double twist links

The diagram of the double twist link `J(k, l)` consists of two boxes of `|k|` and `|l|` half
twists.  This file lists its arcs, for all integers `k` and `l`, and draws two conclusions: a
quarter turn carries the diagram of `J(k, l)` to that of `J(l, k)`, so that the two links are the
same, and the mirror image of the diagram of `J(k, l)` is the diagram of `J(-k, -l)`.  Both would
fail if the half twists of one box were counted with the wrong sign.
-/

namespace Checks.DoubleTwist

open Diagram

/-- The points of tangle diagrams with four ends, the crossings being numbered from zero. -/
abbrev Point : Type := (ℕ × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2)

/-- A point of a tangle diagram with `n` crossings. -/
def point {n : ℕ} : (Fin n × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2) → Point := Sum.map (Prod.map Fin.val id) id

/-- The numbering of the points is injective. -/
theorem point_injective {n : ℕ} : Function.Injective (point (n := n)) :=
  Function.Injective.sumMap (Function.Injective.prodMap Fin.val_injective Function.injective_id)
    Function.injective_id

/-- The ends of a diagram keep their names. -/
@[simp] theorem point_inr {n : ℕ} (e : Fin 2 ⊕ Fin 2) : point (n := n) (.inr e) = .inr e := rfl

/-- The pairing `σ` of the points of a diagram joins `a` to `b`. -/
def Joins {n : ℕ} (σ : (Fin n × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2) → (Fin n × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2))
    (a b : Point) : Prop :=
  ∃ x, point x = a ∧ point (σ x) = b

section Pairing

variable {n : ℕ} {σ : (Fin n × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2) → (Fin n × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2)}
  {κ : ZMod 4 → ZMod 4} {a b : Point}

/-- An arc may be followed backwards. -/
theorem Joins.symm (h2 : ∀ x, σ (σ x) = x) (h : Joins σ a b) : Joins σ b a := by
  obtain ⟨x, rfl, rfl⟩ := h
  exact ⟨σ x, rfl, by rw [h2]⟩

/-- Arcs that do not meet the pair that is cut out stay. -/
theorem Joins.cut (h2 : ∀ x, σ (σ x) = x) (h : Joins σ a b)
    {x y : (Fin n × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2)} (hax : a ≠ point x) (hay : a ≠ point y)
    (hbx : b ≠ point x) (hby : b ≠ point y) : Joins (Diagram.detach σ x y) a b := by
  obtain ⟨z, rfl, rfl⟩ := h
  exact ⟨z, rfl, congrArg point (detach_of_pair h2 rfl (fun h => hax (congrArg point h))
    (fun h => hbx (congrArg point h)) (fun h => hay (congrArg point h))
    fun h => hby (congrArg point h))⟩

/-- The pair that is cut out is joined. -/
theorem joins_detach (h2 : ∀ x, σ (σ x) = x) (h : ∀ x, σ x ≠ x)
    {x y : (Fin n × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2)} (hxy : x ≠ y) :
    Joins (Diagram.detach σ x y) (point x) (point y) :=
  ⟨x, rfl, congrArg point (detach_left h2 h hxy)⟩

/-- The partners of the pair that is cut out are joined. -/
theorem joins_detach_partner (h2 : ∀ x, σ (σ x) = x) (h : ∀ x, σ x ≠ x)
    {x y : (Fin n × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2)} (hxy : x ≠ y) (ha : Joins σ (point x) a)
    (hb : Joins σ (point y) b) : Joins (Diagram.detach σ x y) a b := by
  obtain ⟨x', hx', rfl⟩ := ha
  obtain ⟨y', hy', rfl⟩ := hb
  rw [point_injective hx', point_injective hy']
  exact ⟨σ x, rfl, congrArg point (detach_partner h2 h hxy)⟩

/-- A new crossing keeps the old arcs. -/
theorem Joins.extend (h : Joins σ a b) : Joins (extendEdge σ κ) a b := by
  obtain ⟨x, rfl, rfl⟩ := h
  refine ⟨joinLastCrossing (.inl x), ?_, ?_⟩
  · rcases x with ⟨c, i⟩ | e <;> rfl
  · rw [extendEdge, splitLastCrossing_joinLastCrossing, Sum.map_inl]
    rcases σ x with ⟨c, i⟩ | e <;> rfl

/-- The arcs of a new crossing. -/
theorem joins_extend (i : ZMod 4) : Joins (extendEdge σ κ) (.inl (n, i)) (.inl (n, κ i)) :=
  ⟨.inl (Fin.last n, i), rfl, by
    have : splitLastCrossing (n := n) (B := Fin 2 ⊕ Fin 2) (.inl (Fin.last n, i)) = .inr i := by
      simp [splitLastCrossing]
    rw [extendEdge, this]; rfl⟩

/-- A diagram with `n` crossings has no crossing of number `n`. -/
theorem Joins.ne_left (h : Joins σ a b) (i : ZMod 4) : a ≠ .inl (n, i) := by
  obtain ⟨⟨c, j⟩ | e, rfl, -⟩ := h
  · exact fun h => absurd (congrArg Prod.fst (Sum.inl_injective h)) c.isLt.ne
  · exact Sum.inr_ne_inl

/-- A diagram with `n` crossings has no crossing of number `n`. -/
theorem Joins.ne_right (h : Joins σ a b) (i : ZMod 4) : b ≠ .inl (n, i) := by
  obtain ⟨x, -, rfl⟩ := h
  rcases σ x with ⟨c, j⟩ | e
  · exact fun h => absurd (congrArg Prod.fst (Sum.inl_injective h)) c.isLt.ne
  · exact Sum.inr_ne_inl

end Pairing

section Crossing

variable (T : TangleB.PD 2 2) {κ : ZMod 4 → ZMod 4} (hκ : ∀ i, κ (κ i) = i) (hκ' : ∀ i, κ i ≠ i)
  {b₁ b₂ : Fin 2 ⊕ Fin 2} {i₁ i₂ : ZMod 4} {pos : Bool}
  (hP : TangleB.PD.IsPlanar
    (detach (detach (extendEdge T.edge κ) (Sum.inr b₁) (Sum.inl (Fin.last _, i₁)))
      (Sum.inr b₂) (Sum.inl (Fin.last _, i₂))))

/-- Adding a crossing keeps the arcs that do not end at the two ends in question. -/
theorem joins_addCrossing_of_joins {a b : Point} (h : Joins T.edge a b) (ha₁ : a ≠ .inr b₁)
    (ha₂ : a ≠ .inr b₂) (hb₁ : b ≠ .inr b₁) (hb₂ : b ≠ .inr b₂) :
    Joins (addCrossing T κ hκ hκ' b₁ b₂ i₁ i₂ pos hP).edge a b := by
  have e1 := extendEdge_extendEdge T.edge_edge hκ
  exact ((h.extend (κ := κ)).cut e1 (x := .inr b₁) (y := .inl (Fin.last _, i₁)) ha₁
    (h.ne_left i₁) hb₁ (h.ne_right i₁)).cut (detach_detach e1 _ _) (x := .inr b₂)
      (y := .inl (Fin.last _, i₂)) ha₂ (h.ne_left i₂) hb₂ (h.ne_right i₂)

/-- The arc that ended at the first end now ends at the new crossing. -/
theorem joins_addCrossing_first (h12 : κ i₁ ≠ i₂) {a : Point} (h : Joins T.edge (.inr b₁) a)
    (ha : a ≠ .inr b₂) :
    Joins (addCrossing T κ hκ hκ' b₁ b₂ i₁ i₂ pos hP).edge a (.inl (T.numCrossings, κ i₁)) := by
  have e1 := extendEdge_extendEdge T.edge_edge hκ
  have f1 := extendEdge_ne T.edge_ne hκ'
  refine (joins_detach_partner e1 f1 (x := .inr b₁) (y := .inl (Fin.last _, i₁)) (by simp)
    h.extend (joins_extend i₁)).cut (detach_detach e1 _ _) (x := .inr b₂)
      (y := .inl (Fin.last _, i₂)) ha (h.ne_right i₂) Sum.inl_ne_inr ?_
  intro h'
  exact h12 (congrArg Prod.snd (Sum.inl_injective h'))

/-- The arc that ended at the second end now ends at the new crossing. -/
theorem joins_addCrossing_second (hb : b₁ ≠ b₂) (hi : i₁ ≠ i₂) (h21 : κ i₂ ≠ i₁) {a : Point}
    (h : Joins T.edge (.inr b₂) a) (ha : a ≠ .inr b₁) :
    Joins (addCrossing T κ hκ hκ' b₁ b₂ i₁ i₂ pos hP).edge a (.inl (T.numCrossings, κ i₂)) := by
  have e1 := extendEdge_extendEdge T.edge_edge hκ
  have f1 := extendEdge_ne T.edge_ne hκ'
  refine joins_detach_partner (detach_detach e1 _ _) (detach_ne f1 _ _) (x := .inr b₂)
    (y := .inl (Fin.last _, i₂)) (by simp) (h.extend.cut e1 (x := .inr b₁)
      (y := .inl (Fin.last _, i₁)) (fun h => hb (Sum.inr_injective h).symm) Sum.inr_ne_inl ha
        (h.ne_right i₁)) ((joins_extend i₂).cut e1 (x := .inr b₁) (y := .inl (Fin.last _, i₁))
          Sum.inl_ne_inr ?_ Sum.inl_ne_inr ?_)
  · exact fun h' => hi (congrArg Prod.snd (Sum.inl_injective h')).symm
  · exact fun h' => h21 (congrArg Prod.snd (Sum.inl_injective h'))

/-- The first end is joined to the new crossing. -/
theorem joins_addCrossing_end_first (hb : b₁ ≠ b₂) (hi : i₁ ≠ i₂) :
    Joins (addCrossing T κ hκ hκ' b₁ b₂ i₁ i₂ pos hP).edge (.inr b₁)
      (.inl (T.numCrossings, i₁)) := by
  have e1 := extendEdge_extendEdge T.edge_edge hκ
  have f1 := extendEdge_ne T.edge_ne hκ'
  refine (joins_detach e1 f1 (x := .inr b₁) (y := .inl (Fin.last _, i₁)) (by simp)).cut
    (detach_detach e1 _ _) (x := .inr b₂) (y := .inl (Fin.last _, i₂))
      (fun h => hb (Sum.inr_injective h)) Sum.inr_ne_inl Sum.inl_ne_inr ?_
  exact fun h' => hi (congrArg Prod.snd (Sum.inl_injective h'))

/-- The second end is joined to the new crossing. -/
theorem joins_addCrossing_end_second :
    Joins (addCrossing T κ hκ hκ' b₁ b₂ i₁ i₂ pos hP).edge (.inr b₂)
      (.inl (T.numCrossings, i₂)) :=
  joins_detach (detach_detach (extendEdge_extendEdge T.edge_edge hκ) _ _)
    (detach_ne (extendEdge_ne T.edge_ne hκ') _ _) (x := .inr b₂) (y := .inl (Fin.last _, i₂))
    (by simp)

/-- An arc that joined the two ends becomes a loop at the new crossing. -/
theorem joins_addCrossing_kink (hi : i₁ ≠ i₂) (h21 : κ i₂ ≠ i₁)
    (h : Joins T.edge (.inr b₁) (.inr b₂)) :
    Joins (addCrossing T κ hκ hκ' b₁ b₂ i₁ i₂ pos hP).edge (.inl (T.numCrossings, κ i₁))
      (.inl (T.numCrossings, κ i₂)) := by
  have e1 := extendEdge_extendEdge T.edge_edge hκ
  have f1 := extendEdge_ne T.edge_ne hκ'
  refine joins_detach_partner (detach_detach e1 _ _) (detach_ne f1 _ _) (x := .inr b₂)
    (y := .inl (Fin.last _, i₂)) (by simp) (joins_detach_partner e1 f1 (x := .inr b₁)
      (y := .inl (Fin.last _, i₁)) (by simp) h.extend (joins_extend i₁))
      ((joins_extend i₂).cut e1 (x := .inr b₁) (y := .inl (Fin.last _, i₁))
          Sum.inl_ne_inr ?_ Sum.inl_ne_inr ?_)
  · exact fun h' => hi (congrArg Prod.snd (Sum.inl_injective h')).symm
  · exact fun h' => h21 (congrArg Prod.snd (Sum.inl_injective h'))

end Crossing

section Bands

variable {p : Bool} {T : TangleB.PD 2 2} {a b : Point}

/-- A crossing on the right keeps the arcs that do not end at the right ends. -/
theorem Joins.hTwist (h : Joins T.edge a b) (ha₁ : a ≠ .inr endNE) (ha₂ : a ≠ .inr endSE)
    (hb₁ : b ≠ .inr endNE) (hb₂ : b ≠ .inr endSE) : Joins (hTwist p T).edge a b :=
  joins_addCrossing_of_joins T (by decide) (by decide) _ h ha₁ ha₂ hb₁ hb₂

/-- A crossing on top keeps the arcs that do not end at the top ends. -/
theorem Joins.vTwist (h : Joins T.edge a b) (ha₁ : a ≠ .inr endNW) (ha₂ : a ≠ .inr endNE)
    (hb₁ : b ≠ .inr endNW) (hb₂ : b ≠ .inr endNE) : Joins (vTwist p T).edge a b :=
  joins_addCrossing_of_joins T (by decide) (by decide) _ h ha₁ ha₂ hb₁ hb₂

/-- A horizontal band keeps the arcs that do not end at the right ends. -/
theorem Joins.iterate_hTwist (h : Joins T.edge a b) (ha₁ : a ≠ .inr endNE) (ha₂ : a ≠ .inr endSE)
    (hb₁ : b ≠ .inr endNE) (hb₂ : b ≠ .inr endSE) (n : ℕ) :
    Joins ((Diagram.hTwist p)^[n] T).edge a b := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.hTwist ha₁ ha₂ hb₁ hb₂

/-- A vertical band keeps the arcs that do not end at the top ends. -/
theorem Joins.iterate_vTwist (h : Joins T.edge a b) (ha₁ : a ≠ .inr endNW) (ha₂ : a ≠ .inr endNE)
    (hb₁ : b ≠ .inr endNW) (hb₂ : b ≠ .inr endNE) (n : ℕ) :
    Joins ((Diagram.vTwist p)^[n] T).edge a b := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.vTwist ha₁ ha₂ hb₁ hb₂

/-- A horizontal band of `n` crossings has `n` crossings. -/
theorem numCrossings_hTwist (n : ℕ) :
    ((Diagram.hTwist p)^[n] T).numCrossings = T.numCrossings + n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply']; exact congrArg (· + 1) ih

/-- A vertical band of `n` crossings has `n` crossings. -/
theorem numCrossings_vTwist (n : ℕ) :
    ((Diagram.vTwist p)^[n] T).numCrossings = T.numCrossings + n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply']; exact congrArg (· + 1) ih

/-- The right ends are joined to a crossing added on the right. -/
theorem joins_hTwist_ends (T : TangleB.PD 2 2) :
    Joins (Diagram.hTwist p T).edge (.inr endNE) (.inl (T.numCrossings, 3)) ∧
    Joins (Diagram.hTwist p T).edge (.inr endSE) (.inl (T.numCrossings, 2)) :=
  ⟨joins_addCrossing_end_first T (by decide) (by decide) _ (by decide) (by decide),
    joins_addCrossing_end_second T (by decide) (by decide) _⟩

/-- The top ends are joined to a crossing added on top. -/
theorem joins_vTwist_ends (T : TangleB.PD 2 2) :
    Joins (Diagram.vTwist p T).edge (.inr endNW) (.inl (T.numCrossings, 0)) ∧
    Joins (Diagram.vTwist p T).edge (.inr endNE) (.inl (T.numCrossings, 3)) :=
  ⟨joins_addCrossing_end_first T (by decide) (by decide) _ (by decide) (by decide),
    joins_addCrossing_end_second T (by decide) (by decide) _⟩

/-- The arcs that ended at the right ends now end at the crossing added on the right. -/
theorem joins_hTwist_arcs (h₁ : Joins T.edge (.inr endNE) a) (h₂ : Joins T.edge (.inr endSE) b)
    (ha : a ≠ .inr endSE) (hb : b ≠ .inr endNE) :
    Joins (Diagram.hTwist p T).edge a (.inl (T.numCrossings, 0)) ∧
    Joins (Diagram.hTwist p T).edge b (.inl (T.numCrossings, 1)) :=
  ⟨joins_addCrossing_first T (by decide) (by decide) _ (by decide) h₁ ha,
    joins_addCrossing_second T (by decide) (by decide) _ (by decide) (by decide) (by decide) h₂ hb⟩

/-- The arcs that ended at the top ends now end at the crossing added on top. -/
theorem joins_vTwist_arcs (h₁ : Joins T.edge (.inr endNW) a) (h₂ : Joins T.edge (.inr endNE) b)
    (ha : a ≠ .inr endNE) (hb : b ≠ .inr endNW) :
    Joins (Diagram.vTwist p T).edge a (.inl (T.numCrossings, 1)) ∧
    Joins (Diagram.vTwist p T).edge b (.inl (T.numCrossings, 2)) :=
  ⟨joins_addCrossing_first T (by decide) (by decide) _ (by decide) h₁ ha,
    joins_addCrossing_second T (by decide) (by decide) _ (by decide) (by decide) (by decide) h₂ hb⟩

/-- The right ends of a horizontal band of crossings, and the arcs between its crossings. -/
theorem joins_hTwist_chain (n : ℕ) :
    Joins ((Diagram.hTwist p)^[n + 1] T).edge (.inr endNE) (.inl (T.numCrossings + n, 3)) ∧
    Joins ((Diagram.hTwist p)^[n + 1] T).edge (.inr endSE) (.inl (T.numCrossings + n, 2)) ∧
    ∀ i < n, Joins ((Diagram.hTwist p)^[n + 1] T).edge (.inl (T.numCrossings + i, 3))
        (.inl (T.numCrossings + (i + 1), 0)) ∧
      Joins ((Diagram.hTwist p)^[n + 1] T).edge (.inl (T.numCrossings + i, 2))
        (.inl (T.numCrossings + (i + 1), 1)) := by
  induction n with
  | zero =>
    exact ⟨(joins_hTwist_ends T).1, (joins_hTwist_ends T).2,
      fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ n ih =>
    obtain ⟨k1, k2, k3⟩ := ih
    have l := joins_hTwist_ends (p := p) ((Diagram.hTwist p)^[n + 1] T)
    have l' := joins_hTwist_arcs (p := p) k1 k2 Sum.inl_ne_inr Sum.inl_ne_inr
    rw [numCrossings_hTwist] at l l'
    rw [Function.iterate_succ_apply']
    refine ⟨l.1, l.2, fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact ⟨(k3 i hi).1.hTwist Sum.inl_ne_inr Sum.inl_ne_inr Sum.inl_ne_inr Sum.inl_ne_inr,
        (k3 i hi).2.hTwist Sum.inl_ne_inr Sum.inl_ne_inr Sum.inl_ne_inr Sum.inl_ne_inr⟩
    · exact l'

/-- The top ends of a vertical band of crossings, and the arcs between its crossings. -/
theorem joins_vTwist_chain (n : ℕ) :
    Joins ((Diagram.vTwist p)^[n + 1] T).edge (.inr endNW) (.inl (T.numCrossings + n, 0)) ∧
    Joins ((Diagram.vTwist p)^[n + 1] T).edge (.inr endNE) (.inl (T.numCrossings + n, 3)) ∧
    ∀ i < n, Joins ((Diagram.vTwist p)^[n + 1] T).edge (.inl (T.numCrossings + i, 0))
        (.inl (T.numCrossings + (i + 1), 1)) ∧
      Joins ((Diagram.vTwist p)^[n + 1] T).edge (.inl (T.numCrossings + i, 3))
        (.inl (T.numCrossings + (i + 1), 2)) := by
  induction n with
  | zero =>
    exact ⟨(joins_vTwist_ends T).1, (joins_vTwist_ends T).2,
      fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ n ih =>
    obtain ⟨k1, k2, k3⟩ := ih
    have l := joins_vTwist_ends (p := p) ((Diagram.vTwist p)^[n + 1] T)
    have l' := joins_vTwist_arcs (p := p) k1 k2 Sum.inl_ne_inr Sum.inl_ne_inr
    rw [numCrossings_vTwist] at l l'
    rw [Function.iterate_succ_apply']
    refine ⟨l.1, l.2, fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact ⟨(k3 i hi).1.vTwist Sum.inl_ne_inr Sum.inl_ne_inr Sum.inl_ne_inr Sum.inl_ne_inr,
        (k3 i hi).2.vTwist Sum.inl_ne_inr Sum.inl_ne_inr Sum.inl_ne_inr Sum.inl_ne_inr⟩
    · exact l'

end Bands

/-- The tangle diagram of a horizontal band of `n` crossings and, on top of it, a vertical band of
`m` crossings. -/
def bands (p q : Bool) (n m : ℕ) : TangleB.PD 2 2 := (vTwist q)^[m] ((hTwist p)^[n] zeroTangle)

/-- The arcs of the diagram made of a horizontal band of the crossings `0`, …, `n - 1` and a
vertical band of the crossings `n`, …, `n + m - 1`. -/
inductive Arc (n m : ℕ) : ℕ × ZMod 4 → ℕ × ZMod 4 → Prop
  | symm {a b} : Arc n m a b → Arc n m b a
  | upper {i} : i + 1 < n → Arc n m (i, 3) (i + 1, 0)
  | lower {i} : i + 1 < n → Arc n m (i, 2) (i + 1, 1)
  | left {j} : j + 1 < m → Arc n m (n + j, 0) (n + (j + 1), 1)
  | right {j} : j + 1 < m → Arc n m (n + j, 3) (n + (j + 1), 2)
  | northWest : 0 < n → 0 < m → Arc n m (0, 0) (n, 1)
  | northEast : 0 < n → 0 < m → Arc n m (n - 1, 3) (n, 2)
  | southWest : 0 < n → 0 < m → Arc n m (0, 1) (n + (m - 1), 0)
  | southEast : 0 < n → 0 < m → Arc n m (n - 1, 2) (n + (m - 1), 3)
  | west : 0 < n → m = 0 → Arc n m (0, 0) (0, 1)
  | east : 0 < n → m = 0 → Arc n m (n - 1, 3) (n - 1, 2)
  | south : n = 0 → 0 < m → Arc n m (0, 1) (0, 2)
  | north : n = 0 → 0 < m → Arc n m (m - 1, 0) (m - 1, 3)

/-- The pairing of the darts of a link diagram joins `a` to `b`. -/
def Meets (D : PD) (a b : ℕ × ZMod 4) : Prop :=
  ∃ x : D.Dart, (x.1.val, x.2) = a ∧ ((D.edge x).1.val, (D.edge x).2) = b

/-- An arc of a link diagram may be followed backwards. -/
theorem Meets.symm {D : PD} {a b : ℕ × ZMod 4} (h : Meets D a b) : Meets D b a := by
  obtain ⟨x, rfl, rfl⟩ := h
  exact ⟨D.edge x, rfl, by rw [D.edge_edge]⟩

section Closure

variable {T : TangleB.PD 2 2} {a b : ℕ × ZMod 4}

/-- An arc that is left when the ends of a tangle diagram are cut off is an arc of the closure. -/
theorem meets_denominator (h : Joins (detach (detach T.edge (.inr endNW) (.inr endSW))
    (.inr endNE) (.inr endSE)) (.inl a) (.inl b)) : Meets (denominator T) a b := by
  obtain ⟨⟨c, i⟩ | e, hx, hy⟩ := h
  · refine ⟨(c, i), Sum.inl_injective hx, ?_⟩
    rw [detach_detach_inl T (by decide)] at hy
    exact Sum.inl_injective hy
  · exact absurd hx Sum.inr_ne_inl

/-- The arcs between crossings are arcs of the closure. -/
theorem meets_of_joins (h : Joins T.edge (.inl a) (.inl b)) : Meets (denominator T) a b :=
  meets_denominator ((h.cut T.edge_edge (x := .inr endNW) (y := .inr endSW) Sum.inl_ne_inr
    Sum.inl_ne_inr Sum.inl_ne_inr Sum.inl_ne_inr).cut (detach_detach T.edge_edge _ _)
      (x := .inr endNE) (y := .inr endSE) Sum.inl_ne_inr Sum.inl_ne_inr Sum.inl_ne_inr
        Sum.inl_ne_inr)

/-- The arcs that end at the two left ends are joined in the closure. -/
theorem meets_of_left (h₁ : Joins T.edge (.inr endNW) (.inl a))
    (h₂ : Joins T.edge (.inr endSW) (.inl b)) : Meets (denominator T) a b :=
  meets_denominator ((joins_detach_partner T.edge_edge T.edge_ne (x := .inr endNW)
    (y := .inr endSW) (by simp) h₁ h₂).cut (detach_detach T.edge_edge _ _)
      (x := .inr endNE) (y := .inr endSE) Sum.inl_ne_inr Sum.inl_ne_inr Sum.inl_ne_inr
        Sum.inl_ne_inr)

/-- The arcs that end at the two right ends are joined in the closure. -/
theorem meets_of_right (h₁ : Joins T.edge (.inr endNE) (.inl a))
    (h₂ : Joins T.edge (.inr endSE) (.inl b)) : Meets (denominator T) a b :=
  meets_denominator (joins_detach_partner (detach_detach T.edge_edge _ _)
    (detach_ne T.edge_ne _ _) (x := .inr endNE) (y := .inr endSE) (by simp)
    (h₁.cut T.edge_edge (x := .inr endNW) (y := .inr endSW) (by simp) (by simp)
      Sum.inl_ne_inr Sum.inl_ne_inr) (h₂.cut T.edge_edge (x := .inr endNW) (y := .inr endSW)
        (by simp) (by simp) Sum.inl_ne_inr Sum.inl_ne_inr))

/-- If an arc joins the two bottom ends, the arcs that end at the top ends are joined in the
closure. -/
theorem meets_of_bottom (h₁ : Joins T.edge (.inr endNW) (.inl a))
    (h₂ : Joins T.edge (.inr endNE) (.inl b)) (h : Joins T.edge (.inr endSW) (.inr endSE)) :
    Meets (denominator T) a b :=
  (meets_denominator (joins_detach_partner (detach_detach T.edge_edge _ _)
    (detach_ne T.edge_ne _ _) (x := .inr endNE) (y := .inr endSE) (by simp)
    (h₂.cut T.edge_edge (x := .inr endNW) (y := .inr endSW) (by simp) (by simp)
      Sum.inl_ne_inr Sum.inl_ne_inr) ((joins_detach_partner T.edge_edge T.edge_ne
        (x := .inr endNW) (y := .inr endSW) (by simp) h₁ h).symm
          (detach_detach T.edge_edge _ _)))).symm

end Closure

/-- The arcs of a horizontal band of crossings. -/
theorem joins_horizontal (p : Bool) (n : ℕ) :
    Joins ((hTwist p)^[n + 1] zeroTangle).edge (.inr endNW) (.inl (0, 0)) ∧
    Joins ((hTwist p)^[n + 1] zeroTangle).edge (.inr endSW) (.inl (0, 1)) ∧
    Joins ((hTwist p)^[n + 1] zeroTangle).edge (.inr endNE) (.inl (n, 3)) ∧
    Joins ((hTwist p)^[n + 1] zeroTangle).edge (.inr endSE) (.inl (n, 2)) ∧
    ∀ i < n, Joins ((hTwist p)^[n + 1] zeroTangle).edge (.inl (i, 3)) (.inl (i + 1, 0)) ∧
      Joins ((hTwist p)^[n + 1] zeroTangle).edge (.inl (i, 2)) (.inl (i + 1, 1)) := by
  have h0 := joins_hTwist_arcs (p := p) (T := zeroTangle) (a := .inr endNW) (b := .inr endSW)
    ⟨.inr endNE, rfl, rfl⟩ ⟨.inr endSE, rfl, rfl⟩ (by decide) (by decide)
  have h := joins_hTwist_chain (p := p) (T := zeroTangle) n
  simp only [show zeroTangle.numCrossings = 0 from rfl, zero_add] at h h0
  refine ⟨?_, ?_, h⟩ <;> rw [Function.iterate_succ_apply]
  · exact h0.1.iterate_hTwist (by decide) (by decide) Sum.inl_ne_inr Sum.inl_ne_inr n
  · exact h0.2.iterate_hTwist (by decide) (by decide) Sum.inl_ne_inr Sum.inl_ne_inr n

/-- The listed arcs are arcs of the closure of the two bands. -/
theorem Arc.meets {p q : Bool} {n m : ℕ} {a b : ℕ × ZMod 4} (h : Arc n m a b) :
    Meets (denominator (bands p q n m)) a b := by
  have old {T : TangleB.PD 2 2} {a b} (h : Joins T.edge (.inl a) (.inl b)) (m : ℕ) :
      Joins ((vTwist q)^[m] T).edge (.inl a) (.inl b) :=
    h.iterate_vTwist Sum.inl_ne_inr Sum.inl_ne_inr Sum.inl_ne_inr Sum.inl_ne_inr m
  have hn : ((hTwist p)^[n] zeroTangle).numCrossings = n :=
    (numCrossings_hTwist n).trans (Nat.zero_add n)
  induction h with
  | symm _ ih => exact ih.symm
  | @upper i hi =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.ne_zero_of_lt hi)
    exact meets_of_joins (old ((joins_horizontal p n).2.2.2.2 i (Nat.lt_of_succ_lt_succ hi)).1 m)
  | @lower i hi =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.ne_zero_of_lt hi)
    exact meets_of_joins (old ((joins_horizontal p n).2.2.2.2 i (Nat.lt_of_succ_lt_succ hi)).2 m)
  | @left j hj =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.ne_zero_of_lt hj)
    have := (joins_vTwist_chain (p := q) (T := (hTwist p)^[n] zeroTangle) m).2.2 j
      (Nat.lt_of_succ_lt_succ hj)
    rw [hn] at this
    exact meets_of_joins this.1
  | @right j hj =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.ne_zero_of_lt hj)
    have := (joins_vTwist_chain (p := q) (T := (hTwist p)^[n] zeroTangle) m).2.2 j
      (Nat.lt_of_succ_lt_succ hj)
    rw [hn] at this
    exact meets_of_joins this.2
  | northWest h1 h2 =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero h1.ne'
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero h2.ne'
    obtain ⟨k1, -, k3, -⟩ := joins_horizontal p n
    have := joins_vTwist_arcs (p := q) k1 k3 Sum.inl_ne_inr Sum.inl_ne_inr
    rw [hn] at this
    exact meets_of_joins (old this.1 m)
  | northEast h1 h2 =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero h1.ne'
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero h2.ne'
    obtain ⟨k1, -, k3, -⟩ := joins_horizontal p n
    have := joins_vTwist_arcs (p := q) k1 k3 Sum.inl_ne_inr Sum.inl_ne_inr
    rw [hn] at this
    exact meets_of_joins (old this.2 m)
  | southWest h1 h2 =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero h1.ne'
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero h2.ne'
    have := (joins_vTwist_chain (p := q) (T := (hTwist p)^[n + 1] zeroTangle) m).1
    rw [hn] at this
    exact (meets_of_left this ((joins_horizontal p n).2.1.iterate_vTwist (by simp) (by simp)
      Sum.inl_ne_inr Sum.inl_ne_inr (m + 1))).symm
  | southEast h1 h2 =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero h1.ne'
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero h2.ne'
    have := (joins_vTwist_chain (p := q) (T := (hTwist p)^[n + 1] zeroTangle) m).2.1
    rw [hn] at this
    exact (meets_of_right this ((joins_horizontal p n).2.2.2.1.iterate_vTwist (by simp) (by simp)
      Sum.inl_ne_inr Sum.inl_ne_inr (m + 1))).symm
  | west h1 h2 =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero h1.ne'
    subst h2
    exact meets_of_left (joins_horizontal p n).1 (joins_horizontal p n).2.1
  | east h1 h2 =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero h1.ne'
    subst h2
    exact meets_of_right (joins_horizontal p n).2.2.1 (joins_horizontal p n).2.2.2.1
  | south h1 h2 =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero h2.ne'
    subst h1
    exact meets_of_joins (old (T := vTwist q zeroTangle) (joins_addCrossing_kink zeroTangle
      (by decide) (by decide) _ (by decide) (by decide) ⟨.inr endNW, rfl, rfl⟩) m)
  | north h1 h2 =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero h2.ne'
    subst h1
    obtain ⟨k1, k2, -⟩ := joins_vTwist_chain (p := q) (T := zeroTangle) m
    rw [show zeroTangle.numCrossings = 0 from rfl, Nat.zero_add] at k1 k2
    exact meets_of_bottom k1 k2 (Joins.iterate_vTwist (T := zeroTangle) (b := .inr endSE)
      ⟨.inr endSW, rfl, rfl⟩ (by simp) (by simp) (by simp) (by simp) (m + 1))

/-- The quarter turn that exchanges the two bands. -/
def turn (n m : ℕ) (d : ℕ × ZMod 4) : ℕ × ZMod 4 :=
  if d.1 < n then (m + d.1, d.2 + 1) else (d.1 - n, d.2 + 3)

/-- The quarter turn puts the horizontal band on top. -/
theorem turn_of_lt {n m c : ℕ} (h : c < n) (i : ZMod 4) : turn n m (c, i) = (m + c, i + 1) :=
  if_pos h

/-- The quarter turn makes the vertical band horizontal. -/
theorem turn_add {n m : ℕ} (j : ℕ) (i : ZMod 4) : turn n m (n + j, i) = (j, i + 3) := by
  simp [turn]

/-- A quarter turn carries the listed arcs to listed arcs. -/
theorem Arc.turn {n m : ℕ} {a b : ℕ × ZMod 4} (h : Arc n m a b) :
    Arc m n (turn n m a) (turn n m b) := by
  induction h with
  | symm _ ih => exact ih.symm
  | upper hi => rw [turn_of_lt (Nat.lt_of_succ_lt hi), turn_of_lt hi]; exact .left hi
  | lower hi => rw [turn_of_lt (Nat.lt_of_succ_lt hi), turn_of_lt hi]; exact .right hi
  | left hj => rw [turn_add, turn_add]; exact .upper hj
  | right hj => rw [turn_add, turn_add]; exact .lower hj
  | northWest h1 h2 =>
    rw [turn_of_lt h1]; exact (turn_add (n := n) (m := m) 0 1) ▸ (Arc.northWest h2 h1).symm
  | northEast h1 h2 =>
    rw [turn_of_lt (Nat.sub_one_lt h1.ne')]
    exact (turn_add (n := n) (m := m) 0 2) ▸ (Arc.southWest h2 h1).symm
  | southWest h1 h2 => rw [turn_of_lt h1, turn_add]; exact (Arc.northEast h2 h1).symm
  | southEast h1 h2 =>
    rw [turn_of_lt (Nat.sub_one_lt h1.ne'), turn_add]; exact (Arc.southEast h2 h1).symm
  | west h1 h2 => subst h2; rw [turn_of_lt h1, turn_of_lt h1]; exact .south rfl h1
  | east h1 h2 =>
    subst h2
    rw [turn_of_lt (Nat.sub_one_lt h1.ne'), turn_of_lt (Nat.sub_one_lt h1.ne'), Nat.zero_add]
    exact .north rfl h1
  | south h1 h2 => subst h1; exact .west h2 rfl
  | north h1 h2 => subst h1; exact .east h2 rfl

/-- Every dart of the horizontal band is an end of a listed arc. -/
theorem exists_arc_of_lt {n m c : ℕ} (hc : c < n) : ∀ i : ZMod 4, ∃ b, Arc n m (c, i) b := by
  have h0 : 0 < n := Nat.zero_lt_of_lt hc
  have h1 : (∃ b, Arc n m (c, 0) b) ∧ ∃ b, Arc n m (c, 1) b := by
    rcases c with _ | c
    · rcases Nat.eq_zero_or_pos m with hm | hm
      · exact ⟨⟨_, .west h0 hm⟩, _, (Arc.west h0 hm).symm⟩
      · exact ⟨⟨_, .northWest h0 hm⟩, _, .southWest h0 hm⟩
    · exact ⟨⟨_, (Arc.upper hc).symm⟩, _, (Arc.lower hc).symm⟩
  have h2 : (∃ b, Arc n m (c, 2) b) ∧ ∃ b, Arc n m (c, 3) b := by
    rcases Nat.lt_or_ge (c + 1) n with h | h
    · exact ⟨⟨_, .lower h⟩, _, .upper h⟩
    · obtain rfl : c = n - 1 := by omega
      rcases Nat.eq_zero_or_pos m with hm | hm
      · exact ⟨⟨_, (Arc.east h0 hm).symm⟩, _, .east h0 hm⟩
      · exact ⟨⟨_, .southEast h0 hm⟩, _, .northEast h0 hm⟩
  intro i
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by revert i; decide
  rcases this with rfl | rfl | rfl | rfl
  exacts [h1.1, h1.2, h2.1, h2.2]

/-- Every dart is an end of a listed arc. -/
theorem exists_arc {n m c : ℕ} (hc : c < n + m) (i : ZMod 4) : ∃ b, Arc n m (c, i) b := by
  rcases Nat.lt_or_ge c n with h | h
  · exact exists_arc_of_lt h i
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
    have hc' : c < m := by omega
    obtain ⟨b, hb⟩ := exists_arc_of_lt (m := n) hc' (i + 3)
    have := hb.turn
    rw [turn_of_lt hc', add_assoc, show (3 + 1 : ZMod 4) = 0 from rfl, add_zero] at this
    exact ⟨_, this⟩

/-- The two kinds of crossings of the two bands. -/
theorem oddOver_bands (p q : Bool) (n m : ℕ) :
    ∀ c, (bands p q n m).oddOver c = if c.val < n then p else q := by
  have h1 : ∀ c, ((hTwist p)^[n] zeroTangle).oddOver c = p := by
    induction n with
    | zero => exact fun c => c.elim0
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      intro c
      change (if h : c.val < _ then _ else p) = p
      split_ifs with h
      · exact ih _
      · rfl
  have hn : ((hTwist p)^[n] zeroTangle).numCrossings = n :=
    (numCrossings_hTwist n).trans (Nat.zero_add n)
  induction m with
  | zero => exact fun c => (h1 c).trans (if_pos (c.isLt.trans_eq hn)).symm
  | succ m ih =>
    rw [bands, Function.iterate_succ_apply']
    intro c
    change (if h : c.val < _ then _ else q) = _
    split_ifs with h h' h'
    · exact (ih _).trans (if_pos h')
    · exact (ih _).trans (if_neg h')
    · rw [numCrossings_vTwist, hn] at h
      omega
    · rfl

/-- An arc from an end to a crossing does not run to another end. -/
theorem Joins.ne_inr {n : ℕ}
    {σ : (Fin n × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2) → (Fin n × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2)}
    {e : Fin 2 ⊕ Fin 2} {d : ℕ × ZMod 4} (h : Joins σ (.inr e) (.inl d)) (e' : Fin 2 ⊕ Fin 2) :
    σ (.inr e) ≠ .inr e' := by
  obtain ⟨x, hx, hd⟩ := h
  obtain rfl : x = .inr e := point_injective hx
  rintro h
  rw [h] at hd
  exact Sum.inr_ne_inl hd

/-- The closure of two bands with at least one crossing has no round component. -/
theorem loops_bands (p q : Bool) {n m : ℕ} (h : 0 < n + m) :
    (denominator (bands p q n m)).loops = 0 := by
  have h0 : (bands p q n m).loops = 0 := by
    have h1 : ((hTwist p)^[n] zeroTangle).loops = 0 := by
      clear h
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply']; exact ih
    clear h
    induction m with
    | zero => exact h1
    | succ m ih => rw [bands, Function.iterate_succ_apply']; exact ih
  obtain ⟨d, d', h1, h2⟩ : ∃ d d', Joins (bands p q n m).edge (.inr endNW) (.inl d) ∧
      Joins (bands p q n m).edge (.inr endNE) (.inl d') := by
    rcases m with _ | m
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero h.ne'
      exact ⟨_, _, (joins_horizontal p n).1, (joins_horizontal p n).2.2.1⟩
    · exact ⟨_, _, (joins_vTwist_chain m).1, (joins_vTwist_chain m).2.1⟩
  change (bands p q n m).loops + (if _ then 1 else 0) + (if _ then 1 else 0) = 0
  rw [h0, if_neg (h1.ne_inr _), if_neg]
  exact (h2.cut (TangleB.PD.edge_edge _) (x := .inr endNW) (y := .inr endSW) (by simp) (by simp)
      Sum.inl_ne_inr Sum.inl_ne_inr).ne_inr _

/-- The partner of a dart in a link diagram is the other end of its arc. -/
theorem Meets.edge_eq {D : PD} {x : D.Dart} {b : ℕ × ZMod 4} (h : Meets D (x.1.val, x.2) b) :
    ((D.edge x).1.val, (D.edge x).2) = b := by
  obtain ⟨y, hy, rfl⟩ := h
  obtain rfl : y = x := Prod.ext (Fin.ext (Prod.mk.inj hy).1) (Prod.mk.inj hy).2
  rfl

/-- The upper strands of the closure of the two bands. -/
theorem isOver_bands (p q : Bool) (n m : ℕ) (c : (denominator (bands p q n m)).Crossing)
    (i : ZMod 4) : (denominator (bands p q n m)).isOver (c, i) =
      (decide (i = 1 ∨ i = 3) == if c.val < n then p else q) :=
  congrArg (decide (i = 1 ∨ i = 3) == ·) (oddOver_bands p q n m c)

/-- A quarter turn exchanges the two bands. -/
theorem iso_bands {p q p' q' : Bool} {n m : ℕ} (hp : 0 < n → q' = !p) (hq : 0 < m → p' = !q) :
    (denominator (bands p q n m)).Iso (denominator (bands p' q' m n)) := by
  have hn (p q : Bool) (n m : ℕ) : (denominator (bands p q n m)).numCrossings = n + m :=
    (numCrossings_vTwist m).trans
      (congrArg (· + m) ((numCrossings_hTwist n).trans (Nat.zero_add n)))
  let e := (finCongr (hn p q n m)).trans (finAddFlip.trans (finCongr (hn p' q' m n).symm))
  let r : (denominator (bands p q n m)).Crossing → ZMod 4 := fun c => if c.val < n then 1 else 3
  have he (c : (denominator (bands p q n m)).Crossing) (i : ZMod 4) :
      ((e c).val, i + r c) = turn n m (c.val, i) := by
    have hc : c.val < n + m := c.isLt.trans_eq (hn p q n m)
    unfold turn
    split_ifs with h
    · exact Prod.ext (congrArg Fin.val (finAddFlip_apply_mk_left h hc))
        (congrArg (i + ·) (if_pos h))
    · exact Prod.ext (congrArg Fin.val (finAddFlip_apply_mk_right (Nat.le_of_not_lt h) hc))
        (congrArg (i + ·) (if_neg h))
  refine ⟨?_, e, r, fun c i => ?_, fun c i => ?_⟩
  · rcases Nat.eq_zero_or_pos (n + m) with h | h
    · obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp h
      rfl
    · rw [loops_bands p q h, loops_bands p' q' (by omega)]
  · obtain ⟨b, hb⟩ := exists_arc (c.isLt.trans_eq (hn p q n m)) i
    have h1 := (hb.meets (p := p) (q := q)).edge_eq (x := (c, i))
    have h2 := hb.turn.meets (p := p') (q := q')
    rw [← he] at h2
    have h3 := h2.edge_eq (x := (e c, i + r c))
    rw [← h1, ← he] at h3
    exact Prod.ext (Fin.ext (Prod.mk.inj h3).1) (Prod.mk.inj h3).2
  · have hc : c.val < n + m := c.isLt.trans_eq (hn p q n m)
    have h1 := he c i
    have key : ∀ (t : Bool) (i : ZMod 4), (decide (i + 1 = 1 ∨ i + 1 = 3) == !t) =
        (decide (i = 1 ∨ i = 3) == t) ∧ (decide (i + 3 = 1 ∨ i + 3 = 3) == !t) =
        (decide (i = 1 ∨ i = 3) == t) := by decide
    rw [isOver_bands, isOver_bands]
    unfold turn at h1
    split_ifs at h1 with h
    · rw [(Prod.mk.inj h1).1, (Prod.mk.inj h1).2, if_neg (by omega), if_pos h, hp (by omega)]
      exact (key p i).1
    · rw [(Prod.mk.inj h1).1, (Prod.mk.inj h1).2, if_pos (by dsimp only; omega), if_neg h,
        hq (by omega)]
      exact (key q i).2

/-- Diagrams of two bands with the same numbers of crossings, in which the hands of the two bands
are opposite, are mirror images of each other. -/
theorem iso_mirror_bands {p q p' q' : Bool} {n m : ℕ} (hp : 0 < n → p' = !p)
    (hq : 0 < m → q' = !q) :
    (denominator (bands p q n m)).mirror.Iso (denominator (bands p' q' n m)) := by
  have hn (p q : Bool) (n m : ℕ) : (denominator (bands p q n m)).numCrossings = n + m :=
    (numCrossings_vTwist m).trans
      (congrArg (· + m) ((numCrossings_hTwist n).trans (Nat.zero_add n)))
  refine ⟨?_, finCongr ((hn p q n m).trans (hn p' q' n m).symm), 0, fun c i => ?_, fun c i => ?_⟩
  · rcases Nat.eq_zero_or_pos (n + m) with h | h
    · obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp h
      rfl
    · exact (loops_bands p q h).trans (loops_bands p' q' h).symm
  · obtain ⟨b, hb⟩ := exists_arc (c.isLt.trans_eq (hn p q n m)) i
    have h1 := (hb.meets (p := p) (q := q)).edge_eq (x := (c, i))
    have h2 := (hb.meets (p := p') (q := q')).edge_eq
      (x := (finCongr ((hn p q n m).trans (hn p' q' n m).symm) c, i))
    rw [← h1] at h2
    simp only [Pi.zero_apply, add_zero]
    exact Prod.ext (Fin.ext (Prod.mk.inj h2).1) (Prod.mk.inj h2).2
  · have hc : c.val < n + m := c.isLt.trans_eq (hn p q n m)
    refine (isOver_bands p' q' n m _ _).trans
      (Eq.trans ?_ (congrArg (!·) (isOver_bands p q n m c i)).symm)
    have key : ∀ t t' : Bool, (t == !t') = !(t == t') := by decide
    rw [Pi.zero_apply, add_zero]
    change (_ == if c.val < n then p' else q') = _
    split_ifs with h
    · rw [hp (by omega), key]
    · rw [hq (by omega), key]

section Knots

open Knot
open scoped Manifold

/-- The diagram of `J(k, l)` is the closure of a horizontal band of `|l|` crossings and a vertical
band of `|k|` crossings. -/
theorem doubleTwistDiagram_eq (k l : ℤ) : doubleTwistDiagram k l =
    denominator (bands (decide (l < 0)) (decide (0 < k)) l.natAbs k.natAbs) := by
  have h : doubleTwistDiagram k l =
    denominator (bands (decide (0 < -l)) (decide (0 < k)) (-l).natAbs k.natAbs) := rfl
  rw [h, Int.natAbs_neg]
  simp only [Left.neg_pos_iff]

/-- The diagram of `J(k, l)`, turned by a right angle, is the diagram of `J(l, k)`. -/
theorem iso_doubleTwistDiagram_swap (k l : ℤ) :
    (doubleTwistDiagram k l).Iso (doubleTwistDiagram l k) := by
  rw [doubleTwistDiagram_eq, doubleTwistDiagram_eq]
  exact iso_bands (fun h => by rw [← decide_not]; congr 1; apply propext; omega)
    (fun h => by rw [← decide_not]; congr 1; apply propext; omega)

/-- The mirror image of the diagram of `J(k, l)` is the diagram of `J(-k, -l)`: a mirror turns
right-handed half twists into left-handed ones. -/
theorem iso_mirror_doubleTwistDiagram (k l : ℤ) :
    (doubleTwistDiagram k l).mirror.Iso (doubleTwistDiagram (-k) (-l)) := by
  rw [doubleTwistDiagram_eq, doubleTwistDiagram_eq, Int.natAbs_neg, Int.natAbs_neg]
  exact iso_mirror_bands (fun h => by rw [← decide_not]; congr 1; apply propext; omega)
    (fun h => by rw [← decide_not]; congr 1; apply propext; omega)

/-- **The two boxes of a double twist link may be exchanged.**  A link is `J(k, l)` exactly when it
is `J(l, k)`. -/
theorem isDoubleTwist_comm (k l : ℤ) {n : ℕ}
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    IsDoubleTwist k l K ↔ IsDoubleTwist l k K := by
  have key {k l : ℤ} (h : IsDoubleTwist k l K) : IsDoubleTwist l k K := by
    obtain ⟨o, L, hL, D, hD, hDL⟩ := h
    obtain ⟨o', ho'⟩ := hD.of_iso (iso_doubleTwistDiagram_swap k l)
    exact ⟨o', L, hL, D, ho', hDL⟩
  exact ⟨key, key⟩

end Knots

end Checks.DoubleTwist
