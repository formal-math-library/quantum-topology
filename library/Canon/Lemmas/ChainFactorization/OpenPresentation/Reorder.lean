/-
Reordering the items of a cell changes its value by the Koszul sign.
-/
import Canon.Lemmas.ChainFactorization.Cellular.PermSurface
import Canon.Lemmas.ChainFactorization.OpenPresentation.DiscAbsorbers

/-!
# The value of a reordered cell

In a surface without closed boundaries every item either emits, absorbs, or is an incoming
boundary of degree zero, so exchanging neighbouring items, and hence neighbouring blocks of
items, multiplies the value by the Koszul sign.

## Main results

* `CellList.IsNodal.value_exchange`, `CellList.IsNodal.value_block_swap`.
-/

universe w u v

namespace ChainFactorization

open UnitalExtendedCalabiYau UnitalExtendedCalabiYau.Emitter UnitalExtendedCalabiYau.Absorber

namespace UnitalExtendedCalabiYau

variable {Λ : Type u} {ι : Type*} {K : Type w} [CommRing K] {dim : ℤ}
  {Φ : UnitalExtendedCalabiYau.{w, u, v} K Λ dim} {lab : ι → Λ × Λ} {X : Type*}

/-- The degree of an operation that may be absent. -/
def optDeg {A : Type*} (deg : A → ℤ) (o : Option A) : ℤ := (o.map deg).getD 0

/-- Exchanging two members of the list from which emitters are taken. -/
theorem emitsLike_filterMap_swap (f : X → Option (Emitter Φ lab)) (pre post : List X) (x y : X)
    (h : ∀ c c', f x = some c → f y = some c' → c'.Commutes c) :
    EmitsLike ((pre ++ x :: y :: post).filterMap f)
      (optDeg Emitter.deg (f y) * optDeg Emitter.deg (f x))
      ((pre ++ y :: x :: post).filterMap f) := by
  simp only [List.filterMap_append, List.filterMap_cons]
  refine EmitsLike.prepend ?_ _
  rcases hx : f x with _ | c <;> rcases hy : f y with _ | c'
  all_goals first
    | exact emitsLike_swap (h c c' hx hy) _
    | (simp only [optDeg, Option.map_none, Option.getD_none, mul_zero, zero_mul]
       exact EmitsLike.refl _)

/-- Exchanging two members of the list from which absorbers are taken. -/
theorem absorbsLike_filterMap_swap (f : X → Option (Absorber Φ lab)) (pre post : List X) (x y : X)
    (h : ∀ c c', f x = some c → f y = some c' → c.Commutes c') :
    AbsorbsLike ((pre ++ x :: y :: post).filterMap f)
      (optDeg Absorber.deg (f x) * optDeg Absorber.deg (f y))
      ((pre ++ y :: x :: post).filterMap f) := by
  simp only [List.filterMap_append, List.filterMap_cons]
  refine AbsorbsLike.prepend ?_ _
  rcases hx : f x with _ | c <;> rcases hy : f y with _ | c'
  all_goals first
    | exact absorbsLike_swap (h c c' hx hy) _
    | (simp only [optDeg, Option.map_none, Option.getD_none, mul_zero, zero_mul]
       exact AbsorbsLike.refl _)

end UnitalExtendedCalabiYau

namespace CellItem

variable {L : Type u} {W CI OI OO : Type}

/-- The degree of an item as an emission. -/
def emitDegree (d : ℤ) : CellItem L W CI OI OO → ℤ
  | .edge a b => (CellItem.edge a b : CellItem L W CI OI OO).degree d
  | .openOut o b => (CellItem.openOut o b : CellItem L W CI OI OO).degree d
  | _ => 0

/-- The degree of an item as an absorption. -/
def absorbDegree (d : ℤ) : CellItem L W CI OI OO → ℤ
  | .disc w => (CellItem.disc w : CellItem L W CI OI OO).degree d
  | .freeDisc l => (CellItem.freeDisc l : CellItem L W CI OI OO).degree d
  | _ => 0

end CellItem

namespace CellList

variable {L : Type u} {d : ℤ} {W CI OI OO : Type}

/-- The degree of the discs, item by item. -/
theorem discDegree_cons (x : CellItem L W CI OI OO) (t : List (CellItem L W CI OI OO)) :
    discDegree d (x :: t) = x.absorbDegree d + discDegree d t := by
  cases x <;> rfl

/-- The sign exponent, item by item. -/
theorem phaseExp_cons (x : CellItem L W CI OI OO) (t : List (CellItem L W CI OI OO)) :
    phaseExp d (x :: t) = x.emitDegree d * discDegree d t + phaseExp d t := by
  cases x <;> simp [phaseExp, CellItem.emitDegree]

/-- The degree of the discs is additive. -/
theorem discDegree_append (s t : List (CellItem L W CI OI OO)) :
    discDegree d (s ++ t) = discDegree d s + discDegree d t := by
  induction s with
  | nil => simp [discDegree]
  | cons x s ih => rw [List.cons_append, discDegree_cons, discDegree_cons, ih]; ring

/-- The change of the sign exponent when two items change places. -/
theorem phaseExp_exchange (pre post : List (CellItem L W CI OI OO)) (x y) :
    phaseExp d (pre ++ x :: y :: post) - phaseExp d (pre ++ y :: x :: post) =
      x.emitDegree d * y.absorbDegree d - y.emitDegree d * x.absorbDegree d := by
  induction pre with
  | nil =>
    simp only [List.nil_append, phaseExp_cons, discDegree_cons]
    ring
  | cons z pre ih =>
    rw [List.cons_append, List.cons_append, phaseExp_cons, phaseExp_cons]
    have h : discDegree d (pre ++ x :: y :: post) = discDegree d (pre ++ y :: x :: post) := by
      simp only [discDegree_append, discDegree_cons]
      ring
    rw [h, ← ih]
    ring

variable {K : Type w} [CommRing K] {dim : ℤ} {α β : OpenClosedBoundary L}
  {Φ : UnitalExtendedCalabiYau.{w, u, v} K L dim} {l l' : CellList α β}

namespace IsNodal

variable (hl : l.IsNodal)
include hl

/-- Two surfaces with the same tags at the slots have the same intervals at them. -/
theorem intervalAt_eq_of_slotTags (hα : α.numClosed = 0) (hl' : l'.IsNodal)
    (hp : l.slotTags.Perm l'.slotTags) : l'.intervalAt = l.intervalAt := by
  funext a
  have key : ∀ (m m' : CellList α β), m'.IsNodal → m.slotTags.Perm m'.slotTags →
      ∀ i, m.intervalAt a = some i → m'.intervalAt a = some i := by
    intro m m' hm' hmm i hi
    refine hm'.intervalAt_of_mem hα (hmm.mem_iff.1 ?_)
    rw [intervalAt, Option.map_eq_some_iff] at hi
    obtain ⟨t, ht, rfl⟩ := hi
    have h := List.find?_some ht
    simp only [decide_eq_true_eq] at h
    rw [← h]
    exact List.mem_of_find?_eq_some ht
  rcases h : l.intervalAt a with _ | i
  · rcases h' : l'.intervalAt a with _ | i
    · rfl
    · rw [key l' l hl hp.symm i h'] at h
      exact absurd h (by simp)
  · exact key l l' hl' hp i h

/-- Reordering keeps the intervals at the slots. -/
theorem intervalAt_eq_of_perm (hα : α.numClosed = 0) (p : l.Perm l') :
    l'.intervalAt = l.intervalAt :=
  hl.intervalAt_eq_of_slotTags hα (hl.of_perm p) (p.flatMap_right _)

/-- Reordering keeps the tags of the incoming boundaries. -/
theorem inTags_eq_of_perm (p : l.Perm l') : l'.inTags = l.inTags := by
  refine List.map_congr_left fun o _ => ?_
  obtain ⟨⟨o', a⟩, ha, rfl⟩ := List.mem_map.1 (hl.openIn_perm.mem_iff.2 (List.mem_finRange o))
  obtain ⟨x, hx, hxa⟩ := List.mem_filterMap.1 ha
  cases x <;> simp [CellItem.openInIndex] at hxa
  obtain ⟨rfl, rfl⟩ := hxa
  rw [(hl.of_perm p).lookup_openIn (p.mem_iff.1 hx), hl.lookup_openIn hx]

/-- The degree of the emission of an item. -/
theorem optDeg_emitter (hα : α.numClosed = 0) {x} (hx : x ∈ l) :
    optDeg Emitter.deg (CellItem.emitter Φ l.intervalAt x) = x.emitDegree dim := by
  cases x with
  | edge a b =>
    obtain ⟨p, q, hpq, -⟩ := hl.exists_intervalAt hα
      (hl.end_mem_slots hx (a := b) (by simp [CellItem.ends]))
    simp [CellItem.emitter, hpq, optDeg, copair, Emitter.ofDisc, Disc.deg, CellItem.emitDegree,
      CellItem.degree, CellItem.cellDim, CellItem.detCount]
  | openOut o b =>
    obtain ⟨p, q, hpq, -⟩ := hl.exists_intervalAt hα
      (hl.end_mem_slots hx (a := b) (by simp [CellItem.ends]))
    simp [CellItem.emitter, hpq, optDeg, copair, Emitter.ofDisc, Disc.deg, CellItem.emitDegree,
      CellItem.degree, CellItem.cellDim, CellItem.detCount]
  | _ => rfl

/-- The degree of the absorption of an item. -/
theorem optDeg_absorber (hα : α.numClosed = 0) (D : DiscValues Φ) {x} (hx : x ∈ l) :
    optDeg Absorber.deg (CellItem.absorber D x) = x.absorbDegree dim := by
  cases x with
  | disc w =>
    obtain ⟨v, hv, hw⟩ := hl.exists_corners hα hx
    simp only [CellItem.word] at hv hw
    have hlen : w.length = v.length := by rw [hw, List.length_map]
    simp [CellItem.absorber, optDeg, D.deg_disc, hv, hlen, CellItem.absorbDegree, CellItem.degree,
      CellItem.cellDim, CellItem.detCount]
  | freeDisc a =>
    simp [CellItem.absorber, optDeg, D.deg_free, CellItem.absorbDegree, CellItem.degree,
      CellItem.cellDim, CellItem.detCount]
  | _ => rfl

omit hl in
/-- The degree of an item is that of its emission and absorption. -/
theorem degree_eq_emitDegree_add (hα : α.numClosed = 0) (hβ : β.numClosed = 0)
    (x : CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin β.numOpen)) :
    x.degree d = x.emitDegree d + x.absorbDegree d ∧ x.emitDegree d * x.absorbDegree d = 0 := by
  cases x with
  | annulus c _ => exact (Fin.cast hβ c).elim0
  | closedIn c _ => exact (Fin.cast hα c).elim0
  | _ =>
    simp [CellItem.emitDegree, CellItem.absorbDegree, CellItem.degree, CellItem.cellDim,
      CellItem.detCount]

/-- An absorption of a surface is the value of a disc. -/
theorem absorber_isValue (hα : α.numClosed = 0) {x} (hx : x ∈ l) {f : CornerAbsorber Φ}
    (hf : CellItem.absorber (discValues Φ) x = some f) :
    (∃ v, v ≠ [] ∧ f = (discValues Φ).disc v) ∨ ∃ a, f = (discValues Φ).free a := by
  cases x <;> simp [CellItem.absorber] at hf
  · exact Or.inr ⟨_, hf.symm⟩
  · obtain ⟨v, hv, hw⟩ := hl.exists_corners hα hx
    simp only [CellItem.word] at hv hw
    refine Or.inl ⟨v, fun e => hl.disc_ne_nil _ hx ?_, by rw [← hf, hv]⟩
    simp [hw, e]

end IsNodal

/-- Exchanging two neighbouring items multiplies the value by the Koszul sign. -/
theorem IsNodal.value_exchange {pre post : CellList α β} {x y}
    (hl : IsNodal (pre ++ x :: y :: post)) (hα : α.numClosed = 0) (hβ : β.numClosed = 0) :
    value (discValues Φ) (pre ++ x :: y :: post) =
      ((x.degree dim * y.degree dim).negOnePow : ℤ) •
        value (discValues Φ) (pre ++ y :: x :: post) := by
  have p : (pre ++ x :: y :: post).Perm (pre ++ y :: x :: post) :=
    (List.Perm.swap y x post).append_left pre
  have hx : x ∈ pre ++ x :: y :: post := by simp
  have hy : y ∈ pre ++ x :: y :: post := by simp
  have hc : EmitsLike ((pre ++ x :: y :: post : CellList α β).emitters Φ)
      (y.emitDegree dim * x.emitDegree dim)
      ((pre ++ y :: x :: post : CellList α β).emitters Φ) := by
    rw [← hl.optDeg_emitter (Φ := Φ) hα hx, ← hl.optDeg_emitter (Φ := Φ) hα hy, emitters,
      emitters, hl.intervalAt_eq_of_perm hα p]
    refine emitsLike_filterMap_swap _ pre post x y fun c c' h₁ h₂ => ?_
    have hcop : ∀ {z : CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen)
        (Fin β.numOpen)} {e : CornerEmitter Φ},
        CellItem.emitter Φ (intervalAt (pre ++ x :: y :: post : CellList α β)) z = some e →
          ∃ n m p q, e = copair Φ n m p q := by
      intro z e he
      cases z <;> simp only [CellItem.emitter, Option.map_eq_some_iff, reduceCtorEq] at he <;>
        obtain ⟨i, -, rfl⟩ := he <;> exact ⟨_, _, _, _, rfl⟩
    obtain ⟨_, _, _, _, rfl⟩ := hcop h₁
    obtain ⟨_, _, _, _, rfl⟩ := hcop h₂
    exact Emitter.commutes_ofDisc _ _ _ _ _ _
  have hf : AbsorbsLike ((pre ++ x :: y :: post : CellList α β).absorbers (discValues Φ))
      (x.absorbDegree dim * y.absorbDegree dim)
      ((pre ++ y :: x :: post : CellList α β).absorbers (discValues Φ)) := by
    rw [← hl.optDeg_absorber hα (discValues Φ) hx, ← hl.optDeg_absorber hα (discValues Φ) hy]
    exact absorbsLike_filterMap_swap _ pre post x y fun c c' h₁ h₂ =>
      discValues_commutes Φ (hl.absorber_isValue hα hx h₁) (hl.absorber_isValue hα hy h₂)
  rw [value_eq_of_like hl hα hβ (hl.inTags_eq_of_perm p) hc hf]
  congr 2
  rw [Int.negOnePow_eq_iff]
  have h := phaseExp_exchange (d := dim) pre post x y
  obtain ⟨ex, ox⟩ := IsNodal.degree_eq_emitDegree_add (d := dim) hα hβ x
  obtain ⟨ey, oy⟩ := IsNodal.degree_eq_emitDegree_add (d := dim) hα hβ y
  refine ⟨phaseExp dim (pre ++ y :: x :: post) - y.emitDegree dim * x.absorbDegree dim, ?_⟩
  rw [ex, ey]
  linear_combination h

/-- The degree of a concatenation. -/
theorem degree_append (s t : CellList α β) :
    CellList.degree (s ++ t) d = CellList.degree s d + CellList.degree t d := by
  simp [CellList.degree]

/-- An item moves past a block with the Koszul sign. -/
private theorem IsNodal.value_move (hα : α.numClosed = 0) (hβ : β.numClosed = 0)
    (post Y : CellList α β) (x) : ∀ (pre : CellList α β), IsNodal (pre ++ x :: (Y ++ post)) →
      value (discValues Φ) (pre ++ x :: (Y ++ post)) =
        ((x.degree dim * Y.degree dim).negOnePow : ℤ) •
          value (discValues Φ) (pre ++ (Y ++ x :: post)) := by
  induction Y with
  | nil => intro pre _; simp [CellList.degree]
  | cons y Y ih =>
    intro pre hl
    rw [List.cons_append] at hl ⊢
    rw [hl.value_exchange hα hβ,
      show pre ++ y :: x :: (Y ++ post) = (pre ++ [y]) ++ x :: (Y ++ post) by simp,
      ih (pre ++ [y]) (by simpa using hl.of_perm ((List.Perm.swap y x _).append_left pre)),
      smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
    congr 1
    · simp [CellList.degree, mul_add]
    · simp

/-- Exchanging two neighbouring blocks multiplies the value by the Koszul sign. -/
theorem IsNodal.value_block_swap (hα : α.numClosed = 0) (hβ : β.numClosed = 0)
    (pre X Y post : CellList α β) (hl : IsNodal (pre ++ (X ++ (Y ++ post)))) :
    value (discValues Φ) (pre ++ (X ++ (Y ++ post))) =
      ((X.degree dim * Y.degree dim).negOnePow : ℤ) •
        value (discValues Φ) (pre ++ (Y ++ (X ++ post))) := by
  induction X generalizing pre with
  | nil => simp [CellList.degree]
  | cons x X ih =>
    rw [List.cons_append] at hl
    have h₁ : IsNodal ((pre ++ [x]) ++ (X ++ (Y ++ post))) := by simpa using hl
    have h₂ : IsNodal (pre ++ x :: (Y ++ (X ++ post))) :=
      hl.of_perm ((List.Perm.cons x (List.perm_append_comm_assoc X Y post)).append_left pre)
    rw [show pre ++ (x :: X ++ (Y ++ post)) = (pre ++ [x]) ++ (X ++ (Y ++ post)) by simp,
      ih (pre ++ [x]) h₁,
      show (pre ++ [x]) ++ (Y ++ (X ++ post)) = pre ++ x :: (Y ++ (X ++ post)) by simp,
      value_move hα hβ (X ++ post) Y x pre h₂, smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
    congr 1
    simp [CellList.degree, add_mul, add_comm]

end CellList

end ChainFactorization
