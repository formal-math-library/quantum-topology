/-
Plane maps with a kernel on the out counts, and the contraction of one of their arcs.
-/
import Canon.Lemmas.ColoredJones.Tail.LocalRaising
import Canon.Lemmas.Perm.DeletePoint
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval

/-!
# Contraction of arcs in a state sum on a map

A state sum on a map: darts with a rotation and a pairing into arcs, the fixed points of the
pairing being inert, numbers at the corners, turns on the arcs and a kernel on the counts of
strands at the darts.  Two darts `a`, `b` form a vertex of valency two at which the map is cut
open.  The map is contractible when every other vertex has the corner sum `2 |C| - 4`, carries a
kernel that satisfies the raising identity and vanishes off the balanced counts, every face away
from `a` and `b` turns once, and Euler's formula holds.  Contracting an arc sums the kernel over
the count on the arc; it keeps the value of the state sum.

## Main definitions

* `ColoredJones.Tail.ContractionState`, `ColoredJones.Tail.ContractionState.stateSum`.
* `ColoredJones.Tail.ContractionState.Contractible`: the conditions.
* `ColoredJones.Tail.ContractionState.contract`: the contraction of an arc.

## Main results

* `ColoredJones.Tail.ContractionState.stateSum_contract`: the state sum is kept.
-/

open Equiv Finset

namespace ColoredJones.Tail

/-- A map with numbers at its corners, turns on its arcs and a kernel on the counts. -/
structure ContractionState (G R : Type*) where
  /-- The next dart around a vertex. -/
  rot : Perm G
  /-- The other end of an arc; the inert darts are fixed. -/
  flip : Perm G
  /-- The number at the corner after a dart. -/
  corner : G → ℤ
  /-- The turn of the arc that leaves at a dart. -/
  turn : G → ℤ
  /-- The kernel. -/
  weight : (G → ℤ) → R

namespace ContractionState

variable {G R : Type*} [Fintype G] [DecidableEq G] [CommRing R] (P : ContractionState G R)

/-- The darts that are not inert. -/
def live : Finset G := univ.filter fun y => P.flip y ≠ y

/-- The darts at the vertices other than `{a, b}`. -/
def inner (a b : G) : Finset G := univ.filter fun y => P.flip y ≠ y ∧ y ≠ a ∧ y ≠ b

/-- The boundary walk of the faces. -/
def facePerm : Perm G := P.rot * P.flip

/-- The turn of a step along the boundary of a face. -/
def faceWeight (g : G) : ℤ := P.corner (P.flip g) - P.turn g

/-- The total turn along the boundary of the face of a dart. -/
def faceSum (g : G) : ℤ := ∑ z ∈ P.facePerm.cycleFinset g, P.faceWeight z

/-- The counts on the arcs with the value `x` at `a`. -/
def values (N : ℕ) (a : G) (x : ℤ) : Finset (G → ℤ) :=
  (Fintype.piFinset fun _ : G => Icc (0 : ℤ) N).filter fun m =>
    (∀ y, P.flip y = y → m y = 0) ∧ (∀ y, P.flip y ≠ y → m (P.flip y) = N - m y) ∧ m a = x

/-- The state sum of the open map, with the value `x` at `a`. -/
def stateSum (η : Rˣ) (N : ℕ) (a : G) (x : ℤ) : R :=
  ∑ m ∈ P.values N a x, ((η ^ ∑ y ∈ P.live, P.turn y * m y : Rˣ) : R) * P.weight m

/-- Lowering a count by one. -/
def lower (m : G → ℤ) (y : G) : G → ℤ := Function.update m y (m y - 1)

/-- The raising identity of a kernel at the vertex of the dart `y`. -/
def IsRaising (η A : Rˣ) (N : ℕ) (y : G) : Prop :=
  ∀ (m : G → ℤ) (c : G → R),
    2 * ∑ z ∈ P.rot.cycleFinset y, m z = (N : ℤ) * (P.rot.cycleFinset y).card + 2 →
    (∀ z, P.rot.SameCycle y z →
      c (P.rot z) = (raisingRatio η A N (P.corner z) (m z) : R) * c z) →
    ∑ z ∈ P.rot.cycleFinset y, c z * raisingFactor A N (m z) * P.weight (lower m z) = 0

/-- The conditions under which the open map is a multiple of a single arc; `S` is the turn along
the face of `a`. -/
structure Contractible (η A : Rˣ) (N : ℕ) (a b : G) (S : ℤ) : Prop where
  flip_flip : ∀ y, P.flip (P.flip y) = y
  rot_of_flip_eq : ∀ y, P.flip y = y → P.rot y = y
  ne : a ≠ b
  rot_left : P.rot a = b
  rot_right : P.rot b = a
  flip_left : P.flip a ≠ a
  flip_right : P.flip b ≠ b
  exists_inner : (P.inner a b).Nonempty
  even_card : ∀ y ∈ P.inner a b, Even (P.rot.cycleFinset y).card
  sum_corner : ∀ y ∈ P.inner a b,
    ∑ z ∈ P.rot.cycleFinset y, P.corner z = 2 * ((P.rot.cycleFinset y).card : ℤ) - 4
  turn_flip : ∀ y, P.flip y ≠ y → P.turn (P.flip y) = -P.turn y
  connected : ∀ s : Finset G, s.Nonempty → s ⊆ P.live → (∀ y ∈ s, P.rot y ∈ s) →
    (∀ y ∈ s, P.flip y ∈ s) → a ∈ s
  euler : 2 * (Nat.card (Quotient (Perm.SameCycle.setoid P.rot)) +
      Nat.card (Quotient (Perm.SameCycle.setoid P.facePerm))) + 3 * P.live.card =
    4 * Fintype.card G + 4
  face_pos : ∀ g, P.flip g ≠ g → ¬ P.facePerm.SameCycle g a → ¬ P.facePerm.SameCycle g b →
    P.faceSum g = 4
  face_left : P.faceSum a = S
  support : ∀ m, P.weight m ≠ 0 → ∀ y ∈ P.inner a b,
    0 ≤ m y ∧ m y ≤ N ∧ 2 * ∑ z ∈ P.rot.cycleFinset y, m z =
      (N : ℤ) * (P.rot.cycleFinset y).card
  raising : ∀ y ∈ P.inner a b, P.IsRaising η A N y
  weight_congr : ∀ m m', (∀ y ∈ P.inner a b, m y = m' y) → P.weight m = P.weight m'

variable {P}

omit [CommRing R] in
/-- A dart is live iff the pairing moves it. -/
theorem mem_live {y : G} : y ∈ P.live ↔ P.flip y ≠ y := by simp [live]

omit [CommRing R] in
/-- A dart is inner iff it is live and differs from `a` and `b`. -/
theorem mem_inner {a b y : G} : y ∈ P.inner a b ↔ P.flip y ≠ y ∧ y ≠ a ∧ y ≠ b := by simp [inner]

namespace Contractible

variable {η A : Rˣ} {N : ℕ} {a b : G} {S : ℤ}

/-- The rotation moves every live dart. -/
theorem rot_ne (h : P.Contractible η A N a b S) {y : G} (hy : P.flip y ≠ y) : P.rot y ≠ y := by
  intro he
  by_cases ha : y = a
  · exact h.ne (by rw [← h.rot_left, ← ha, he])
  by_cases hb : y = b
  · exact h.ne (by rw [← hb, ← he, hb, h.rot_right])
  have := h.even_card y (mem_inner.2 ⟨hy, ha, hb⟩)
  rw [Perm.cycleFinset_of_apply_eq he, card_singleton] at this
  exact absurd this (by decide)

/-- The rotation keeps live darts live. -/
theorem flip_rot_ne (h : P.Contractible η A N a b S) {y : G} (hy : P.flip y ≠ y) :
    P.flip (P.rot y) ≠ P.rot y := fun he =>
  h.rot_ne hy (P.rot.injective (h.rot_of_flip_eq _ he))

/-- The cycle of `a` is `{a, b}`. -/
theorem sameCycle_left (h : P.Contractible η A N a b S) {y : G} :
    P.rot.SameCycle a y ↔ y = a ∨ y = b := by
  constructor
  · intro hy
    obtain ⟨n, rfl⟩ := hy.exists_nat_pow_eq
    clear hy
    induction n with
    | zero => exact Or.inl rfl
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply]
      rcases ih with e | e
      · exact Or.inr (by rw [e, h.rot_left])
      · exact Or.inl (by rw [e, h.rot_right])
  · rintro (rfl | rfl)
    · exact Perm.SameCycle.refl _ _
    · rw [← h.rot_left]
      exact Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _)

/-- The vertices other than `{a, b}` consist of inner darts. -/
theorem mem_inner_of_sameCycle (h : P.Contractible η A N a b S) {y z : G}
    (hy : y ∈ P.inner a b) (hyz : P.rot.SameCycle y z) : z ∈ P.inner a b := by
  obtain ⟨n, rfl⟩ := hyz.exists_nat_pow_eq
  clear hyz
  induction n with
  | zero => exact hy
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply]
    set w := (P.rot ^ n) y with hw
    rw [mem_inner] at ih ⊢
    refine ⟨h.flip_rot_ne ih.1, fun e => ih.2.2 ?_, fun e => ih.2.1 ?_⟩
    · exact P.rot.injective (by rw [e, h.rot_right])
    · exact P.rot.injective (by rw [e, h.rot_left])

/-- An arc whose darts are both inner with the second following the first around a vertex is
not all of that vertex. -/
theorem rot_flip_ne (h : P.Contractible η A N a b S) {d : G} (hd : d ∈ P.inner a b)
    (hd' : P.flip d ∈ P.inner a b)
    (hs : ¬ P.rot.SameCycle d (P.flip d) ∨ P.rot d = P.flip d) : P.rot (P.flip d) ≠ d := by
  intro e
  rcases hs with hs | hs
  · refine hs (Perm.SameCycle.symm ?_)
    conv_rhs => rw [← e]
    exact Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _)
  · have hsub : ({d, P.flip d} : Finset G) ⊆ P.live := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact mem_live.2 (mem_inner.1 hd).1
      · exact mem_live.2 (mem_inner.1 hd').1
    have := h.connected {d, P.flip d} ⟨d, by simp⟩ hsub
      (fun z hz => by
        simp only [mem_insert, mem_singleton] at hz ⊢
        rcases hz with rfl | rfl
        · exact Or.inr hs
        · exact Or.inl e)
      (fun z hz => by
        simp only [mem_insert, mem_singleton] at hz ⊢
        rcases hz with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl (h.flip_flip d))
    simp only [mem_insert, mem_singleton] at this
    rcases this with e' | e'
    · exact (mem_inner.1 hd).2.1 e'.symm
    · exact (mem_inner.1 hd').2.1 e'.symm

end Contractible

/-- The counts `m` with `x` strands leaving at `d` along its arc. -/
def pinch (P : ContractionState G R) (N : ℕ) (m : G → ℤ) (d : G) (x : ℤ) : G → ℤ :=
  Function.update (Function.update m d x) (P.flip d) ((N : ℤ) - x)

/-- The contraction of the arc at `d`: its two ends become inert, and the kernel is summed over
the count on the arc. -/
def contract (P : ContractionState G R) (η : Rˣ) (N : ℕ) (d : G) : ContractionState G R where
  rot := ((swap d (P.flip d) * P.rot).deletePoint d).deletePoint (P.flip d)
  flip := swap d (P.flip d) * P.flip
  corner y := P.corner y + (if P.rot y = d then P.corner (P.flip d) - P.turn d else 0) +
    (if P.rot y = P.flip d then P.corner d + P.turn d else 0)
  turn := P.turn
  weight m := ∑ x ∈ Icc (0 : ℤ) N,
    ((η ^ (P.turn d * (2 * x - N)) : Rˣ) : R) * P.weight (P.pinch N m d x)

omit [Fintype G] [CommRing R] in
/-- After pinching the count at the dart itself is `x`. -/
theorem pinch_self {N : ℕ} {m : G → ℤ} {d : G} {x : ℤ} (hd : P.flip d ≠ d) :
    P.pinch N m d x d = x := by
  rw [pinch, Function.update_of_ne hd.symm, Function.update_self]

omit [Fintype G] [CommRing R] in
/-- After pinching the count at the other end is `N - x`. -/
theorem pinch_flip {N : ℕ} {m : G → ℤ} {d : G} {x : ℤ} :
    P.pinch N m d x (P.flip d) = N - x := by
  rw [pinch, Function.update_self]

omit [Fintype G] [CommRing R] in
/-- Pinching keeps the counts away from the arc. -/
theorem pinch_of_ne {N : ℕ} {m : G → ℤ} {d y : G} {x : ℤ} (h₁ : y ≠ d) (h₂ : y ≠ P.flip d) :
    P.pinch N m d x y = m y := by
  rw [pinch, Function.update_of_ne h₂, Function.update_of_ne h₁]

omit [Fintype G] [CommRing R] in
/-- Lowering away from the arc commutes with pinching. -/
theorem lower_pinch {N : ℕ} {m : G → ℤ} {d z : G} {x : ℤ} (h₁ : z ≠ d) (h₂ : z ≠ P.flip d) :
    P.pinch N (lower m z) d x = lower (P.pinch N m d x) z := by
  funext y
  rcases eq_or_ne y z with rfl | hy
  · rw [pinch_of_ne h₁ h₂, lower, Function.update_self, lower, Function.update_self,
      pinch_of_ne h₁ h₂]
  · rw [lower, lower, Function.update_of_ne hy]
    by_cases hy₁ : y = P.flip d
    · subst hy₁
      rw [pinch_flip, pinch_flip]
    by_cases hy₂ : y = d
    · subst hy₂
      rw [pinch, pinch, Function.update_of_ne hy₁, Function.update_of_ne hy₁,
        Function.update_self, Function.update_self]
    · rw [pinch_of_ne hy₂ hy₁, pinch_of_ne hy₂ hy₁, Function.update_of_ne hy]

omit [Fintype G] in
/-- The pairing of the contracted map, in terms of the old one. -/
theorem flip_contract_apply (η : Rˣ) (N : ℕ) (d y : G) :
    (P.contract η N d).flip y = swap d (P.flip d) (P.flip y) := rfl

omit [Fintype G] in
/-- The kernel of the contracted map sums the old one over the count on the arc. -/
theorem contract_weight (η : Rˣ) (N : ℕ) (d : G) (m : G → ℤ) :
    (P.contract η N d).weight m = ∑ x ∈ Icc (0 : ℤ) N,
      ((η ^ (P.turn d * (2 * x - N)) : Rˣ) : R) * P.weight (P.pinch N m d x) := rfl

omit [Fintype G] in
/-- Contraction keeps the turns. -/
theorem contract_turn (η : Rˣ) (N : ℕ) (d : G) : (P.contract η N d).turn = P.turn := rfl

omit [Fintype G] in
/-- The corners of the contracted map, in terms of the old ones. -/
theorem contract_corner (η : Rˣ) (N : ℕ) (d y : G) :
    (P.contract η N d).corner y =
      P.corner y + (if P.rot y = d then P.corner (P.flip d) - P.turn d else 0) +
        (if P.rot y = P.flip d then P.corner d + P.turn d else 0) := rfl

section Step

variable {η A : Rˣ} {N : ℕ} {a b : G} {S : ℤ}

/-- Away from the contracted arc the pairing is unchanged. -/
theorem flip_contract_of_ne (h : P.Contractible η A N a b S) {d y : G} (h₁ : y ≠ d)
    (h₂ : y ≠ P.flip d) : (P.contract η N d).flip y = P.flip y := by
  rw [flip_contract_apply]
  exact swap_apply_of_ne_of_ne (fun e => h₂ (by rw [← e, h.flip_flip]))
    fun e => h₁ (P.flip.injective e)

omit [Fintype G] in
/-- The first end of a contracted arc becomes inert. -/
theorem flip_contract_self (η : Rˣ) (N : ℕ) (d : G) : (P.contract η N d).flip d = d := by
  rw [flip_contract_apply, swap_apply_right]

/-- The second end of a contracted arc becomes inert. -/
theorem flip_contract_flip (h : P.Contractible η A N a b S) (d : G) :
    (P.contract η N d).flip (P.flip d) = P.flip d := by
  rw [flip_contract_apply, h.flip_flip, swap_apply_left]

/-- The live darts after contraction are the live ones off the arc. -/
theorem flip_contract_ne_iff (h : P.Contractible η A N a b S) {d y : G} :
    (P.contract η N d).flip y ≠ y ↔ P.flip y ≠ y ∧ y ≠ d ∧ y ≠ P.flip d := by
  by_cases h₁ : y = d
  · subst h₁
    simp [flip_contract_self]
  by_cases h₂ : y = P.flip d
  · subst h₂
    simp [flip_contract_flip h]
  · simp [flip_contract_of_ne h h₁ h₂, h₁, h₂]

/-- Contraction removes the two ends of the arc from the live darts. -/
theorem live_contract (h : P.Contractible η A N a b S) (d : G) :
    (P.contract η N d).live = (P.live.erase d).erase (P.flip d) := by
  ext y
  rw [mem_live, flip_contract_ne_iff h, mem_erase, mem_erase, mem_live]
  tauto

/-- Contracting an arc keeps the state sum. -/
theorem stateSum_contract (h : P.Contractible η A N a b S) {d : G} (hd : d ∈ P.inner a b)
    (hd' : P.flip d ∈ P.inner a b) (x : ℤ) :
    (P.contract η N d).stateSum η N a x = P.stateSum η N a x := by
  obtain ⟨hdl, hda, -⟩ := mem_inner.1 hd
  obtain ⟨hdl', hda', -⟩ := mem_inner.1 hd'
  have hne : d ≠ P.flip d := fun e => hdl e.symm
  simp only [stateSum, contract_turn, contract_weight]
  simp_rw [mul_sum, ← mul_assoc, ← Units.val_mul, ← zpow_add]
  rw [← sum_product']
  refine sum_nbij' (fun p => P.pinch N p.1 d p.2)
    (fun m => (Function.update (Function.update m d 0) (P.flip d) 0, m d)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨m, t⟩ hm
    simp only [mem_product, values, mem_filter, Fintype.mem_piFinset, mem_Icc] at hm ⊢
    obtain ⟨⟨hr, h0, hc, hx⟩, ht⟩ := hm
    refine ⟨fun y => ?_, fun y hy => ?_, fun y hy => ?_, ?_⟩
    · by_cases h₁ : y = d
      · subst h₁
        rw [pinch_self hdl]
        exact ht
      by_cases h₂ : y = P.flip d
      · subst h₂
        rw [pinch_flip]
        omega
      · rw [pinch_of_ne h₁ h₂]
        exact hr y
    · have h₁ : y ≠ d := fun e => hdl (e ▸ hy)
      have h₂ : y ≠ P.flip d := fun e => hdl' (e ▸ hy)
      rw [pinch_of_ne h₁ h₂]
      exact h0 y (by rw [flip_contract_of_ne h h₁ h₂]; exact hy)
    · by_cases h₁ : y = d
      · subst h₁
        rw [pinch_flip, pinch_self hdl]
      by_cases h₂ : y = P.flip d
      · subst h₂
        rw [h.flip_flip, pinch_self hdl, pinch_flip]
        ring
      · have e := flip_contract_of_ne (η := η) (N := N) h h₁ h₂
        rw [pinch_of_ne h₁ h₂, pinch_of_ne (fun e' => h₂ (by rw [← e', h.flip_flip]))
          fun e' => h₁ (P.flip.injective e')]
        rw [← e] at hy ⊢
        exact hc y hy
    · rw [pinch_of_ne hda.symm hda'.symm]
      exact hx
  · intro m hm
    simp only [mem_product, values, mem_filter, Fintype.mem_piFinset, mem_Icc] at hm ⊢
    obtain ⟨hr, h0, hc, hx⟩ := hm
    refine ⟨⟨fun y => ?_, fun y hy => ?_, fun y hy => ?_, ?_⟩, hr d⟩
    · simp only [Function.update_apply]
      split_ifs
      · omega
      · omega
      · exact hr y
    · simp only [Function.update_apply]
      split_ifs with h₁ h₂
      · rfl
      · rfl
      · exact h0 y (by rwa [flip_contract_of_ne h h₂ h₁] at hy)
    · obtain ⟨hy₀, h₁, h₂⟩ := (flip_contract_ne_iff h).1 hy
      rw [flip_contract_of_ne h h₁ h₂,
        Function.update_of_ne (fun e' => h₁ (P.flip.injective e')),
        Function.update_of_ne (fun e' => h₂ (by rw [← e', h.flip_flip])),
        Function.update_of_ne h₂, Function.update_of_ne h₁]
      exact hc y hy₀
    · rw [Function.update_of_ne hda'.symm, Function.update_of_ne hda.symm]
      exact hx
  · rintro ⟨m, t⟩ hm
    simp only [mem_product, values, mem_filter, Fintype.mem_piFinset] at hm
    refine Prod.ext (funext fun y => ?_) (pinch_self hdl)
    simp only [Function.update_apply]
    split_ifs with h₁ h₂
    · rw [h₁]
      exact (hm.1.2.1 _ (flip_contract_flip h d)).symm
    · rw [h₂]
      exact (hm.1.2.1 _ (flip_contract_self η N d)).symm
    · exact pinch_of_ne h₂ h₁
  · intro m hm
    simp only [values, mem_filter] at hm
    funext y
    dsimp only
    by_cases h₁ : y = P.flip d
    · subst h₁
      rw [pinch_flip, hm.2.2.1 d hdl]
    by_cases h₂ : y = d
    · subst h₂
      rw [pinch_self hdl]
    · rw [pinch_of_ne h₂ h₁, Function.update_of_ne h₁, Function.update_of_ne h₂]
  · rintro ⟨m, t⟩ hm
    congr 3
    have hd₁ : d ∈ P.live := mem_live.2 hdl
    have hd₂ : P.flip d ∈ P.live.erase d := mem_erase.2 ⟨hne.symm, mem_live.2 hdl'⟩
    rw [live_contract h d, ← sum_erase_add _ _ hd₁, ← sum_erase_add _ _ hd₂, pinch_self hdl,
      pinch_flip,
      h.turn_flip d hdl, add_assoc]
    congr 1
    · refine sum_congr rfl fun y hy => ?_
      simp only [mem_erase] at hy
      rw [pinch_of_ne hy.2.1 hy.1]
    · ring

end Step

end ContractionState

end ColoredJones.Tail
