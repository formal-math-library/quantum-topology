/-
A value of the Jones polynomial on the closures of rational tangles.
-/
import Canon.Diagram.Rational
import Canon.LinkPoly.Jones
import Canon.Lemmas.Diagram.CircleCount
import Canon.Lemmas.Diagram.DetachThread
import Canon.Lemmas.Diagram.RationalLoops
import Canon.Lemmas.LinkPoly.Contraction
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic

/-!
# A value of the Jones polynomial on closed rational tangles

The Jones state sum at `t ^ (1 / 2) = 2` in `ℤ/13` of the numerator closure of a rational tangle
depends on the directions at the four ends and on numerator and denominator of the fraction modulo
`12` only.  This separates some two-bridge links from their mirror images and from themselves
with other directions.

The proof follows the sums of the two closures through the twists: a twist sends the pair of sums
to a combination of the old pair, as smoothing the new crossing leaves one of the two closures of
the old tangle and at most one circle more.

## Main results

* `Diagram.RationalJones.jonesAt_numerator_rationalTangle`
-/

namespace Diagram

namespace RationalJones

open Sum (inl inr)
open StateCircles (circleSetoid)
open StateCircles.Contraction

variable {n : ℕ}

/-! ### Circles of small systems -/

section Reach

variable {H : Type*} [DecidableEq H]

/-- The points reached from `z` by at most `k` steps along `α` or `τ`. -/
def reach (α τ : H → H) : ℕ → H → Finset H
  | 0, z => {z}
  | k + 1, z => reach α τ k z ∪ (reach α τ k z).image α ∪ (reach α τ k z).image τ

/-- A point reached from `z` lies on the circle of `z`. -/
theorem rel_of_mem_reach {α τ : H → H} {z : H} :
    ∀ {k : ℕ} {y : H}, y ∈ reach α τ k z → (circleSetoid α τ).r z y
  | 0, y, h => (Finset.mem_singleton.1 h : y = z) ▸ rel_refl _ _ _
  | k + 1, y, h => by
    simp only [reach, Finset.mem_union, Finset.mem_image] at h
    rcases h with (h | ⟨w, hw, rfl⟩) | ⟨w, hw, rfl⟩
    exacts [rel_of_mem_reach h, rel_trans (rel_of_mem_reach hw) (rel_fst _ _ _),
      rel_trans (rel_of_mem_reach hw) (rel_snd _ _ _)]

/-- If `f` is constant along the steps, takes every value at a marked point, and every point is
reached from the marked point of its value, then the circles are as many as the values. -/
theorem numCircles_eq_of_labels [Finite H] (α τ : H → H) {c : ℕ} (f : H → Fin c) (g : Fin c → H)
    (k : ℕ) (hg : ∀ i, f (g i) = i) (hα : ∀ h, f (α h) = f h) (hτ : ∀ h, f (τ h) = f h)
    (hreach : ∀ h, g (f h) ∈ reach α τ k h) : StateCircles.numCircles α τ = c := by
  have hid : StateCircles.numCircles (id : Fin c → Fin c) id = c := by
    have hrel : ∀ a b : Fin c, (circleSetoid (id : Fin c → Fin c) id).r a b → a = b := by
      intro a b h
      induction h with
      | rel x y h => exact (h.elim id id).symm
      | refl x => rfl
      | symm x y _ ih => exact ih.symm
      | trans x y z _ _ h₁ h₂ => exact h₁.trans h₂
    refine Eq.trans (Nat.card_congr ?_) (Nat.card_fin c)
    exact ⟨Quotient.lift id hrel, Quotient.mk _,
      fun q => Quotient.inductionOn q fun _ => rfl, fun _ => rfl⟩
  rw [numCircles_eq α τ id id g f hg (fun _ => rel_refl _ _ _) (fun _ => rel_refl _ _ _)
    (fun h => Or.inl (hα h)) (fun h => Or.inl (hτ h))
    (fun h => rel_of_mem_reach (hreach h)), hid]

end Reach

/-! ### State sums of the two closures -/

/-- The arcs closing a tangle diagram outside: to the numerator closure for `true`, to the
denominator closure for `false`. -/
def closePair : Bool → Fin 2 ⊕ Fin 2 → Fin 2 ⊕ Fin 2
  | true => Sum.map Fin.rev Fin.rev
  | false => Sum.swap

/-- The smoothing of a state at the darts of crossings with the over strands `v`. -/
def smoothAt (v s : Fin n → Bool) (d : Fin n × ZMod 4) : Fin n × ZMod 4 :=
  if PD.overOfOdd v d = s d.1 then (d.1, d.2 + 1) else (d.1, d.2 - 1)

/-- The circles of a state of a closure of a tangle diagram. -/
noncomputable def circles (T : TangleB.PD 2 2) (s : Fin T.numCrossings → Bool) (b : Bool) : ℕ :=
  StateCircles.numCircles T.edge (Sum.map (smoothAt T.oddOver s) (closePair b)) + T.loops

/-- The state sum of a closure at `t ^ (1 / 2) = 2` in `ℤ/13`, the loop value being `4`. -/
noncomputable def closureSum (T : TangleB.PD 2 2) (b : Bool) : ZMod 13 :=
  ∑ s : Fin T.numCrossings → Bool, (∏ c, if s c then 2 else 1) * 4 ^ (circles T s b - 1)

/-- The factor of a positive (`true`) or negative crossing: `-2` or `-7 ^ 2`. -/
def crossingFactor (positive : Bool) : ZMod 13 := if positive then 11 else 3

/-- The writhe factor of a tangle diagram with directions. -/
def weight (T : TangleB.PD 2 2)
    (out : (Fin T.numCrossings × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2) → Bool) : ZMod 13 :=
  ∏ c, crossingFactor ((out (inl (c, 0)) == out (inl (c, 1))) != T.oddOver c)

/-- The Jones value of a closure of a tangle diagram with directions. -/
noncomputable def closureValue (T : TangleB.PD 2 2)
    (out : (Fin T.numCrossings × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2) → Bool) (b : Bool) : ZMod 13 :=
  weight T out * closureSum T b

/-- A crossing but the last is smoothed as without the last. -/
theorem smoothAt_snoc_castSucc (v : Fin (n + 1) → Bool) (w s : Fin n → Bool) (β : Bool)
    (hv : ∀ c, v c.castSucc = w c) (c : Fin n) (i : ZMod 4) :
    smoothAt v (Fin.snoc s β) (c.castSucc, i) =
      ((smoothAt w s (c, i)).1.castSucc, (smoothAt w s (c, i)).2) := by
  simp only [smoothAt, PD.overOfOdd, Fin.snoc_castSucc, hv]
  by_cases h : (decide (i = 1 ∨ i = 3) == w c) = s c <;> simp only [h, if_true, if_false]

/-- The last crossing is turned by its own value of the state. -/
theorem smoothAt_snoc_last (v : Fin (n + 1) → Bool) (s : Fin n → Bool) (β pos : Bool)
    (hv : v (Fin.last n) = pos) (i : ZMod 4) :
    smoothAt v (Fin.snoc s β) (Fin.last n, i) = (Fin.last n,
      if (decide (i = 1 ∨ i = 3) == (pos == β)) = true then i + 1 else i - 1) := by
  simp only [smoothAt, PD.overOfOdd, Fin.snoc_last, hv]
  cases pos <;> cases β <;> cases decide (i = 1 ∨ i = 3) <;> rfl

/-- A state of a closure has a circle. -/
theorem one_le_circles (T : TangleB.PD 2 2) (s : Fin T.numCrossings → Bool) (b : Bool) :
    1 ≤ circles T s b := by
  have h : 0 < StateCircles.numCircles T.edge (Sum.map (smoothAt T.oddOver s) (closePair b)) :=
    Nat.card_pos_iff.2 ⟨⟨Quotient.mk _ (inr endNW)⟩, inferInstance⟩
  exact Nat.le_add_right_of_le h

/-! ### One crossing more -/

section Local

variable (κ : ZMod 4 → ZMod 4) (b₁ b₂ : Fin 2 ⊕ Fin 2) (i₁ i₂ : ZMod 4) (γ b : Bool)

/-- Where the ends of the old diagram sit among the ends and the darts of the new crossing. -/
def port (e : Fin 2 ⊕ Fin 2) : ZMod 4 ⊕ (Fin 2 ⊕ Fin 2) :=
  if e = b₁ then inl (κ i₁) else if e = b₂ then inl (κ i₂) else inr e

/-- The two new arcs without crossings. -/
def link (z : ZMod 4 ⊕ (Fin 2 ⊕ Fin 2)) : ZMod 4 ⊕ (Fin 2 ⊕ Fin 2) :=
  if z = inl i₁ then inr b₁ else if z = inr b₁ then inl i₁
  else if z = inl i₂ then inr b₂ else if z = inr b₂ then inl i₂ else z

/-- The smoothing of the new crossing with the closing arcs; `γ` tells whether the state agrees
with the over strand. -/
def turn : ZMod 4 ⊕ (Fin 2 ⊕ Fin 2) → ZMod 4 ⊕ (Fin 2 ⊕ Fin 2) :=
  Sum.map (fun i => if (decide (i = 1 ∨ i = 3) == γ) = true then i + 1 else i - 1) (closePair b)

/-- An end of the old diagram on the circle of a point near the new crossing, if there is one;
the place of an end gets that end. -/
def endLabel (z : ZMod 4 ⊕ (Fin 2 ⊕ Fin 2)) : Option (Fin 2 ⊕ Fin 2) :=
  ([endNW, endNE, endSW, endSE].find? fun e => decide (port κ b₁ b₂ i₁ i₂ e = z)).or
    ([endNW, endNE, endSW, endSE].find? fun e =>
      decide (port κ b₁ b₂ i₁ i₂ e ∈ reach (link b₁ b₂ i₁ i₂) (turn γ b) 7 z))

/-- Near the new crossing the state leaves the old diagram closed up by `closePair b'`, and `k`
circles more. -/
def IsLocalContraction (b' : Bool) (k : ℕ) : Prop :=
  (∀ e, endLabel κ b₁ b₂ i₁ i₂ γ b (port κ b₁ b₂ i₁ i₂ e) = some e ∧
      port κ b₁ b₂ i₁ i₂ (closePair b' e) ∈
        reach (link b₁ b₂ i₁ i₂) (turn γ b) 7 (port κ b₁ b₂ i₁ i₂ e)) ∧
    (∀ z, (∃ e, port κ b₁ b₂ i₁ i₂ e = z) ∨
      z = inl i₁ ∨ z = inl i₂ ∨ z = inr b₁ ∨ z = inr b₂) ∧
    (∀ z, endLabel κ b₁ b₂ i₁ i₂ γ b (link b₁ b₂ i₁ i₂ z) = endLabel κ b₁ b₂ i₁ i₂ γ b z ∧
      (endLabel κ b₁ b₂ i₁ i₂ γ b (turn γ b z) = endLabel κ b₁ b₂ i₁ i₂ γ b z ∨
        ∃ e, endLabel κ b₁ b₂ i₁ i₂ γ b z = some e ∧
          endLabel κ b₁ b₂ i₁ i₂ γ b (turn γ b z) = some (closePair b' e))) ∧
    (∀ z e, endLabel κ b₁ b₂ i₁ i₂ γ b z = some e →
      port κ b₁ b₂ i₁ i₂ e ∈ reach (link b₁ b₂ i₁ i₂) (turn γ b) 7 z) ∧
    k ≤ 1 ∧ ∃ g : Fin k → ZMod 4 ⊕ (Fin 2 ⊕ Fin 2),
      (∀ i, endLabel κ b₁ b₂ i₁ i₂ γ b (g i) = none) ∧
      ∀ z, endLabel κ b₁ b₂ i₁ i₂ γ b z = none →
        ∃ i, g i ∈ reach (link b₁ b₂ i₁ i₂) (turn γ b) 7 z

end Local

/-- The closures of a diagram with one crossing more, state by state. -/
theorem circles_addCrossing (T : TangleB.PD 2 2) {κ : ZMod 4 → ZMod 4}
    (hκ : ∀ i, κ (κ i) = i) (hκ' : ∀ i, κ i ≠ i) {b₁ b₂ : Fin 2 ⊕ Fin 2} {i₁ i₂ : ZMod 4}
    (hb : b₁ ≠ b₂) (hi : i₁ ≠ i₂) (hκi : κ i₁ ≠ i₂) {pos : Bool} {hP}
    (s : Fin T.numCrossings → Bool) (β b b' : Bool) (k : ℕ)
    (hloc : IsLocalContraction κ b₁ b₂ i₁ i₂ (pos == β) b b' k) :
    circles (addCrossing T κ hκ hκ' b₁ b₂ i₁ i₂ pos hP) (Fin.snoc s β) b =
      circles T s b' + k := by
  obtain ⟨hport, hcover, hstep, hexit, hk, g, hg, hnone⟩ := hloc
  obtain ⟨K, hK, hKslot, hKend, hKb₁, hKb₂, hD₁, hD₂⟩ :=
    exists_thread_detach_detach_extendEdge T.edge_edge T.edge_ne hκ hκ' hb hi hκi
  set D := addCrossing T κ hκ hκ' b₁ b₂ i₁ i₂ pos hP
  set σ : (Fin (T.numCrossings + 1) × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2) → _ :=
    Sum.map (smoothAt D.oddOver (Fin.snoc s β)) (closePair b) with hσ
  let at' : ZMod 4 ⊕ (Fin 2 ⊕ Fin 2) → (Fin (T.numCrossings + 1) × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2) :=
    Sum.map (fun i => (Fin.last _, i)) id
  let L := endLabel κ b₁ b₂ i₁ i₂ (pos == β) b
  let lab : (Fin (T.numCrossings + 1) × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2) →
      Option ((Fin T.numCrossings × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2)) := fun h =>
    match splitLastCrossing h with
    | inl (inl d) => some (inl d)
    | inl (inr e) => (L (inr e)).map inr
    | inr i => (L (inl i)).map inr
  have hlab_at : ∀ z, lab (at' z) = (L z).map inr := by
    rintro (i | e)
    · simp [lab, at', splitLastCrossing]
    · rfl
  have hKport : ∀ e, K (inr e) = at' (port κ b₁ b₂ i₁ i₂ e) := by
    intro e
    unfold port
    split_ifs with h₁ h₂
    · rw [h₁, hKb₁]; rfl
    · rw [h₂, hKb₂]; rfl
    · exact hKend e h₁ h₂
  have hlabK : ∀ x, lab (K x) = some x := by
    rintro (⟨c, i⟩ | e)
    · simp [hKslot, lab, splitLastCrossing]
    · rw [hKport, hlab_at, show L _ = some e from (hport e).1]; rfl
  have hover : ∀ c, D.oddOver c = if h : c.val < T.numCrossings then T.oddOver ⟨c.val, h⟩ else pos :=
    fun c => rfl
  have hcast : ∀ c i, σ (K (inl (c, i))) = K (inl (smoothAt T.oddOver s (c, i))) := by
    intro c i
    rw [hKslot]
    exact (congrArg inl (smoothAt_snoc_castSucc D.oddOver T.oddOver s β
      (fun c => (hover _).trans (dif_pos c.2)) c i)).trans (hKslot _ _).symm
  have hlast : ∀ z, σ (at' z) = at' (turn (pos == β) b z) := by
    rintro (i | e)
    · exact congrArg inl (smoothAt_snoc_last D.oddOver s β pos
        ((hover _).trans (dif_neg (Nat.lt_irrefl _))) i)
    · rfl
  have hlink : ∀ z, link b₁ b₂ i₁ i₂ z = z ∨ D.edge (at' z) = at' (link b₁ b₂ i₁ i₂ z) := by
    intro z
    unfold link
    split_ifs with h₁ h₂ h₃ h₄
    · subst h₁; exact Or.inr hD₁
    · subst h₂; exact Or.inr ((congrArg D.edge hD₁.symm).trans (D.edge_edge _))
    · subst h₃; exact Or.inr hD₂
    · subst h₄; exact Or.inr ((congrArg D.edge hD₂.symm).trans (D.edge_edge _))
    · exact Or.inl rfl
  have hreach : ∀ {j : ℕ} {z w}, w ∈ reach (link b₁ b₂ i₁ i₂) (turn (pos == β) b) j z →
      (circleSetoid D.edge σ).r (at' z) (at' w) := by
    intro j z w h
    refine rel_map (α := D.edge) (τ := σ) (fun u => ?_) (fun u => ?_) (rel_of_mem_reach h)
    · rcases hlink u with h | h
      · rw [h]; exact rel_refl _ _ _
      · rw [← h]; exact rel_fst _ _ _
    · rw [← hlast]; exact rel_snd _ _ _
  unfold circles
  rw [show D.loops = T.loops from rfl, Nat.add_right_comm, Nat.add_right_cancel_iff]
  refine numCircles_eq_add D.edge σ T.edge (Sum.map (smoothAt T.oddOver s) (closePair b')) K lab
    (fun i => at' (g i)) hlabK (fun x => ?_) ?_ ?_ ?_ ?_ (fun i => ?_) ?_ ?_
  · rw [← hK]; exact rel_fst _ _ _
  · rintro (⟨c, i⟩ | e)
    · rw [Sum.map_inl, ← hcast]; exact rel_snd _ _ _
    · rw [Sum.map_inr, hKport, hKport]; exact hreach (hport e).2
  · intro h
    rcases hs : splitLastCrossing h with (d | e) | i
    case inl.inl =>
      obtain rfl : h = K (inl d) := by
        rw [← joinLastCrossing_splitLastCrossing h, hs]; exact (hKslot _ _).symm
      exact Or.inr ⟨_, hlabK _, Or.inl ((congrArg lab (hK _)).trans (hlabK _))⟩
    all_goals
      obtain ⟨z, rfl⟩ : ∃ z, at' z = h := by
        rw [← joinLastCrossing_splitLastCrossing h, hs]
        first | exact ⟨inr _, rfl⟩ | exact ⟨inl _, rfl⟩
      rcases hcover z with ⟨e', rfl⟩ | hz
      · rw [← hKport]
        exact Or.inr ⟨_, hlabK _, Or.inl ((congrArg lab (hK _)).trans (hlabK _))⟩
      · rcases hlink z with h' | h'
        · exfalso
          rcases hz with rfl | rfl | rfl | rfl <;> simp [link, hi.symm, hb.symm] at h'
        · exact Or.inl (by rw [h', hlab_at, hlab_at, show L _ = L z from (hstep z).1])
  · intro h
    rcases hs : splitLastCrossing h with (⟨c, j⟩ | e) | i
    case inl.inl =>
      obtain rfl : h = K (inl (c, j)) := by
        rw [← joinLastCrossing_splitLastCrossing h, hs]; exact (hKslot _ _).symm
      exact Or.inr ⟨_, hlabK _, Or.inr ((congrArg lab (hcast c j)).trans (hlabK _))⟩
    all_goals
      obtain ⟨z, rfl⟩ : ∃ z, at' z = h := by
        rw [← joinLastCrossing_splitLastCrossing h, hs]
        first | exact ⟨inr _, rfl⟩ | exact ⟨inl _, rfl⟩
      rw [hlast, hlab_at, hlab_at]
      rcases (show L (turn (pos == β) b z) = L z ∨ ∃ e, L z = some e ∧
        L (turn (pos == β) b z) = some (closePair b' e) from (hstep z).2) with h' | ⟨e', h', h''⟩
      · exact Or.inl (by rw [h'])
      · exact Or.inr ⟨inr e', by rw [h']; rfl, Or.inr (by rw [h'']; rfl)⟩
  · intro h u hu
    rcases hs : splitLastCrossing h with (⟨c, j⟩ | e) | i
    case inl.inl =>
      obtain rfl : h = K (inl (c, j)) := by
        rw [← joinLastCrossing_splitLastCrossing h, hs]; exact (hKslot _ _).symm
      rw [hlabK, Option.some.injEq] at hu
      subst hu
      exact rel_refl _ _ _
    all_goals
      obtain ⟨z, rfl⟩ : ∃ z, at' z = h := by
        rw [← joinLastCrossing_splitLastCrossing h, hs]
        first | exact ⟨inr _, rfl⟩ | exact ⟨inl _, rfl⟩
      obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.1 ((hlab_at z).symm.trans hu)
      rw [hKport]
      exact hreach (hexit z e' he')
  · rw [hlab_at, show L (g i) = none from hg i]; rfl
  · intro h hh
    obtain ⟨z, rfl⟩ : ∃ z, at' z = h := by
      rcases hs : splitLastCrossing h with (⟨c, j⟩ | e) | i
      · simp [lab, hs] at hh
      all_goals
        rw [← joinLastCrossing_splitLastCrossing h, hs]
        first | exact ⟨inr _, rfl⟩ | exact ⟨inl _, rfl⟩
    obtain ⟨i, hi'⟩ := hnone z (Option.map_eq_none_iff.1 ((hlab_at z).symm.trans hh))
    exact ⟨i, hreach hi'⟩
  · exact fun i i' _ => Fin.ext (by have := i.isLt; have := i'.isLt; omega)

/-- The closure left by a smoothing of a twist: a horizontal one for `h`, a vertical one else. -/
def nextClosing (h γ b : Bool) : Bool := if γ = h then b else !h

/-- The circles left by a smoothing of a twist besides the closure. -/
def extraCircles (h γ b : Bool) : ℕ := if γ ≠ h ∧ b = !h then 1 else 0

/-- The two closures after a twist. -/
theorem isLocalContraction_twist : ∀ γ b,
    IsLocalContraction (fun i => 3 - i) endNE endSE 3 2 γ b (nextClosing true γ b)
      (extraCircles true γ b) ∧
    IsLocalContraction (fun i => 1 - i) endNW endNE 0 3 γ b (nextClosing false γ b)
      (extraCircles false γ b) := by
  intro γ b
  cases γ <;> cases b <;> refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    decide +kernel

/-- The two values of the closures after a crossing is added, from those before. -/
theorem closureValue_addCrossing (T : TangleB.PD 2 2) {κ : ZMod 4 → ZMod 4}
    {hκ : ∀ i, κ (κ i) = i} {hκ' : ∀ i, κ i ≠ i} {b₁ b₂ : Fin 2 ⊕ Fin 2} {i₁ i₂ : ZMod 4}
    (hb : b₁ ≠ b₂) (hi : i₁ ≠ i₂) (hκi : κ i₁ ≠ i₂) {pos : Bool} {hP} (h : Bool)
    (hloc : ∀ γ b, IsLocalContraction κ b₁ b₂ i₁ i₂ γ b (nextClosing h γ b) (extraCircles h γ b))
    (out : (Fin (T.numCrossings + 1) × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2) → Bool)
    {old : (Fin T.numCrossings × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2) → Bool}
    (hold : ∀ c i, old (inl (c, i)) = out (inl (c.castSucc, i))) (b : Bool) :
    closureValue (addCrossing T κ hκ hκ' b₁ b₂ i₁ i₂ pos hP) out b =
      crossingFactor ((out (inl (Fin.last _, 0)) == out (inl (Fin.last _, 1))) != pos) *
        (4 ^ extraCircles h (pos == false) b *
            closureValue T old (nextClosing h (pos == false) b) +
          2 * 4 ^ extraCircles h (pos == true) b *
            closureValue T old (nextClosing h (pos == true) b)) := by
  set D := addCrossing T κ hκ hκ' b₁ b₂ i₁ i₂ pos hP
  have hw : weight D out =
      weight T old *
        crossingFactor ((out (inl (Fin.last _, 0)) == out (inl (Fin.last _, 1))) != pos) := by
    refine (Fin.prod_univ_castSucc _).trans ?_
    simp [weight, D, addCrossing, hold]
  have hterm : ∀ β (s : Fin T.numCrossings → Bool),
      (∏ c, if Fin.snoc (α := fun _ => Bool) s β c then (2 : ZMod 13) else 1) *
          4 ^ (circles D (Fin.snoc s β) b - 1) =
        (if β then 2 else 1) * 4 ^ extraCircles h (pos == β) b *
          ((∏ c, if s c then 2 else 1) *
            4 ^ (circles T s (nextClosing h (pos == β) b) - 1)) := by
    intro β s
    rw [Fin.prod_univ_castSucc, circles_addCrossing T hκ hκ' hb hi hκi s β b _ _ (hloc _ _),
      Nat.sub_add_comm (one_le_circles T s _), pow_add]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    ring
  have hs : closureSum D b =
      4 ^ extraCircles h (pos == false) b * closureSum T (nextClosing h (pos == false) b) +
        2 * 4 ^ extraCircles h (pos == true) b * closureSum T (nextClosing h (pos == true) b) := by
    unfold closureSum
    refine ((Fin.snocEquiv fun _ : Fin (T.numCrossings + 1) => Bool).sum_comp _).symm.trans ?_
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Finset.mul_sum, Finset.mul_sum, add_comm]
    congr 1 <;> refine Finset.sum_congr rfl fun s _ => (hterm _ s).trans ?_ <;> simp
  unfold closureValue
  rw [hw, hs]
  ring

/-! ### The closed form -/

/-- The parities that the directions at the ends force on a fraction `x / y`, with the coprimality
of `x` and `y` modulo `2` and `3`. -/
def endsFit (x y : ZMod 12) (nw ne sw se : Bool) : Bool :=
  !(x.val % 3 == 0 && y.val % 3 == 0) &&
    (if x.val % 2 = 0 then y.val % 2 == 1 && ne == !nw && se == !sw
    else if y.val % 2 = 0 then sw == !nw && se == !ne
    else se == !nw && sw == !ne)

/-- The sign `1` or `-1` of a residue prime to `3`. -/
def residueSign (x : ZMod 12) : ZMod 13 := if x.val % 3 = 1 then 1 else -1

/-- The value of a closure of a rational tangle of fraction `x / y`. -/
def valueAt (x y : ZMod 12) (b nw ne sw : Bool) : ZMod 13 :=
  5 ^ (if x.val % 2 = 0 then (if nw = sw then x + y - 1 else y - 1)
      else if y.val % 2 = 0 then (if nw = ne then x + y else x)
      else (if nw = sw then x else y - 1)).val *
    if b then (if x.val % 3 = 0 then 4 * residueSign y else 8 * residueSign x)
    else (if y.val % 3 = 0 then 6 * residueSign x else residueSign y)

/-- The step of a twist. -/
def twistSign (pos : Bool) : ZMod 12 := if pos then 1 else -1

/-- The closed form follows a horizontal twist. -/
theorem valueAt_hTwist : ∀ (x y : ZMod 12) (pos nw ne sw se : Bool),
    endsFit x y nw se sw ne = true →
      endsFit (x + twistSign pos * y) y nw ne sw se = true ∧ ∀ b,
        crossingFactor ((se == ne) != pos) *
            (4 ^ extraCircles true (pos == false) b *
                valueAt x y (nextClosing true (pos == false) b) nw se sw +
              2 * 4 ^ extraCircles true (pos == true) b *
                valueAt x y (nextClosing true (pos == true) b) nw se sw) =
          valueAt (x + twistSign pos * y) y b nw ne sw := by
  decide +kernel

/-- The closed form follows a vertical twist. -/
theorem valueAt_vTwist : ∀ (x y : ZMod 12) (pos nw ne sw se : Bool),
    endsFit x y ne nw sw se = true →
      endsFit x (y + twistSign pos * x) nw ne sw se = true ∧ ∀ b,
        crossingFactor (((!nw) == ne) != pos) *
            (4 ^ extraCircles false (pos == false) b *
                valueAt x y (nextClosing false (pos == false) b) ne nw sw +
              2 * 4 ^ extraCircles false (pos == true) b *
                valueAt x y (nextClosing false (pos == true) b) ne nw sw) =
          valueAt x (y + twistSign pos * x) b nw ne sw := by
  decide +kernel

/-- The directions along the arcs and across the crossings of a tangle diagram. -/
def IsDirection (T : TangleB.PD 2 2)
    (out : (Fin T.numCrossings × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2) → Bool) : Prop :=
  (∀ z, out (T.edge z) = !out z) ∧ ∀ c i, out (inl (c, i + 2)) = !out (inl (c, i))

/-- Both closures have the closed value for the fraction `x / y`, for all directions. -/
def HasClosedValue (T : TangleB.PD 2 2) (x y : ZMod 12) : Prop :=
  ∀ out, IsDirection T out →
    endsFit x y (out (inr endNW)) (out (inr endNE)) (out (inr endSW)) (out (inr endSE)) = true ∧
      ∀ b, closureValue T out b =
        valueAt x y b (out (inr endNW)) (out (inr endNE)) (out (inr endSW))

/-- A horizontal twist keeps the closed form. -/
theorem HasClosedValue.hTwist {T : TangleB.PD 2 2} {x y : ZMod 12} (h : HasClosedValue T x y)
    (pos : Bool) : HasClosedValue (hTwist pos T) (x + twistSign pos * y) y := by
  intro out ⟨he, ho⟩
  obtain ⟨K, hK, hKslot, hKend, hK₁, hK₂, hD₁, hD₂⟩ :=
    exists_thread_detach_detach_extendEdge T.edge_edge T.edge_ne
      (κ := fun i => 3 - i) (b₁ := endNE) (b₂ := endSE) (i₁ := 3) (i₂ := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hold : IsDirection T (out ∘ K) := ⟨fun z => by
    show out (K (T.edge z)) = !out (K z)
    rw [← hK]; exact he _,
    fun c i => by
      show out (K (inl (c, i + 2))) = !out (K (inl (c, i)))
      rw [hKslot, hKslot]; exact ho _ _⟩
  obtain ⟨hfit, hval⟩ := h _ hold
  have h3 : out (inl (Fin.last _, 3)) = !out (inr endNE) := by
    rw [← Bool.not_not (out (inl _))]
    exact congrArg (!·) ((he _).symm.trans (congrArg out hD₁))
  have h2 : out (inl (Fin.last _, 2)) = !out (inr endSE) := by
    rw [← Bool.not_not (out (inl _))]
    exact congrArg (!·) ((he _).symm.trans (congrArg out hD₂))
  have h1 : out (inl (Fin.last _, 1)) = out (inr endNE) := by
    simpa [show (3 : ZMod 4) + 2 = 1 by decide, h3] using ho (Fin.last _) 3
  have h0 : out (inl (Fin.last _, 0)) = out (inr endSE) := by
    simpa [show (2 : ZMod 4) + 2 = 0 by decide, h2] using ho (Fin.last _) 2
  have eNW : (out ∘ K) (inr endNW) = out (inr endNW) :=
    congrArg out (hKend _ (by decide) (by decide))
  have eSW : (out ∘ K) (inr endSW) = out (inr endSW) :=
    congrArg out (hKend _ (by decide) (by decide))
  have eNE : (out ∘ K) (inr endNE) = out (inr endSE) := (congrArg out hK₁).trans h0
  have eSE : (out ∘ K) (inr endSE) = out (inr endNE) := (congrArg out hK₂).trans h1
  rw [eNW, eNE, eSW, eSE] at hfit
  obtain ⟨hfit', hstep⟩ := valueAt_hTwist x y pos _ _ _ _ hfit
  refine ⟨hfit', fun b => ?_⟩
  refine (closureValue_addCrossing T (by decide) (by decide) (by decide) true
    (fun γ b => (isLocalContraction_twist γ b).1) out (old := out ∘ K)
    (fun c i => congrArg out (hKslot c i)) b).trans ?_
  rw [hval, hval, eNW, eNE, eSW]
  exact (congrArg₂ (fun u v => crossingFactor ((u == v) != pos) * _) h0 h1).trans (hstep b)

/-- A vertical twist keeps the closed form. -/
theorem HasClosedValue.vTwist {T : TangleB.PD 2 2} {x y : ZMod 12} (h : HasClosedValue T x y)
    (pos : Bool) : HasClosedValue (vTwist pos T) x (y + twistSign pos * x) := by
  intro out ⟨he, ho⟩
  obtain ⟨K, hK, hKslot, hKend, hK₁, hK₂, hD₁, hD₂⟩ :=
    exists_thread_detach_detach_extendEdge T.edge_edge T.edge_ne
      (κ := fun i => 1 - i) (b₁ := endNW) (b₂ := endNE) (i₁ := 0) (i₂ := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hold : IsDirection T (out ∘ K) := ⟨fun z => by
    show out (K (T.edge z)) = !out (K z)
    rw [← hK]; exact he _,
    fun c i => by
      show out (K (inl (c, i + 2))) = !out (K (inl (c, i)))
      rw [hKslot, hKslot]; exact ho _ _⟩
  obtain ⟨hfit, hval⟩ := h _ hold
  have h0 : out (inl (Fin.last _, 0)) = !out (inr endNW) := by
    rw [← Bool.not_not (out (inl _))]
    exact congrArg (!·) ((he _).symm.trans (congrArg out hD₁))
  have h3 : out (inl (Fin.last _, 3)) = !out (inr endNE) := by
    rw [← Bool.not_not (out (inl _))]
    exact congrArg (!·) ((he _).symm.trans (congrArg out hD₂))
  have h1 : out (inl (Fin.last _, 1)) = out (inr endNE) := by
    simpa [show (3 : ZMod 4) + 2 = 1 by decide, h3] using ho (Fin.last _) 3
  have h2 : out (inl (Fin.last _, 2)) = out (inr endNW) := by
    simpa [show (0 : ZMod 4) + 2 = 2 by decide, h0] using ho (Fin.last _) 0
  have eNW : (out ∘ K) (inr endNW) = out (inr endNE) := (congrArg out hK₁).trans h1
  have eNE : (out ∘ K) (inr endNE) = out (inr endNW) := (congrArg out hK₂).trans h2
  have eSW : (out ∘ K) (inr endSW) = out (inr endSW) :=
    congrArg out (hKend _ (by decide) (by decide))
  have eSE : (out ∘ K) (inr endSE) = out (inr endSE) :=
    congrArg out (hKend _ (by decide) (by decide))
  rw [eNW, eNE, eSW, eSE] at hfit
  obtain ⟨hfit', hstep⟩ := valueAt_vTwist x y pos _ _ _ _ hfit
  refine ⟨hfit', fun b => ?_⟩
  refine (closureValue_addCrossing T (by decide) (by decide) (by decide) false
    (fun γ b => (isLocalContraction_twist γ b).2) out (old := out ∘ K)
    (fun c i => congrArg out (hKslot c i)) b).trans ?_
  rw [hval, hval, eNW, eNE, eSW]
  exact (congrArg₂ (fun u v => crossingFactor ((u == v) != pos) * _) h0 h1).trans (hstep b)

/-- A band of twists keeps the closed form. -/
theorem HasClosedValue.iterate {T : TangleB.PD 2 2} {x y : ZMod 12} (h : HasClosedValue T x y)
    (pos : Bool) : ∀ m : ℕ,
    HasClosedValue ((Diagram.hTwist pos)^[m] T) (x + twistSign pos * m * y) y ∧
      HasClosedValue ((Diagram.vTwist pos)^[m] T) x (y + twistSign pos * m * x)
  | 0 => by simpa using h
  | m + 1 => by
    obtain ⟨h₁, h₂⟩ := h.iterate pos m
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact ⟨(show x + twistSign pos * m * y + twistSign pos * y =
        x + twistSign pos * ((m + 1 : ℕ) : ZMod 12) * y by push_cast; ring) ▸ h₁.hTwist pos,
      (show y + twistSign pos * m * x + twistSign pos * x =
        y + twistSign pos * ((m + 1 : ℕ) : ZMod 12) * x by push_cast; ring) ▸ h₂.vTwist pos⟩

/-- The length of a band with its sign. -/
theorem twistSign_mul_natAbs (a : ℤ) :
    twistSign (decide (0 < a)) * (a.natAbs : ZMod 12) = (a : ZMod 12) := by
  unfold twistSign
  by_cases ha : 0 < a
  · rw [decide_eq_true ha, if_pos rfl, one_mul, ← Int.cast_natCast, Int.natAbs_of_nonneg ha.le]
  · rw [decide_eq_false ha, if_neg Bool.false_ne_true, neg_one_mul, ← Int.cast_natCast,
      ← Int.cast_neg]
    exact congrArg _ (by omega)

/-- The diagrams without crossings have the closed form. -/
theorem hasClosedValue_nil : HasClosedValue inftyTangle 1 0 ∧ HasClosedValue zeroTangle 0 1 := by
  have key : ∀ (T : TangleB.PD 2 2), T.numCrossings = 0 → T.loops = 0 → ∀ out b c,
      (∀ s, circles T s b = c) → closureValue T out b = 4 ^ (c - 1) := by
    intro T h0 _ out b c hc
    have : IsEmpty (Fin T.numCrossings) := by rw [h0]; infer_instance
    simp [closureValue, weight, closureSum, hc]
  have circ : ∀ (T : TangleB.PD 2 2) (s : Fin T.numCrossings → Bool) (b : Bool) (c : ℕ)
      (f : (Fin T.numCrossings × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2) → Fin c)
      (g : Fin c → (Fin T.numCrossings × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2)),
      T.loops = 0 → (∀ i, f (g i) = i) → (∀ h, f (T.edge h) = f h) →
      (∀ h, f (Sum.map (smoothAt T.oddOver s) (closePair b) h) = f h) →
      (∀ h, g (f h) ∈ reach T.edge (Sum.map (smoothAt T.oddOver s) (closePair b)) 2 h) →
      circles T s b = c := fun T s b c f g hl h₁ h₂ h₃ h₄ => by
    rw [circles, hl, add_zero]; exact numCircles_eq_of_labels _ _ f g 2 h₁ h₂ h₃ h₄
  constructor <;> rintro out ⟨he, -⟩
  · have e1 : out (inr endSW) = !out (inr endNW) := by
      rw [← he]; exact congrArg out (by decide)
    have e2 : out (inr endSE) = !out (inr endNE) := by
      rw [← he]; exact congrArg out (by decide)
    have ht : closureValue inftyTangle out true = 1 := key _ rfl rfl out true 1 fun s =>
      circ inftyTangle s true 1 (fun _ => 0) (fun _ => inr endNW) rfl
        (by decide) (by decide) (by revert s; decide) (by revert s; decide)
    have hf : closureValue inftyTangle out false = 4 := key _ rfl rfl out false 2 fun s =>
      circ inftyTangle s false 2 (Sum.elim (fun d => d.1.elim0) (Sum.elim id id))
        (fun i => inr (inr i)) rfl (by decide) (by decide) (by revert s; decide)
        (by revert s; decide)
    rw [e1, e2]
    refine ⟨by cases out (inr endNW) <;> cases out (inr endNE) <;> decide, fun b => ?_⟩
    cases b <;> simp only [ht, hf] <;>
      cases out (inr endNW) <;> cases out (inr endNE) <;> decide
  · have e1 : out (inr endNE) = !out (inr endNW) := by
      rw [← he]; exact congrArg out (by decide)
    have e2 : out (inr endSE) = !out (inr endSW) := by
      rw [← he]; exact congrArg out (by decide)
    have ht : closureValue zeroTangle out true = 4 := key _ rfl rfl out true 2 fun s =>
      circ zeroTangle s true 2 (Sum.elim (fun d => d.1.elim0) (Sum.elim (fun _ => 0) fun _ => 1))
        (fun i => inr (if i = 0 then endSW else endNW)) rfl (by decide) (by decide)
        (by revert s; decide) (by revert s; decide)
    have hf : closureValue zeroTangle out false = 1 := key _ rfl rfl out false 1 fun s =>
      circ zeroTangle s false 1 (fun _ => 0) (fun _ => inr endNW) rfl
        (by decide) (by decide) (by revert s; decide) (by revert s; decide)
    rw [e1, e2]
    refine ⟨by cases out (inr endNW) <;> cases out (inr endSW) <;> decide, fun b => ?_⟩
    cases b <;> simp only [ht, hf] <;>
      cases out (inr endNW) <;> cases out (inr endSW) <;> decide

/-- The diagrams of rational tangles have the closed form of their fractions. -/
theorem hasClosedValue_rationalAux : ∀ (b : Bool) (l : List ℤ),
    HasClosedValue (rationalAux b l) (auxFraction b l).1 (auxFraction b l).2
  | true, [] => by simpa [rationalAux, auxFraction, fraction] using hasClosedValue_nil.1
  | false, [] => by simpa [rationalAux, auxFraction, fraction] using hasClosedValue_nil.2
  | true, a :: l => by
    have h := ((hasClosedValue_rationalAux false l).iterate (decide (0 < a)) a.natAbs).1
    simp only [rationalAux, auxFraction, fraction, Prod.swap] at h ⊢
    rw [twistSign_mul_natAbs] at h
    push_cast
    rwa [add_comm ((a : ZMod 12) * _)]
  | false, a :: l => by
    have h := ((hasClosedValue_rationalAux true l).iterate (decide (0 < a)) a.natAbs).2
    simp only [rationalAux, auxFraction, fraction, Prod.swap] at h ⊢
    rw [twistSign_mul_natAbs] at h
    push_cast
    rwa [add_comm ((a : ZMod 12) * _)]

/-! ### The numerator closure -/

/-- `t ^ (1 / 2) = 2` in `ℤ/13`. -/
def root : (ZMod 13)ˣ := ⟨2, 7, by decide, by decide⟩

/-- When no arc of a tangle diagram joins two ends, the numerator closure is read off by sending
each end to the dart joined to the end it is closed to. -/
theorem numerator_edge {T : TangleB.PD 2 2} (g : Fin 2 ⊕ Fin 2 → Fin T.numCrossings × ZMod 4)
    (hg : ∀ e, T.edge (inr e) = inl (g e)) (z : (Fin T.numCrossings × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2)) :
    (numerator T).edge (Sum.elim id (fun e => g (closePair true e)) z) =
      Sum.elim id (fun e => g (closePair true e)) (T.edge z) := by
  set d₁ := detach T.edge (inr endNW) (inr endNE)
  let K := fun z => threadPair d₁ (inr endSW) (inr endSE)
    (threadPair T.edge (inr endNW) (inr endNE) z)
  have hne : ∀ x y : Fin 2 ⊕ Fin 2, T.edge (inr x) ≠ inr y := by simp [hg]
  have h₁ : ∀ e, e ≠ endNW → e ≠ endNE → d₁ (inr e) = inl (g e) := fun e h h' =>
    (detach_apply_of_ne_of_ne T.edge_edge (by simpa using h) (by simpa using h')
      (hne _ _) (hne _ _)).trans (hg e)
  have hK : ∀ z, K z = inl (Sum.elim id (fun e => g (closePair true e)) z) := by
    have hstay : ∀ w, w ≠ inr endNW → w ≠ inr endNE →
        threadPair T.edge (inr endNW) (inr endNE) w = w := fun w h h' => threadPair_of_ne h h'
    rintro (d | e)
    · show threadPair d₁ _ _ (threadPair T.edge _ _ (inl d)) = _
      rw [hstay _ (by simp) (by simp), threadPair_of_ne (by simp) (by simp)]
      rfl
    show threadPair d₁ _ _ (threadPair T.edge _ _ (inr e)) = _
    have hE : ∀ e : Fin 2 ⊕ Fin 2, e = endSW ∨ e = endSE ∨ e = endNW ∨ e = endNE := by decide
    rcases hE e with rfl | rfl | rfl | rfl
    · rw [hstay _ (by simp) (by simp), threadPair_left (by simp), h₁ _ (by decide) (by decide)]
      rfl
    · rw [hstay _ (by simp) (by simp), threadPair_right, h₁ _ (by decide) (by decide)]
      rfl
    · rw [threadPair_left (e := T.edge) (by simp), hg, threadPair_of_ne (by simp) (by simp)]
      rfl
    · rw [threadPair_right (e := T.edge), hg, threadPair_of_ne (by simp) (by simp)]
      rfl
  have h := detach_threadPair (detach_detach T.edge_edge (inr endNW) (inr endNE))
    (detach_ne T.edge_ne _ _) (a := inr endSW) (b := inr endSE) (by simp)
    (threadPair T.edge (inr endNW) (inr endNE) z)
  rw [detach_threadPair T.edge_edge T.edge_ne (by simp)] at h
  have h' : detach d₁ (inr endSW) (inr endSE) (K z) = K (T.edge z) := h
  rw [hK, hK] at h'
  exact pull_eq (ι := inl) (ρ := Sum.getLeft?) (fun _ => rfl) h'

/-- Closing up keeps the circles, when every end leads to a crossing. -/
theorem numCircles_closed
    (E : (Fin n × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2) → (Fin n × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2))
    (E' τ : Fin n × ZMod 4 → Fin n × ZMod 4) (g : Fin 2 ⊕ Fin 2 → Fin n × ZMod 4)
    (hg : ∀ e, E (inr e) = inl (g e))
    (h : ∀ z, E' (Sum.elim id (fun e => g (closePair true e)) z) =
      Sum.elim id (fun e => g (closePair true e)) (E z)) :
    StateCircles.numCircles E (Sum.map τ (closePair true)) = StateCircles.numCircles E' τ := by
  have hclose : ∀ e, closePair true (closePair true e) = e := by decide
  refine numCircles_eq E _ E' τ inl (Sum.elim id fun e => g (closePair true e)) (fun u => rfl)
    (fun u => ?_) (fun u => rel_snd _ _ (inl u)) (fun z => Or.inr (Or.inl (h z).symm)) ?_ ?_
  · have h' : E' u = Sum.elim id (fun e => g (closePair true e)) (E (inl u)) := h (inl u)
    rw [h']
    refine rel_trans (rel_fst _ _ _) ?_
    generalize E (inl u) = z
    rcases z with d | e
    · exact rel_refl _ _ _
    · rw [Sum.elim_inr, ← hg]
      exact rel_trans (rel_snd _ _ _) (rel_fst _ _ _)
  · rintro (d | e)
    · exact Or.inr (Or.inr rfl)
    · have h' := h (inr e)
      rw [hg] at h'
      exact Or.inr (Or.inl ((congrArg g (hclose e)).trans h'.symm))
  · rintro (d | e)
    · exact rel_refl _ _ _
    · rw [Sum.elim_inr, ← hg]
      exact rel_trans (rel_snd _ _ _) (rel_fst _ _ _)

/-- The Jones value of the numerator closure of a diagram without arcs between two ends and
without loops is the value of the tangle for the directions induced at the ends. -/
theorem exists_jonesAt_numerator {T : TangleB.PD 2 2} (hl : T.loops = 0)
    (hN : (numerator T).loops = 0) (g : Fin 2 ⊕ Fin 2 → Fin T.numCrossings × ZMod 4)
    (hg : ∀ e, T.edge (inr e) = inl (g e)) (o : (numerator T).Orientation) :
    ∃ out, IsDirection T out ∧ LinkPoly.jonesAt root (numerator T) o = closureValue T out true ∧
      ∀ e, out (inr (closePair true e)) = !out (inr e) ∧ out (inr (closePair true e)) = o.out (g e) := by
  let lab : (Fin T.numCrossings × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2) → Fin T.numCrossings × ZMod 4 :=
    Sum.elim id (fun e => g (closePair true e))
  let out : (Fin T.numCrossings × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2) → Bool := fun z => o.out (lab z)
  have hclose : ∀ e, closePair true (closePair true e) = e := by decide
  have hjoin : ∀ e, (numerator T).edge (g (closePair true e)) = g e := fun e => by
    have h := numerator_edge g hg (inr e)
    rw [hg] at h
    exact h
  have hedge : ∀ e, out (inr (closePair true e)) = o.out (g e) := fun e =>
    congrArg (fun x => o.out (g x)) (hclose e)
  refine ⟨out, ⟨fun z => (congrArg o.out (numerator_edge g hg z).symm).trans (o.out_edge _),
    fun c i => o.out_opp (c, i)⟩, ?_, fun e => ⟨?_, hedge e⟩⟩
  pick_goal 2
  · exact (hedge e).trans ((congrArg o.out (hjoin e).symm).trans (o.out_edge _))
  have hcirc : ∀ s : (numerator T).State, (numerator T).numCircles s = circles T s true :=
    fun s => (PD.numCircles_eq _ s).trans (congrArg₂ (· + ·)
      (numCircles_closed T.edge (numerator T).edge ((numerator T).smooth s) g hg
        (numerator_edge g hg)).symm (hN.trans hl.symm))
  have hw : weight T out =
      ∏ c, if (numerator T).sign o c = 1 then (11 : ZMod 13) else 3 := by
    refine Finset.prod_congr rfl fun c _ => ?_
    have hover : (numerator T).oddOver c = T.oddOver c := by
      show (decide ((1 : ZMod 4) = 1 ∨ (1 : ZMod 4) = 3) == T.oddOver c) = _
      cases T.oddOver c <;> rfl
    show crossingFactor ((o.out (c, 0) == o.out (c, 1)) != T.oddOver c) = _
    unfold PD.sign crossingFactor
    rw [hover]
    cases (o.out (c, 0) == o.out (c, 1)) != T.oddOver c <;> rfl
  have hneg : (Finset.univ.filter fun c => ¬ (numerator T).sign o c = 1) =
      Finset.univ.filter fun c => (numerator T).sign o c = -1 := by
    ext c
    rcases PD.sign_eq_one_or _ o c with h | h <;> simp [h]
  have hsign : ∀ p m : ℕ, (-1 : ZMod 13) ^ (p + m) * 2 ^ p * 7 ^ (2 * m) = 11 ^ p * 3 ^ m := by
    intro p m
    rw [show (11 : ZMod 13) = -1 * 2 from rfl, show (3 : ZMod 13) = -1 * 7 ^ 2 from rfl, pow_mul,
      mul_pow (-1 : ZMod 13) 2, mul_pow (-1 : ZMod 13) (7 ^ 2), pow_add]
    ring
  show _ = weight T out * closureSum T true
  rw [hw, Finset.prod_ite, Finset.prod_const, Finset.prod_const, hneg, ← hsign,
    LinkPoly.card_sign_add_card_sign]
  refine congrArg₂ (· * ·) rfl (Finset.sum_congr rfl fun s _ => ?_)
  have hprod : ∀ {m : ℕ} (s : Fin m → Bool), (∏ c, if s c then (2 : ZMod 13) else 1) =
      2 ^ (Finset.univ.filter fun c => s c = true).card := fun s => by simp [Finset.prod_ite]
  exact congrArg₂ (· * ·) (hprod s).symm (congrArg (fun c => (4 : ZMod 13) ^ (c - 1)) (hcirc s))

/-- **The value of the Jones polynomial of a closed rational tangle.**  For a fraction `x / y`
with `x`, `y` non-zero the Jones state sum at `2` in `ℤ/13` of the numerator closure is
`valueAt` of the residues of `x` and `y` modulo `12` and of the directions at the four ends,
which are `false` at `NW` and `SW` if both closing arcs run from left to right. -/
theorem jonesAt_numerator_rationalTangle {l : List ℤ} (hx : (fraction l).1 ≠ 0)
    (hy : (fraction l).2 ≠ 0) (o : (numerator (rationalTangle l)).Orientation) :
    ∃ nw sw : Bool,
      endsFit (fraction l).1 (fraction l).2 nw (!nw) sw (!sw) = true ∧
      LinkPoly.jonesAt root (numerator (rationalTangle l)) o =
        valueAt (fraction l).1 (fraction l).2 true nw (!nw) sw ∧
      ((∀ e d, (rationalTangle l).edge (inr e) = inl d →
          o.out d = decide (e = endNW ∨ e = endSW)) → nw = false ∧ sw = false) := by
  obtain ⟨hl, harc⟩ := rationalAux_arcs true l
  have hend : ∀ e, ∃ d, (rationalTangle l).edge (inr e) = inl d := fun e => by
    rcases h : (rationalTangle l).edge (inr e) with d | e'
    · exact ⟨d, rfl⟩
    · exfalso
      rcases harc e e' h with ⟨-, h⟩ | ⟨-, h⟩
      exacts [hx h, hy h]
  choose g hg using hend
  obtain ⟨out, hdir, hval, hout⟩ :=
    exists_jonesAt_numerator hl (loops_numerator_rationalTangle hx hy) g hg o
  obtain ⟨hfit, hclosed⟩ := hasClosedValue_rationalAux true l out hdir
  have hNE : out (inr endNE) = !out (inr endNW) := (hout endNW).1
  have hSE : out (inr endSE) = !out (inr endSW) := (hout endSW).1
  simp only [auxFraction, hNE, hSE] at hfit hclosed
  exact ⟨_, _, hfit, hval.trans (hclosed true), fun hrun =>
    ⟨(hout endNE).2.trans ((hrun _ _ (hg _)).trans (by decide)),
      (hout endSE).2.trans ((hrun _ _ (hg _)).trans (by decide))⟩⟩

end RationalJones

end Diagram
