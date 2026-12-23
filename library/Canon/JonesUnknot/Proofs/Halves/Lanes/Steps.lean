/-
Crossings that are added to many discs of knot diagrams at once.
-/
import Canon.JonesUnknot.Proofs.Halves.Clasp
import Canon.JonesUnknot.Proofs.Halves.Lanes.Basic

/-!
# Crossings for many discs at once

Many discs of knot diagrams are made crossing by crossing, one in each lane, and what is known about
them is calculated side by side.  A state is a list of data, and an element of it has an entry for
each disc.

* `RefinedNotions.Lanes.digit`: the number whose binary digits are in a lane.
* `RefinedNotions.Lanes.step`: a new crossing for each disc.
* `RefinedNotions.Lanes.step_of`: what holds of the discs after such a step.
-/

namespace RefinedNotions

namespace JonesUnknot

/-- The place of a letter on the rim. -/
def letterPlace (i : ℕ) : ℕ := if i < 48 then i / 6 else i / 2 - 24

/-- The kind of a letter. -/
def letterKind (i : ℕ) : ℕ := if i < 48 then 2 * (2 - i % 6 / 2) + i % 2 else 6 + i % 2

namespace Disc

/-- The disc with the crossings of a letter of the kind `q` on the first arcs of its rim: for
`q < 6` one crossing with the label `q % 2` that meets `3 - q / 2` arcs, otherwise a clasp on two
arcs. -/
def receiveKind (A : Disc) (q : ℕ) : Disc :=
  if q < 6 then A.attach (3 - q / 2) (q % 2 == 1) else
    ((A.attach 1 (q % 2 == 1)).rotate 1).attach 3 (!(q % 2 == 1))

/-- The disc with the crossings of a letter, from the place and the kind of the letter. -/
theorem step_eq (A : Disc) (i : ℕ) :
    A.step i = (A.rotate (letterPlace i)).receiveKind (letterKind i) := by
  unfold letterPlace letterKind receiveKind
  by_cases hi : i < 48
  · rw [step_of_lt A hi, if_pos hi, if_pos hi, if_pos (by omega), act,
      show 3 - (2 * (2 - i % 6 / 2) + i % 2) / 2 = i % 6 / 2 + 1 by omega,
      show (2 * (2 - i % 6 / 2) + i % 2) % 2 = i % 2 by omega]
  · rw [step_of_le A (not_lt.1 hi), if_neg hi, if_neg hi, if_neg (by omega), act, act]
    have h : ∀ b < 2, (11 - b) / 6 = 1 ∧ (11 - b) % 6 / 2 + 1 = 3 ∧
        ((11 - b) % 2 == 1) = !(b == 1) ∧ (6 + b) % 2 = b := by decide
    obtain ⟨h1, h2, h3, h4⟩ := h (i % 2) (Nat.mod_lt i two_pos)
    rw [h1, h2, h3, h4, show (6 * (i / 2 - 24) + i % 2) / 6 = i / 2 - 24 by omega,
      show (6 * (i / 2 - 24) + i % 2) % 6 / 2 + 1 = 1 by omega,
      show (6 * (i / 2 - 24) + i % 2) % 2 = i % 2 by omega]

end Disc

end JonesUnknot

namespace Lanes

open JonesUnknot

/-- The number whose binary digits are in the lane `j` of the masks. -/
def digit : List ℕ → ℕ → ℕ
  | [], _ => 0
  | c :: cs, j => (c.testBit j).toNat + 2 * digit cs j

variable {E : Type} (L : Lanes E)

/-- The element with the number `k` of a list, or `z` if the list is too short. -/
def item (z : E) (l : List E) : ℕ → E :=
  l.rec (fun _ => z) fun a _ f k => k.rec a fun k _ => f k

/-- The value of a function at a number that is calculated first. -/
def call (s : ℕ → E) (k : ℕ) : E := k.rec (s 0) fun k _ => s (k + 1)

/-- In each lane the value of `f` at its number. -/
def choose (cs : List ℕ) : (ℕ → E) → E :=
  cs.rec (fun f => f 0) fun c _ g f => L.select c (g fun i => f (2 * i + 1)) (g fun i => f (2 * i))

/-- The rim of each disc is read from the place with the number of its lane, where the element `k`
of a state becomes its element `t k` when the rim is read from the next place. -/
def turnBy (cs : List ℕ) : (ℕ → ℕ) → (ℕ → E) → ℕ → E :=
  cs.rec (fun _ s => s) fun c _ g t s =>
    g (fun k => t (t k)) fun k => L.select c (call s (t k)) (s k)

/-- Each disc gets the crossing with the numbers of its lane: `ps` tells the place on the rim, and
`qs` the kind of the crossing.  After a crossing of the kind `q` the element `k` of the state `s` is
`f s k q`. -/
def step (t : ℕ → ℕ) (f : (ℕ → E) → ℕ → ℕ → E) (ps qs : List ℕ) (s : ℕ → E) (k : ℕ) : E :=
  choose L qs (f (turnBy L ps t s) k)

/-- The sum of the values of `f` at the numbers of a list. -/
def total (f : ℕ → E) (l : List ℕ) : E :=
  l.rec L.zero fun i l _ => l.rec (f i) fun k _ y => L.add (f k) y

/-- The elements of a list. -/
theorem item_eq {z : E} : ∀ {l : List E} {k : ℕ}, item z l k = l.getD k z
  | [], _ | _ :: _, 0 => rfl
  | _ :: l, k + 1 => by
    rw [List.getD_cons_succ]
    exact item_eq (l := l)

theorem call_eq (s : ℕ → E) (k : ℕ) : call s k = s k := by cases k <;> rfl

variable {L} {T : Type*} {val : E → ℕ → T} {j : ℕ}

/-- The value of `f` in a lane. -/
theorem val_choose (hL : L.Selects val) (hj : j < L.width) :
    ∀ (cs : List ℕ) (f : ℕ → E), val (choose L cs f) j = val (f (digit cs j)) j
  | [], _ => rfl
  | c :: cs, f => by
    refine (hL c (choose L cs _) (choose L cs _) j hj).trans ?_
    rw [val_choose hL hj, val_choose hL hj, digit]
    cases c.testBit j <;> simp [add_comm]

/-- The sum in a lane. -/
theorem val_total {S : Type*} [CommRing S] {x : S} {val : E → ℕ → S} (hL : L.Reads x val)
    (hj : j < L.width) (f : ℕ → E) : ∀ l, val (total L f l) j = (l.map fun i => val (f i) j).sum
  | [] => hL.zero j hj
  | i :: l => by
    induction l with
    | nil => simp [total]
    | cons k l ih =>
      refine (hL.add _ (total L f (i :: l)) j hj).trans ?_
      rw [ih]
      simp only [List.map_cons, List.sum_cons]
      ring

variable {K : ℕ} {H : Disc → (ℕ → E) → Prop}

/-- The rim of the disc in a lane is read from the place with the number of the lane, if `H` only
depends on the elements in the lane. -/
theorem turnBy_of (hL : L.Selects val) (hj : j < L.width)
    (hH : ∀ {A s s'}, H A s → (∀ k < K, val (s k) j = val (s' k) j) → H A s') (cs : List ℕ)
    {m : ℕ} {t : ℕ → ℕ} {A : Disc} {s : ℕ → E}
    (ht : ∀ n s, H (A.rotate n) s → H (A.rotate (n + m)) fun k => s (t k)) {n : ℕ}
    (h : H (A.rotate n) s) : H (A.rotate (n + m * digit cs j)) (turnBy L cs t s) := by
  induction cs generalizing m t n s with
  | nil => exact h
  | cons c cs ih =>
    have ht' : ∀ n s, H (A.rotate n) s → H (A.rotate (n + (m + m))) fun k => s (t (t k)) :=
      fun n s h => by
        rw [← add_assoc]
        exact ht _ _ (ht _ _ h)
    have key : H (A.rotate (n + m * (c.testBit j).toNat))
        fun k => L.select c (call s (t k)) (s k) := by
      cases hc : c.testBit j with
      | false => exact hH h fun k _ => by simp [hL _ _ _ j hj, hc]
      | true => exact hH (mul_one m ▸ ht _ _ h) fun k _ => by simp [hL _ _ _ j hj, hc, call_eq]
    have := ih ht' key
    rwa [show n + m * (c.testBit j).toNat + (m + m) * digit cs j = n + m * digit (c :: cs) j by
      rw [digit]
      ring] at this

/-- **Each disc gets the crossing with the numbers of its lane**, if `H` only depends on the
elements in the lane. -/
theorem step_of (hL : L.Selects val) (hj : j < L.width) {t : ℕ → ℕ}
    (hH : ∀ {A s s'}, H A s → (∀ k < K, val (s k) j = val (s' k) j) → H A s')
    {f : (ℕ → E) → ℕ → ℕ → E} {A B : Disc} {s : ℕ → E} (h : H A s)
    (ht : ∀ n s, H (A.rotate n) s → H (A.rotate (n + 1)) fun k => s (t k)) {ps qs : List ℕ}
    {p q : ℕ} (hp : digit ps j = p) (hq : digit qs j = q)
    (hf : ∀ s s', H (A.rotate p) s → (∀ k < K, val (f s k q) j = val (s' k) j) → H B s') :
    H B (step L t f ps qs s) := by
  have h0 : A.rotate 0 = A := by simp [Disc.rotate]
  have h1 := turnBy_of (H := H) hL hj hH ps ht (n := 0) (by rwa [h0])
  rw [zero_add, one_mul, hp] at h1
  exact hf _ _ h1 fun k _ => by rw [step, val_choose hL hj, hq]

end Lanes

end RefinedNotions
