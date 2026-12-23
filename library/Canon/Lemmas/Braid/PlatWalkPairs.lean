/-
The walk along the components of a plat.
-/
import Canon.Lemmas.Braid.HurwitzPair
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Algebra.Group.TypeTags.Basic

/-!
# The walk along a plat

The top of a plat has `m` free ends, in the places below `m`, followed by ends joined in pairs;
so has the bottom, and a permutation `π` gives the bottom place of every top place.  The composite
of the two pairings walks along the components.  If the ends carry signed labels that are
opposite at the two ends of a pair and number the free ends, every component through a free top
end `a` ends at the free bottom end `a`, and a closed component can be joined to an open one
by permuting three top places.

## Main definitions

* `Braid.pairPartner m`: the pairing.
* `Braid.platWalk m π`: the walk.
* `Braid.IsPlatLabelling`: the labels.
* `Braid.IsOnOpen`: a place lies on a component through a free top end.

## Main results

* `Braid.IsPlatLabelling.isOnOpen_of_lt`: the open components join like free ends.
* `Braid.IsPlatLabelling.isOnOpen_merge`: the joining step.
-/

namespace Braid

open Function

/-- The other end of the pair of a place; the places below `m` are their own partners. -/
def pairPartner (m p : ℕ) : ℕ :=
  if p < m then p else if (p - m) % 2 = 0 then p + 1 else p - 1

/-- The pairing is an involution. -/
theorem pairPartner_pairPartner (m p : ℕ) : pairPartner m (pairPartner m p) = p := by
  simp only [pairPartner]
  split_ifs <;> omega

/-- The pairing keeps the set of places of the plat. -/
theorem pairPartner_lt_iff {m r p : ℕ} :
    pairPartner m p < m + 2 * r ↔ p < m + 2 * r := by
  simp only [pairPartner]
  split_ifs <;> omega

/-- The free places are their own partners. -/
theorem pairPartner_of_lt {m p : ℕ} (h : p < m) : pairPartner m p = p := if_pos h

/-- The pairing keeps the set of paired places. -/
theorem le_pairPartner_iff {m p : ℕ} : m ≤ pairPartner m p ↔ m ≤ p := by
  simp only [pairPartner]
  split_ifs <;> omega

/-- A paired place differs from its partner. -/
theorem pairPartner_ne {m p : ℕ} (h : m ≤ p) : pairPartner m p ≠ p := by
  simp only [pairPartner]
  split_ifs <;> omega

/-- Exactly the free places are their own partners. -/
theorem pairPartner_eq_self_iff {m p : ℕ} : pairPartner m p = p ↔ p < m :=
  ⟨fun h => lt_of_not_ge fun h' => pairPartner_ne h' h, pairPartner_of_lt⟩

/-- The pairing of the bottom, read at the top. -/
def bottomPartner (m : ℕ) (π : Equiv.Perm ℕ) (p : ℕ) : ℕ :=
  π.symm (pairPartner m (π p))

/-- The pairing of the bottom, read at the top, is an involution. -/
theorem bottomPartner_bottomPartner (m : ℕ) (π : Equiv.Perm ℕ) (p : ℕ) :
    bottomPartner m π (bottomPartner m π p) = p := by
  simp [bottomPartner, pairPartner_pairPartner]

/-- The walk along the components: across a top pair, then across a bottom pair. -/
def platWalk (m : ℕ) (π : Equiv.Perm ℕ) (p : ℕ) : ℕ :=
  bottomPartner m π (pairPartner m p)

/-- The walk is injective. -/
theorem platWalk_injective (m : ℕ) (π : Equiv.Perm ℕ) : Injective (platWalk m π) :=
  (LeftInverse.injective fun p => bottomPartner_bottomPartner m π p).comp
    (LeftInverse.injective fun p => pairPartner_pairPartner m p)

/-- The place `p` lies on a component through a free top end. -/
def IsOnOpen (m : ℕ) (π : Equiv.Perm ℕ) (p : ℕ) : Prop :=
  ∃ a < m, ∃ i, (platWalk m π)^[i] a = p

/-- Signed labels of the top places: free ends are numbered, the labels at both ends of a pair
are opposite. -/
structure IsPlatLabelling (m r : ℕ) (π : Equiv.Perm ℕ)
    (z : ℕ → Multiplicative (ℕ →₀ ℤ)) : Prop where
  /-- The permutation moves only the places of the plat. -/
  perm_eq : ∀ p, m + 2 * r ≤ p → π p = p
  /-- The label of a free top end. -/
  top_free : ∀ p < m, z p = Multiplicative.ofAdd (Finsupp.single p 1)
  /-- The label of a free bottom end. -/
  bottom_free : ∀ p < m + 2 * r, π p < m → z p = Multiplicative.ofAdd (Finsupp.single (π p) 1)
  /-- A top pair has opposite labels. -/
  top_pair : ∀ p < m + 2 * r, m ≤ p → z (pairPartner m p) = (z p)⁻¹
  /-- A bottom pair has opposite labels. -/
  bottom_pair : ∀ p < m + 2 * r, m ≤ π p → z (bottomPartner m π p) = (z p)⁻¹
  /-- No label is trivial. -/
  ne_inv : ∀ p < m + 2 * r, z p ≠ (z p)⁻¹

namespace IsPlatLabelling

variable {m r : ℕ} {π : Equiv.Perm ℕ} {z : ℕ → Multiplicative (ℕ →₀ ℤ)}

/-- The permutation of a labelled plat keeps the set of places. -/
theorem perm_lt (h : IsPlatLabelling m r π z) {p : ℕ} (hp : p < m + 2 * r) :
    π p < m + 2 * r := by
  by_contra hc
  have h1 := h.perm_eq _ (not_lt.1 hc)
  exact hc ((π.injective h1).symm ▸ hp)

/-- The pairing of the bottom keeps the set of places of a labelled plat. -/
theorem bottomPartner_lt (h : IsPlatLabelling m r π z) {p : ℕ} (hp : p < m + 2 * r) :
    bottomPartner m π p < m + 2 * r := by
  by_contra hc
  have h1 := h.perm_eq _ (not_lt.1 hc)
  rw [bottomPartner, Equiv.apply_symm_apply] at h1
  have := pairPartner_lt_iff.2 (h.perm_lt hp)
  rw [h1] at this
  exact hc this

/-- The walk keeps the set of places of a labelled plat. -/
theorem platWalk_lt (h : IsPlatLabelling m r π z) {p : ℕ} (hp : p < m + 2 * r) :
    platWalk m π p < m + 2 * r :=
  h.bottomPartner_lt (pairPartner_lt_iff.2 hp)

/-- All iterates of the walk keep the set of places of a labelled plat. -/
theorem iterate_lt (h : IsPlatLabelling m r π z) {p : ℕ} (hp : p < m + 2 * r) :
    ∀ i, (platWalk m π)^[i] p < m + 2 * r
  | 0 => hp
  | i + 1 => by
    rw [iterate_succ_apply']
    exact h.platWalk_lt (h.iterate_lt hp i)

/-- Every place of a labelled plat has a positive period under the walk. -/
theorem minimalPeriod_pos (h : IsPlatLabelling m r π z) {p : ℕ} (hp : p < m + 2 * r) :
    0 < minimalPeriod (platWalk m π) p := by
  obtain ⟨i, j, hne, he⟩ := Finite.exists_ne_map_eq_of_infinite
    fun i => (⟨(platWalk m π)^[i] p, h.iterate_lt hp i⟩ : Fin (m + 2 * r))
  have he' : (platWalk m π)^[i] p = (platWalk m π)^[j] p := congrArg Fin.val he
  rcases lt_or_gt_of_ne hne with hij | hij
  · exact IsPeriodicPt.minimalPeriod_pos (n := j - i) (by omega)
      (iterate_cancel (platWalk_injective m π) he'.symm)
  · exact IsPeriodicPt.minimalPeriod_pos (n := i - j) (by omega)
      (iterate_cancel (platWalk_injective m π) he')

/-- The labels along a walk from `p` agree with the label of `p` up to sign. -/
theorem label_iterate (h : IsPlatLabelling m r π z) {p : ℕ} (hp : p < m + 2 * r) :
    ∀ i, z ((platWalk m π)^[i] p) = z p ∨ z ((platWalk m π)^[i] p) = (z p)⁻¹
  | 0 => Or.inl rfl
  | i + 1 => by
    rw [iterate_succ_apply']
    set q := (platWalk m π)^[i] p with hq
    have hqM : q < m + 2 * r := h.iterate_lt hp i
    have h1 : z (pairPartner m q) = z q ∨ z (pairPartner m q) = (z q)⁻¹ := by
      rcases lt_or_ge q m with hm | hm
      · exact Or.inl (by rw [pairPartner_of_lt hm])
      · exact Or.inr (h.top_pair q hqM hm)
    have hPM : pairPartner m q < m + 2 * r := pairPartner_lt_iff.2 hqM
    have h2 : z (platWalk m π q) = z (pairPartner m q) ∨
        z (platWalk m π q) = (z (pairPartner m q))⁻¹ := by
      rcases lt_or_ge (π (pairPartner m q)) m with hm | hm
      · exact Or.inl (by rw [platWalk, bottomPartner, pairPartner_of_lt hm, Equiv.symm_apply_apply])
      · exact Or.inr (h.bottom_pair _ hPM hm)
    rcases h.label_iterate hp i with h3 | h3 <;> rcases h1 with h4 | h4 <;>
      rcases h2 with h5 | h5 <;> simp [h5, h4, hq ▸ h3]

/-- The walk from the partner of the image goes back to the partner. -/
theorem pairPartner_iterate (m : ℕ) (π : Equiv.Perm ℕ) : ∀ (i : ℕ) (p : ℕ),
    (platWalk m π)^[i] (pairPartner m ((platWalk m π)^[i] p)) = pairPartner m p
  | 0, p => rfl
  | i + 1, p => by
    conv_lhs => rw [iterate_succ_apply, iterate_succ_apply']
    have : platWalk m π (pairPartner m (platWalk m π ((platWalk m π)^[i] p))) =
        pairPartner m ((platWalk m π)^[i] p) := by
      simp [platWalk, pairPartner_pairPartner, bottomPartner_bottomPartner]
    rw [this, pairPartner_iterate m π i p]

/-- The partner of a place on an open component is on an open component. -/
theorem isOnOpen_pairPartner (h : IsPlatLabelling m r π z) {p : ℕ} (hp : IsOnOpen m π p) :
    IsOnOpen m π (pairPartner m p) := by
  obtain ⟨a, ha, i, rfl⟩ := hp
  set n := minimalPeriod (platWalk m π) a with hn
  have hn0 : 0 < n := h.minimalPeriod_pos (by omega)
  refine ⟨a, ha, n * (i + 1) - i, ?_⟩
  have h1 : (platWalk m π)^[n * (i + 1)] a = a :=
    (isPeriodicPt_minimalPeriod (platWalk m π) a).mul_const (i + 1)
  have hi : i ≤ n * (i + 1) := le_trans (Nat.le_succ i) (Nat.le_mul_of_pos_left _ hn0)
  refine (platWalk_injective m π).iterate i ?_
  rw [← iterate_add_apply, show i + (n * (i + 1) - i) = n * (i + 1) by omega, h1,
    pairPartner_iterate, pairPartner_of_lt ha]

/-- The walk from a free end reaches no other free end. -/
theorem eq_of_label (h : IsPlatLabelling m r π z) {a b i : ℕ} (ha : a < m) (hb : b < m)
    (he : (platWalk m π)^[i] a = b) : b = a := by
  by_contra hne
  rcases h.label_iterate (show a < m + 2 * r by omega) i with h1 | h1 <;>
    rw [he, h.top_free a ha, h.top_free b hb] at h1 <;>
    simpa [Finsupp.single_apply, hne, Ne.symm hne] using
      congrArg (fun x : Multiplicative (ℕ →₀ ℤ) => x.toAdd b) h1

/-- The free bottom end at the other end of the component of a free top end has the same
number, and so every free bottom end lies on an open component. -/
theorem isOnOpen_of_lt (h : IsPlatLabelling m r π z) {p : ℕ} (hp : π p < m) :
    IsOnOpen m π p := by
  set b := π p with hb
  set n := minimalPeriod (platWalk m π) b with hn
  have hbM : b < m + 2 * r := by omega
  have hn0 : 0 < n := h.minimalPeriod_pos hbM
  have hper : (platWalk m π)^[n] b = b := isPeriodicPt_minimalPeriod _ _
  rcases Nat.even_or_odd' n with ⟨j, hj | hj⟩
  · exfalso
    have h1 : pairPartner m ((platWalk m π)^[j] b) = (platWalk m π)^[j] b := by
      refine (platWalk_injective m π).iterate j ?_
      rw [pairPartner_iterate, pairPartner_of_lt hp, ← iterate_add_apply, ← two_mul, ← hj, hper]
    have h2 := h.eq_of_label hp (pairPartner_eq_self_iff.1 h1) rfl
    have := IsPeriodicPt.minimalPeriod_le (f := platWalk m π) (x := b) (by omega : 0 < j) h2
    omega
  · set u := (platWalk m π)^[j + 1] b with hu
    have huM : u < m + 2 * r := h.iterate_lt hbM _
    have h1 : bottomPartner m π u = u := by
      have e : ∀ x, bottomPartner m π x = platWalk m π (pairPartner m x) := fun x => by
        simp [platWalk, pairPartner_pairPartner]
      refine (platWalk_injective m π).iterate j ?_
      rw [e, ← iterate_succ_apply, hu, pairPartner_iterate, pairPartner_of_lt hp,
        ← iterate_add_apply, show j + (j + 1) = n by omega, hper]
    have h2 : π u < m := by
      have h3 := congrArg π h1
      rw [bottomPartner, Equiv.apply_symm_apply] at h3
      exact pairPartner_eq_self_iff.1 h3
    have h4 : u = p := by
      by_contra hne
      have hne' : π u ≠ b := fun e => hne (π.injective (e.trans hb))
      rcases h.label_iterate hbM (j + 1) with h5 | h5 <;>
        rw [← hu, h.top_free b hp, h.bottom_free u huM h2] at h5 <;>
        simpa [Finsupp.single_apply, hne', Ne.symm hne'] using
          congrArg (fun x : Multiplicative (ℕ →₀ ℤ) => x.toAdd b) h5
    exact ⟨b, hp, j + 1, hu.symm.trans h4⟩

/-- On a closed component the walk keeps the label. -/
theorem label_iterate_of_not_isOnOpen (h : IsPlatLabelling m r π z) {p : ℕ}
    (hp : p < m + 2 * r) (hc : ¬ IsOnOpen m π p) :
    ∀ i, z ((platWalk m π)^[i] p) = z p ∧ ¬ IsOnOpen m π ((platWalk m π)^[i] p)
  | 0 => ⟨rfl, hc⟩
  | i + 1 => by
    obtain ⟨hz, hnot⟩ := h.label_iterate_of_not_isOnOpen hp hc i
    rw [iterate_succ_apply']
    set q := (platWalk m π)^[i] p with hq
    have hqM : q < m + 2 * r := h.iterate_lt hp i
    have hqm : m ≤ q := le_of_not_gt fun hlt => hnot ⟨q, hlt, 0, rfl⟩
    have hP : ¬ IsOnOpen m π (pairPartner m q) := fun ho => hnot <| by
      simpa [pairPartner_pairPartner] using h.isOnOpen_pairPartner ho
    have hb : m ≤ π (pairPartner m q) := le_of_not_gt fun hlt => hP (h.isOnOpen_of_lt hlt)
    refine ⟨?_, fun ho => hP ?_⟩
    · rw [platWalk, h.bottom_pair _ (pairPartner_lt_iff.2 hqM) hb, h.top_pair q hqM hqm,
        inv_inv, hz]
    · obtain ⟨a, ha, j, hj⟩ := ho
      have hn0 := h.minimalPeriod_pos (show a < m + 2 * r by omega)
      have h2 : IsOnOpen m π q := by
        refine ⟨a, ha, j + (minimalPeriod (platWalk m π) a - 1), ?_⟩
        refine (platWalk_injective m π) ?_
        rw [← iterate_succ_apply' (platWalk m π), show (j + (minimalPeriod (platWalk m π) a - 1)).succ =
          j + minimalPeriod (platWalk m π) a by omega, iterate_add_apply,
          iterate_minimalPeriod, hj]
      exact h.isOnOpen_pairPartner h2

/-- The permutation of three top places that joins a closed component through `q` to the
component of the free end `a`. -/
def mergeSwap (m q a : ℕ) : Equiv.Perm ℕ :=
  Equiv.swap q a * Equiv.swap a (pairPartner m q)

/-- Joining a closed component to an open one leaves the open components open and opens the
closed one. -/
theorem isOnOpen_merge (h : IsPlatLabelling m r π z) {q a : ℕ} (hq : q < m + 2 * r)
    (hc : ¬ IsOnOpen m π q) (ha : a < m) {p : ℕ}
    (hp : IsOnOpen m π p ∨ p = q) :
    IsOnOpen m (π * mergeSwap m q a) ((mergeSwap m q a).symm p) := by
  set σ := mergeSwap m q a with hσ
  have hqm : m ≤ q := le_of_not_gt fun hlt => hc ⟨q, hlt, 0, rfl⟩
  set q' := pairPartner m q with hq'
  have hq'q : q' ≠ q := pairPartner_ne hqm
  have hq'm : m ≤ q' := le_pairPartner_iff.2 hqm
  have hq'M : q' < m + 2 * r := pairPartner_lt_iff.2 hq
  have hc' : ¬ IsOnOpen m π q' := fun ho => hc <| by
    simpa [hq', pairPartner_pairPartner] using h.isOnOpen_pairPartner ho
  set R := platWalk m π with hR
  -- the walk of the joined plat, in the places before the permutation
  let R' : ℕ → ℕ := fun x => bottomPartner m π (σ (pairPartner m (σ.symm x)))
  have hconj : ∀ i x, (platWalk m (π * σ))^[i] (σ.symm x) = σ.symm (R'^[i] x) := by
    intro i
    induction i with
    | zero => intro x; rfl
    | succ i ih =>
      intro x
      rw [iterate_succ_apply', iterate_succ_apply', ih]
      simp [R', platWalk, bottomPartner, Equiv.Perm.mul_def]
  have hσa : σ a = q' := by
    simp only [hσ, mergeSwap, ← hq', Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    exact Equiv.swap_apply_of_ne_of_ne hq'q (by omega)
  have hσq : σ q = a := by
    simp only [hσ, mergeSwap, ← hq', Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (show q ≠ a by omega) hq'q.symm, Equiv.swap_apply_left]
  have hσq' : σ q' = q := by
    simp only [hσ, mergeSwap, ← hq', Equiv.Perm.mul_apply, Equiv.swap_apply_right]
  have hσo : ∀ x, x ≠ a → x ≠ q → x ≠ q' → σ x = x := fun x h1 h2 h3 => by
    simp only [hσ, mergeSwap, ← hq', Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_of_ne_of_ne h1 h3, Equiv.swap_apply_of_ne_of_ne h2 h1]
  have hR1 : R' q' = R q := by
    have e : σ.symm q' = a := (σ.symm_apply_eq).2 hσa.symm
    simp only [R', e, pairPartner_of_lt ha, hσa]
    rfl
  have hR2 : R' q = R a := by
    have e : σ.symm q = q' := (σ.symm_apply_eq).2 hσq'.symm
    simp only [R', e, hq', pairPartner_pairPartner, hσq]
    simp [hR, platWalk, pairPartner_of_lt ha]
  have hR3 : ∀ x, x ≠ a → x ≠ q → x ≠ q' → R' x = R x := fun x h1 h2 h3 => by
    have e : σ.symm x = x := (σ.symm_apply_eq).2 (hσo x h1 h2 h3).symm
    have g1 : pairPartner m x ≠ q := fun e => h3 (by rw [hq', ← e, pairPartner_pairPartner])
    have g2 : pairPartner m x ≠ q' := fun e => h2 <| by
      rw [← pairPartner_pairPartner m x, e, hq', pairPartner_pairPartner]
    have g3 : pairPartner m x ≠ a := fun e => h1 <| by
      rw [← pairPartner_pairPartner m x, e, pairPartner_of_lt ha]
    simp [R', e, hσo _ g3 g1 g2, hR, platWalk]
  -- the orbit of `q` is entered from `q'`
  set n := minimalPeriod R q with hn
  have hn0 : 0 < n := h.minimalPeriod_pos hq
  have havoid : ∀ i, 0 < i → i < n → R^[i] q ≠ a ∧ R^[i] q ≠ q ∧ R^[i] q ≠ q' := fun i h0 h1 => by
    refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
    · exact (h.label_iterate_of_not_isOnOpen hq hc i).2 (e ▸ ⟨a, ha, 0, rfl⟩)
    · have := IsPeriodicPt.minimalPeriod_le (f := R) (x := q) h0 e
      omega
    · have := (h.label_iterate_of_not_isOnOpen hq hc i).1
      rw [show (platWalk m π)^[i] q = q' from e, hq', h.top_pair q hq hqm] at this
      exact h.ne_inv q hq this.symm
  have hcirc : ∀ i, 1 ≤ i → i ≤ n → R'^[i] q' = R^[i] q := by
    intro i h1
    induction i, h1 using Nat.le_induction with
    | base => exact fun _ => hR1
    | succ i hi ih =>
      intro hle
      obtain ⟨g1, g2, g3⟩ := havoid i hi (by omega)
      rw [iterate_succ_apply', iterate_succ_apply', ih (by omega), hR3 _ g1 g2 g3]
  have hend : R'^[n] q' = q := (hcirc n hn0 le_rfl).trans iterate_minimalPeriod
  set k := minimalPeriod R a with hk
  have hk0 : 0 < k := h.minimalPeriod_pos (show a < m + 2 * r by omega)
  have hmain : ∀ i, 1 ≤ i → i ≤ k → R'^[i + n] q' = R^[i] a := by
    intro i h1
    induction i, h1 using Nat.le_induction with
    | base =>
      intro _
      rw [iterate_add_apply, hend]
      exact hR2
    | succ i hi ih =>
      intro hle
      have hopen : IsOnOpen m π (R^[i] a) := ⟨a, ha, i, rfl⟩
      have g1 : R^[i] a ≠ a := fun e => by
        have := IsPeriodicPt.minimalPeriod_le (f := R) (x := a) (show 0 < i by omega) e
        omega
      rw [show i + 1 + n = (i + n) + 1 by omega, iterate_succ_apply', iterate_succ_apply',
        ih (by omega), hR3 _ g1 (fun e => hc (e ▸ hopen)) (fun e => hc' (e ▸ hopen))]
  have key : ∀ x, (∃ i, R'^[i] q' = x) → IsOnOpen m (π * σ) (σ.symm x) := by
    rintro x ⟨i, rfl⟩
    exact ⟨a, ha, i, by rw [← hconj, (σ.symm_apply_eq).2 hσa.symm]⟩
  rcases hp with ⟨a', ha', i, rfl⟩ | rfl
  swap
  · exact key _ ⟨n, hend⟩
  by_cases hea : a' = a
  · subst hea
    refine key _ ?_
    rcases Nat.eq_zero_or_pos (i % k) with h0 | h0
    · exact ⟨k + n, by rw [hmain k hk0 le_rfl, iterate_minimalPeriod,
        ← iterate_mod_minimalPeriod_eq, h0]; rfl⟩
    · exact ⟨i % k + n, by
        rw [hmain _ h0 (Nat.mod_lt _ hk0).le, iterate_mod_minimalPeriod_eq]⟩
  · have hstay : ∀ i, R'^[i] a' = R^[i] a' := by
      intro i
      induction i with
      | zero => rfl
      | succ i ih =>
        have hopen : IsOnOpen m π (R^[i] a') := ⟨a', ha', i, rfl⟩
        have g1 : R^[i] a' ≠ a := fun e => hea (h.eq_of_label ha' ha e).symm
        rw [iterate_succ_apply', iterate_succ_apply', ih,
          hR3 _ g1 (fun e => hc (e ▸ hopen)) (fun e => hc' (e ▸ hopen))]
    refine ⟨a', ha', i, ?_⟩
    conv_lhs => rw [← (σ.symm_apply_eq).2 (hσo a' hea (by omega) (by omega)).symm]
    rw [hconj, hstay]

end IsPlatLabelling

end Braid
