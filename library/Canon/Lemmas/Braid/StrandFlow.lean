import Canon.Lemmas.Braid.StrandWalk
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.Ring

/-!
# Values carried along the strands of a set of half-edges

In the setting of `Canon/Lemmas/Braid/StrandWalk.lean` a diagram cut along horizontal lines is a
set of half-edges with two maps: `α` passes to the half-edge at the same point on the other side
of its line, and `β` runs along a piece of strand without crossings to its other end.  Following
a strand from a half-edge `x` means applying `β` and then `α` until an end of a crossing is
reached.

Given a number `ζ y` for every end of a crossing `y`, the value `Braid.strandFlow α β isDart ζ x`
at a half-edge `x` is the number of the end of a crossing that the strand followed from `x`
reaches, and zero if it reaches none (the strand is then a closed curve without crossings).

## Main statements

* `Braid.strandFlow_of_isDart`, `Braid.strandFlow_step`: the value at an end of a crossing, and
  its invariance along a piece of strand.
* `Braid.strandWalk_exists_hit_back`: on a finite set of half-edges, a strand that reaches an end
  of a crossing in one direction reaches one in the other direction.
* `Braid.strandFlow_alpha`, `Braid.strandFlow_beta`: if the numbers at the two ends of every
  strand between crossings are opposite, then the value changes sign from a half-edge to the
  half-edge on the other side of its line, and from one end of a piece of strand to the other.
-/

namespace Braid

variable {H : Type*} (α β : H → H) (isDart : H → Bool)

open Classical in
/-- The number carried by the strand through the half-edge `x`: the number `ζ y` of the first end
of a crossing `y` met by following the strand from `x`, and `0` if no end of a crossing is
met. -/
noncomputable def strandFlow (ζ : H → ℤ) (x : H) : ℤ :=
  if h : ∃ k, isDart ((fun y => α (β y))^[k] x) = true then
    ζ ((fun y => α (β y))^[Nat.find h] x)
  else 0

variable {α β isDart}

/-- The value at a half-edge from which the strand first meets an end of a crossing after `k`
steps. -/
theorem strandFlow_eq_of_hit (ζ : H → ℤ) {x : H} {k : ℕ}
    (hk : isDart ((fun y => α (β y))^[k] x) = true)
    (hmin : ∀ j < k, isDart ((fun y => α (β y))^[j] x) = false) :
    strandFlow α β isDart ζ x = ζ ((fun y => α (β y))^[k] x) := by
  classical
  have hex : ∃ k, isDart ((fun y => α (β y))^[k] x) = true := ⟨k, hk⟩
  have hfind : Nat.find hex = k := by
    rw [Nat.find_eq_iff]
    exact ⟨hk, fun j hj => by simp [hmin j hj]⟩
  unfold strandFlow
  rw [dif_pos hex, hfind]

/-- The value at a half-edge from which the strand meets no end of a crossing is zero. -/
theorem strandFlow_eq_zero (ζ : H → ℤ) {x : H}
    (h : ∀ k, isDart ((fun y => α (β y))^[k] x) = false) :
    strandFlow α β isDart ζ x = 0 := by
  classical
  unfold strandFlow
  rw [dif_neg]
  rintro ⟨k, hk⟩
  rw [h k] at hk
  exact Bool.noConfusion hk

/-- At an end of a crossing the value is its own number. -/
theorem strandFlow_of_isDart (ζ : H → ℤ) {x : H} (hx : isDart x = true) :
    strandFlow α β isDart ζ x = ζ x :=
  strandFlow_eq_of_hit ζ (k := 0) hx fun j hj => absurd hj (Nat.not_lt_zero j)

/-- Every half-edge from which the strand meets an end of a crossing has a first such
meeting. -/
theorem exists_first_hit {x : H} (h : ∃ k, isDart ((fun y => α (β y))^[k] x) = true) :
    ∃ k, isDart ((fun y => α (β y))^[k] x) = true ∧
      ∀ j < k, isDart ((fun y => α (β y))^[j] x) = false := by
  classical
  exact ⟨Nat.find h, Nat.find_spec h, fun j hj => by simpa using Nat.find_min h hj⟩

/-- The value does not change along a piece of strand: it is the same at a half-edge that is not
an end of a crossing and at the half-edge that follows it on the strand. -/
theorem strandFlow_step (ζ : H → ℤ) {x : H} (hx : isDart x = false) :
    strandFlow α β isDart ζ (α (β x)) = strandFlow α β isDart ζ x := by
  by_cases h : ∃ k, isDart ((fun y => α (β y))^[k] (α (β x))) = true
  · obtain ⟨k, hk, hmin⟩ := exists_first_hit h
    have hk' : isDart ((fun y => α (β y))^[k + 1] x) = true := by
      rw [Function.iterate_succ_apply]
      exact hk
    have hmin' : ∀ j < k + 1, isDart ((fun y => α (β y))^[j] x) = false := by
      intro j hj
      cases j with
      | zero => exact hx
      | succ j =>
        rw [Function.iterate_succ_apply]
        exact hmin j (by omega)
    rw [strandFlow_eq_of_hit ζ hk hmin, strandFlow_eq_of_hit ζ hk' hmin',
      Function.iterate_succ_apply]
  · have h1 : ∀ k, isDart ((fun y => α (β y))^[k] (α (β x))) = false := fun k => by
      by_contra hk
      exact h ⟨k, by simpa using hk⟩
    have h2 : ∀ k, isDart ((fun y => α (β y))^[k] x) = false := by
      intro k
      cases k with
      | zero => exact hx
      | succ k =>
        rw [Function.iterate_succ_apply]
        exact h1 k
    rw [strandFlow_eq_zero ζ h1, strandFlow_eq_zero ζ h2]

variable {S : Finset H}
  (hαS : ∀ x ∈ S, α x ∈ S) (hβS : ∀ x ∈ S, β x ∈ S)
  (hαα : ∀ x ∈ S, α (α x) = x)
  (hββ : ∀ x ∈ S, isDart x = false → β (β x) = x)
  (hβD : ∀ x ∈ S, isDart x = false → isDart (β x) = false)

include hαS hβS hαα hββ in
/-- Walking back along a strand: if the first `k` half-edges of the strand followed from `u` are
not ends of crossings, then after `j ≤ k` steps the strand followed from the far side of the
`k`-th one is on the far side of the half-edge that the forward walk visits at step `k - j`. -/
theorem strandWalk_back {u : H} (hu : u ∈ S) {k : ℕ}
    (hk : ∀ j < k, isDart ((fun y => α (β y))^[j] u) = false) (j : ℕ) (hj : j ≤ k) :
    (fun y => α (β y))^[j] (α ((fun y => α (β y))^[k] u)) =
      α ((fun y => α (β y))^[k - j] u) := by
  have hmem : ∀ j, (fun y => α (β y))^[j] u ∈ S := strandWalk_iterate_mem hαS hβS hu
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    obtain ⟨c, hc⟩ : ∃ c, k - j = c + 1 := ⟨k - j - 1, by omega⟩
    have hc' : k - (j + 1) = c := by omega
    rw [hc, hc', Function.iterate_succ_apply']
    show α (β (α (α (β ((fun y => α (β y))^[c] u))))) = α ((fun y => α (β y))^[c] u)
    rw [hαα _ (hβS _ (hmem c)), hββ _ (hmem c) (hk c (by omega))]

include hαS hβS hαα hββ in
/-- A strand that never meets an end of a crossing and comes back to a half-edge it has visited
comes back to its starting point. -/
theorem strandWalk_periodic {u : H} (hu : u ∈ S)
    (hnd : ∀ j, isDart ((fun y => α (β y))^[j] u) = false) (a b : ℕ)
    (h : (fun y => α (β y))^[a] u = (fun y => α (β y))^[a + b] u) :
    u = (fun y => α (β y))^[b] u := by
  have hmem : ∀ j, (fun y => α (β y))^[j] u ∈ S := strandWalk_iterate_mem hαS hβS hu
  induction a with
  | zero => simpa using h
  | succ a ih =>
    apply ih
    have e1 : a + 1 + b = (a + b) + 1 := by omega
    rw [e1, Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
    have h1 : β ((fun y => α (β y))^[a] u) = β ((fun y => α (β y))^[a + b] u) := by
      have := congrArg α h
      rwa [hαα _ (hβS _ (hmem a)), hαα _ (hβS _ (hmem (a + b)))] at this
    have := congrArg β h1
    rwa [hββ _ (hmem a) (hnd a), hββ _ (hmem (a + b)) (hnd (a + b))] at this

include hαS hβS hαα hββ hβD in
/-- On a finite set of half-edges, if the strand followed from `x` meets an end of a crossing,
then so does the strand followed in the other direction, from the far side of `x`. -/
theorem strandWalk_exists_hit_back {x : H} (hx : x ∈ S)
    (h : ∃ k, isDart ((fun y => α (β y))^[k] x) = true) :
    ∃ k, isDart ((fun y => α (β y))^[k] (α x)) = true := by
  by_contra hcon
  have hnd : ∀ j, isDart ((fun y => α (β y))^[j] (α x)) = false := fun j => by
    by_contra hj
    exact hcon ⟨j, by simpa using hj⟩
  have hu : α x ∈ S := hαS x hx
  have hmem : ∀ j, (fun y => α (β y))^[j] (α x) ∈ S := strandWalk_iterate_mem hαS hβS hu
  -- two of the half-edges visited coincide, so the walk returns to its start
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun j : ℕ => (⟨(fun y => α (β y))^[j] (α x), hmem j⟩ : S))
  have heq' : (fun y => α (β y))^[i] (α x) = (fun y => α (β y))^[j] (α x) :=
    congrArg Subtype.val heq
  obtain ⟨b, hb, hper⟩ : ∃ b, 0 < b ∧ α x = (fun y => α (β y))^[b] (α x) := by
    rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
    · refine ⟨j - i, by omega, strandWalk_periodic hαS hβS hαα hββ hu hnd i (j - i) ?_⟩
      rw [Nat.add_sub_cancel' hlt.le]
      exact heq'
    · refine ⟨i - j, by omega, strandWalk_periodic hαS hβS hαα hββ hu hnd j (i - j) ?_⟩
      rw [Nat.add_sub_cancel' hlt.le]
      exact heq'.symm
  -- walking back, the strand from `x` runs through the same half-edges and returns to `x`
  have hback := strandWalk_back hαS hβS hαα hββ hu (k := b) (fun j _ => hnd j)
  rw [← hper, hαα x hx] at hback
  have hfix : (fun y => α (β y))^[b] x = x := by
    rw [hback b le_rfl, Nat.sub_self, Function.iterate_zero, id, hαα x hx]
  have hfree : ∀ j < b, isDart ((fun y => α (β y))^[j] x) = false := by
    intro j hj
    rw [hback j hj.le]
    obtain ⟨c, hc⟩ : ∃ c, b - j = c + 1 := ⟨b - j - 1, by omega⟩
    rw [hc, Function.iterate_succ_apply']
    show isDart (α (α (β ((fun y => α (β y))^[c] (α x))))) = false
    rw [hαα _ (hβS _ (hmem c))]
    exact hβD _ (hmem c) (hnd c)
  obtain ⟨k, hk⟩ := h
  have hmod : (fun y => α (β y))^[k % b] x = (fun y => α (β y))^[k] x :=
    Function.IsPeriodicPt.iterate_mod_apply hfix k
  rw [← hmod, hfree _ (Nat.mod_lt k hb)] at hk
  exact Bool.noConfusion hk

include hαS hβS hαα hββ hβD in
/-- Suppose that the numbers at the two ends of every strand between two ends of crossings are
opposite.  Then the value carried through a half-edge changes sign on passing to the half-edge at
the same point on the other side of the line: the two are followed in opposite directions. -/
theorem strandFlow_alpha (ζ : H → ℤ)
    (hζ : ∀ y ∈ S, isDart y = true → ∀ k, isDart ((fun y => α (β y))^[k] (α y)) = true →
      (∀ j < k, isDart ((fun y => α (β y))^[j] (α y)) = false) →
      ζ ((fun y => α (β y))^[k] (α y)) = -ζ y)
    {x : H} (hx : x ∈ S) :
    strandFlow α β isDart ζ (α x) = -strandFlow α β isDart ζ x := by
  by_cases h : ∃ k, isDart ((fun y => α (β y))^[k] x) = true
  · obtain ⟨k, hk, hmin⟩ := exists_first_hit h
    obtain ⟨k', hk', hmin'⟩ :=
      exists_first_hit (strandWalk_exists_hit_back hαS hβS hαα hββ hβD hx h)
    have hu : α x ∈ S := hαS x hx
    have hmem : ∀ j, (fun y => α (β y))^[j] (α x) ∈ S := strandWalk_iterate_mem hαS hβS hu
    have hback := strandWalk_back hαS hβS hαα hββ hu hmin'
    -- the strand followed from the far side of the end reached backwards passes through `x`
    have hx' : (fun y => α (β y))^[k'] (α ((fun y => α (β y))^[k'] (α x))) = x := by
      rw [hback k' le_rfl, Nat.sub_self, Function.iterate_zero, id, hαα x hx]
    have hfree : ∀ j < k',
        isDart ((fun y => α (β y))^[j] (α ((fun y => α (β y))^[k'] (α x)))) = false := by
      intro j hj
      rw [hback j hj.le]
      obtain ⟨c, hc⟩ : ∃ c, k' - j = c + 1 := ⟨k' - j - 1, by omega⟩
      rw [hc, Function.iterate_succ_apply']
      show isDart (α (α (β ((fun y => α (β y))^[c] (α x))))) = false
      rw [hαα _ (hβS _ (hmem c))]
      exact hβD _ (hmem c) (hmin' c (by omega))
    have hit : isDart ((fun y => α (β y))^[k + k']
        (α ((fun y => α (β y))^[k'] (α x)))) = true := by
      rw [Function.iterate_add_apply, hx']
      exact hk
    have hfree' : ∀ j < k + k',
        isDart ((fun y => α (β y))^[j] (α ((fun y => α (β y))^[k'] (α x)))) = false := by
      intro j hj
      by_cases hjk : j < k'
      · exact hfree j hjk
      · obtain ⟨i, rfl⟩ : ∃ i, j = i + k' := ⟨j - k', by omega⟩
        rw [Function.iterate_add_apply, hx']
        exact hmin i (by omega)
    have key := hζ _ (hmem k') hk' (k + k') hit hfree'
    rw [Function.iterate_add_apply, hx'] at key
    rw [strandFlow_eq_of_hit ζ hk hmin, strandFlow_eq_of_hit ζ hk' hmin', key, neg_neg]
  · have h1 : ∀ k, isDart ((fun y => α (β y))^[k] x) = false := fun k => by
      by_contra hk
      exact h ⟨k, by simpa using hk⟩
    have h2 : ∀ k, isDart ((fun y => α (β y))^[k] (α x)) = false := by
      intro k
      by_contra hk
      have := strandWalk_exists_hit_back hαS hβS hαα hββ hβD (hαS x hx) ⟨k, by simpa using hk⟩
      rw [hαα x hx] at this
      exact h this
    rw [strandFlow_eq_zero ζ h1, strandFlow_eq_zero ζ h2, neg_zero]

include hαS hβS hαα hββ hβD in
/-- Under the same hypothesis the value changes sign from one end of a piece of strand without
crossings to its other end. -/
theorem strandFlow_beta (ζ : H → ℤ)
    (hζ : ∀ y ∈ S, isDart y = true → ∀ k, isDart ((fun y => α (β y))^[k] (α y)) = true →
      (∀ j < k, isDart ((fun y => α (β y))^[j] (α y)) = false) →
      ζ ((fun y => α (β y))^[k] (α y)) = -ζ y)
    {x : H} (hx : x ∈ S) (hd : isDart x = false) :
    strandFlow α β isDart ζ (β x) = -strandFlow α β isDart ζ x := by
  have h1 := strandFlow_alpha hαS hβS hαα hββ hβD ζ hζ (hβS x hx)
  rw [strandFlow_step ζ hd] at h1
  rw [h1, neg_neg]

end Braid
