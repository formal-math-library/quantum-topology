/-
The identities behind the structure relation of the bimodule of a maximum.
-/
import Canon.Lemmas.BorderedKnot.MaximumStates
import Canon.Lemmas.BorderedKnot.SliceProduct
import Canon.BorderedKnot.Maximum

/-!
# The identities of the bimodule of a maximum

A maximum at `c` spreads a pure element of the slice above to one of the slice below, with weight
zero at the two new positions.  Without inputs there are two kinds of terms: a loop at every
state, with a full turn at one new position and the exterior generator of the other, and a switch
between the two states over the same state, with half a turn at both.  The identities below are
the structure relation of these operations with zero, one and two inputs.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.SlicePure.spreadMax_mul`, `BorderedKnot.SlicePure.spreadMax_mul_detour`:
  two inputs.
* `BorderedKnot.SlicePure.deriv_spreadMax`, `BorderedKnot.SlicePure.maxLoop_comm`,
  `BorderedKnot.SlicePure.maxSwitch_comm`, `BorderedKnot.SlicePure.maxSwitch_eq_none`: one input.
* `BorderedKnot.SlicePure.deriv_maxLoop`, `BorderedKnot.SlicePure.maxSwitch_mul`: no input.
-/

namespace BorderedKnot

open SliceState

namespace SliceState

/-- Positions are shifted injectively. -/
theorem shiftUp_injective (c : ℕ) : Function.Injective (shiftUp c) := fun a b h => by
  unfold shiftUp at h; split_ifs at h <;> omega

variable {c m : ℕ} {x x' y y' : Finset ℕ}

/-- States below with counts out of reach of those above are not close. -/
theorem MaxPair.not_close (hc : 1 ≤ c) (h : MaxPair c x x') (k : MaxPair c y y')
    (hn : ¬ (countFrom y' c + 1 ≤ countFrom x c ∧ countFrom x c ≤ countFrom y' (c - 1) + 1)) :
    ¬ Close x y := fun hxy => by
  have h1 := (hxy (c - 1)).1
  have h2 := (hxy (c + 1)).2
  rw [show c - 1 + 1 = c by omega, k.countFrom_low (show c - 1 < c by omega)] at h1
  rw [show c + 1 + 1 = c + 2 by omega, k.countFrom_high le_rfl, h.countFrom_succ] at h2
  have h3 := h.countFrom_c
  omega

/-- The admissibility of a weight is kept by spreading it. -/
theorem MaxPair.abs_le_spreadAt (h : MaxPair c x x') (k : MaxPair c y y')
    (e : countFrom x c = countFrom y c) {W : ℕ → ℕ}
    (hW : ∀ t, |countFrom x' t - countFrom y' t| ≤ W t) (t : ℕ) :
    |countFrom x t - countFrom y t| ≤ spreadAt c W t := by
  unfold spreadAt
  split_ifs with h1 h2
  · rw [h.countFrom_low h1, k.countFrom_low h1, add_sub_add_right_eq_sub]
    exact hW t
  · obtain rfl | rfl : t = c ∨ t = c + 1 := by omega
    · simp [e]
    · simp [h.countFrom_succ_eq k e]
  · obtain ⟨s, rfl⟩ : ∃ s, t = s + 2 := ⟨t - 2, by omega⟩
    rw [h.countFrom_high (show c ≤ s by omega), k.countFrom_high (show c ≤ s by omega)]
    simpa using hW s

/-- The states below a maximum lie in the larger slice. -/
theorem MaxPair.le_of (hcm : c ≤ m + 1) (h : MaxPair c x x') (hx : ∀ a ∈ x', a ≤ m) :
    ∀ a ∈ x, a ≤ m + 2 := fun a ha => by
  by_contra hlt
  have := hx _ ((h.high (a - 2) (by omega)).2 (by rwa [show a - 2 + 2 = a by omega]))
  omega

/-- States below over states of one size have one size. -/
theorem MaxPair.card_eq (hc : 1 ≤ c) (h : MaxPair c x x') (k : MaxPair c y y')
    (hxy : x'.card = y'.card) : x.card = y.card := by
  have h1 := h.countFrom_low (show 0 < c from hc)
  have h2 := k.countFrom_low (show 0 < c from hc)
  simp only [countFrom_zero, hxy] at h1 h2
  omega

end SliceState

namespace SlicePure

/-- A pure element spread over a maximum at `c`, between the given states. -/
noncomputable def spreadMax (m c : ℕ) (x y : Finset ℕ) (p : SlicePure) : Option SlicePure :=
  keep (m + 2) ⟨x, y, spreadAt c p.weight, p.gens.image (shiftUp c)⟩

/-- The loop at a state: a full turn at `a` and the exterior generator of `b`. -/
noncomputable def maxLoop (m a b : ℕ) (x : Finset ℕ) : Option SlicePure :=
  keep (m + 2) ⟨x, x, raise a fun _ => 0, {b}⟩

/-- The switch between two states over one: half a turn at both new positions. -/
noncomputable def maxSwitch (m c : ℕ) (x y : Finset ℕ) : Option SlicePure :=
  keep (m + 2) ⟨x, y, fun t => if t = c ∨ t = c + 1 then 1 else 0, ∅⟩

variable {m c : ℕ} {x y z x' : Finset ℕ} {p q : SlicePure}

open Classical in
/-- The product of two kept elements is the kept composite, as vanishing weights form an ideal. -/
theorem mul_keep (hp : IsPure m p) (hq : IsPure m q) (h : p.right = q.left)
    (hd : Disjoint p.gens q.gens) :
    (keep m p).bind (fun u => (keep m q).bind fun v => mul m u v) =
      keep m ⟨p.left, q.right, fun t => p.weight t + q.weight t, p.gens ∪ q.gens⟩ := by
  unfold keep mul keep
  by_cases h1 : Vanishes m p.left p.right p.weight
  · simp [h1, vanishes_comp_left hp hq h h1]
  by_cases h2 : Vanishes m q.left q.right q.weight
  · simp [h1, h2, vanishes_comp_right hp hq h h2]
  simp only [h1, h2, if_false, Option.bind_some]
  simp [h, hd]

/-- A spread element is admissible. -/
theorem IsPure.spreadMax (hc : 1 ≤ c) (hcm : c ≤ m + 1) (hp : IsPure m p)
    (hx : MaxPair c x p.left) (hy : MaxPair c y p.right) (e : countFrom x c = countFrom y c)
    (J : Finset ℕ) : IsPure (m + 2) ⟨x, y, spreadAt c p.weight, J⟩ where
  left_le := hx.le_of hcm hp.left_le
  right_le := hy.le_of hcm hp.right_le
  card_eq := hx.card_eq hc hy hp.card_eq
  min_le := hx.abs_le_spreadAt hy e hp.min_le

/-- Spreading respects products through a reachable middle state. -/
theorem spreadMax_mul (hc : 1 ≤ c) (hcm : c ≤ m + 1) (hp : IsPure m p) (hq : IsPure m q)
    (h : p.right = q.left) (hx : MaxPair c x p.left) (hy : MaxPair c y p.right)
    (hz : MaxPair c z q.right) (e : countFrom x c = countFrom y c)
    (e' : countFrom y c = countFrom z c) :
    (spreadMax m c x y p).bind (fun u => (spreadMax m c y z q).bind fun v => mul (m + 2) u v) =
      (mul m p q).bind (spreadMax m c x z) := by
  classical
  have hd : Disjoint (p.gens.image (shiftUp c)) (q.gens.image (shiftUp c)) ↔
      Disjoint p.gens q.gens := Finset.disjoint_image (shiftUp_injective c)
  have hy' : MaxPair c y q.left := h ▸ hy
  have hw : (fun t => spreadAt c p.weight t + spreadAt c q.weight t) =
      spreadAt c fun t => p.weight t + q.weight t := by
    funext t; unfold spreadAt; split_ifs <;> rfl
  by_cases d : Disjoint p.gens q.gens
  · refine (mul_keep (hp.spreadMax hc hcm hx hy e (p.gens.image (shiftUp c)))
      (hq.spreadMax hc hcm hy' hz e' (q.gens.image (shiftUp c))) rfl
      (hd.2 d)).trans ?_
    simp only [hw]
    rw [← Finset.image_union]
    unfold mul
    simp only [h, d, and_self, if_true]
    unfold keep spreadMax keep
    by_cases v : Vanishes m p.left q.right fun t => p.weight t + q.weight t
    · simp [v, hx.vanishes hc hcm hz (e.trans e') v]
    · simp [v]
  · unfold spreadMax mul keep
    split_ifs <;> simp_all

/-- A product through an unreachable middle state spreads to zero. -/
theorem spreadMax_mul_detour (hc : 1 ≤ c) (hcm : c ≤ m + 1) (hp : IsPure m p) (hq : IsPure m q)
    (h : p.right = q.left) (hx : MaxPair c x p.left) (hz : MaxPair c z q.right)
    (e : countFrom x c = countFrom z c) (hpv : ¬ Vanishes m p.left p.right p.weight)
    (hqv : ¬ Vanishes m q.left q.right q.weight)
    (hn : ¬ (countFrom p.right c + 1 ≤ countFrom x c ∧
      countFrom x c ≤ countFrom p.right (c - 1) + 1)) :
    (mul m p q).bind (spreadMax m c x z) = none := by
  classical
  have v : Vanishes (m + 2) x z (spreadAt c fun t => p.weight t + q.weight t) :=
    hx.vanishes_detour (y' := p.right) hc hcm hz e (not_not.1 fun hne => hpv (Or.inl hne))
      (h ▸ not_not.1 fun hne => hqv (Or.inl hne)) hp.left_le hp.right_le hp.card_eq hp.min_le
      (h ▸ hq.min_le) hn
  unfold mul spreadMax keep
  split_ifs <;> simp [v]

/-- Spreading commutes with the derivatives. -/
theorem deriv_spreadMax (hc : 1 ≤ c) (hcm : c ≤ m + 1) (hp : IsPure m p)
    (hx : MaxPair c x p.left) (hy : MaxPair c y p.right) (e : countFrom x c = countFrom y c)
    (j : ℕ) :
    (spreadMax m c x y p).bind (deriv (m + 2) (shiftUp c j)) =
      (deriv m j p).bind (spreadMax m c x y) := by
  classical
  have hw : raise (shiftUp c j) (spreadAt c p.weight) = spreadAt c (raise j p.weight) := by
    funext t
    simp only [raise, spreadAt, shiftUp]
    split_ifs <;> omega
  have hmem : shiftUp c j ∈ p.gens.image (shiftUp c) ↔ j ∈ p.gens :=
    (shiftUp_injective c).mem_finset_image
  have hp' := hp.spreadMax hc hcm hx hy e (p.gens.image (shiftUp c))
  have v1 : Vanishes (m + 2) x y (spreadAt c p.weight) →
      Vanishes (m + 2) x y (spreadAt c (raise j p.weight)) := fun v => by
    rw [← hw]
    exact v.add_right (z := y) (W' := fun t => if t = shiftUp c j then 2 else 0) hp'.left_le
      hp'.right_le hp'.card_eq hp'.min_le fun t => by simp; split <;> omega
  have v2 : Vanishes m p.left p.right (raise j p.weight) →
      Vanishes (m + 2) x y (spreadAt c (raise j p.weight)) := hx.vanishes hc hcm hy e
  have he := Finset.image_erase (shiftUp_injective c) p.gens j
  unfold spreadMax deriv keep
  by_cases hj : j ∈ p.gens <;>
    by_cases n1 : Vanishes (m + 2) x y (spreadAt c p.weight) <;>
    by_cases n2 : Vanishes m p.left p.right (raise j p.weight) <;>
    simp_all

/-- The loop at a state is admissible. -/
theorem IsPure.loop (hx : ∀ a ∈ x, a ≤ m + 2) (a : ℕ) (J : Finset ℕ) :
    IsPure (m + 2) ⟨x, x, SlicePure.raise a fun _ => 0, J⟩ where
  left_le := hx
  right_le := hx
  card_eq := rfl
  min_le t := by simp

/-- The switch between two states over one is admissible. -/
theorem IsPure.switch (hc : 1 ≤ c) (hcm : c ≤ m + 1) (hx : MaxPair c x x')
    (hy : MaxPair c y x') (hx' : ∀ a ∈ x', a ≤ m) :
    IsPure (m + 2) ⟨x, y, fun t => if t = c ∨ t = c + 1 then 1 else 0, ∅⟩ where
  left_le := hx.le_of hcm hx'
  right_le := hy.le_of hcm hx'
  card_eq := hx.card_eq hc hy rfl
  min_le t := by
    have hb : ∀ (s : Finset ℕ), 0 ≤ ind s (c + 1) ∧ ind s (c + 1) ≤ 1 := fun s => by
      unfold ind; split <;> norm_num
    have := hb x
    have := hb y
    have := hx.countFrom_c
    have := hy.countFrom_c
    have := hx.countFrom_succ
    have := hy.countFrom_succ
    rcases lt_or_ge t c with ht | ht
    · simp [hx.countFrom_low ht, hy.countFrom_low ht, show t ≠ c by omega,
        show t ≠ c + 1 by omega]
    rcases lt_or_ge t (c + 2) with ht' | ht'
    · obtain rfl | rfl : t = c ∨ t = c + 1 := by omega
      all_goals simp only [or_true, true_or, if_true, Nat.cast_one, abs_le]; constructor <;> omega
    · obtain ⟨s, rfl⟩ : ∃ s, t = s + 2 := ⟨t - 2, by omega⟩
      simp [hx.countFrom_high (show c ≤ s by omega), hy.countFrom_high (show c ≤ s by omega),
        show s + 2 ≠ c by omega,
        show s + 2 ≠ c + 1 by omega]

/-- Loops commute with spread elements. -/
theorem maxLoop_comm (hc : 1 ≤ c) (hcm : c ≤ m + 1) (hp : IsPure m p)
    (hx : MaxPair c x p.left) (hy : MaxPair c y p.right) (e : countFrom x c = countFrom y c)
    {a b : ℕ} (hb : b = c ∨ b = c + 1) :
    (maxLoop m a b x).bind (fun u => (spreadMax m c x y p).bind fun v => mul (m + 2) u v) =
      (spreadMax m c x y p).bind (fun u => (maxLoop m a b y).bind fun v => mul (m + 2) u v) := by
  classical
  have hp' := hp.spreadMax hc hcm hx hy e (p.gens.image (shiftUp c))
  have hd : Disjoint ({b} : Finset ℕ) (p.gens.image (shiftUp c)) := by
    simp only [Finset.disjoint_singleton_left, Finset.mem_image, not_exists, not_and]
    intro t _ ht
    unfold shiftUp at ht
    split_ifs at ht <;> omega
  rw [maxLoop, spreadMax, mul_keep (IsPure.loop hp'.left_le a _) hp' rfl hd,
    maxLoop, mul_keep hp' (IsPure.loop hp'.right_le a _) rfl hd.symm]
  simp only [Finset.union_comm _ ({b} : Finset ℕ), add_comm (raise a (fun _ => 0) _)]

/-- A switch before spreading equals spreading before the switch. -/
theorem maxSwitch_comm (hc : 1 ≤ c) (hcm : c ≤ m + 1) (hp : IsPure m p) {w : Finset ℕ}
    (hx : MaxPair c x p.left) (hy : MaxPair c y p.left) (hw : MaxPair c w p.right)
    (hz : MaxPair c z p.right) (ey : countFrom y c = countFrom z c)
    (ew : countFrom x c = countFrom w c) :
    (maxSwitch m c x y).bind (fun u => (spreadMax m c y z p).bind fun v => mul (m + 2) u v) =
      (spreadMax m c x w p).bind (fun u => (maxSwitch m c w z).bind fun v => mul (m + 2) u v) := by
  classical
  rw [maxSwitch, spreadMax, mul_keep (IsPure.switch hc hcm hx hy hp.left_le)
      (hp.spreadMax hc hcm hy hz ey (p.gens.image (shiftUp c))) rfl (by simp),
    spreadMax, maxSwitch, mul_keep (hp.spreadMax hc hcm hx hw ew (p.gens.image (shiftUp c)))
      (IsPure.switch hc hcm hw hz hp.right_le) rfl (by simp)]
  simp only [Finset.empty_union, Finset.union_empty, add_comm (spreadAt c p.weight _)]

/-- A composite of a switch and a spread element between states out of reach vanishes. -/
theorem maxSwitch_eq_none (hc : 1 ≤ c) {z' : Finset ℕ} (hx : MaxPair c x x')
    (hz : MaxPair c z z')
    (hn : ¬ (countFrom z' c + 1 ≤ countFrom x c ∧ countFrom x c ≤ countFrom z' (c - 1) + 1) ∨
      ¬ (countFrom x' c + 1 ≤ countFrom z c ∧ countFrom z c ≤ countFrom x' (c - 1) + 1))
    (hp : p.left = x) (hq : q.right = z) :
    mul (m + 2) p q = none := by
  classical
  have v : ¬ Close p.left q.right := by
    rcases hn with hn | hn
    · exact hp ▸ hq ▸ hx.not_close hc hz hn
    · exact hp ▸ hq ▸ fun h => hz.not_close hc hx hn h.symm
  unfold mul keep
  split_ifs with h h'
  · rfl
  · exact absurd (Or.inl v) h'
  · rfl

/-- The derivative of a loop is a full turn at both positions. -/
theorem deriv_maxLoop (hx : ∀ a ∈ x, a ≤ m + 2) (a b : ℕ) :
    (maxLoop m a b x).bind (deriv (m + 2) b) =
      keep (m + 2) ⟨x, x, raise b (raise a fun _ => 0), ∅⟩ := by
  classical
  unfold maxLoop deriv keep
  by_cases v : Vanishes (m + 2) x x (raise a fun _ => 0)
  · have v' : Vanishes (m + 2) x x (raise b (raise a fun _ => 0)) :=
      v.add_right (z := x) (W' := fun t => if t = b then 2 else 0) hx hx rfl
        (fun t => by simp) fun t => by simp; split <;> omega
    simp [v, v']
  · simp [v]

/-- Switching back and forth is a full turn at both positions. -/
theorem maxSwitch_mul (hc : 1 ≤ c) (hcm : c ≤ m + 1) (hx : MaxPair c x x')
    (hy : MaxPair c y x') (hx' : ∀ a ∈ x', a ≤ m) :
    (maxSwitch m c x y).bind (fun u => (maxSwitch m c y x).bind fun v => mul (m + 2) u v) =
      keep (m + 2) ⟨x, x, raise (c + 1) (raise c fun _ => 0), ∅⟩ := by
  classical
  rw [maxSwitch, maxSwitch, mul_keep (IsPure.switch hc hcm hx hy hx')
    (IsPure.switch hc hcm hy hx hx') rfl (by simp)]
  congr 2
  funext t
  simp only [raise]
  split_ifs <;> omega

/-- At a state with no other state over the same one, a full turn at both positions vanishes. -/
theorem keep_eq_none_of_single (hc : 1 ≤ c) (hcm : c ≤ m + 1) (hx : MaxPair c x x')
    (h : c - 1 ∉ x') :
    keep (m + 2) ⟨x, x, raise (c + 1) (raise c fun _ => 0), ∅⟩ = none := by
  classical
  have h1 : c - 1 ∉ x := fun hh => h (hx.mid.2 (Or.inl hh))
  have h2 : c + 1 ∉ x := fun hh => h (hx.mid.2 (Or.inr hh))
  refine if_pos (Or.inr ⟨c - 1, c + 1, by omega, by omega, by simp [h1], by simp [h2],
    fun t ht ht' => ⟨rfl, ?_⟩⟩)
  obtain rfl | rfl : t = c ∨ t = c + 1 := by omega
  all_goals simp [raise]

end SlicePure

end BorderedKnot
