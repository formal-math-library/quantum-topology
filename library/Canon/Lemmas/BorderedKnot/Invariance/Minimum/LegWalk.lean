/-
Vanishing along a path of the operation graph of a leftmost minimum.
-/
import Canon.Lemmas.BorderedKnot.MinimumFirst

/-!
# Vanishing along a path of a leftmost minimum

The inputs on a path of the operation graph of a leftmost minimum start at states that hold at most
one of the first two intervals, and together with the least weights from a lifted state they leave
one of the two legs free.  So when an element on the way vanishes, the whole does, and this is
seen below the minimum.

This file contains lemmas and auxiliary definitions for them only.

## Main definitions

* `BorderedKnot.LegWalk.legged`: a weight with the least values at the two legs.
* `BorderedKnot.LegWalk.Free`: an element leaves a leg free.

## Main results

* `BorderedKnot.LegWalk.free_of_spells`: inputs on a path.
* `BorderedKnot.LegWalk.vanishes_walk`: vanishing passes to the whole.
* `BorderedKnot.LegWalk.vanishes_below`: vanishing of the whole is seen below the minimum.
-/

namespace BorderedKnot.LegWalk

open SliceState SlicePure MinimumLowering MinimumQuotient MinimumVertex

attribute [local instance] Classical.propDecidable

/-- The difference of the counts of a lifted state and of `s` at the first point, or the
second. -/
def legGap (s : Finset ℕ) (t : ℕ) : ℤ :=
  if t = 1 then ind s 0 else ind s 0 + ind s 1 - 1

/-- The weight `W` with the least values from a lifted state to `s` at the first two points. -/
def legged (s : Finset ℕ) (W : ℕ → ℕ) (t : ℕ) : ℕ :=
  if t = 1 ∨ t = 2 then (legGap s t).natAbs else W t

/-- An element of weight `W` from `s`, after the least weights up to `s`, leaves a leg free. -/
def Free (s : Finset ℕ) (W : ℕ → ℕ) : Prop :=
  legGap s 1 = 0 ∧ W 1 = 0 ∨ legGap s 2 = 0 ∧ W 2 = 0

/-- The values of a vertex have the parities of the least weights up to `s`. -/
def Compatible (r : Bool) (u : MinimumVertex) (s : Finset ℕ) : Prop :=
  Even (((values u).1 : ℤ) - legGap s (dn r)) ∧
    Even (((values u).2.1 : ℤ) - legGap s (up r))

/-- The difference at a leg is at most one. -/
theorem legGap_le (s : Finset ℕ) (t : ℕ) : -1 ≤ legGap s t ∧ legGap s t ≤ 1 := by
  unfold legGap SliceState.ind
  constructor <;> split_ifs <;> norm_num

/-- A preferred state leaves a leg free. -/
theorem free_of_preferred {s : Finset ℕ} (h : Preferred s) {W : ℕ → ℕ} (h1 : W 1 = 0)
    (h2 : W 2 = 0) : Free s W := by
  by_cases h0 : 0 ∈ s <;> simp [Free, legGap, SliceState.ind, h0, h.1, h1, h2]

variable {n : ℕ} {L : Finset ℕ}

/-- The counts of a lifted state at the two legs. -/
theorem countFrom_legs (hL : 0 ∉ L ∧ 1 ∈ L) {s : Finset ℕ} (hcard : L.card = s.card) {t : ℕ}
    (ht : t = 1 ∨ t = 2) : countFrom L t - countFrom s t = legGap s t := by
  have h1 := countFrom_eq_succ_add_ind L 0
  have h2 := countFrom_eq_succ_add_ind L 1
  have h3 := countFrom_eq_succ_add_ind s 0
  have h4 := countFrom_eq_succ_add_ind s 1
  rw [countFrom_zero, show ind L 0 = 0 from if_neg hL.1, hcard] at h1
  rw [countFrom_zero] at h3
  rw [show ind L 1 = 1 from if_pos hL.2] at h2
  simp only [Nat.reduceAdd, zero_add] at h1 h2 h3 h4
  rcases ht with rfl | rfl <;> simp only [legGap, if_true, show (2 : ℕ) ≠ 1 by omega, if_false] <;>
    omega

/-- A weight with the least values at the legs from a lifted state is admissible when it is so
at the other points. -/
theorem isPure_legged (hL : 0 ∉ L ∧ 1 ∈ L) (hLn : ∀ a ∈ L, a ≤ n) {s : Finset ℕ}
    (hsn : ∀ a ∈ s, a ≤ n) (hcard : L.card = s.card) {W : ℕ → ℕ}
    (hW : ∀ t, t ≠ 1 → t ≠ 2 → |countFrom L t - countFrom s t| ≤ W t) :
    IsPure n ⟨L, s, legged s W, ∅⟩ := by
  refine ⟨hLn, hsn, hcard, fun t => ?_⟩
  show |countFrom L t - countFrom s t| ≤ (legged s W t : ℕ)
  unfold legged
  split_ifs with h
  · rw [countFrom_legs hL hcard h, Int.natCast_natAbs]
  · exact hW t (fun e => h (Or.inl e)) fun e => h (Or.inr e)

/-- One more element that leaves a leg free. -/
theorem vanishes_step (hL : 0 ∉ L ∧ 1 ∈ L) {s s' : Finset ℕ} {W V : ℕ → ℕ}
    (hs : IsPure n ⟨L, s, legged s W, ∅⟩) (hv : IsPure n ⟨s, s', V, ∅⟩) (hf : Free s V) :
    IsPure n ⟨L, s', legged s' fun t => W t + V t, ∅⟩ ∧
      (Vanishes n L s (legged s W) ∨ Vanishes n s s' V →
        Vanishes n L s' (legged s' fun t => W t + V t)) := by
  have hc := hs.comp hv rfl ∅
  have hhigh : ∀ t, t ≠ 1 → t ≠ 2 → legged s W t + V t = W t + V t := fun t h1 h2 => by
    rw [legged, if_neg (not_or.2 ⟨h1, h2⟩)]
  have hq : IsPure n ⟨L, s', legged s' fun t => W t + V t, ∅⟩ :=
    isPure_legged hL hs.left_le hv.right_le hc.card_eq fun t h1 h2 => by
      have := hc.min_le t
      simp only [hhigh t h1 h2] at this
      exact this
  have hz : ∀ t, t = 1 ∨ t = 2 → legGap s t = 0 → V t = 0 →
      legged s W t + V t = 0 ∧ legged s' (fun t => W t + V t) t = 0 := fun t ht h1 h2 => by
    have h0 : legged s W t + V t = 0 := by simp [legged, ht, h1, h2]
    refine ⟨h0, ?_⟩
    have := hc.min_le t
    simp only [h0, Nat.cast_zero, abs_nonpos_iff] at this
    rw [countFrom_legs hL hc.card_eq ht] at this
    simp [legged, ht, this]
  have hf' : (legged s W 1 + V 1 = 0 ∨ legged s W 2 + V 2 = 0) ∧
      (legged s' (fun t => W t + V t) 1 = 0 ∨ legged s' (fun t => W t + V t) 2 = 0) := by
    rcases hf with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨Or.inl (hz 1 (Or.inl rfl) h1 h2).1, Or.inl (hz 1 (Or.inl rfl) h1 h2).2⟩
    · exact ⟨Or.inr (hz 2 (Or.inr rfl) h1 h2).1, Or.inr (hz 2 (Or.inr rfl) h1 h2).2⟩
  refine ⟨hq, fun h =>
    (vanishes_congr_high (p := ⟨L, s', _, ∅⟩) hL hc hq rfl rfl hf'.1 hf'.2 fun t ht => ?_).2 ?_⟩
  · show legged s' (fun t => W t + V t) t = legged s W t + V t
    rw [hhigh t (by omega) (by omega), legged, if_neg (by omega)]
  · exact h.elim (vanishes_comp_left hs hv rfl) (vanishes_comp_right hs hv rfl)

variable {m k : ℕ} {S : Finset ℕ}

/-- An edge keeps compatibility, and its input leaves a leg free. -/
theorem compatible_edge {r : Bool} {u v : MinimumVertex} {a : PureElement m k S}
    (he : edgeOf r a u = some v) (hu : Compatible r u a.left.1) :
    Compatible r v a.right.1 ∧ Free a.left.1 a.weight ∧ ¬ (0 ∈ a.left.1 ∧ 1 ∈ a.left.1) := by
  have e : edgeOf r a u =
      edge (a.weight (dn r)) (a.weight (up r)) (decide (up r ∈ a.gens)) u := by
    cases r <;> simp [edgeOf, up, dn]
  obtain ⟨-, hstep⟩ := (edge_eq_stepVertex _ _ _ u v).1 (Or.inl (e ▸ he))
  have hcard : a.left.1.card = a.right.1.card := a.left.card.trans a.right.card.symm
  have hpar : ∀ t, t = 1 ∨ t = 2 →
      Even ((a.weight t : ℤ) - (legGap a.right.1 t - legGap a.left.1 t)) := fun t ht => by
    have := a.parity t
    rwa [show countFrom a.left.1 t - countFrom a.right.1 t =
        legGap a.right.1 t - legGap a.left.1 t by
      have h1 := countFrom_eq_succ_add_ind a.left.1 0
      have h2 := countFrom_eq_succ_add_ind a.left.1 1
      have h3 := countFrom_eq_succ_add_ind a.right.1 0
      have h4 := countFrom_eq_succ_add_ind a.right.1 1
      rw [countFrom_zero] at h1 h3
      simp only [Nat.reduceAdd, zero_add, hcard] at h1 h2 h3 h4
      rcases ht with rfl | rfl <;>
        simp only [legGap, if_true, show (2 : ℕ) ≠ 1 by omega, if_false] <;> omega] at this
  obtain ⟨hu1, hu2⟩ := hu
  have hd := hpar (dn r) (dn_cases r).1
  have hp := hpar (up r) (up_cases r).1
  have bd := legGap_le a.left.1 (dn r)
  have bp := legGap_le a.left.1 (up r)
  simp only [Compatible, Int.even_iff] at hd hp hu1 hu2 ⊢
  refine ⟨?_, ?_, fun hboth => ?_⟩
  · unfold stepVertex at hstep
    constructor <;> split_ifs at hstep <;>
      simp only [Option.some.injEq] at hstep <;>
      subst hstep <;> simp only [values] <;> push_cast <;> omega
  · have hz : ((values u).1 + a.weight (dn r) = 0) ∨ ((values u).2.1 + a.weight (up r) = 0) := by
      unfold stepVertex at hstep
      split_ifs at hstep <;> omega
    rcases hz with hz | hz
    · have : legGap a.left.1 (dn r) = 0 ∧ a.weight (dn r) = 0 := by omega
      cases r
      exacts [Or.inr this, Or.inl this]
    · have : legGap a.left.1 (up r) = 0 ∧ a.weight (up r) = 0 := by omega
      cases r
      exacts [Or.inl this, Or.inr this]
  · have e1 : ∀ t, legGap a.left.1 t = 1 := fun t => by
      simp [legGap, SliceState.ind, hboth.1, hboth.2]
    rw [e1] at hu1 hu2
    cases u <;> simp [values] at hu1 hu2

/-- Inputs on a path from a compatible vertex. -/
theorem free_of_isPath {r : Bool} : ∀ (as : List (PureElement m k S)) (u w : MinimumVertex)
    (x y : IdemState m k), IsPath r u as w → DAOperations.Composable x as y →
      Compatible r u x.1 →
        ∀ a ∈ as, Free a.left.1 a.weight ∧ ¬ (0 ∈ a.left.1 ∧ 1 ∈ a.left.1)
  | [], _, _, _, _, h, _, _ => h.elim
  | [a], _, _, _, _, ⟨he, _⟩, ⟨hl, _⟩, hu => by
    simp only [List.mem_singleton, forall_eq]
    exact (compatible_edge he (hl ▸ hu)).2
  | a :: b :: as, _, w, _, y, ⟨v, he, _, hp⟩, ⟨hl, hc⟩, hu => by
    obtain ⟨hv, h⟩ := compatible_edge he (hl ▸ hu)
    exact List.forall_mem_cons.2 ⟨h, free_of_isPath (b :: as) v w a.right y hp hc hv⟩

/-- The vertex of a preferred state is compatible with it. -/
theorem compatible_ofState (r : Bool) {s : Finset ℕ} (h : Preferred s) :
    Compatible r (ofState r s) s := by
  by_cases h0 : 0 ∈ s <;> cases r <;>
    simp [Compatible, ofState, values, legGap, SliceState.ind, h0, h.1, up, dn]

/-- Inputs that spell a path or a loop from a preferred state. -/
theorem free_of_spells {r : Bool} (x : MinGen m k) {y : IdemState m k}
    {as : List (PureElement m k S)} (hs : Spells r (ofState r x.1.1) as)
    (hc : DAOperations.Composable x.1 as y) :
    ∀ a ∈ as, Free a.left.1 a.weight ∧ ¬ (0 ∈ a.left.1 ∧ 1 ∈ a.left.1) := by
  obtain ⟨w, ⟨⟨a, rfl, -, h1, h2, -⟩, -⟩ | hp⟩ := hs
  · simp only [List.mem_singleton, forall_eq, hc.1]
    exact ⟨free_of_preferred (preferred_of_gen x) h1 h2,
      fun hh => (preferred_of_gen x).1 hh.2⟩
  · exact free_of_isPath as _ w x.1 y hp hc (compatible_ofState r (preferred_of_gen x))

/-- A weight vanishing at some element on the way vanishes at the end. -/
theorem vanishes_walk (hL : 0 ∉ L ∧ 1 ∈ L) (h : IdemState m k → Finset ℕ)
    (F : (ℕ → ℕ) → ℕ → ℕ) : ∀ (as : List (PureElement m k S)) (x y : IdemState m k) (W : ℕ → ℕ),
      DAOperations.Composable x as y →
        (∀ a ∈ as, IsPure n ⟨h a.left, h a.right, F a.weight, ∅⟩ ∧
          Free (h a.left) (F a.weight)) →
          IsPure n ⟨L, h x, legged (h x) W, ∅⟩ →
            IsPure n ⟨L, h y,
                legged (h y) fun t => W t + (as.map fun a => F a.weight t).sum, ∅⟩ ∧
              ((Vanishes n L (h x) (legged (h x) W) ∨
                  ∃ a ∈ as, Vanishes n (h a.left) (h a.right) (F a.weight)) →
                Vanishes n L (h y)
                  (legged (h y) fun t => W t + (as.map fun a => F a.weight t).sum))
  | [], x, y, W, hc, _, hW => by
    obtain rfl : x = y := hc
    simpa using hW
  | a :: as, x, y, W, ⟨hl, hc⟩, ha, hW => by
    subst hl
    obtain ⟨⟨hp, hf⟩, ha'⟩ := List.forall_mem_cons.1 ha
    obtain ⟨hW', hstep⟩ := vanishes_step hL hW hp hf
    obtain ⟨hpure, hvan⟩ :=
      vanishes_walk hL h F as a.right y (fun t => W t + F a.weight t) hc ha' hW'
    simp only [List.map_cons, List.sum_cons, ← Nat.add_assoc]
    refine ⟨hpure, fun hv => hvan ?_⟩
    rcases hv with hv | ⟨b, hb, hv⟩
    · exact Or.inl (hstep (Or.inl hv))
    · rcases List.mem_cons.1 hb with rfl | hb
      · exact Or.inl (hstep (Or.inr hv))
      · exact Or.inr ⟨b, hb, hv⟩

/-- Vanishing from a lift to a preferred state is seen below the minimum. -/
theorem vanishes_below {x y y' : Finset ℕ} (hn : 2 ≤ n) (hy : Preferred y)
    (hlow : IsLowering y y') {W W' : ℕ → ℕ}
    (hp : IsPure n ⟨liftState x, y, legged y W, ∅⟩) (hW : ∀ t, 1 ≤ t → W' t = W (t + 2))
    (hv : Vanishes n (liftState x) y (legged y W)) : Vanishes (n - 2) x y' W' := by
  refine (vanishes_lower hn hy hlow hp ?_ fun t ht => ?_).1 hv
  · by_cases h0 : 0 ∈ y <;> simp [legged, legGap, SliceState.ind, h0, hy.1]
  · rw [hW t ht, legged, if_neg (by omega)]

end BorderedKnot.LegWalk
