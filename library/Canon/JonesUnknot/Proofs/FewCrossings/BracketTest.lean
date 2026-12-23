/-
Signed Gauss words whose Jones polynomial is not one, found in the kernel.
-/
import Canon.JonesUnknot.Proofs.FewCrossings.WordBracket

/-!
# The Jones polynomial of a word in the kernel

The state sum of a word is computed modulo the prime number `2 ^ 31 - 1` at `t ^ (1 / 2) = 5`.  The
crossings are smoothed in the order of their second visits, and states that match the free ends in
the same way are taken together.  The end `j` of the word has the number `10 j`; a matching is one
number, in which the ten binary digits from `10 j` on are the number of the partner of that end.

* `RefinedNotions.JonesUnknot.bracketTest`: whether the value is not `1`.
* `RefinedNotions.JonesUnknot.jones_ne_one_of_bracketTest`: what this says.
-/

open scoped Manifold

namespace RefinedNotions.JonesUnknot

open VolumeConjecture.Expansion VolumeConjecture.Expansion.SignedWord
open VolumeConjecture.Expansion.SignedWord.KernelChecker
open ConjectureProofs.JonesUnknot
open Diagram LinkPoly EndMatching

/-- The remainder modulo `2 ^ 31 - 1`. -/
def residue (a : ℕ) : ℕ := Nat.mod a 2147483647

/-- The partner of the end `x` in the matching `M`. -/
def partner (M x : ℕ) : ℕ := Nat.land (Nat.shiftRight M x) 1023

/-- The matching after the ends `x` and `y` are joined. -/
def joinEnds (M x y : ℕ) : ℕ :=
  Nat.xor (Nat.xor M (Nat.xor (Nat.shiftLeft (partner M x) x) (Nat.shiftLeft (partner M y) y)))
    (Nat.xor (Nat.shiftLeft (Nat.xor x (partner M y)) (partner M x))
      (Nat.shiftLeft (Nat.xor y (partner M x)) (partner M y)))

/-- The coefficient after the ends `x` and `y` are joined: a circle gives the factor `-5 - 5⁻¹`. -/
def joinWeight (M x y c : ℕ) : ℕ :=
  cond (Nat.beq (partner M x) y) (residue (Nat.mul c 1288490183)) c

/-- Add a state, a matching with a coefficient, to a list of states. -/
def addState {α : Type} (M c : ℕ) (st : List (ℕ × ℕ)) : (List (ℕ × ℕ) → α) → α :=
  List.rec (motive := fun _ => (List (ℕ × ℕ) → α) → α) (fun k => k [(M, c)])
    (fun z l r k => cond (Nat.beq (Prod.fst z) M)
      (k ((M, residue (Nat.add (Prod.snd z) c)) :: l)) (r fun l => k (z :: l))) st

/-- Add the state in which the ends `x` and `y` and then the ends `x'` and `y'` are joined. -/
def addJoined {α : Type} (M c x y x' y' : ℕ) (st : List (ℕ × ℕ)) (k : List (ℕ × ℕ) → α) : α :=
  addState (joinEnds (joinEnds M x y) x' y')
    (joinWeight (joinEnds M x y) x' y' (joinWeight M x y c)) st k

/-- Smooth a crossing with the ends `a`, `b` and `e`, `f` of its two strands in all states: the
coefficients of the two smoothings are `u` and `v`. -/
def smoothStates (a b e f u v : ℕ) (k : List (ℕ × ℕ) → ℕ) (st : List (ℕ × ℕ)) :
    List (ℕ × ℕ) → ℕ :=
  List.rec (motive := fun _ => List (ℕ × ℕ) → ℕ) k
    (fun z _ r acc =>
      addJoined (Prod.fst z) (residue (Nat.mul (Prod.snd z) u)) a f e b acc fun acc =>
      addJoined (Prod.fst z) (residue (Nat.mul (Prod.snd z) v)) a e b f acc r) st

/-- The state sum of a word with the signs `s` and the positions `Q` of its visits, from the states
before the visits `w` on: a crossing is smoothed at its second visit. -/
def sweepWord (s : List Bool) (Q : ℕ) (w : List ℕ) : List (ℕ × ℕ) → ℕ :=
  List.rec (motive := fun _ => List (ℕ × ℕ) → ℕ)
    (fun st => List.rec 0 (fun z _ r => residue (Nat.add (Prod.snd z) r)) st)
    (fun x _ r st =>
      forceNat (entry Q x) fun l => forceNat (entry Q (Nat.xor x 1)) fun k =>
      cond (Nat.blt k l)
        (forceNat (Nat.add (Nat.mul 20 k) 10) fun a => forceNat (Nat.add (Nat.mul 20 l) 10) fun e =>
          cond (boolAt s (Nat.div x 2))
            (smoothStates a (Nat.add a 10) e (Nat.add e 10) 2147483642 2147483622 r st [])
            (smoothStates a (Nat.add a 10) e (Nat.add e 10) 1288490188 687194767 r st []))
        (r st)) w

/-- The matching before any crossing is smoothed: `m` arcs with two ends each. -/
def startEnds (m : ℕ) : ℕ :=
  Nat.rec 0 (fun j r => Nat.xor r
    (Nat.xor (Nat.shiftLeft (Nat.add (Nat.mul 20 j) 10) (Nat.mul 20 j))
      (Nat.shiftLeft (Nat.mul 20 j) (Nat.add (Nat.mul 20 j) 10)))) m

/-- **The test of a word whose Jones polynomial is not one**, without any data. -/
def bracketTest (W : SignedWord) : Bool :=
  forceNat (count W.signs) fun n => cond (Nat.ble n 25)
    (forceNat (positions W.word 0) fun Q =>
      forceNat (startEnds (Nat.add (Nat.mul 2 n) 1)) fun M =>
      cond (Nat.beq (residue (sweepWord W.signs Q W.word [(M, 1)])) 1) false true) false

/-! ### Matchings as numbers -/

variable {A : Set ℕ} {M x y z c : ℕ}

/-- The digits of an end, bit by bit. -/
theorem partner_xor (a b x : ℕ) :
    partner (Nat.xor a b) x = Nat.xor (partner a x) (partner b x) := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  show (((a ^^^ b) >>> x) &&& 1023).testBit i =
    (((a >>> x) &&& 1023) ^^^ ((b >>> x) &&& 1023)).testBit i
  simp only [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight]
  cases Nat.testBit 1023 i <;> simp

/-- A number below `1024` from the digit `x` on is the digits of the end `x`. -/
theorem partner_shiftLeft {v : ℕ} (hv : v < 1024) (hx : 10 ∣ x) (hz : 10 ∣ z) :
    partner (Nat.shiftLeft v x) z = if z = x then v else 0 := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  show (((v <<< x) >>> z) &&& (2 ^ 10 - 1)).testBit i = _
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftLeft,
    Nat.testBit_two_pow_sub_one]
  have hbig : ∀ j, 10 ≤ j → v.testBit j = false := fun j hj =>
    Nat.testBit_lt_two_pow (hv.trans_le (Nat.pow_le_pow_right (by omega) hj : 2 ^ 10 ≤ 2 ^ j))
  by_cases hi : i < 10
  · by_cases h : z = x
    · subst h
      simp [hi]
    · rw [if_neg h, Nat.zero_testBit]
      by_cases hle : z + i ≥ x
      · rw [hbig (z + i - x) (by omega)]
        simp
      · simp [hle]
  · rw [decide_eq_false hi, Bool.and_false]
    split_ifs
    · exact (hbig i (by omega)).symm
    · simp

/-- Joining two free ends in the number of a matching. -/
theorem partner_joinEnds (h : IsFree A (partner M)) (hA : ∀ z ∈ A, 10 ∣ z ∧ z < 1024) (hx : x ∈ A)
    (hy : y ∈ A) (hxy : x ≠ y) (hz : z ∈ A) (hzx : z ≠ x) (hzy : z ≠ y) :
    partner (joinEnds M x y) z = glue (partner M) x y z := by
  have hp := h.mem x hx
  have hq := h.mem y hy
  have hpx := h.inv x hx
  have hqy := h.inv y hy
  have hlt : ∀ a ∈ A, ∀ b ∈ A, Nat.xor a b < 1024 := fun a ha b hb =>
    Nat.xor_lt_two_pow (n := 10) (hA a ha).2 (hA b hb).2
  have hpq : partner M x ≠ partner M y := fun he => hxy (by rw [← hpx, he, hqy])
  have hself : ∀ a b : ℕ, Nat.xor a (Nat.xor a b) = b := fun a b => by
    show a ^^^ (a ^^^ b) = b
    rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  have hzero : ∀ a : ℕ, Nat.xor a 0 = a := Nat.xor_zero
  have hzero' : ∀ a : ℕ, Nat.xor 0 a = a := Nat.zero_xor
  rw [joinEnds, partner_xor, partner_xor, partner_xor, partner_xor,
    partner_shiftLeft (hA _ hp).2 (hA _ hx).1 (hA _ hz).1, if_neg hzx,
    partner_shiftLeft (hA _ hq).2 (hA _ hy).1 (hA _ hz).1, if_neg hzy,
    partner_shiftLeft (hlt _ hx _ hq) (hA _ hp).1 (hA _ hz).1,
    partner_shiftLeft (hlt _ hy _ hp) (hA _ hq).1 (hA _ hz).1, hzero, hzero, glue]
  by_cases h1 : z = partner M x
  · rw [if_pos h1, if_neg (h1 ▸ hpq), if_pos h1, hzero, h1, hpx, hself]
  · by_cases h2 : z = partner M y
    · rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2, hzero', h2, hqy, hself]
    · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2, hzero, hzero]

/-! ### The coefficients -/

/-- The value of `t ^ (1 / 2)`, a unit modulo the prime number `2 ^ 31 - 1`. -/
def unitFive : (ZMod 2147483647)ˣ where
  val := (5 : ℕ)
  inv := (858993459 : ℕ)
  val_inv := by
    rw [← Nat.cast_mul, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff']
  inv_val := by
    rw [← Nat.cast_mul, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff']

/-- The value of a circle. -/
theorem circle_eq :
    ((1288490183 : ℕ) : ZMod 2147483647) =
      -(unitFive : ZMod 2147483647) - ((unitFive⁻¹ : _ˣ) : _) := by
  show _ = -((5 : ℕ) : ZMod 2147483647) - ((858993459 : ℕ) : ZMod 2147483647)
  rw [eq_sub_iff_add_eq, eq_neg_iff_add_eq_zero, ← Nat.cast_add, ← Nat.cast_add,
    ← Nat.cast_zero, ZMod.natCast_eq_natCast_iff']

/-- Taking remainders does not change the value. -/
theorem cast_residue (a : ℕ) : ((residue a : ℕ) : ZMod 2147483647) = a := ZMod.natCast_mod a _

/-- The coefficient after two ends are joined. -/
theorem cast_joinWeight (M x y c : ℕ) : ((joinWeight M x y c : ℕ) : ZMod 2147483647) =
    c * (-(unitFive : ZMod 2147483647) - ((unitFive⁻¹ : _ˣ) : _)) ^
      (if partner M x = y then 1 else 0) := by
  rw [joinWeight, beq_eq_decide, Bool.cond_decide]
  split_ifs
  · rw [cast_residue, pow_one, ← circle_eq, ← Nat.cast_mul]
    rfl
  · rw [pow_zero, mul_one]

/-- The value of a list of states, if `g` is the value of a matching. -/
def stateSum (g : ℕ → ZMod 2147483647) (st : List (ℕ × ℕ)) : ZMod 2147483647 :=
  (st.map fun z => (z.2 : ZMod 2147483647) * g z.1).sum

/-- Adding a state. -/
theorem exists_addState (M c : ℕ) : ∀ st : List (ℕ × ℕ), ∃ st' : List (ℕ × ℕ),
    (∀ k : List (ℕ × ℕ) → ℕ, addState M c st k = k st') ∧
      (∀ z ∈ st', z.1 = M ∨ ∃ z' ∈ st, z'.1 = z.1) ∧
      ∀ g, stateSum g st' = c * g M + stateSum g st
  | [] => ⟨[(M, c)], fun _ => rfl, by simp, fun g => by simp [stateSum]⟩
  | z :: l => by
    obtain ⟨st', h1, h2, h3⟩ := exists_addState M c l
    by_cases hz : z.1 = M
    · refine ⟨(M, residue (Nat.add z.2 c)) :: l, fun k => ?_, ?_, fun g => ?_⟩
      · show cond (Nat.beq z.1 M) _ _ = _
        rw [beq_eq_decide, decide_eq_true hz, cond_true]
      · rintro w hw
        rcases List.mem_cons.1 hw with rfl | hw
        · exact .inl rfl
        · exact .inr ⟨w, List.mem_cons_of_mem _ hw, rfl⟩
      · simp only [stateSum, List.map_cons, List.sum_cons, cast_residue, hz]
        rw [show Nat.add z.2 c = z.2 + c from rfl, Nat.cast_add]
        ring
    · refine ⟨z :: st', fun k => ?_, ?_, fun g => ?_⟩
      · show cond (Nat.beq z.1 M) _ (addState M c l fun l => k (z :: l)) = _
        rw [beq_eq_decide, decide_eq_false hz, cond_false, h1]
      · rintro w hw
        rcases List.mem_cons.1 hw with rfl | hw
        · exact .inr ⟨w, List.mem_cons_self, rfl⟩
        · exact (h2 w hw).imp_right fun ⟨v, hv, e⟩ => ⟨v, List.mem_cons_of_mem _ hv, e⟩
      · have := h3 g
        simp only [stateSum, List.map_cons, List.sum_cons] at this ⊢
        rw [this]
        ring

/-- The matchings of the free ends, as numbers. -/
def AreFree (A : Set ℕ) (st : List (ℕ × ℕ)) : Prop := ∀ z ∈ st, IsFree A (partner z.1)

/-- The value of a matching in the sum over the crossings `r` that are not smoothed yet. -/
def restSum (r : List ((ZMod 2147483647 × List (ℕ × ℕ)) × (ZMod 2147483647 × List (ℕ × ℕ))))
    (M : ℕ) : ZMod 2147483647 :=
  total (-(unitFive : ZMod 2147483647) - ((unitFive⁻¹ : _ˣ) : _)) (partner M) r

variable {r : List ((ZMod 2147483647 × List (ℕ × ℕ)) × (ZMod 2147483647 × List (ℕ × ℕ)))}

/-- Adding the state in which two pairs of ends are joined. -/
theorem exists_addJoined {x' y' : ℕ} (h : IsFree A (partner M)) (hA : ∀ z ∈ A, 10 ∣ z ∧ z < 1024)
    (hnd : (endsOf [(x, y), (x', y')]).Nodup) (hps : ∀ z ∈ endsOf [(x, y), (x', y')], z ∈ A)
    {B : Set ℕ} (hB : A \ {z | z ∈ endsOf [(x, y), (x', y')]} = B) (hr : Fits B r)
    {st : List (ℕ × ℕ)} (hst : AreFree B st) :
    ∃ st' : List (ℕ × ℕ), (∀ k : List (ℕ × ℕ) → ℕ, addJoined M c x y x' y' st k = k st') ∧
      AreFree B st' ∧ stateSum (restSum r) st' =
        c * (-(unitFive : ZMod 2147483647) - ((unitFive⁻¹ : _ˣ) : _)) ^
            closed (partner M) [(x, y), (x', y')] *
          total (-(unitFive : ZMod 2147483647) - ((unitFive⁻¹ : _ˣ) : _))
            (glueAll (partner M) [(x, y), (x', y')]) r + stateSum (restSum r) st := by
  obtain ⟨st', h1, h2, h3⟩ := exists_addState (joinEnds (joinEnds M x y) x' y')
    (joinWeight (joinEnds M x y) x' y' (joinWeight M x y c)) st
  have hfree := h.glueAll _ hnd hps
  simp only [endsOf, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
    List.nil_append, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at hnd hps
  obtain ⟨⟨hxy, hxx', hxy'⟩, ⟨hyx', hyy'⟩, hx'y'⟩ := hnd
  have hx := hps x (.inl rfl)
  have hy := hps y (.inr (.inl rfl))
  have hx' := hps x' (.inr (.inr (.inl rfl)))
  have hy' := hps y' (.inr (.inr (.inr rfl)))
  have hg := h.glue hx hy hxy
  have e1 : ∀ z ∈ A \ {x, y}, partner (joinEnds M x y) z = glue (partner M) x y z := fun z hz =>
    partner_joinEnds h hA hx hy hxy hz.1 (fun e => hz.2 (.inl e)) fun e => hz.2 (.inr e)
  have hfree1 : IsFree (A \ {x, y}) (partner (joinEnds M x y)) := hg.congr e1
  have m1 : x' ∈ A \ {x, y} := ⟨hx', by rintro (e | e); exacts [hxx' e.symm, hyx' e.symm]⟩
  have m2 : y' ∈ A \ {x, y} := ⟨hy', by rintro (e | e); exacts [hxy' e.symm, hyy' e.symm]⟩
  have e2 : ∀ z ∈ B, partner (joinEnds (joinEnds M x y) x' y') z =
      glueAll (partner M) [(x, y), (x', y')] z := fun z hz => by
    rw [← hB] at hz
    have hz2 := hz.2
    simp only [endsOf, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
      List.nil_append, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false, not_or] at hz2
    obtain ⟨z1, z2, z3, z4⟩ := hz2
    have m3 : z ∈ A \ {x, y} := ⟨hz.1, by rintro (e | e); exacts [z1 e, z2 e]⟩
    rw [partner_joinEnds hfree1 (fun z hz => hA z hz.1) m1 m2 hx'y' m3 z3 z4]
    simp only [glueAll, glue, e1 _ m1, e1 _ m2, e1 _ m3]
  refine ⟨st', h1, fun z hz => ?_, ?_⟩
  · rcases h2 z hz with e | ⟨w, hw, e⟩
    · rw [e]
      exact (hB ▸ hfree).congr e2
    · exact e ▸ hst w hw
  · rw [h3, cast_joinWeight, cast_joinWeight, restSum, total_congr_of_fits _ r e2 hr, e1 _ m1]
    simp only [closed, add_zero, pow_add]
    ring

/-- A smoothed crossing in all states. -/
theorem exists_smoothStates {a b e f u v : ℕ} (hA : ∀ z ∈ A, 10 ∣ z ∧ z < 1024)
    (hf : Fits A ((((u : ZMod 2147483647), [(a, f), (e, b)]),
      ((v : ZMod 2147483647), [(a, e), (b, f)])) :: r)) (k : List (ℕ × ℕ) → ℕ) :
    ∀ {st : List (ℕ × ℕ)}, AreFree A st → ∀ {acc : List (ℕ × ℕ)},
    AreFree (A \ {z | z ∈ endsOf [(a, f), (e, b)]}) acc →
    ∃ acc', smoothStates a b e f u v k st acc = k acc' ∧
      AreFree (A \ {z | z ∈ endsOf [(a, f), (e, b)]}) acc' ∧
      stateSum (restSum r) acc' = stateSum (restSum r) acc +
        stateSum (restSum (((u, [(a, f), (e, b)]), (v, [(a, e), (b, f)])) :: r)) st
  | [], _, acc, hacc => ⟨acc, rfl, hacc, by simp [stateSum]⟩
  | z :: st, hst, acc, hacc => by
    obtain ⟨hnd, hp, hps, hr⟩ := id hf
    have hz := hst z List.mem_cons_self
    obtain ⟨acc1, k1, f1, s1⟩ := exists_addJoined (c := residue (Nat.mul z.2 u)) hz hA hnd hps rfl
      hr hacc
    obtain ⟨acc2, k2, f2, s2⟩ := exists_addJoined (c := residue (Nat.mul z.2 v)) hz hA
      (hp.nodup_iff.2 hnd) (fun w hw => hps w (hp.mem_iff.1 hw))
      (by congr 1; ext z; exact hp.mem_iff) hr f1
    obtain ⟨acc3, k3, f3, s3⟩ := exists_smoothStates hA hf k
      (fun w hw => hst w (List.mem_cons_of_mem _ hw)) f2
    refine ⟨acc3, ?_, f3, ?_⟩
    · show addJoined z.1 _ a f e b acc (fun acc => addJoined z.1 _ a e b f acc
        (smoothStates a b e f u v k st)) = _
      rw [k1, k2, k3]
    · rw [s3, s2, s1, cast_residue, cast_residue, show Nat.mul z.2 u = z.2 * u from rfl,
        show Nat.mul z.2 v = z.2 * v from rfl, Nat.cast_mul, Nat.cast_mul]
      simp only [stateSum, List.map_cons, List.sum_cons]
      rw [show restSum (((u, [(a, f), (e, b)]), (v, [(a, e), (b, f)])) :: r) z.1 = _ from rfl,
        restSum, total]
      ring

/-- The crossings of a part of a word in the state sum, each at its second visit, with the numbers
of the ends. -/
def sweepSteps (s : List Bool) (Q : ℕ) (w : List ℕ) :
    List ((ZMod 2147483647 × List (ℕ × ℕ)) × (ZMod 2147483647 × List (ℕ × ℕ))) :=
  ((w.filter fun x => decide (entry Q (Nat.xor x 1) < entry Q x)).map fun x =>
    wordStep unitFive (boolAt s (Nat.div x 2)) (entry Q (Nat.xor x 1)) (entry Q x)).map fun c =>
      ((c.1.1, renamed (10 * ·) c.1.2), (c.2.1, renamed (10 * ·) c.2.2))

/-- The coefficients of the smoothings that follow the directions. -/
theorem cast_straight (b : Bool) : ((if b then 2147483642 else 1288490188 : ℕ) : ZMod 2147483647) =
    -((if b then unitFive else unitFive⁻¹ : _ˣ) : ZMod 2147483647) := by
  cases b
  · show ((1288490188 : ℕ) : ZMod 2147483647) = -((858993459 : ℕ) : ZMod 2147483647)
    rw [eq_neg_iff_add_eq_zero, ← Nat.cast_add, ← Nat.cast_zero, ZMod.natCast_eq_natCast_iff']
  · show ((2147483642 : ℕ) : ZMod 2147483647) = -((5 : ℕ) : ZMod 2147483647)
    rw [eq_neg_iff_add_eq_zero, ← Nat.cast_add, ← Nat.cast_zero, ZMod.natCast_eq_natCast_iff']

/-- The coefficients of the smoothings that do not follow the directions. -/
theorem cast_turned (b : Bool) : ((if b then 2147483622 else 687194767 : ℕ) : ZMod 2147483647) =
    -((if b then unitFive else unitFive⁻¹ : _ˣ) : ZMod 2147483647) ^ 2 := by
  cases b
  · show ((687194767 : ℕ) : ZMod 2147483647) = -((858993459 : ℕ) : ZMod 2147483647) ^ 2
    rw [eq_neg_iff_add_eq_zero, ← Nat.cast_pow, ← Nat.cast_add, ← Nat.cast_zero,
      ZMod.natCast_eq_natCast_iff']
    norm_num
  · show ((2147483622 : ℕ) : ZMod 2147483647) = -((5 : ℕ) : ZMod 2147483647) ^ 2
    rw [eq_neg_iff_add_eq_zero, ← Nat.cast_pow, ← Nat.cast_add, ← Nat.cast_zero,
      ZMod.natCast_eq_natCast_iff']
    norm_num

/-- The sweep at one visit. -/
theorem sweepWord_cons (s : List Bool) (Q x : ℕ) (w : List ℕ) (st : List (ℕ × ℕ)) :
    sweepWord s Q (x :: w) st = if entry Q (Nat.xor x 1) < entry Q x then
      smoothStates (20 * entry Q (Nat.xor x 1) + 10) (20 * entry Q (Nat.xor x 1) + 10 + 10)
        (20 * entry Q x + 10) (20 * entry Q x + 10 + 10)
        (if boolAt s (Nat.div x 2) then 2147483642 else 1288490188)
        (if boolAt s (Nat.div x 2) then 2147483622 else 687194767) (sweepWord s Q w) st []
      else sweepWord s Q w st := by
  have h : sweepWord s Q (x :: w) st =
      forceNat (entry Q x) fun l => forceNat (entry Q (Nat.xor x 1)) fun k => cond (Nat.blt k l)
        (forceNat (Nat.add (Nat.mul 20 k) 10) fun a => forceNat (Nat.add (Nat.mul 20 l) 10) fun e =>
          cond (boolAt s (Nat.div x 2))
            (smoothStates a (Nat.add a 10) e (Nat.add e 10) 2147483642 2147483622 (sweepWord s Q w)
              st [])
            (smoothStates a (Nat.add a 10) e (Nat.add e 10) 1288490188 687194767 (sweepWord s Q w)
              st []))
        (sweepWord s Q w st) := rfl
  rw [h]
  simp only [forceNat_eq, blt_eq_decide, Bool.cond_decide]
  congr 1
  cases boolAt s (Nat.div x 2) <;> rfl

/-- **The sweep of a word is its state sum.** -/
theorem cast_sweepWord (s : List Bool) (Q : ℕ) : ∀ (w : List ℕ) {A : Set ℕ},
    (∀ z ∈ A, 10 ∣ z ∧ z < 1024) → Fits A (sweepSteps s Q w) → ∀ {st : List (ℕ × ℕ)},
    AreFree A st → ((sweepWord s Q w st : ℕ) : ZMod 2147483647) =
      stateSum (restSum (sweepSteps s Q w)) st
  | [], A, _, _, st, hst => by
    induction st with
    | nil => simp [sweepWord, stateSum]
    | cons z st ih =>
      show ((residue (Nat.add z.2 (sweepWord s Q [] st)) : ℕ) : ZMod 2147483647) = _
      rw [cast_residue, show Nat.add z.2 (sweepWord s Q [] st) = z.2 + sweepWord s Q [] st from rfl,
        Nat.cast_add, ih fun w hw => hst w (List.mem_cons_of_mem _ hw)]
      simp [stateSum, restSum, sweepSteps, total]
  | x :: w, A, hA, hf, st, hst => by
    rw [sweepWord_cons]
    by_cases hlt : entry Q (Nat.xor x 1) < entry Q x
    · rw [if_pos hlt]
      have hcons : sweepSteps s Q (x :: w) =
          ((((if boolAt s (Nat.div x 2) then 2147483642 else 1288490188 : ℕ) : ZMod 2147483647),
              [(20 * entry Q (Nat.xor x 1) + 10, 20 * entry Q x + 10 + 10),
                (20 * entry Q x + 10, 20 * entry Q (Nat.xor x 1) + 10 + 10)]),
            (((if boolAt s (Nat.div x 2) then 2147483622 else 687194767 : ℕ) : ZMod 2147483647),
              [(20 * entry Q (Nat.xor x 1) + 10, 20 * entry Q x + 10),
                (20 * entry Q (Nat.xor x 1) + 10 + 10, 20 * entry Q x + 10 + 10)])) ::
            sweepSteps s Q w := by
        rw [sweepSteps, List.filter_cons_of_pos (by simpa using hlt)]
        rw [cast_straight, cast_turned]
        refine congrArg₂ List.cons (Prod.ext (Prod.ext rfl ?_) (Prod.ext rfl ?_)) rfl
        · simp [wordStep, straight, renamed]
          omega
        · simp [wordStep, turned, renamed]
          omega
      rw [hcons] at hf ⊢
      obtain ⟨acc, k1, f1, s1⟩ := exists_smoothStates hA hf (sweepWord s Q w) hst (acc := [])
        (by simp [AreFree])
      rw [k1, cast_sweepWord s Q w (fun z hz => hA z hz.1) hf.2.2.2 f1, s1]
      simp [stateSum]
    · rw [if_neg hlt]
      have hcons : sweepSteps s Q (x :: w) = sweepSteps s Q w := by
        rw [sweepSteps, List.filter_cons_of_neg (by simpa using hlt)]
        rfl
      rw [hcons] at hf ⊢
      exact cast_sweepWord s Q w hA hf hst

/-- The number of the matching before any crossing is smoothed. -/
theorem partner_startEnds : ∀ (m : ℕ), m ≤ 51 → ∀ j,
    partner (startEnds m) (10 * j) = if j < 2 * m then 10 * arcEnd j else 0
  | 0, _, j => by simp [startEnds, partner]
  | m + 1, hm, j => by
    show partner (Nat.xor (startEnds m) (Nat.xor (Nat.shiftLeft (20 * m + 10) (20 * m))
      (Nat.shiftLeft (20 * m) (20 * m + 10)))) (10 * j) = _
    rw [partner_xor, partner_xor, partner_startEnds m (by omega), partner_shiftLeft (by omega)
      (by omega) (by omega), partner_shiftLeft (by omega) (by omega) (by omega)]
    have hzero : ∀ a : ℕ, Nat.xor a 0 = a := Nat.xor_zero
    have hzero' : ∀ a : ℕ, Nat.xor 0 a = a := Nat.zero_xor
    rcases Nat.lt_or_ge j (2 * m) with h | h
    · rw [if_pos h, if_neg (by omega), if_neg (by omega), if_pos (by omega), hzero, hzero]
    · rw [if_neg (by omega), hzero']
      obtain rfl | rfl | h : j = 2 * m ∨ j = 2 * m + 1 ∨ 2 * m + 1 < j := by omega
      · rw [if_pos (by omega), if_neg (by omega), if_pos (by omega), hzero, arcEnd_two_mul]
        omega
      · rw [if_neg (by omega), if_pos (by omega), if_pos (by omega), hzero', arcEnd_two_mul_add_one]
        omega
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), hzero]

variable {W : SignedWord}

/-- The visits that are second at their crossing. -/
def secondVisits (W : SignedWord) : List (Fin W.size × Bool) :=
  W.visits.filter fun v => decide (W.position (v.1, !v.2) < W.position v)

/-- There is one second visit at each crossing. -/
theorem secondVisits_spec (hv : W.Valid) : (∀ c, c ∈ (secondVisits W).map Prod.fst) ∧
    ((secondVisits W).map Prod.fst).Nodup := by
  have hmem : ∀ v, v ∈ W.visits := fun v => by
    have h := hv.visitCode_mem v
    rw [← hv.map_visits] at h
    obtain ⟨w, hw, e⟩ := List.mem_map.1 h
    exact visitCode_injective e ▸ hw
  have hnd : W.visits.Nodup := List.Nodup.of_map visitCode (hv.map_visits ▸ hv.nodup)
  refine ⟨fun c => ?_, ?_⟩
  · have hne : W.position (c, false) ≠ W.position (c, true) := fun h => by
      simpa using hv.position_injective h
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact List.mem_map.2 ⟨(c, true), List.mem_filter.2 ⟨hmem _, decide_eq_true h⟩, rfl⟩
    · exact List.mem_map.2 ⟨(c, false), List.mem_filter.2 ⟨hmem _, decide_eq_true h⟩, rfl⟩
  · refine List.Nodup.map_on ?_ (hnd.filter _)
    rintro ⟨c, b⟩ hb ⟨c', b'⟩ hb' (rfl : c = c')
    have h := of_decide_eq_true (List.mem_filter.1 hb).2
    have h' := of_decide_eq_true (List.mem_filter.1 hb').2
    cases b <;> cases b' <;> first | rfl | exact absurd h (lt_asymm h')

/-- The crossings of a word in the sweep. -/
theorem sweepSteps_word (hv : W.Valid) (hn : W.size ≤ 25) :
    sweepSteps W.signs (positions W.word 0) W.word = ((secondVisits W).map fun v =>
      wordStep unitFive (W.signs[v.1]) (W.position (v.1, !v.2)) (W.position v)).map fun c =>
        ((c.1.1, renamed (10 * ·) c.1.2), (c.2.1, renamed (10 * ·) c.2.2)) := by
  have hlen : 0 + W.word.length ≤ 64 := by
    rw [hv.length_word]
    omega
  have hpos : ∀ v : Fin W.size × Bool, entry (positions W.word 0) (visitCode v) = W.position v :=
    fun v => by rw [entry_positions _ _ _ hv.nodup hlen, if_pos (hv.visitCode_mem v), zero_add,
      SignedWord.position]
  have hother : ∀ v : Fin W.size × Bool, Nat.xor (visitCode v) 1 = visitCode (v.1, !v.2) :=
    fun v => by
      obtain ⟨a, b⟩ := v
      have h0 : ∀ b : Bool, visitCode (a, b) = Nat.bit b a := fun b => by
        cases b <;> simp [visitCode]
      rw [h0, h0]
      show Nat.bit b a ^^^ Nat.bit true 0 = _
      rw [Nat.xor_bit, Nat.xor_zero]
      cases b <;> rfl
  have hsign : ∀ v : Fin W.size × Bool, boolAt W.signs (Nat.div (visitCode v) 2) = W.signs[v.1] :=
    fun v => by
      rw [show Nat.div (visitCode v) 2 = v.1 from visitCode_div_two v, boolAt_eq,
        List.getD_eq_getElem _ _ v.1.isLt]
      rfl
  have hfilter : W.word.filter (fun x => decide (entry (positions W.word 0) (Nat.xor x 1) <
      entry (positions W.word 0) x)) = (secondVisits W).map visitCode := by
    conv_lhs => rw [← hv.map_visits]
    rw [List.filter_map, secondVisits]
    congr 1
    refine List.filter_congr fun v _ => ?_
    simp only [Function.comp_apply, hother, hpos, hv.map_visits]
  rw [sweepSteps, hfilter]
  refine congrArg (List.map _) (List.map_map.trans (List.map_congr_left fun v _ => ?_))
  simp only [Function.comp_apply, hother, hpos, hsign]

/-- **The sweep of a planar word is the value of its Jones polynomial.** -/
theorem jonesAt_root (hv : W.Valid) (hpl : W.diagram.IsPlanar) (h0 : 0 < W.size)
    (hn : W.size ≤ 25) : jonesAt unitFive (wordCode hpl) (PD.ofLinkOrientation W.diagram hpl) =
      ((sweepWord W.signs (positions W.word 0) W.word [(startEnds (2 * W.size + 1), 1)] : ℕ) :
        ZMod 2147483647) := by
  obtain ⟨hcs, hnd⟩ := secondVisits_spec hv
  have hfirst : (((secondVisits W).map Prod.fst).map fun c => wordStep unitFive (W.signs[c])
      (W.position (c, decide (W.position (c, true) < W.position (c, false))))
      (W.position (c, !decide (W.position (c, true) < W.position (c, false))))) =
      (secondVisits W).map fun v =>
        wordStep unitFive (W.signs[v.1]) (W.position (v.1, !v.2)) (W.position v) := by
    rw [List.map_map]
    refine List.map_congr_left fun v hv' => ?_
    obtain ⟨c, b⟩ := v
    have h := of_decide_eq_true (List.mem_filter.1 hv').2
    have hb : decide (W.position (c, true) < W.position (c, false)) = !b := by
      cases b
      · exact decide_eq_true h
      · exact decide_eq_false (lt_asymm h)
    simp only [Function.comp_apply, hb, Bool.not_not]
  rw [jonesAt_eq_wordSum hpl hv h0 unitFive
    (fun c => decide (W.position (c, true) < W.position (c, false))) hcs hnd, hfirst]
  have hinj : Function.Injective (10 * · : ℕ → ℕ) := fun a b h => by
    simp only at h
    omega
  rw [← total_renamed hinj _ _ (N := fun s => 10 * arcEnd (s / 10)) fun z => by
      simp only [Nat.mul_div_cancel_left z (by omega : 0 < 10)],
    ← sweepSteps_word hv hn]
  set A : Set ℕ := {z | ∃ j < 4 * W.size + 2, z = 10 * j}
  have hA : ∀ z ∈ A, 10 ∣ z ∧ z < 1024 := by
    rintro z ⟨j, hj, rfl⟩
    exact ⟨⟨j, rfl⟩, by omega⟩
  have hstart : ∀ z ∈ A, partner (startEnds (2 * W.size + 1)) z = 10 * arcEnd (z / 10) := by
    rintro z ⟨j, hj, rfl⟩
    rw [partner_startEnds _ (by omega), if_pos (by omega),
      Nat.mul_div_cancel_left j (by omega : 0 < 10)]
  have hfree : IsFree A (partner (startEnds (2 * W.size + 1))) := by
    have harc : ∀ j < 4 * W.size + 2, arcEnd j < 4 * W.size + 2 ∧ arcEnd j ≠ j ∧
        arcEnd (arcEnd j) = j := fun j hj => by
      rcases Nat.even_or_odd' j with ⟨i, rfl | rfl⟩
      · rw [arcEnd_two_mul, arcEnd_two_mul_add_one]
        omega
      · rw [arcEnd_two_mul_add_one, arcEnd_two_mul]
        omega
    refine IsFree.congr ⟨?_, ?_, ?_⟩ hstart
    · rintro z ⟨j, hj, rfl⟩
      exact ⟨arcEnd j, (harc j hj).1, by rw [Nat.mul_div_cancel_left j (by omega : 0 < 10)]⟩
    · rintro z ⟨j, hj, rfl⟩
      have := (harc j hj).2.1
      rw [Nat.mul_div_cancel_left j (by omega : 0 < 10)]
      omega
    · rintro z ⟨j, hj, rfl⟩
      simp only [Nat.mul_div_cancel_left _ (by omega : 0 < 10), (harc j hj).2.2]
  have hfits : Fits A (sweepSteps W.signs (positions W.word 0) W.word) := by
    have hends : ∀ v : Fin W.size × Bool, ∀ s : Bool,
        endsOf (renamed (10 * ·)
          (wordStep unitFive s (W.position (v.1, !v.2)) (W.position v)).1.2) =
          [10 * (2 * W.position (v.1, !v.2) + 1), 10 * (2 * W.position v + 2),
            10 * (2 * W.position v + 1), 10 * (2 * W.position (v.1, !v.2) + 2)] := fun v s => rfl
    rw [sweepSteps_word hv hn]
    refine fits_of_pairwise ?_ ?_
    · simp only [List.mem_map, exists_exists_and_eq_and, forall_exists_index, and_imp]
      rintro c v hv' rfl
      have hlt := of_decide_eq_true (List.mem_filter.1 hv').2
      have h1 := hv.position_lt v
      refine ⟨?_, ?_, ?_⟩
      · rw [hends]
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true,
          List.nodup_nil, and_true]
        omega
      · exact (List.perm_append_comm (l₁ := [_, _]) (l₂ := [_])).cons _
      · rw [hends]
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro z (rfl | rfl | rfl | rfl) <;> exact ⟨_, by omega, rfl⟩
    · refine List.pairwise_map.2 (List.pairwise_map.2 ((List.pairwise_map.1 hnd).imp ?_))
      intro v w hvw
      have hne : ∀ a b : Bool, W.position (v.1, a) ≠ W.position (w.1, b) := fun a b h =>
        hvw (Prod.ext_iff.1 (hv.position_injective h)).1
      have h1 := hne (!v.2) (!w.2)
      have h2 := hne (!v.2) w.2
      have h3 := hne v.2 (!w.2)
      have h4 := hne v.2 w.2
      rw [hends, hends]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro z (rfl | rfl | rfl | rfl) <;> simp only [Prod.mk.eta] at * <;> omega
  rw [cast_sweepWord _ _ _ hA hfits (st := [(startEnds (2 * W.size + 1), 1)])
    (by simpa [AreFree] using hfree), ← total_congr_of_fits _ _ hstart hfits]
  simp [stateSum, restSum]

/-- An accepted word is the diagram of a link whose Jones polynomial is not one. -/
theorem jones_wordCode_ne_one (hv : W.Valid) (h : bracketTest W = true)
    (hpl : W.diagram.IsPlanar) :
    jones (wordCode hpl) (PD.ofLinkOrientation W.diagram hpl) ≠ 1 := by
  simp only [bracketTest, forceNat_eq, count_eq, Bool.cond_false_right, Bool.and_eq_true,
    Nat.ble_eq, Bool.cond_false_left, Bool.and_true, Bool.not_eq_true', beq_eq_decide,
    decide_eq_false_iff_not] at h
  obtain ⟨hn, h⟩ := h
  intro hV
  have h0 : 0 < W.size := Nat.pos_of_ne_zero fun h0 => h <| by
    have hw : W.word = [] := List.length_eq_zero_iff.1 (by rw [hv.length_word, h0])
    rw [hw]
    rfl
  have hval := congrArg (LaurentPolynomial.eval₂ (Int.castRingHom (ZMod 2147483647)) unitFive) hV
  rw [map_one, jones, map_jonesAt, show Units.map _ _ = unitFive by ext; simp,
    jonesAt_root hv hpl h0 hn] at hval
  exact h ((ZMod.natCast_eq_natCast_iff' _ 1 _).1 (hval.trans Nat.cast_one.symm))

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {P : PD} {o : P.Orientation}

/-- **An accepted word is the word of no knot with Jones polynomial one.** -/
theorem jones_ne_one_of_bracketTest (h : W.IsCodeOf K) (hW : bracketTest W = true)
    (hP : P.IsDiagramOfSphere o K) : jones P o ≠ 1 := by
  obtain ⟨hv, L, hL, hK⟩ := h
  obtain ⟨L', hKL', hP'⟩ := hP
  have hpl : W.diagram.IsPlanar := hL.isPlanar
  have hLP : (wordCode hpl).IsDiagramOf (PD.ofLinkOrientation W.diagram hpl) L :=
    PD.isDiagramOf_iff_represents.2
      (hL.of_isIso (W.diagram.isIso_toLinkDiagram_ofUnoriented hpl).symm)
  intro hV
  refine jones_wordCode_ne_one hv hW hpl ?_
  rcases hK with hK | hK
  · rw [jones_eq_of_isDiagramOf_of_isotopic
      (Knot.Link.isotopic_of_isotopic_toSphere (hK.trans hKL')) hLP hP']
    exact hV
  · let o' : (wordCode hpl).Orientation :=
      ⟨fun x => !(PD.ofLinkOrientation W.diagram hpl).out x,
        fun x => by rw [(PD.ofLinkOrientation W.diagram hpl).out_edge],
        fun x => by rw [(PD.ofLinkOrientation W.diagram hpl).out_opp],
        (PD.ofLinkOrientation W.diagram hpl).loopDir⟩
    have hsign : ∀ c, (wordCode hpl).sign o' c =
        (wordCode hpl).sign (PD.ofLinkOrientation W.diagram hpl) c := fun c => by
      have hxor : ∀ a b : Bool, ((!a) == !b) = (a == b) := by decide
      simp only [PD.sign, o', hxor]
    have hs : jones (wordCode hpl) o' =
        jones (wordCode hpl) (PD.ofLinkOrientation W.diagram hpl) := by
      unfold jones jonesAt
      simp only [hsign]
    rw [← hs, jones_eq_of_isDiagramOf_of_isotopic (Knot.Link.isotopic_of_isotopic_toSphere
      (k := L.reverse) (k' := L') (by
        rw [Knot.Link.toSphere_reverse]
        exact hK.trans hKL')) (hLP.reverse (o' := o') fun _ => rfl) hP']
    exact hV

end RefinedNotions.JonesUnknot
