/-
Tables of the circle counts of all states of a link diagram, computed by cutting arcs.
-/
import Canon.Lemmas.Diagram.MoveCircles
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Counting the states of a diagram by circles

The Kauffman bracket of a diagram with `n` crossings is a sum over `2 ^ n` states, and only needs
the number of states with a given number of `B`-smoothings and a given number of circles.  This
file computes these numbers for a given diagram code in a way that the kernel can run, also for
cables with dozens of crossings, and proves that the result is what the state sum needs.

The smoothing of a state pairs the four darts at every crossing.  If the pairs of the smoothing
are cut out of the arcs of the diagram one after the other (`Diagram.detach`), every cut whose two
darts are not yet joined by an arc splits off a closed curve, and at the end every pair is a
closed curve of its own; so the state has `2 n - j` closed curves, where `j` is the number of
cuts that split off a curve (`StateCircles.numCircles_cutAll`).  The cuts at the first crossings
are shared by all states that agree there, and two states that lead to the same arcs on the
remaining crossings are continued together.

The arcs are stored in a natural number, sixteen bits for each dart, so that a cut is a few
bitwise operations.  The result is one natural number whose digits in base `2 ^ 64` are the
numbers of states.

## Main definitions and statements

* `Diagram.StateTable.tree`: the sum over all ways to smooth a list of crossings;
  `Diagram.StateTable.tree_eq`: its value.
* `Diagram.PD.bracketStateTable`: the table of the states of a diagram.
* `Diagram.PD.sum_state_eq`: for a diagram with fewer than `64` crossings, a sum over all states
  of a function of the number of `B`-smoothings and the number of circles, as a sum over the
  digits of the table.

## The Kauffman state sum as a list of coefficients

The table is then turned into the coefficients of the Kauffman state sum
`∑ A ^ (a - b) * (-A ^ 2 - A ^ (-2)) ^ c`, again by a computation that the kernel can run, so that
the exact bracket of an explicit diagram, for instance of a cable with dozens of crossings, is
obtained by `decide +kernel`. 

* `Diagram.StateTable.evalList`: the value of a polynomial given by its list of coefficients.
* `Diagram.PD.bracketCoeffs`: the coefficients of the state sum of a diagram.
* `Diagram.PD.sum_bracket_eq`: the state sum at a unit `A` of any commutative ring is a power of
  `A⁻¹` times the polynomial in `A ^ 2` with these coefficients.
* `Diagram.PD.sum_bracket_laurent`: the state sum in `ℤ[T;T⁻¹]` is the Laurent polynomial
  `Diagram.StateTable.laurentOfList` of these coefficients.
-/

namespace Diagram

namespace StateTable

/-! ### Fields of sixteen bits -/

/-- The number made of the sixteen bits of `T` that start at the bit `p`. -/
def field (T p : ℕ) : ℕ := Nat.land (Nat.shiftRight T p) 65535

/-- The number `T` with `v`, moved to the bit `p`, added bitwise without carries. -/
def xorAt (T p v : ℕ) : ℕ := Nat.xor T (Nat.shiftLeft v p)

/-- A bit of a field of `T` is the corresponding bit of `T`. -/
theorem testBit_field (T p i : ℕ) :
    (field T p).testBit i = (decide (i < 16) && T.testBit (p + i)) := by
  have h : (65535 : ℕ) = 2 ^ 16 - 1 := by norm_num
  show ((T >>> p) &&& 65535).testBit i = _
  rw [Nat.testBit_and, Nat.testBit_shiftRight, h, Nat.testBit_two_pow_sub_one, Bool.and_comm]

/-- The fields of the table `0` are zero. -/
theorem field_zero (p : ℕ) : field 0 p = 0 := by
  show ((0 >>> p) &&& 65535) = 0
  simp

/-- A number of sixteen bits has no bit from the sixteenth on. -/
theorem testBit_eq_false_of_lt {v i : ℕ} (hv : v < 65536) (hi : 16 ≤ i) : v.testBit i = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le hv (by
    calc (65536 : ℕ) = 2 ^ 16 := by norm_num
      _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hi))

/-- Writing into one field changes that field and no field that does not overlap it. -/
theorem field_xorAt {v : ℕ} (hv : v < 65536) (T : ℕ) {p p' : ℕ}
    (h : p' = p ∨ p + 16 ≤ p' ∨ p' + 16 ≤ p) :
    field (xorAt T p v) p' = if p' = p then Nat.xor (field T p') v else field T p' := by
  apply Nat.eq_of_testBit_eq
  intro i
  have e1 : (field (xorAt T p v) p').testBit i =
      (decide (i < 16) &&
        (T.testBit (p' + i) ^^ (decide (p ≤ p' + i) && v.testBit (p' + i - p)))) := by
    rw [testBit_field]
    show (decide (i < 16) && (T ^^^ (v <<< p)).testBit (p' + i)) = _
    rw [Nat.testBit_xor, Nat.testBit_shiftLeft]
  rw [e1]
  split_ifs with hp
  · subst hp
    show _ = ((field T p') ^^^ v).testBit i
    rw [Nat.testBit_xor, testBit_field]
    by_cases hi : i < 16
    · simp [hi]
    · have := testBit_eq_false_of_lt hv (not_lt.mp hi)
      simp [hi, this]
  · rw [testBit_field]
    by_cases hi : i < 16
    · rcases h with h | h | h
      · exact absurd h hp
      · have := testBit_eq_false_of_lt hv (show 16 ≤ p' + i - p by omega)
        simp [hi, this]
      · have : ¬ p ≤ p' + i := by omega
        simp [hi, this]
    · simp [hi]

/-! ### Tables of pairings -/

section Rep

variable {H : Type*} [DecidableEq H]

/-- The bit positions `addr d` of the fields of a table: they start after the first `32` bits and
do not overlap. -/
structure IsAddr (addr : H → ℕ) : Prop where
  /-- The first `32` bits are not used by the fields. -/
  ge : ∀ d, 32 ≤ addr d
  /-- A position is a number of sixteen bits. -/
  lt : ∀ d, addr d < 65536
  /-- The fields of different points do not overlap. -/
  sep : ∀ d d', d ≠ d' → addr d + 16 ≤ addr d' ∨ addr d' + 16 ≤ addr d

/-- Different points have different positions. -/
theorem IsAddr.injective {addr : H → ℕ} (h : IsAddr addr) : Function.Injective addr := by
  intro d d' hdd
  by_contra hne
  rcases h.sep d d' hne with h' | h' <;> omega

/-- Writing into the field of a point changes the field of that point and of no other point. -/
theorem IsAddr.field_xorAt {addr : H → ℕ} (h : IsAddr addr) {v : ℕ} (hv : v < 65536) (T : ℕ)
    (x d : H) :
    field (xorAt T (addr x) v) (addr d) =
      if d = x then Nat.xor (field T (addr d)) v else field T (addr d) := by
  by_cases hd : d = x
  · subst hd
    rw [StateTable.field_xorAt hv T (Or.inl rfl), if_pos rfl, if_pos rfl]
  · rw [StateTable.field_xorAt hv T (Or.inr (h.sep x d (Ne.symm hd))), if_neg hd,
      if_neg fun h' => hd (h.injective h')]

/-- After the values `v d` have been written into the fields of the points of a list without
repetitions, the field of a point of the list has changed by its value, and no other field has
changed. -/
theorem field_foldl_xorAt {H : Type*} [DecidableEq H] {addr : H → ℕ} (haddr : IsAddr addr)
    (v : H → ℕ) (hv : ∀ d, v d < 65536) :
    ∀ (l : List H) (T : ℕ) (x : H), l.Nodup →
      field (l.foldl (fun T d => xorAt T (addr d) (v d)) T) (addr x) =
        if x ∈ l then Nat.xor (field T (addr x)) (v x) else field T (addr x) := by
  intro l
  induction l with
  | nil => intro T x _; simp
  | cons d l ih =>
    intro T x hl
    rw [List.foldl_cons, ih _ x (List.nodup_cons.mp hl).2, haddr.field_xorAt (hv d)]
    by_cases hx : x = d
    · subst hx
      rw [if_neg (List.nodup_cons.mp hl).1, if_pos rfl, if_pos List.mem_cons_self]
    · rw [if_neg hx]
      by_cases hxl : x ∈ l
      · rw [if_pos hxl, if_pos (List.mem_cons_of_mem _ hxl)]
      · rw [if_neg hxl, if_neg fun h => (List.mem_cons.mp h).elim hx hxl]

/-- The table `T` records the pairing `e` on the points of `L`: the field of a point of `L`
holds the position of its partner. -/
def Rep (addr : H → ℕ) (L : H → Prop) (T : ℕ) (e : H → H) : Prop :=
  ∀ d, L d → field T (addr d) = addr (e d)

/-- The table of a pairing after the pair at the positions `a`, `b` has been cut out: the fields
of `a` and `b` are cleared, and their former partners are recorded as partners of each other. -/
def cutTable (T a b : ℕ) : ℕ :=
  xorAt (xorAt (xorAt (xorAt T a (field T a)) b (field T b)) (field T a) (Nat.xor a (field T b)))
    (field T b) (Nat.xor b (field T a))

/-- Whether cutting out the pair at the positions `a`, `b` splits off a closed curve: `0` if the
two points are partners already, `1` otherwise. -/
def cutCnt (T a b : ℕ) : ℕ := bif Nat.beq (field T a) b then 0 else 1

/-- The bitwise sum of two numbers of sixteen bits is a number of sixteen bits. -/
theorem xor_lt {x y : ℕ} (hx : x < 65536) (hy : y < 65536) : Nat.xor x y < 65536 :=
  Nat.xor_lt_two_pow (n := 16) hx hy

/-- Adding a number bitwise twice gives back the other summand. -/
theorem xor_xor_self (x y : ℕ) : Nat.xor x (Nat.xor x y) = y := by
  show x ^^^ (x ^^^ y) = y
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

/-- If `T` records the pairing `e` on the points of `L`, then `cutTable` records the pairing
`Diagram.detach e a b` on the points of `L` other than `a` and `b`. -/
theorem rep_cutTable {addr : H → ℕ} (haddr : IsAddr addr) {L : H → Prop} {T : ℕ} {e : H → H}
    (he : ∀ x, e (e x) = x) (hne : ∀ x, e x ≠ x) (hT : Rep addr L T e)
    {a b : H} (ha : L a) (hb : L b) (hab : a ≠ b) :
    Rep addr (fun d => L d ∧ d ≠ a ∧ d ≠ b) (cutTable T (addr a) (addr b)) (detach e a b) := by
  have hpa : field T (addr a) = addr (e a) := hT a ha
  have hqb : field T (addr b) = addr (e b) := hT b hb
  rintro d ⟨hd, hda, hdb⟩
  have key : field (cutTable T (addr a) (addr b)) (addr d) =
      if d = e b then Nat.xor
        (if d = e a then Nat.xor (field T (addr d)) (Nat.xor (addr a) (addr (e b)))
        else field T (addr d)) (Nat.xor (addr b) (addr (e a)))
      else (if d = e a then Nat.xor (field T (addr d)) (Nat.xor (addr a) (addr (e b)))
        else field T (addr d)) := by
    unfold cutTable
    rw [hpa, hqb, haddr.field_xorAt (xor_lt (haddr.lt b) (haddr.lt _)),
      haddr.field_xorAt (xor_lt (haddr.lt a) (haddr.lt _)),
      haddr.field_xorAt (haddr.lt _), haddr.field_xorAt (haddr.lt _), if_neg hdb, if_neg hda]
  rw [key]
  by_cases h1 : d = e a
  · have h2 : d ≠ e b := fun h2 => hab (by rw [← he a, ← h1, h2, he])
    rw [if_neg h2, if_pos h1, hT d hd, h1, he, xor_xor_self, detach_partner he hne hab]
  · by_cases h2 : d = e b
    · rw [if_pos h2, if_neg h1, hT d hd, h2, he, xor_xor_self, detach_partner_right he hne hab]
    · rw [if_neg h2, if_neg h1, hT d hd, detach_of_ne he hda hdb h1 h2]

/-- If the pairing `e` maps `L` into itself, then `Diagram.detach e a b` maps the points of `L`
other than `a` and `b` to such points. -/
theorem live_cut {L : H → Prop} {e : H → H}
    (he : ∀ x, e (e x) = x) (hne : ∀ x, e x ≠ x) (hL : ∀ d, L d → L (e d))
    {a b : H} (ha : L a) (hb : L b) (hab : a ≠ b) (d : H) (hd : L d ∧ d ≠ a ∧ d ≠ b) :
    L (detach e a b d) ∧ detach e a b d ≠ a ∧ detach e a b d ≠ b := by
  obtain ⟨hd, hda, hdb⟩ := hd
  by_cases h1 : d = e a
  · rw [h1, detach_partner he hne hab]
    refine ⟨hL b hb, fun h => hdb ?_, hne b⟩
    rw [h1, ← h, he]
  · by_cases h2 : d = e b
    · rw [h2, detach_partner_right he hne hab]
      refine ⟨hL a ha, hne a, fun h => hda ?_⟩
      rw [h2, ← h, he]
    · rw [detach_of_ne he hda hdb h1 h2]
      refine ⟨hL d hd, fun h => h1 ?_, fun h => h2 ?_⟩
      · rw [← h, he]
      · rw [← h, he]

/-- `cutCnt` tells whether the points at two positions are partners in the recorded pairing. -/
theorem cutCnt_eq {addr : H → ℕ} (haddr : IsAddr addr) {L : H → Prop} {T : ℕ} {e : H → H}
    (hT : Rep addr L T e) {a : H} (ha : L a) (b : H) :
    cutCnt T (addr a) (addr b) = if e a = b then 0 else 1 := by
  unfold cutCnt
  rw [hT a ha]
  by_cases h : e a = b
  · rw [if_pos h, h, Nat.beq_refl]
    rfl
  · have h' : Nat.beq (addr (e a)) (addr b) = false := by
      rw [← Bool.not_eq_true]
      exact fun h' => h (haddr.injective (Nat.eq_of_beq_eq_true h'))
    rw [if_neg h, h']
    rfl

/-- The table `T` with its first `32` bits, which no field uses, replaced by the remainder of
the other bits modulo a prime number. -/
def rechk (T : ℕ) : ℕ :=
  Nat.lor (Nat.shiftLeft (Nat.shiftRight T 32) 32) (Nat.mod (Nat.shiftRight T 32) 4294967291)

/-- `rechk` does not change the fields after the first `32` bits. -/
theorem field_rechk (T : ℕ) {p : ℕ} (hp : 32 ≤ p) : field (rechk T) p = field T p := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_field, testBit_field]
  congr 1
  show (((T >>> 32) <<< 32) ||| ((T >>> 32) % 4294967291)).testBit (p + i) = _
  have h1 : ((T >>> 32) % 4294967291).testBit (p + i) = false := by
    apply Nat.testBit_lt_two_pow
    have h2 : (T >>> 32) % 4294967291 < 4294967291 := Nat.mod_lt _ (by norm_num)
    have h3 : (2 : ℕ) ^ 32 ≤ 2 ^ (p + i) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h4 : (4294967291 : ℕ) ≤ 2 ^ 32 := by norm_num
    omega
  have h2 : 32 ≤ p + i := by omega
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, h1, Bool.or_false]
  simp [h2]

/-- The value `f x`, in a form in which `x` is computed before `f` is applied. -/
def forceNat {α : Type} (x : ℕ) (f : ℕ → α) : α :=
  match Nat.add x 1 with
  | 0 => f 0
  | y + 1 => f y

/-- `forceNat x f` is `f x`. -/
theorem forceNat_eq {α : Type} (x : ℕ) (f : ℕ → α) : forceNat x f = f x := rfl

/-- One smoothing of a crossing: the pairs at the positions `x0`, `y` and `x2`, `y'` are cut out
of the table `T`, and the value `K` of the new table is moved up by `64` bits for each closed
curve that was split off, and by `64 * base` bits. -/
def branch (T x0 x2 y y' base : ℕ) (K : ℕ → ℕ) : ℕ :=
  forceNat (cutTable T x0 y) fun T1 =>
    forceNat (rechk (cutTable T1 x2 y')) fun T2 =>
      Nat.shiftLeft (K T2)
        (Nat.mul 64 (Nat.add base (Nat.add (cutCnt T x0 y) (cutCnt T1 x2 y'))))

/-- The sum over all ways to smooth the crossings of a list, one after the other, of `2` to the
power `64 * (W * k + j)`, where `k` is the number of crossings that get the second smoothing and
`j` the number of closed curves split off by the cuts.  A crossing is given by the positions
`x0`, `x2` of two opposite points and the positions `yF`, `yT` of the partners of `x0` in the
first and in the second smoothing. -/
def tree (W : ℕ) : List (ℕ × ℕ × ℕ × ℕ) → ℕ → ℕ
  | [], _ => 1
  | (x0, x2, yF, yT) :: rest, T =>
    Nat.add (branch T x0 x2 yF yT 0 (tree W rest)) (branch T x0 x2 yT yF W (tree W rest))

/-- The four points of a crossing. -/
def dartsOf (x : H × H × H × H) : List H := [x.1, x.2.1, x.2.2.1, x.2.2.2]

/-- The two pairs that a smoothing of a crossing joins: the first point with the third and the
second with the fourth, or the first with the fourth and the second with the third. -/
def cutsAt (x : H × H × H × H) (b : Bool) : List (H × H) :=
  bif b then [(x.1, x.2.2.2), (x.2.1, x.2.2.1)] else [(x.1, x.2.2.1), (x.2.1, x.2.2.2)]

/-- The pairs joined by the smoothings of all crossings that a state chooses. -/
def cuts {m : ℕ} (g : Fin m → H × H × H × H) (s : Fin m → Bool) : List (H × H) :=
  (List.ofFn fun i => cutsAt (g i) (s i)).flatten

/-- The positions of the four points of a crossing. -/
def addr4 (addr : H → ℕ) (x : H × H × H × H) : ℕ × ℕ × ℕ × ℕ :=
  (addr x.1, addr x.2.1, addr x.2.2.1, addr x.2.2.2)

/-- The value of `branch` on a table of a pairing `e`: the function `K` is applied to a table of
the pairing with the two pairs cut out, and the result is multiplied by `2 ^ 64` to the power
`base` plus the number of closed curves that the two cuts split off. -/
theorem branch_eq {addr : H → ℕ} (haddr : IsAddr addr) {L : H → Prop} {T : ℕ} {e : H → H}
    (he : ∀ x, e (e x) = x) (hne : ∀ x, e x ≠ x) (hT : Rep addr L T e)
    {a1 b1 a2 b2 : H} (h1 : L a1) (h2 : L b1) (h3 : L a2) (h4 : L b2) (h12 : a1 ≠ b1)
    (h13 : a1 ≠ a2) (h14 : a1 ≠ b2) (h23 : b1 ≠ a2) (h24 : b1 ≠ b2) (h34 : a2 ≠ b2) (base : ℕ)
    (K : ℕ → ℕ) :
    ∃ T2, Rep addr (fun d => (L d ∧ d ≠ a1 ∧ d ≠ b1) ∧ d ≠ a2 ∧ d ≠ b2) T2
        (detach (detach e a1 b1) a2 b2) ∧
      branch T (addr a1) (addr a2) (addr b1) (addr b2) base K =
        K T2 * 2 ^ (64 * (base + ((if e a1 = b1 then 0 else 1) +
          (if detach e a1 b1 a2 = b2 then 0 else 1)))) := by
  have hT1 := rep_cutTable haddr he hne hT h1 h2 h12
  have he1 := detach_detach he a1 b1
  have hne1 := detach_ne hne a1 b1
  have h3' : L a2 ∧ a2 ≠ a1 ∧ a2 ≠ b1 := ⟨h3, Ne.symm h13, Ne.symm h23⟩
  have h4' : L b2 ∧ b2 ≠ a1 ∧ b2 ≠ b1 := ⟨h4, Ne.symm h14, Ne.symm h24⟩
  refine ⟨rechk (cutTable (cutTable T (addr a1) (addr b1)) (addr a2) (addr b2)), ?_, ?_⟩
  · intro d hd
    rw [field_rechk _ (haddr.ge d)]
    exact rep_cutTable haddr he1 hne1 hT1 h3' h4' h34 d hd
  · unfold branch
    rw [forceNat_eq, forceNat_eq, cutCnt_eq haddr hT h1 b1, cutCnt_eq haddr hT1 h3' b2]
    exact Nat.shiftLeft_eq _ _

/-- The number of entries `true` of a tuple with a new first entry. -/
theorem card_filter_cons {m : ℕ} (b : Bool) (s : Fin m → Bool) :
    (Finset.univ.filter fun i => (Fin.cons b s : Fin (m + 1) → Bool) i = true).card =
      (if b = true then 1 else 0) + (Finset.univ.filter fun i => s i = true).card := by
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
  simp

omit [DecidableEq H] in
/-- The pairs chosen by a state: those at the first crossing, then those at the others. -/
theorem cuts_cons {m : ℕ} (g : Fin (m + 1) → H × H × H × H) (b : Bool) (s : Fin m → Bool) :
    cuts g (Fin.cons b s) = cutsAt (g 0) b ++ cuts (fun i => g i.succ) s := by
  simp [cuts, List.ofFn_succ]

/-- One smoothing of the first crossing in the induction for `Diagram.StateTable.tree_eq`: the
value of `branch` is the sum over the states of the other crossings. -/
theorem branch_sum {addr : H → ℕ} (haddr : IsAddr addr) (W : ℕ) {m : ℕ}
    (ih : ∀ (g : Fin m → H × H × H × H) (L : H → Prop) (T : ℕ) (e : H → H),
      (∀ x, e (e x) = x) → (∀ x, e x ≠ x) → (∀ d, L d → L (e d)) → Rep addr L T e →
      (∀ i, ∀ u ∈ dartsOf (g i), L u) → (∀ i, (dartsOf (g i)).Nodup) →
      (∀ i j, i ≠ j → ∀ u ∈ dartsOf (g i), u ∉ dartsOf (g j)) →
      tree W (List.ofFn fun i => addr4 addr (g i)) T =
        ∑ s : Fin m → Bool,
          2 ^ (64 * (W * (Finset.univ.filter fun i => s i = true).card +
            StateCircles.cutCount e (cuts g s))))
    (g : Fin m → H × H × H × H) {L : H → Prop} {T : ℕ} {e : H → H}
    (he : ∀ x, e (e x) = x) (hne : ∀ x, e x ≠ x) (hL : ∀ d, L d → L (e d)) (hT : Rep addr L T e)
    {a1 b1 a2 b2 : H} (h1 : L a1) (h2 : L b1) (h3 : L a2) (h4 : L b2) (h12 : a1 ≠ b1)
    (h13 : a1 ≠ a2) (h14 : a1 ≠ b2) (h23 : b1 ≠ a2) (h24 : b1 ≠ b2) (h34 : a2 ≠ b2)
    (hg1 : ∀ i, ∀ u ∈ dartsOf (g i), L u ∧ u ≠ a1 ∧ u ≠ b1 ∧ u ≠ a2 ∧ u ≠ b2)
    (hg2 : ∀ i, (dartsOf (g i)).Nodup)
    (hg3 : ∀ i j, i ≠ j → ∀ u ∈ dartsOf (g i), u ∉ dartsOf (g j)) (base : ℕ) :
    branch T (addr a1) (addr a2) (addr b1) (addr b2) base
        (tree W (List.ofFn fun i => addr4 addr (g i))) =
      ∑ s : Fin m → Bool,
        2 ^ (64 * (base + W * (Finset.univ.filter fun i => s i = true).card +
          StateCircles.cutCount e ((a1, b1) :: (a2, b2) :: cuts g s))) := by
  obtain ⟨T2, hT2, hbr⟩ := branch_eq haddr he hne hT h1 h2 h3 h4 h12 h13 h14 h23 h24 h34 base
    (tree W (List.ofFn fun i => addr4 addr (g i)))
  have he1 := detach_detach he a1 b1
  have hne1 := detach_ne hne a1 b1
  have hL1 := live_cut he hne hL h1 h2 h12
  have h3' : L a2 ∧ a2 ≠ a1 ∧ a2 ≠ b1 := ⟨h3, Ne.symm h13, Ne.symm h23⟩
  have h4' : L b2 ∧ b2 ≠ a1 ∧ b2 ≠ b1 := ⟨h4, Ne.symm h14, Ne.symm h24⟩
  have hL2 := live_cut he1 hne1 hL1 h3' h4' h34
  rw [hbr, ih g _ T2 _ (detach_detach he1 a2 b2) (detach_ne hne1 a2 b2) hL2 hT2
    (fun i u hu => by
      obtain ⟨q1, q2, q3, q4, q5⟩ := hg1 i u hu
      exact ⟨⟨q1, q2, q3⟩, q4, q5⟩) hg2 hg3, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← pow_add]
  congr 1
  show _ = 64 * (base + W * _ + ((if e a1 = b1 then 0 else 1) +
    ((if detach e a1 b1 a2 = b2 then 0 else 1) + StateCircles.cutCount _ (cuts g s))))
  ring

/-- **The tree of cuts.**  Let the table `T` record on `L` a pairing `e` without fixed points, and
let `g` list crossings with four different points of `L` each, different crossings having no
point in common.  Then `tree` is the sum, over all states `s` of these crossings, of `2` to the
power `64 * (W * k + j)`, where `k` is the number of crossings with `s i = true` and `j` is the
number of closed curves split off when the pairs chosen by `s` are cut out of `e` in the order
of the crossings. -/
theorem tree_eq {addr : H → ℕ} (haddr : IsAddr addr) (W : ℕ) :
    ∀ (m : ℕ) (g : Fin m → H × H × H × H) (L : H → Prop) (T : ℕ) (e : H → H),
      (∀ x, e (e x) = x) → (∀ x, e x ≠ x) → (∀ d, L d → L (e d)) → Rep addr L T e →
      (∀ i, ∀ u ∈ dartsOf (g i), L u) → (∀ i, (dartsOf (g i)).Nodup) →
      (∀ i j, i ≠ j → ∀ u ∈ dartsOf (g i), u ∉ dartsOf (g j)) →
      tree W (List.ofFn fun i => addr4 addr (g i)) T =
        ∑ s : Fin m → Bool,
          2 ^ (64 * (W * (Finset.univ.filter fun i => s i = true).card +
            StateCircles.cutCount e (cuts g s))) := by
  intro m
  induction m with
  | zero =>
    intro g L T e _ _ _ _ _ _ _
    simp [tree, cuts, StateCircles.cutCount]
  | succ m ih =>
    intro g L T e he hne hL hT hg1 hg2 hg3
    have m0 : ∀ u ∈ dartsOf (g 0), L u := hg1 0
    have n0 := hg2 0
    simp only [dartsOf, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      List.nodup_cons, List.nodup_nil, and_true, not_or] at m0 n0
    obtain ⟨l1, l2, l3, l4⟩ := m0
    obtain ⟨⟨d12, d13, d14⟩, ⟨d23, d24⟩, d34, -⟩ := n0
    have hg1' : ∀ (i : Fin m), ∀ u ∈ dartsOf (g i.succ),
        L u ∧ u ≠ (g 0).1 ∧ u ≠ (g 0).2.1 ∧ u ≠ (g 0).2.2.1 ∧ u ≠ (g 0).2.2.2 := by
      intro i u hu
      have hn := hg3 i.succ 0 (Fin.succ_ne_zero i) u hu
      simp only [dartsOf, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
      exact ⟨hg1 i.succ u hu, hn.1, hn.2.1, hn.2.2.1, hn.2.2.2⟩
    have hg3' : ∀ i j : Fin m, i ≠ j → ∀ u ∈ dartsOf (g i.succ), u ∉ dartsOf (g j.succ) :=
      fun i j hij => hg3 i.succ j.succ fun h => hij (Fin.succ_injective _ h)
    have hF := branch_sum haddr W ih (fun i => g i.succ) he hne hL hT l1 l3 l2 l4 d13 d12 d14
      (Ne.symm d23) d34 d24
      (fun i u hu => by
        obtain ⟨q1, q2, q3, q4, q5⟩ := hg1' i u hu
        exact ⟨q1, q2, q4, q3, q5⟩) (fun i => hg2 i.succ) hg3' 0
    have hT' := branch_sum haddr W ih (fun i => g i.succ) he hne hL hT l1 l4 l2 l3 d14 d12 d13
      (Ne.symm d24) (Ne.symm d34) d23
      (fun i u hu => by
        obtain ⟨q1, q2, q3, q4, q5⟩ := hg1' i u hu
        exact ⟨q1, q2, q5, q3, q4⟩) (fun i => hg2 i.succ) hg3' W
    rw [List.ofFn_succ]
    show Nat.add (branch T (addr (g 0).1) (addr (g 0).2.1) (addr (g 0).2.2.1) (addr (g 0).2.2.2) 0
        (tree W (List.ofFn fun i : Fin m => addr4 addr (g i.succ))))
      (branch T (addr (g 0).1) (addr (g 0).2.1) (addr (g 0).2.2.2) (addr (g 0).2.2.1) W
        (tree W (List.ofFn fun i : Fin m => addr4 addr (g i.succ)))) = _
    rw [hF, hT', ← (Fin.consEquiv fun _ : Fin (m + 1) => Bool).sum_comp, Fintype.sum_prod_type,
      Fintype.sum_bool, Nat.add_eq, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun s _ => ?_
      rw [show (Fin.consEquiv fun _ : Fin (m + 1) => Bool) (true, s) = Fin.cons true s from rfl,
        card_filter_cons, cuts_cons]
      simp only [cutsAt, cond_true, if_true, List.cons_append, List.nil_append]
      congr 2
      ring
    · refine Finset.sum_congr rfl fun s _ => ?_
      rw [show (Fin.consEquiv fun _ : Fin (m + 1) => Bool) (false, s) = Fin.cons false s from rfl,
        card_filter_cons, cuts_cons]
      simp only [cutsAt, cond_false, Bool.false_eq_true, if_false, List.cons_append,
        List.nil_append]
      congr 2
      ring

end Rep

/-! ### Reading a table of counters -/

/-- A number with `M` digits in base `B` is less than `B ^ M`. -/
theorem sum_mul_pow_lt {B : ℕ} {c : ℕ → ℕ} (hc : ∀ t, c t < B) (M : ℕ) :
    ∑ t ∈ Finset.range M, c t * B ^ t < B ^ M := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have h1 : c M * B ^ M ≤ (B - 1) * B ^ M := Nat.mul_le_mul_right _ (Nat.le_pred_of_lt (hc M))
    have h2 : (B - 1) * B ^ M + B ^ M = B ^ M * B := by
      have hB : 1 ≤ B := Nat.one_le_of_lt (hc 0)
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hB, Nat.mul_comm]
    omega

/-- The digits of a number in base `B` are found by division and remainder. -/
theorem sum_mul_pow_div_mod {B : ℕ} {c : ℕ → ℕ} (hc : ∀ t, c t < B) {M j : ℕ} (hj : j < M) :
    (∑ t ∈ Finset.range M, c t * B ^ t) / B ^ j % B = c j := by
  have hB : 0 < B := Nat.zero_lt_of_lt (hc 0)
  induction M with
  | zero => omega
  | succ M ih =>
    rw [Finset.sum_range_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
    · have hp : B ^ M = B ^ j * (B * B ^ (M - j - 1)) := by
        rw [← pow_succ', ← pow_add]
        congr 1
        omega
      have e : c M * B ^ M = B ^ j * (B * (B ^ (M - j - 1) * c M)) := by
        rw [hp]
        ring
      rw [e, Nat.add_mul_div_left _ _ (pow_pos hB j), Nat.add_mul_mod_self_left, ih h]
    · subst h
      rw [Nat.add_mul_div_right _ _ (pow_pos hB j), Nat.div_eq_of_lt (sum_mul_pow_lt hc j),
        Nat.zero_add, Nat.mod_eq_of_lt (hc j)]

/-- If fewer than `B` indices are given places `idx i`, the number of indices at the place `j`
is the `j`-th digit in base `B` of the sum of the powers `B ^ idx i`. -/
theorem card_filter_eq_div_mod {ι : Type*} [Fintype ι] (idx : ι → ℕ) {B M : ℕ}
    (hB : Fintype.card ι < B) (hM : ∀ i, idx i < M) {j : ℕ} (hj : j < M) :
    (Finset.univ.filter fun i => idx i = j).card = (∑ i, B ^ idx i) / B ^ j % B := by
  have h1 : ∑ i, B ^ idx i =
      ∑ t ∈ Finset.range M, (Finset.univ.filter fun i => idx i = t).card * B ^ t := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := idx) (t := Finset.range M)
      (fun i _ => Finset.mem_range.mpr (hM i))]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2], Finset.sum_const,
      smul_eq_mul]
  rw [h1, sum_mul_pow_div_mod (fun t => lt_of_le_of_lt (Finset.card_le_univ _) hB) hj]

/-- A sum of values `F (idx i)` over fewer than `B` indices is the sum over the places `t` of
the `t`-th digit in base `B` of `∑ i, B ^ idx i` times `F t`. -/
theorem sum_comp_eq_sum_range {ι : Type*} [Fintype ι] (idx : ι → ℕ) {B M : ℕ}
    (hB : Fintype.card ι < B) (hM : ∀ i, idx i < M) {N : Type*} [AddCommMonoid N] (F : ℕ → N) :
    ∑ i, F (idx i) = ∑ t ∈ Finset.range M, ((∑ i, B ^ idx i) / B ^ t % B) • F t := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := idx) (t := Finset.range M)
    (fun i _ => Finset.mem_range.mpr (hM i))]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2], Finset.sum_const,
    card_filter_eq_div_mod idx hB hM (Finset.mem_range.mp ht)]

end StateTable

/-! ### Cutting all pairs of a pairing out of another one -/

/-- Let `σ` and `τ` be involutions without fixed points.  After the pairs of a list of pairs of
`σ` have been cut out of `τ`, the result agrees with `σ` on every point of these pairs, and on
every point where `τ` agreed with `σ` before. -/
theorem cutAll_apply_eq {H : Type*} [DecidableEq H] {σ : H → H} (hσ : ∀ x, σ (σ x) = x)
    (hσne : ∀ x, σ x ≠ x) :
    ∀ (es : List (H × H)) (τ : H → H), (∀ x, τ (τ x) = x) → (∀ x, τ x ≠ x) →
      (∀ p ∈ es, σ p.1 = p.2) →
      ∀ x, (τ x = σ x ∨ ∃ p ∈ es, x = p.1 ∨ x = p.2) → StateCircles.cutAll τ es x = σ x := by
  intro es
  induction es with
  | nil =>
    intro τ _ _ _ x hx
    rcases hx with hx | ⟨p, hp, -⟩
    · exact hx
    · exact absurd hp List.not_mem_nil
  | cons p es ih =>
    intro τ hτ hτne hes x hx
    have hp : σ p.1 = p.2 := hes p List.mem_cons_self
    have hab : p.1 ≠ p.2 := fun h => hσne p.1 (hp.trans h.symm)
    have hp' : σ p.2 = p.1 := by rw [← hp, hσ]
    show StateCircles.cutAll (detach τ p.1 p.2) es x = σ x
    have hhead : x = p.1 ∨ x = p.2 → detach τ p.1 p.2 x = σ x := by
      rintro (rfl | rfl)
      · rw [detach_left hτ hτne hab, hp]
      · rw [detach_right hτne hab, hp']
    refine ih _ (detach_detach hτ p.1 p.2) (detach_ne hτne p.1 p.2)
      (fun q hq => hes q (List.mem_cons_of_mem _ hq)) x ?_
    rcases hx with hx | ⟨q, hq, hxq⟩
    · by_cases h1 : x = p.1
      · exact Or.inl (hhead (Or.inl h1))
      · by_cases h2 : x = p.2
        · exact Or.inl (hhead (Or.inr h2))
        · left
          rw [detach_of_ne hτ h1 h2 ?_ ?_, hx]
          · intro h
            apply h2
            have : σ x = p.1 := by rw [← hx, h, hτ]
            rw [← hp, ← this, hσ]
          · intro h
            apply h1
            have : σ x = p.2 := by rw [← hx, h, hτ]
            rw [← hp', ← this, hσ]
    · rcases List.mem_cons.mp hq with rfl | hq
      · exact Or.inl (hhead hxq)
      · exact Or.inr ⟨q, hq, hxq⟩

namespace PD

open StateTable

variable (D : PD)

/-- The position of the field of a dart in the table of the arcs of a diagram. -/
def dartAddr (d : D.Dart) : ℕ := 32 + 16 * (4 * d.1.val + d.2.val)

/-- The positions of the darts of a diagram with fewer than `64` crossings start after the
first `32` bits, are numbers of sixteen bits, and give fields that do not overlap. -/
theorem isAddr_dartAddr (hn : D.numCrossings < 64) : IsAddr D.dartAddr := by
  have hv : ∀ i : ZMod 4, i.val < 4 := fun i => ZMod.val_lt i
  refine ⟨fun d => Nat.le_add_right _ _, fun d => ?_, fun d d' hdd => ?_⟩
  · have := hv d.2
    have := d.1.isLt
    unfold dartAddr
    omega
  · have h1 := hv d.2
    have h2 := hv d'.2
    have h3 : 4 * d.1.val + d.2.val ≠ 4 * d'.1.val + d'.2.val := by
      intro h
      apply hdd
      have e1 : d.1.val = d'.1.val := by omega
      have e2 : d.2.val = d'.2.val := by omega
      exact Prod.ext (Fin.ext e1) (ZMod.val_injective 4 e2)
    unfold dartAddr
    omega

/-- The darts of a diagram, crossing by crossing. -/
def tableDarts : List D.Dart := List.product (List.finRange D.numCrossings) [0, 1, 2, 3]

/-- Every dart occurs in the list of darts. -/
theorem mem_tableDarts (d : D.Dart) : d ∈ D.tableDarts := by
  have h : ∀ i : ZMod 4, i ∈ ([0, 1, 2, 3] : List (ZMod 4)) := by decide
  exact List.mem_product.mpr ⟨List.mem_finRange _, h d.2⟩

/-- No dart occurs twice in the list of darts. -/
theorem nodup_tableDarts : D.tableDarts.Nodup :=
  List.Nodup.product (List.nodup_finRange _) (by decide)

/-- The table of the arcs of a diagram: the field of every dart holds the position of the other
end of its arc. -/
def edgeTable : ℕ :=
  rechk (D.tableDarts.foldl (fun T d => xorAt T (D.dartAddr d) (D.dartAddr (D.edge d))) 0)

/-- The table `Diagram.PD.edgeTable` records the arcs of the diagram. -/
theorem rep_edgeTable (hn : D.numCrossings < 64) :
    Rep D.dartAddr (fun _ => True) D.edgeTable D.edge := by
  have haddr := D.isAddr_dartAddr hn
  intro d _
  unfold edgeTable
  rw [field_rechk _ (haddr.ge d), field_foldl_xorAt haddr _ (fun d => haddr.lt _) _ _ _
    D.nodup_tableDarts, if_pos (D.mem_tableDarts d), field_zero]
  exact Nat.zero_xor _

/-- The four darts at a crossing: the darts `0` and `2`, then the partners of the dart `0` in
the `A`-smoothing and in the `B`-smoothing. -/
def crossingDarts (c : D.Crossing) : D.Dart × D.Dart × D.Dart × D.Dart :=
  ((c, 0), (c, 2), D.smooth (fun _ => false) (c, 0), D.smooth (fun _ => true) (c, 0))

/-- The positions of the darts at the crossings of a diagram, in the order of the crossings. -/
def crossingList : List (ℕ × ℕ × ℕ × ℕ) :=
  List.ofFn fun c => addr4 D.dartAddr (D.crossingDarts c)

/-- The two smoothings of a crossing join the dart `2` to the partners of the dart `0` in the
other smoothing. -/
theorem smooth_two_eq (c : D.Crossing) :
    D.smooth (fun _ => false) (c, 2) = D.smooth (fun _ => true) (c, 0) ∧
      D.smooth (fun _ => true) (c, 2) = D.smooth (fun _ => false) (c, 0) := by
  have hne := D.smooth_false_ne_smooth_true (c, 0)
  rcases D.smooth_zero_two (fun _ => false) c with ⟨hF0, hF2⟩ | ⟨hF0, hF2⟩ <;>
    rcases D.smooth_zero_two (fun _ => true) c with ⟨hT0, hT2⟩ | ⟨hT0, hT2⟩
  · exact absurd (hF0.trans hT0.symm) hne
  · exact ⟨hF2.trans hT0.symm, hT2.trans hF0.symm⟩
  · exact ⟨hF2.trans hT0.symm, hT2.trans hF0.symm⟩
  · exact absurd (hF0.trans hT0.symm) hne

/-- The two pairs of a state at a crossing `c` are the darts `(c, 0)` and `(c, 2)` with their
partners in the smoothing of the state. -/
theorem cutsAt_crossingDarts (s : D.State) (c : D.Crossing) :
    cutsAt (D.crossingDarts c) (s c) =
      [((c, 0), D.smooth s (c, 0)), ((c, 2), D.smooth s (c, 2))] := by
  have e0 : D.smooth s (c, 0) = D.smooth (fun _ => s c) (c, 0) := rfl
  have e2 : D.smooth s (c, 2) = D.smooth (fun _ => s c) (c, 2) := rfl
  obtain ⟨h1, h2⟩ := D.smooth_two_eq c
  rw [e0, e2]
  cases s c
  · rw [h1]; rfl
  · rw [h2]; rfl

/-- The four darts listed at a crossing are different. -/
theorem nodup_dartsOf_crossingDarts (c : D.Crossing) : (dartsOf (D.crossingDarts c)).Nodup := by
  obtain ⟨a1, a2, a3, a4, -, -⟩ := D.smooth_zero_two_ne (fun _ => false) c
  obtain ⟨b1, -, -, b4, -, -⟩ := D.smooth_zero_two_ne (fun _ => true) c
  have hne := D.smooth_false_ne_smooth_true (c, 0)
  simp only [dartsOf, crossingDarts, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or, List.nodup_nil, and_true, not_false_eq_true]
  exact ⟨⟨a2, a1, b1⟩, ⟨Ne.symm a4, Ne.symm b4⟩, hne⟩

/-- The darts listed at a crossing lie at that crossing. -/
theorem fst_of_mem_dartsOf_crossingDarts {c : D.Crossing} {u : D.Dart}
    (hu : u ∈ dartsOf (D.crossingDarts c)) : u.1 = c := by
  simp only [dartsOf, crossingDarts, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl
  · rfl
  · rfl
  · unfold smooth; split <;> rfl
  · unfold smooth; split <;> rfl

/-- The closed curves of a state and the closed curves split off while its smoothing pairs are
cut out of the arcs are `2 n` together, for a diagram with `n` crossings. -/
theorem numCircles_add_cutCount (s : D.State) :
    StateCircles.numCircles D.edge (D.smooth s) +
        StateCircles.cutCount D.edge (cuts D.crossingDarts s) = 2 * D.numCrossings := by
  have hmem : ∀ p, p ∈ cuts D.crossingDarts s ↔
      ∃ c, p = ((c, 0), D.smooth s (c, 0)) ∨ p = ((c, 2), D.smooth s (c, 2)) := by
    intro p
    unfold cuts
    rw [List.mem_flatten]
    constructor
    · rintro ⟨l, hl, hp⟩
      obtain ⟨c, rfl⟩ := (List.mem_ofFn' _ _).mp hl
      replace hp : p ∈ cutsAt (D.crossingDarts c) (s c) := hp
      rw [cutsAt_crossingDarts] at hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      exact ⟨c, hp⟩
    · rintro ⟨c, hp⟩
      refine ⟨_, (List.mem_ofFn' _ _).mpr ⟨c, rfl⟩, ?_⟩
      show p ∈ cutsAt (D.crossingDarts c) (s c)
      rw [cutsAt_crossingDarts]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      exact hp
  have hes : ∀ p ∈ cuts D.crossingDarts s, D.smooth s p.1 = p.2 := by
    intro p hp
    obtain ⟨c, rfl | rfl⟩ := (hmem p).mp hp <;> rfl
  have hall : ∀ x, ∃ p ∈ cuts D.crossingDarts s, x = p.1 ∨ x = p.2 := by
    rintro ⟨c, i⟩
    rcases D.eq_zero_or_smooth s c i with h | h | h | h
    · exact ⟨_, (hmem _).mpr ⟨c, Or.inl rfl⟩, Or.inl h⟩
    · exact ⟨_, (hmem _).mpr ⟨c, Or.inl rfl⟩, Or.inr h⟩
    · exact ⟨_, (hmem _).mpr ⟨c, Or.inr rfl⟩, Or.inl h⟩
    · exact ⟨_, (hmem _).mpr ⟨c, Or.inr rfl⟩, Or.inr h⟩
  have hcut : StateCircles.cutAll D.edge (cuts D.crossingDarts s) = D.smooth s := by
    funext x
    exact cutAll_apply_eq (D.smooth_involutive s) (D.smooth_ne s) _ _ D.edge_edge D.edge_ne hes x
      (Or.inr (hall x))
  have h := StateCircles.numCircles_cutAll (D.smooth s) (D.smooth_involutive s) (D.smooth_ne s)
    _ hes D.edge D.edge_edge D.edge_ne
  have h2 := numCycles_mul_eq (α := D.smoothPerm s) (τ := D.smoothPerm s)
    (D.smooth_involutive s) (D.smooth_ne s) (D.smooth_involutive s) (D.smooth_ne s)
  have h3 : D.smoothPerm s * D.smoothPerm s = 1 := Equiv.ext fun x => D.smooth_involutive s x
  have h4 : numCycles (1 : Equiv.Perm D.Dart) = 4 * D.numCrossings := by
    rw [numCycles_eq_natCard]
    have e : Quotient (Equiv.Perm.SameCycle.setoid (1 : Equiv.Perm D.Dart)) ≃ D.Dart :=
      (Equiv.ofBijective (Quotient.mk _)
        ⟨fun x y h => Equiv.Perm.sameCycle_one.mp (Quotient.exact h),
          Quotient.mk_surjective⟩).symm
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, ZMod.card,
      Nat.mul_comm]
  rw [h3, h4] at h2
  have h5 : StateCircles.numCircles (D.smooth s) (D.smooth s) = 2 * D.numCrossings := by
    have : StateCircles.numCircles (D.smoothPerm s) (D.smoothPerm s) =
        StateCircles.numCircles (D.smooth s) (D.smooth s) := rfl
    omega
  rw [hcut, h5, StateCircles.Contraction.numCircles_comm] at h
  omega

/-- The table of the states of a diagram with `n` crossings: a number whose digits in base
`2 ^ 64` count the states.  The digit at the place `(2 * n + 1) * k + j` is the number of states
with `k` crossings smoothed the second way and `2 * n - j` closed curves through crossings.  It
is computed by cutting the smoothing pairs of the crossings out of the table of the arcs, one
crossing after the other; states that lead to the same table are counted together. -/
def bracketStateTable : ℕ := tree (2 * D.numCrossings + 1) D.crossingList D.edgeTable

/-- The table of states is the sum over all states of `2 ^ 64` to the power
`(2 * n + 1) * k + j`, where `k` is the number of crossings with the `B`-smoothing and `j` the
number of closed curves split off when the smoothing pairs are cut out of the arcs. -/
theorem bracketStateTable_eq (hn : D.numCrossings < 64) :
    D.bracketStateTable = ∑ s : D.State, (2 ^ 64) ^ ((2 * D.numCrossings + 1) *
      (Finset.univ.filter fun c => s c = true).card +
        StateCircles.cutCount D.edge (cuts D.crossingDarts s)) := by
  unfold bracketStateTable crossingList
  rw [tree_eq (D.isAddr_dartAddr hn) _ D.numCrossings D.crossingDarts (fun _ => True) D.edgeTable
    D.edge D.edge_edge D.edge_ne (fun _ _ => trivial) (D.rep_edgeTable hn) (fun _ _ _ => trivial)
    D.nodup_dartsOf_crossingDarts (fun i j hij u hu hu' => hij
      ((D.fst_of_mem_dartsOf_crossingDarts hu).symm.trans
        (D.fst_of_mem_dartsOf_crossingDarts hu')))]
  exact Finset.sum_congr rfl fun s _ => pow_mul _ _ _

/-- **The states of a diagram, counted by a table.**  For a diagram with `n < 64` crossings, a
sum over all states of a function of the number `k` of crossings with the `B`-smoothing and of
the number of circles of the state is a sum over the digits of `Diagram.PD.bracketStateTable`. -/
theorem sum_state_eq (hn : D.numCrossings < 64) {N : Type*} [AddCommMonoid N] (f : ℕ → ℕ → N) :
    ∑ s : D.State, f (Finset.univ.filter fun c => s c = true).card (D.numCircles s) =
      ∑ t ∈ Finset.range ((2 * D.numCrossings + 1) * (D.numCrossings + 1)),
        (D.bracketStateTable / (2 ^ 64) ^ t % 2 ^ 64) •
          f (t / (2 * D.numCrossings + 1))
            (2 * D.numCrossings - t % (2 * D.numCrossings + 1) + D.loops) := by
  have hW : 0 < 2 * D.numCrossings + 1 := Nat.succ_pos _
  have hj : ∀ s : D.State,
      StateCircles.cutCount D.edge (cuts D.crossingDarts s) < 2 * D.numCrossings + 1 := by
    intro s
    have := D.numCircles_add_cutCount s
    omega
  have hk : ∀ s : D.State, (Finset.univ.filter fun c => s c = true).card ≤ D.numCrossings := by
    intro s
    have := Finset.card_le_univ (Finset.univ.filter fun c => s c = true)
    rwa [Fintype.card_fin] at this
  have hM : ∀ s : D.State,
      (2 * D.numCrossings + 1) * (Finset.univ.filter fun c => s c = true).card +
      StateCircles.cutCount D.edge (cuts D.crossingDarts s) <
        (2 * D.numCrossings + 1) * (D.numCrossings + 1) := by
    intro s
    calc _ < (2 * D.numCrossings + 1) * (Finset.univ.filter fun c => s c = true).card +
          (2 * D.numCrossings + 1) := Nat.add_lt_add_left (hj s) _
      _ = (2 * D.numCrossings + 1) * ((Finset.univ.filter fun c => s c = true).card + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.succ_le_succ (hk s))
  have hB : Fintype.card D.State < 2 ^ 64 := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact Nat.pow_lt_pow_right (by norm_num) hn
  rw [D.bracketStateTable_eq hn, ← sum_comp_eq_sum_range _ hB hM]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h1 := D.numCircles_add_cutCount s
  rw [Nat.mul_add_div hW, Nat.div_eq_of_lt (hj s), Nat.add_zero, Nat.mul_add_mod,
    Nat.mod_eq_of_lt (hj s), D.numCircles_eq s]
  congr 2
  omega

end PD

end Diagram

namespace Diagram

namespace StateTable

/-! ### Polynomials as lists of coefficients -/

section EvalList

variable {R : Type*} [CommRing R]

/-- The value at `y` of the polynomial whose integer coefficients are the entries of a list, the
constant term first. -/
def evalList (l : List ℤ) (y : R) : R := List.foldr (fun (a : ℤ) (r : R) => (a : R) + y * r) 0 l

/-- The empty list is the zero polynomial. -/
theorem evalList_nil (y : R) : evalList [] y = 0 := rfl

/-- The first entry of a list is the constant term, the others are the coefficients of the
quotient by the variable. -/
theorem evalList_cons (a : ℤ) (l : List ℤ) (y : R) :
    evalList (a :: l) y = (a : R) + y * evalList l y := rfl

/-- The sum of two polynomials given by their lists of coefficients. -/
def addList : List ℤ → List ℤ → List ℤ
  | [], l => l
  | a :: l, [] => a :: l
  | a :: l, b :: l' => (a + b) :: addList l l'

/-- `addList` adds the values. -/
theorem evalList_addList (l l' : List ℤ) (y : R) :
    evalList (addList l l') y = evalList l y + evalList l' y := by
  induction l generalizing l' with
  | nil => simp [addList, evalList_nil]
  | cons a l ih =>
    cases l' with
    | nil => simp [addList, evalList_nil]
    | cons b l' =>
      simp only [addList, evalList_cons, ih, Int.cast_add]
      ring

/-- The product of a polynomial, given by its list of coefficients, with `-(y ^ 2 + 1)`. -/
def mulZ (l : List ℤ) : List ℤ := (addList l (0 :: 0 :: l)).map fun a => -a

/-- Changing the sign of all coefficients changes the sign of the value. -/
theorem evalList_map_neg (l : List ℤ) (y : R) :
    evalList (l.map fun a => -a) y = -evalList l y := by
  induction l with
  | nil => simp [evalList_nil]
  | cons a l ih =>
    simp only [List.map_cons, evalList_cons, ih, Int.cast_neg]
    ring

/-- `mulZ` multiplies the value by `-(y ^ 2 + 1)`. -/
theorem evalList_mulZ (l : List ℤ) (y : R) :
    evalList (mulZ l) y = -(y ^ 2 + 1) * evalList l y := by
  unfold mulZ
  rw [evalList_map_neg, evalList_addList, evalList_cons, evalList_cons]
  simp only [Int.cast_zero]
  ring

/-- Iterating `mulZ` multiplies the value by a power of `-(y ^ 2 + 1)`. -/
theorem evalList_iterate_mulZ (k : ℕ) (l : List ℤ) (y : R) :
    evalList (mulZ^[k] l) y = (-(y ^ 2 + 1)) ^ k * evalList l y := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', evalList_mulZ, ih]
    ring

/-- Putting `m` zeros in front of a list of coefficients multiplies the value by `y ^ m`. -/
theorem evalList_replicate_append (m : ℕ) (l : List ℤ) (y : R) :
    evalList (List.replicate m 0 ++ l) y = y ^ m * evalList l y := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append, evalList_cons, ih]
    simp only [Int.cast_zero]
    ring

/-- The value of the polynomial with the coefficients `g 0`, ..., `g (m - 1)`. -/
theorem evalList_map_range (g : ℕ → ℤ) (m : ℕ) (y : R) :
    evalList ((List.range m).map g) y = ∑ i ∈ Finset.range m, (g i : R) * y ^ i := by
  induction m generalizing g with
  | zero => simp [evalList_nil]
  | succ m ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, evalList_cons, Finset.sum_range_succ',
      ih, Finset.mul_sum]
    simp only [Function.comp_apply, pow_zero, mul_one]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

end EvalList

/-- A sum over the numbers below `W * M`, as a sum over quotients and remainders by `W`. -/
theorem sum_range_mul {N : Type*} [AddCommMonoid N] (W M : ℕ) (G : ℕ → N) :
    ∑ t ∈ Finset.range (W * M), G t =
      ∑ k ∈ Finset.range M, ∑ j ∈ Finset.range W, G (W * k + j) := by
  induction M with
  | zero => simp
  | succ M ih => rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]

/-! ### The coefficients of the bracket -/

/-- The coefficients, constant term first, of the polynomial `∑ k ≤ n, N (k, j) * y ^ (n - k)`,
where `N (k, j)` is the digit of `H` in base `2 ^ 64` at the place `(2 * n + 1) * k + j`. -/
def rowList (H n j : ℕ) : List ℤ :=
  (List.range (n + 1)).map fun i =>
    ((H / (2 ^ 64) ^ ((2 * n + 1) * (n - i) + j) % 2 ^ 64 : ℕ) : ℤ)

/-- The coefficients of `∑ j ≤ t, y ^ j * z ^ (t - j) * ∑ k ≤ n, N (k, j) * y ^ (n - k)` with
`z = -(y ^ 2 + 1)`, computed by Horner's rule in `t`. -/
def hornerList (H n : ℕ) : ℕ → List ℤ
  | 0 => rowList H n 0
  | t + 1 => addList (mulZ (hornerList H n t)) (List.replicate (t + 1) 0 ++ rowList H n (t + 1))

/-- The value of `rowList`. -/
theorem evalList_rowList {R : Type*} [CommRing R] (H n j : ℕ) (y : R) :
    evalList (rowList H n j) y = ∑ k ∈ Finset.range (n + 1),
      ((H / (2 ^ 64) ^ ((2 * n + 1) * k + j) % 2 ^ 64 : ℕ) : R) * y ^ (n - k) := by
  unfold rowList
  rw [evalList_map_range, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have e : n - (n + 1 - 1 - k) = k := by omega
  have e' : n + 1 - 1 - k = n - k := by omega
  rw [e, e', Int.cast_natCast]

/-- The value of `hornerList`. -/
theorem evalList_hornerList {R : Type*} [CommRing R] (H n t : ℕ) (y : R) :
    evalList (hornerList H n t) y = ∑ j ∈ Finset.range (t + 1),
      y ^ j * (-(y ^ 2 + 1)) ^ (t - j) * evalList (rowList H n j) y := by
  induction t with
  | zero => simp [hornerList]
  | succ t ih =>
    rw [hornerList, evalList_addList, evalList_mulZ, ih, evalList_replicate_append,
      Finset.sum_range_succ _ (t + 1), Nat.sub_self, pow_zero, mul_one, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have e : t + 1 - j = (t - j) + 1 := by omega
    rw [e, pow_succ]
    ring

end StateTable

namespace PD

open StateTable

variable (D : PD)

/-- The coefficients of the Kauffman state sum of a diagram with `n` crossings and `l` components
without crossings, as a polynomial in `A ^ 2`, after multiplication by `A ^ (5 * n + 2 * l)`: the
entry at the place `i` is the coefficient of `A ^ (2 * i - 5 * n - 2 * l)` in the sum over all
states of `A ^ (a - b) * (-A ^ 2 - A ^ (-2)) ^ c`.  They are computed from the table of states. -/
def bracketCoeffs : List ℤ :=
  mulZ^[D.loops] (hornerList D.bracketStateTable D.numCrossings (2 * D.numCrossings))

/-- **The Kauffman state sum from the table of states.**  For a diagram with `n < 64` crossings
and `l` components without crossings, the state sum at a unit `A` of a commutative ring is
`A ^ (-(5 * n + 2 * l))` times the polynomial in `A ^ 2` with the coefficients
`Diagram.PD.bracketCoeffs`. -/
theorem sum_bracket_eq (hn : D.numCrossings < 64) {R : Type*} [CommRing R] (A : Rˣ) :
    ∑ s : D.State, (A : R) ^ (Finset.univ.filter fun c => s c = false).card *
        ((A⁻¹ : Rˣ) : R) ^ (Finset.univ.filter fun c => s c = true).card *
        (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ D.numCircles s =
      ((A⁻¹ : Rˣ) : R) ^ (5 * D.numCrossings + 2 * D.loops) *
        evalList D.bracketCoeffs ((A : R) ^ 2) := by
  have hau : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := Units.mul_inv A
  have hfalse : ∀ s : D.State, (Finset.univ.filter fun c => s c = false).card =
      D.numCrossings - (Finset.univ.filter fun c => s c = true).card := by
    intro s
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset D.Crossing))
      (fun c => s c = true)
    rw [Finset.card_univ, Fintype.card_fin] at h
    have e : (Finset.univ.filter fun c => ¬ s c = true) = Finset.univ.filter fun c => s c = false :=
      Finset.filter_congr fun c _ => by simp
    rw [e] at h
    omega
  have key : ∀ k j : ℕ, k ≤ D.numCrossings → j ≤ 2 * D.numCrossings →
      (A : R) ^ (5 * D.numCrossings + 2 * D.loops) * ((A : R) ^ (D.numCrossings - k) *
        ((A⁻¹ : Rˣ) : R) ^ k *
        (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ (2 * D.numCrossings - j + D.loops)) =
      ((A : R) ^ 2) ^ (D.numCrossings - k) * ((A : R) ^ 2) ^ j *
        (-(((A : R) ^ 2) ^ 2 + 1)) ^ (2 * D.numCrossings - j + D.loops) := by
    intro k j hk hj
    have e : 5 * D.numCrossings + 2 * D.loops = (D.numCrossings - k) + k + 2 * j +
        2 * (2 * D.numCrossings - j + D.loops) := by omega
    have h1 : (A : R) ^ k * ((A⁻¹ : Rˣ) : R) ^ k = 1 := by rw [← mul_pow, hau, one_pow]
    have h2 : ((A : R) ^ 2) ^ (2 * D.numCrossings - j + D.loops) *
        (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ (2 * D.numCrossings - j + D.loops) =
        (-(((A : R) ^ 2) ^ 2 + 1)) ^ (2 * D.numCrossings - j + D.loops) := by
      rw [← mul_pow]
      congr 1
      linear_combination (-((A : R) * ((A⁻¹ : Rˣ) : R)) - 1) * hau
    rw [e, pow_add, pow_add, pow_add, pow_mul, pow_mul]
    calc _ = ((A : R) ^ (D.numCrossings - k) * (A : R) ^ (D.numCrossings - k)) *
          ((A : R) ^ k * ((A⁻¹ : Rˣ) : R) ^ k) * ((A : R) ^ 2) ^ j *
          (((A : R) ^ 2) ^ (2 * D.numCrossings - j + D.loops) *
            (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ (2 * D.numCrossings - j + D.loops)) := by ring
      _ = _ := by rw [h1, h2]; ring
  have hmain : (A : R) ^ (5 * D.numCrossings + 2 * D.loops) *
      ∑ s : D.State, (A : R) ^ (Finset.univ.filter fun c => s c = false).card *
        ((A⁻¹ : Rˣ) : R) ^ (Finset.univ.filter fun c => s c = true).card *
        (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ D.numCircles s =
      evalList D.bracketCoeffs ((A : R) ^ 2) := by
    have h := D.sum_state_eq hn fun k c => (A : R) ^ (D.numCrossings - k) *
      ((A⁻¹ : Rˣ) : R) ^ k * (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ c
    rw [Finset.sum_congr rfl fun s _ => by rw [hfalse s], h, sum_range_mul, Finset.mul_sum]
    unfold bracketCoeffs
    rw [evalList_iterate_mulZ, evalList_hornerList, Finset.mul_sum,
      Finset.sum_congr rfl fun k _ => Finset.mul_sum _ _ _, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ 2 * D.numCrossings := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [evalList_rowList, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ D.numCrossings := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hW : 0 < 2 * D.numCrossings + 1 := Nat.succ_pos _
    have hjW : j < 2 * D.numCrossings + 1 := Finset.mem_range.mp hj
    rw [Nat.mul_add_div hW, Nat.div_eq_of_lt hjW, Nat.add_zero k, Nat.mul_add_mod,
      Nat.mod_eq_of_lt hjW, nsmul_eq_mul, mul_left_comm, key k j hk' hj', pow_add]
    ring
  calc _ = (((A⁻¹ : Rˣ) : R) ^ (5 * D.numCrossings + 2 * D.loops) *
        (A : R) ^ (5 * D.numCrossings + 2 * D.loops)) *
        ∑ s : D.State, (A : R) ^ (Finset.univ.filter fun c => s c = false).card *
          ((A⁻¹ : Rˣ) : R) ^ (Finset.univ.filter fun c => s c = true).card *
          (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ D.numCircles s := by
        rw [← mul_pow, Units.inv_mul A, one_pow, one_mul]
    _ = _ := by rw [mul_assoc, hmain]

end PD

namespace StateTable

open LaurentPolynomial

/-- The Laurent polynomial `∑ i, l i * T (m + 2 * i)` over the entries `l i` of a list: the
coefficients of the powers `T m`, `T (m + 2)`, `T (m + 4)`, ... are listed. -/
noncomputable def laurentOfList (m : ℤ) : List ℤ → ℤ[T;T⁻¹]
  | [] => 0
  | q :: l => C q * T m + laurentOfList (m + 2) l

/-- `laurentOfList m l` is `T m` times the polynomial in `T 2` with the coefficients `l`. -/
theorem T_mul_evalList (l : List ℤ) (m : ℤ) :
    T m * evalList l (T 2 : ℤ[T;T⁻¹]) = laurentOfList m l := by
  induction l generalizing m with
  | nil => simp [evalList_nil, laurentOfList]
  | cons q l ih =>
    rw [evalList_cons, laurentOfList, ← ih (m + 2), T_add, ← eq_intCast (C : ℤ →+* ℤ[T;T⁻¹]) q]
    ring

end StateTable

namespace PD

open StateTable LaurentPolynomial

variable (D : PD)

/-- **The Kauffman state sum as a list of coefficients.**  For a diagram with `n < 64` crossings
and `l` components without crossings, the state sum in the Laurent polynomials in `A`, where
`A` is the variable `T 1`, is the Laurent polynomial whose coefficients at the powers
`T (-(5 * n + 2 * l) + 2 * i)` are the entries of `Diagram.PD.bracketCoeffs`. -/
theorem sum_bracket_laurent (hn : D.numCrossings < 64) {m : ℤ} {l : List ℤ}
    (hm : m = -(5 * (D.numCrossings : ℤ) + 2 * (D.loops : ℤ))) (hl : D.bracketCoeffs = l) :
    ∑ s : D.State,
        (((isUnit_T 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^
          (Finset.univ.filter fun c => s c = false).card *
        ((((isUnit_T 1).unit : ℤ[T;T⁻¹]ˣ)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^
          (Finset.univ.filter fun c => s c = true).card *
        (-(((isUnit_T 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^ 2 -
          ((((isUnit_T 1).unit : ℤ[T;T⁻¹]ˣ)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^ 2) ^ D.numCircles s =
      laurentOfList m l := by
  have h1 : (((isUnit_T 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T 1 := IsUnit.unit_spec _
  have h2 : ((((isUnit_T 1).unit : ℤ[T;T⁻¹]ˣ)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (-1) := by
    apply Units.inv_eq_of_mul_eq_one_right
    rw [h1, ← T_add]
    exact T_zero
  rw [D.sum_bracket_eq hn, h1, h2, hl, T_pow, T_pow, ← T_mul_evalList, hm]
  congr 2
  · push_cast
    ring

end PD

end Diagram
