/-
The amplitudes of open strings whose states form a Clifford algebra with one generator.
-/
import Canon.Lemmas.ComplementaryLemmas.OpenClosed.Clifford.Transport

/-!
# Kernels of open strings with states in a Clifford algebra

An open string has an even state `1` and an odd state `ξ` with `ξ * ξ = 1`. A linear map from the
states of the incoming strings `I` to those of the outgoing strings `J` has a kernel, a function of
the parities of all strings. Multiplication by `ξ` at the first or at the second end of a string,
from the left or from the right, acts on the kernels by a signed shift.

Let the boundary of a surface run from the string `s` to the string `π s`, and let the
multiplication by `ξ` at the end where it leaves `s` have the same effect as that at the end where
it enters `π s`. Up to a factor there is one kernel with this property.

## Main definitions and results

* `ComplementaryLemmas.Clifford.Kernel`: the kernels.
* `ComplementaryLemmas.Clifford.leave`, `ComplementaryLemmas.Clifford.enter`: multiplication by `ξ` at the ends.
* `ComplementaryLemmas.Clifford.exists_kernel`: the kernel for a permutation of the strings.
-/

open Finset

noncomputable section

namespace ComplementaryLemmas.Clifford

/-- The kernels of the linear maps from the states of the strings `I` to those of the strings `J`:
functions of the parities of the states. -/
abbrev Kernel (I J : Type*) := (I → ZMod 2) × (J → ZMod 2) → ℂ

variable {I J M : Type*} [Fintype I] [LinearOrder I] [Fintype J] [LinearOrder J]
  [Fintype M] [LinearOrder M]

/-- The number of odd states after the string `i`. -/
def after (i : I) (x : I → ZMod 2) : ZMod 2 := ∑ k with i < k, x k

theorem after_add (i : I) (x y : I → ZMod 2) : after i (x + y) = after i x + after i y :=
  sum_add_distrib

theorem after_single (i k : I) : after i (Pi.single k 1) = if i < k then 1 else 0 := by
  rw [after, sum_filter]
  refine (sum_eq_single k (fun l _ hl => ?_) fun h => absurd (mem_univ k) h).trans ?_
  · rw [Pi.single_eq_of_ne hl, ite_self]
  · rw [Pi.single_eq_same]

/-- Multiplication by `ξ` at the second end (`c = true`) or at the first end of an incoming string:
the kernel of the map after this multiplication. -/
def actIn (i : I) (c : Bool) : Module.End ℂ (Kernel I J) :=
  shift (Pi.single i 1, 0) fun z => after i z.1 + if c then 0 else z.1 i

/-- Multiplication by `ξ` at the second end (`c = true`) or at the first end of an outgoing string:
the kernel of the map followed by this multiplication. -/
def actOut (j : J) (c : Bool) : Module.End ℂ (Kernel I J) :=
  shift (0, Pi.single j 1) fun z => after j z.2 + if c then 0 else z.2 j + 1

omit [Fintype J] [LinearOrder J] in
theorem actIn_apply (i : I) (c : Bool) (K : Kernel I J) (x : I → ZMod 2) (y : J → ZMod 2) :
    actIn i c K (x, y) = sgn (after i x + if c then 0 else x i) * K (x + Pi.single i 1, y) := by
  rw [actIn, shift_apply, Prod.mk_add_mk, add_zero]

omit [Fintype I] [LinearOrder I] in
theorem actOut_apply (j : J) (c : Bool) (K : Kernel I J) (x : I → ZMod 2) (y : J → ZMod 2) :
    actOut j c K (x, y) =
      sgn (after j y + if c then 0 else y j + 1) * K (x, y + Pi.single j 1) := by
  rw [actOut, shift_apply, Prod.mk_add_mk, add_zero]

/-- Multiplication by `ξ` at the end of a string where the boundary of the surface leaves it: an
incoming string runs along the boundary, an outgoing one against it. -/
def leave : I ⊕ J → Module.End ℂ (Kernel I J) :=
  Sum.elim (fun i => actIn i true) fun j => actOut j false

/-- Multiplication by `ξ` at the end of a string where the boundary of the surface enters it. -/
def enter : I ⊕ J → Module.End ℂ (Kernel I J) :=
  Sum.elim (fun i => actIn i false) fun j => actOut j true

/-- The sign of the outgoing states. -/
def outSign : Module.End ℂ (Kernel I J) := shift 0 fun z => ∑ j, z.2 j

omit [Fintype I] [LinearOrder I] [LinearOrder J] in
theorem outSign_outSign (K : Kernel I J) : outSign (outSign K) = K := by
  funext z
  rw [outSign, shift_apply, shift_apply, add_zero, ← mul_assoc, sgn_mul_self, one_mul, add_zero]

/-- The place of the shift for a string. -/
def place : I ⊕ J → (I → ZMod 2) × (J → ZMod 2) :=
  Sum.elim (fun i => (Pi.single i 1, 0)) fun j => (0, Pi.single j 1)

/-- The signs of the four kinds of multiplications, each followed by the sign of the outgoing
states. -/
def phase (s : I ⊕ J) (c : Bool) (z : (I → ZMod 2) × (J → ZMod 2)) : ZMod 2 :=
  ∑ j, z.2 j + Sum.elim (fun i => after i z.1 + if c then 0 else z.1 i)
    (fun j => after j z.2 + if c then 0 else z.2 j + 1) s

theorem outSign_mul_act (s : I ⊕ J) (c : Bool) :
    outSign * Sum.elim (fun i => actIn i c) (fun j => actOut j c) s =
      shift (place s) (phase s c) := by
  refine LinearMap.ext fun K => funext fun z => ?_
  rcases s with i | j <;>
  · change sgn _ * (sgn _ * K (z + 0 + _)) = sgn _ * K _
    rw [← mul_assoc, ← sgn_add, add_zero]
    rfl

omit [Fintype I] [Fintype J] in
theorem place_add_self (s : I ⊕ J) : place s + place s = 0 := by
  refine Prod.ext (funext fun i => add_self _) (funext fun j => add_self _)

/-- The change of the signs of the string `s` under the shift for the string `t`. -/
def change (s : I ⊕ J) (c : Bool) (t : I ⊕ J) : ZMod 2 :=
  match s, t with
  | .inl i, .inl k => (if i < k then 1 else 0) + if c = false ∧ i = k then 1 else 0
  | .inl _, .inr _ => 1
  | .inr _, .inl _ => 0
  | .inr j, .inr k => 1 + (if j < k then 1 else 0) + if c = false ∧ j = k then 1 else 0

theorem phase_add (s t : I ⊕ J) (c : Bool) (z : (I → ZMod 2) × (J → ZMod 2)) :
    phase s c (z + place t) = phase s c z + change s c t := by
  rcases s with i | j <;> rcases t with k | k <;>
  · simp only [phase, place, change, Sum.elim_inl, Sum.elim_inr, Prod.snd_add, Prod.fst_add,
      add_zero, after_add, after_single, Pi.add_apply, Pi.single_apply, sum_add_distrib]
    cases c <;> simp <;> ring

theorem order_comm {K : Type*} [LinearOrder K] {c d : Bool} {i k : K} (h : i = k → c ≠ d) :
    ((if k < i then 1 else 0) + if d = false ∧ k = i then 1 else 0 : ZMod 2) =
      1 + ((if i < k then 1 else 0) + if c = false ∧ i = k then 1 else 0) := by
  rcases lt_trichotomy i k with h1 | rfl | h1
  · simp [h1, h1.ne, h1.ne', h1.not_gt, add_self]
  · have := h rfl
    revert this
    cases c <;> cases d <;> simp [add_self]
  · simp [h1, h1.ne, h1.ne', h1.not_gt]

omit [Fintype I] [Fintype J] in
theorem change_comm {s t : I ⊕ J} {c d : Bool} (h : s = t → c ≠ d) :
    change t d s = 1 + change s c t := by
  rcases s with i | j <;> rcases t with k | k
  · exact order_comm fun e => h (congrArg _ e)
  · exact (add_self 1).symm
  · rfl
  · have := order_comm (i := j) (k := k) fun e => h (congrArg _ e)
    simp only [change]
    rw [add_assoc, this, add_assoc]

/-- The multiplications, each followed by the sign of the outgoing states, anticommute. -/
theorem shift_anticomm {s t : I ⊕ J} {c d : Bool} (h : s = t → c ≠ d) :
    shift (place s) (phase s c) * shift (place t) (phase t d) =
      -(shift (place t) (phase t d) * shift (place s) (phase s c)) := by
  have h1 := shift_mul_shift (v := place s) (w := place t) (φ := phase s c) (ψ := phase t d)
    (c := 1) fun z => by
      rw [phase_add, phase_add, change_comm h]
      ring
  rw [h1, sgn_one]
  exact LinearMap.ext fun K => neg_one_smul ℂ _

omit [Fintype J] [LinearOrder J] in
/-- Multiplications at different ends of incoming strings anticommute. -/
theorem actIn_actIn {i k : I} {c d : Bool} (h : i = k → c ≠ d) (K : Kernel I J) :
    actIn i c (actIn k d K) = -actIn k d (actIn i c K) := by
  funext ⟨x, y⟩
  have h1 := order_comm h
  have h2 : (after i x + if c then 0 else x i) +
      (after k (x + Pi.single i 1) + if d then 0 else (x + Pi.single i 1 : I → ZMod 2) k) =
      1 + ((after k x + if d then 0 else x k) +
        (after i (x + Pi.single k 1) + if c then 0 else (x + Pi.single k 1 : I → ZMod 2) i)) := by
    rw [after_add, after_add, after_single, after_single, Pi.add_apply, Pi.add_apply,
      Pi.single_apply, Pi.single_apply]
    cases c <;> cases d <;> simp at h1 ⊢ <;> linear_combination h1
  rw [Pi.neg_apply, actIn_apply, actIn_apply, actIn_apply, actIn_apply, ← mul_assoc, ← sgn_add, h2,
    sgn_add, sgn_one, sgn_add, add_right_comm]
  ring

omit [Fintype J] [LinearOrder J] in
/-- Multiplication at the second end of an incoming string is an involution. -/
theorem actIn_self (i : I) (K : Kernel I J) : actIn i true (actIn i true K) = K := by
  funext ⟨x, y⟩
  rw [actIn_apply, actIn_apply, ← mul_assoc, ← sgn_add, if_pos rfl, add_zero, if_pos rfl, add_zero,
    after_add, after_single, if_neg (lt_irrefl i), add_zero, add_self, sgn_zero, one_mul, add_assoc,
    ← Pi.single_add, add_self, Pi.single_zero, add_zero]

/-- The mark of the end where the boundary leaves the string. -/
def leaving : I ⊕ J → Bool := Sum.elim (fun _ => true) fun _ => false

theorem outSign_leave (s : I ⊕ J) (K : Kernel I J) :
    outSign (leave s K) = shift (place s) (phase s (leaving s)) K := by
  rw [← outSign_mul_act]
  rcases s with i | j <;> rfl

theorem outSign_enter (s : I ⊕ J) (K : Kernel I J) :
    outSign (enter s K) = shift (place s) (phase s !leaving s) K := by
  rw [← outSign_mul_act]
  rcases s with i | j <;> rfl

theorem leave_eq_enter_iff (s t : I ⊕ J) (K : Kernel I J) : leave s K = enter t K ↔
    shift (place s) (phase s (leaving s)) K = shift (place t) (phase t !leaving t) K := by
  rw [← outSign_leave, ← outSign_enter]
  refine ⟨fun h => congrArg _ h, fun h => ?_⟩
  rw [← outSign_outSign (leave s K), h, outSign_outSign]

/-- The parities of the product of a disc for each string: all incoming states are odd and all
outgoing ones even. -/
def base : (I → ZMod 2) × (J → ZMod 2) := (fun _ => 1, fun _ => 0)

/-- If the boundary runs from each string to itself, the kernel is concentrated at one point. -/
theorem forall_leave_eq_enter_iff (K : Kernel I J) :
    (∀ s : I ⊕ J, leave s K = enter s K) ↔ ∀ z, z ≠ base → K z = 0 := by
  have hin : ∀ i, leave (.inl i : I ⊕ J) K = enter (.inl i) K ↔ ∀ z, z.1 i ≠ 1 → K z = 0 := by
    intro i
    refine (shift_eq_shift_iff (place_add_self (.inl i : I ⊕ J))).trans (forall_congr' fun z => ?_)
    refine imp_congr_left ?_
    have h1 : (z + place (.inl i : I ⊕ J)).1 i = z.1 i + 1 := by simp [place]
    rw [if_pos rfl, if_neg Bool.false_ne_true, h1]
    rcases eq_zero_or_one (z.1 i) with h | h <;> simp [h, add_self]
  have hout : ∀ j, leave (.inr j : I ⊕ J) K = enter (.inr j) K ↔ ∀ z, z.2 j ≠ 0 → K z = 0 := by
    intro j
    refine (shift_eq_shift_iff (place_add_self (.inr j : I ⊕ J))).trans (forall_congr' fun z => ?_)
    refine imp_congr_left ?_
    have h1 : (z + place (.inr j : I ⊕ J)).2 j = z.2 j + 1 := by simp [place]
    rw [if_pos rfl, if_neg Bool.false_ne_true, h1]
    rcases eq_zero_or_one (z.2 j) with h | h <;> simp [h, add_self]
  constructor
  · intro h z hz
    by_contra h0
    refine hz (Prod.ext (funext fun i => ?_) (funext fun j => ?_))
    · by_contra h1
      exact h0 ((hin i).1 (h _) z h1)
    · by_contra h1
      exact h0 ((hout j).1 (h _) z h1)
  · rintro h (i | j)
    · exact (hin i).2 fun z hz => h z fun e => hz (by rw [e]; rfl)
    · exact (hout j).2 fun z hz => h z fun e => hz (by rw [e]; rfl)

/-- The sign of all states. -/
def allSign : Module.End ℂ (Kernel I J) := shift 0 fun z => ∑ i, z.1 i + ∑ j, z.2 j

/-- **The kernel for a permutation of the strings.** There is a kernel on which the multiplications
by `ξ` at the end where the boundary leaves a string and at the end where it enters the next string
agree. It is unique up to a factor, and it has a parity. -/
theorem exists_kernel (π : Equiv.Perm (I ⊕ J)) : ∃ K : Kernel I J,
    (∀ s, leave s K = enter (π s) K) ∧ ∑ z, K z * K z = 2 ^ Fintype.card I ∧
    allSign K = (sgn (Fintype.card I) * (Equiv.Perm.sign π : ℤ)) • K ∧
    ∀ K' : Kernel I J, (∀ s, leave s K' = enter (π s) K') → ∃ c : ℂ, K' = c • K := by
  obtain ⟨r, hr⟩ : ∃ r : ℂ, r * r = 2 ^ Fintype.card I := ⟨(Real.sqrt 2 : ℝ) ^ Fintype.card I, by
    rw [← mul_pow, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num⟩
  simp only [leave_eq_enter_iff]
  refine exists_transported (D := fun s : I ⊕ J => shift (place s) (phase s (leaving s)))
    (A := fun s => shift (place s) (phase s !leaving s)) (fun s => ?_)
    (fun s t hst => shift_anticomm fun e => absurd e hst) (fun s t => shift_anticomm ?_)
    (fun s K K' => sum_shift_mul _ _ K K') (P := allSign) (fun s => ?_) ?_ π
  · rw [shift_mul_self (place_add_self s) (c := 0), sgn_zero, one_smul]
    intro z
    rw [phase_add, ← add_assoc, add_self, zero_add]
    rcases s with i | j
    · simp [change, leaving]
    · simp [change, leaving, add_self]
  · rintro rfl
    simp
  · have h1 := shift_mul_shift (v := (0 : (I → ZMod 2) × (J → ZMod 2))) (w := place s)
      (φ := fun z => ∑ i, z.1 i + ∑ j, z.2 j) (ψ := phase s (leaving s)) (c := 1) fun z => by
        rw [add_zero]
        have h2 : ∑ i, (z + place s).1 i + ∑ j, (z + place s).2 j =
            ∑ i, z.1 i + ∑ j, z.2 j + 1 := by
          rcases s with i | j
          · simp [place, sum_add_distrib]
            ring
          · simp [place, sum_add_distrib]
            ring
        rw [h2]
        linear_combination -(add_self 1)
    rw [allSign, h1, sgn_one]
    exact LinearMap.ext fun K => neg_one_smul ℂ _
  · refine ⟨fun z => if z = base then r else 0, ?_, ?_, ?_, fun K' hK' => ?_⟩
    · simp only [← leave_eq_enter_iff]
      exact (forall_leave_eq_enter_iff _).2 fun z hz => if_neg hz
    · rw [sum_eq_single base (fun z _ hz => by simp [hz]) fun h => absurd (mem_univ _) h]
      simpa using hr
    · funext z
      rw [allSign, shift_apply, add_zero, Pi.smul_apply, smul_eq_mul]
      by_cases hz : z = base
      · rw [hz]
        simp [base]
      · rw [if_neg hz, mul_zero, mul_zero]
    · simp only [← leave_eq_enter_iff] at hK'
      have h1 := (forall_leave_eq_enter_iff K').1 hK'
      have hr0 : r ≠ 0 := by
        rintro rfl
        rw [mul_zero] at hr
        exact pow_ne_zero _ two_ne_zero hr.symm
      refine ⟨K' base / r, funext fun z => ?_⟩
      rw [Pi.smul_apply, smul_eq_mul]
      by_cases hz : z = base
      · rw [if_pos hz, hz, div_mul_cancel₀ _ hr0]
      · rw [if_neg hz, mul_zero, h1 z hz]

end ComplementaryLemmas.Clifford
