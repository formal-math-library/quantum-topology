/-
The norm of the composite of two amplitudes of open strings with states in a Clifford algebra.
-/
import Canon.Lemmas.ComplementaryLemmas.OpenClosed.Clifford.Sewing

/-!
# The norm of a composite kernel

The norm of a kernel is the sum of the squares of its values. Let the multiplications by `ξ` at all
sewn strings be moved to the other strings, so that they do not change the norm of the composite of
two kernels. They generate all operators on the states of the sewn strings, and the mean value of
the norm over them is a multiple of the product of the two norms.

## Main results

* `ComplementaryLemmas.Clifford.norm_glue`: the norm of the composite.
-/

open Finset

noncomputable section

namespace ComplementaryLemmas.Clifford

variable {I J M : Type*} [Fintype I] [LinearOrder I] [Fintype J] [LinearOrder J]
  [Fintype M] [LinearOrder M]

/-- The pairing of two tuples of bits. -/
def bitPair (v y : M → ZMod 2) : ZMod 2 := ∑ k, v k * y k

omit [LinearOrder M] in
theorem bitPair_add_left (v w y : M → ZMod 2) :
    bitPair (v + w) y = bitPair v y + bitPair w y := by
  simp only [bitPair, Pi.add_apply, add_mul, sum_add_distrib]

omit [LinearOrder M] in
theorem bitPair_add_right (v y z : M → ZMod 2) :
    bitPair v (y + z) = bitPair v y + bitPair v z := by
  simp only [bitPair, Pi.add_apply, mul_add, sum_add_distrib]

theorem bitPair_single_left (k : M) (y : M → ZMod 2) : bitPair (Pi.single k 1) y = y k := by
  rw [bitPair, sum_eq_single k (fun l _ hl => by rw [Pi.single_eq_of_ne hl, zero_mul])
    fun h => absurd (mem_univ k) h, Pi.single_eq_same, one_mul]

/-- The sum of the signs of all pairings with a tuple of bits. -/
theorem sum_sgn_bitPair (y : M → ZMod 2) :
    ∑ v, sgn (bitPair v y) = if y = 0 then 2 ^ Fintype.card M else 0 := by
  by_cases hy : y = 0
  · rw [if_pos hy, hy]
    simp [bitPair, ZMod.card]
  · rw [if_neg hy]
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hy
    have h1 : ∑ v, sgn (bitPair v y) = -∑ v, sgn (bitPair v y) := by
      conv_lhs => rw [← Equiv.sum_comp (Equiv.addRight (Pi.single k (1 : ZMod 2)))]
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun v _ => ?_
      rw [show Equiv.addRight (Pi.single k (1 : ZMod 2)) v = v + Pi.single k 1 from rfl,
        bitPair_add_left, bitPair_single_left, (eq_zero_or_one (y k)).resolve_left hk, sgn_add,
        sgn_one, mul_neg_one]
    exact self_eq_neg.1 h1

/-- The squares of the transforms of a function of bits. -/
theorem sum_transform (f : (M → ZMod 2) → ℂ) :
    ∑ v, (∑ y, sgn (bitPair v y) * f y) * ∑ y, sgn (bitPair v y) * f y =
      2 ^ Fintype.card M * ∑ y, f y * f y := by
  have h1 : ∀ v, (∑ y, sgn (bitPair v y) * f y) * ∑ y, sgn (bitPair v y) * f y =
      ∑ y, ∑ z, f y * f z * sgn (bitPair v (y + z)) := fun v => by
    rw [sum_mul_sum]
    refine sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
    rw [bitPair_add_right, sgn_add]
    ring
  rw [sum_congr rfl fun v _ => h1 v, sum_comm, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm, sum_eq_single y (fun z _ hz => ?_) fun h => absurd (mem_univ y) h, ← mul_sum,
    sum_sgn_bitPair, if_pos (show y + y = 0 from funext fun k => add_self _), mul_comm]
  rw [← mul_sum, sum_sgn_bitPair, if_neg, mul_zero]
  intro h
  refine hz (funext fun k => ?_)
  have h2 := congrFun h k
  exact (eq_neg_of_add_eq_zero_right h2).trans (CharTwo.neg_eq _)

/-- The norm of a kernel: the sum of the squares of its values. -/
def norm (K : Kernel I J) : ℂ := ∑ z, K z * K z

omit [Fintype I] [LinearOrder I] [Fintype J] [LinearOrder J] in
/-- An operator on the states of the sewn strings: a change of the bits `u` with the signs of `v`.
-/
def twist (p : (M → ZMod 2) × (M → ZMod 2)) : Module.End ℂ (Kernel M J) :=
  shift (p.1, 0) fun z => bitPair p.2 z.1

omit [Fintype J] [LinearOrder J] [LinearOrder M] in
theorem twist_apply (p : (M → ZMod 2) × (M → ZMod 2)) (K : Kernel M J) (y : M → ZMod 2)
    (z : J → ZMod 2) : twist p K (y, z) = sgn (bitPair p.2 y) * K (y + p.1, z) := by
  rw [twist, shift_apply, Prod.mk_add_mk, add_zero]

/-- The mean value of the norm over the operators on the states of the sewn strings. -/
theorem sum_norm_glue_twist (K₁ : Kernel I M) (K₂ : Kernel M J) :
    ∑ p, norm (glue K₁ (twist p K₂)) = 2 ^ Fintype.card M * (norm K₁ * norm K₂) := by
  have h1 : ∀ p : (M → ZMod 2) × (M → ZMod 2), norm (glue K₁ (twist p K₂)) =
      ∑ x, ∑ z, (∑ y, sgn (bitPair p.2 y) * (K₁ (x, y) * K₂ (y + p.1, z))) *
        ∑ y, sgn (bitPair p.2 y) * (K₁ (x, y) * K₂ (y + p.1, z)) := fun p => by
    rw [norm, Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => sum_congr rfl fun z _ => ?_
    have h2 : glue K₁ (twist p K₂) (x, z) =
        ∑ y, sgn (bitPair p.2 y) * (K₁ (x, y) * K₂ (y + p.1, z)) :=
      sum_congr rfl fun y _ => by rw [twist_apply, mul_left_comm]
    rw [h2]
  have h2 : ∀ u : M → ZMod 2, ∑ v, norm (glue K₁ (twist (u, v) K₂)) =
      2 ^ Fintype.card M * ∑ x, ∑ z, ∑ y, K₁ (x, y) * K₁ (x, y) *
        (K₂ (y + u, z) * K₂ (y + u, z)) := fun u => by
    rw [sum_congr rfl fun v _ => h1 (u, v), sum_comm, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [sum_transform fun y => K₁ (x, y) * K₂ (y + u, z)]
    exact congrArg _ (sum_congr rfl fun y _ => mul_mul_mul_comm _ _ _ _)
  rw [Fintype.sum_prod_type, sum_congr rfl fun u _ => h2 u, ← mul_sum]
  refine congrArg _ ?_
  rw [sum_comm, norm, Fintype.sum_prod_type, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  have h3 : ∀ y : M → ZMod 2, norm K₂ = ∑ u, ∑ z, K₂ (y + u, z) * K₂ (y + u, z) := fun y => by
    rw [norm, Fintype.sum_prod_type]
    exact (Equiv.sum_comp (Equiv.addLeft y) fun w => ∑ z, K₂ (w, z) * K₂ (w, z)).symm
  rw [sum_mul, sum_congr rfl fun u _ => sum_comm, sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [h3 y, mul_sum]
  exact sum_congr rfl fun u _ => (mul_sum _ _ _).symm

theorem norm_sgn_smul (a : ZMod 2) (K : Kernel I J) :
    norm (sgn a • K) = norm K :=
  sum_congr rfl fun z _ => by
    rw [Pi.smul_apply, smul_eq_mul, mul_mul_mul_comm, sgn_mul_self, one_mul]

/-- The bits of the signs of the multiplication by `ξ` at an end of an incoming string. -/
def mark (k : M) (c : Bool) : M → ZMod 2 :=
  fun l => (if k < l then 1 else 0) + if c then 0 else if k = l then 1 else 0

theorem bitPair_mark (k : M) (c : Bool) (y : M → ZMod 2) :
    bitPair (mark k c) y = after k y + if c then 0 else y k := by
  have h1 : ∀ l, mark k c l * y l =
      (if k < l then y l else 0) + if k = l then (if c then 0 else y k) else 0 := fun l => by
    rw [mark, add_mul, ite_mul, one_mul, zero_mul]
    congr 1
    by_cases h : k = l
    · subst h
      cases c <;> simp
    · cases c <;> simp [h]
  rw [bitPair, sum_congr rfl fun l _ => h1 l, sum_add_distrib, ← sum_filter, after, sum_ite_eq,
    if_pos (mem_univ k)]

omit [Fintype J] [LinearOrder J] in
theorem actIn_twist (k : M) (c : Bool) (p : (M → ZMod 2) × (M → ZMod 2)) (K : Kernel M J) :
    actIn k c (twist p K) =
      sgn (bitPair p.2 (Pi.single k 1)) • twist (p + (Pi.single k 1, mark k c)) K := by
  funext ⟨y, z⟩
  rw [Pi.smul_apply, smul_eq_mul, actIn_apply, twist_apply, twist_apply, ← bitPair_mark,
    bitPair_add_right, sgn_add, Prod.snd_add, Prod.fst_add, bitPair_add_left, sgn_add, add_assoc y,
    add_comm (Pi.single k 1)]
  ring

omit [Fintype J] [LinearOrder J] in
theorem twist_actIn (k : M) (c : Bool) (p : (M → ZMod 2) × (M → ZMod 2)) (K : Kernel M J) :
    twist p (actIn k c K) =
      sgn (bitPair (mark k c) p.1) • twist (p + (Pi.single k 1, mark k c)) K := by
  funext ⟨y, z⟩
  rw [Pi.smul_apply, smul_eq_mul, twist_apply, twist_apply, actIn_apply, ← bitPair_mark,
    bitPair_add_right, sgn_add, Prod.snd_add, Prod.fst_add, bitPair_add_left, sgn_add, add_assoc y]
  ring

omit [Fintype I] [LinearOrder I] [Fintype J] [LinearOrder J] in
theorem glue_smul (K₁ : Kernel I M) (c : ℂ) (K₂ : Kernel M J) :
    glue K₁ (c • K₂) = c • glue K₁ K₂ :=
  funext fun _ => (sum_congr rfl fun _ _ => mul_left_comm _ _ _).trans (mul_sum _ _ _).symm

omit [LinearOrder M] in
/-- The outgoing strings do not matter for the operators on the states of the sewn strings. -/
theorem twist_actOut (p : (M → ZMod 2) × (M → ZMod 2)) (j : J) (c : Bool) (K : Kernel M J) :
    twist p (actOut j c K) = actOut j c (twist p K) := by
  funext ⟨y, z⟩
  rw [twist_apply, actOut_apply, actOut_apply, twist_apply, mul_left_comm]

variable {π₁ : Equiv.Perm (I ⊕ M)} {π₂ : Equiv.Perm (M ⊕ J)} {K₁ : Kernel I M} {K₂ : Kernel M J}

/-- If the boundary of the sewn surface always comes to a string of this surface, a multiplication
by `ξ` at a sewn string does not change the norm of the composite. -/
theorem norm_glue_twist (h₁ : ∀ s, leave s K₁ = enter (π₁ s) K₁)
    (h₂ : ∀ s, leave s K₂ = enter (π₂ s) K₂)
    (hT : ∀ y, ∃ n : ℕ, (follow π₁ π₂ ^ n) y ∈ Set.range outer) (k : M) (c : Bool)
    (p : (M → ZMod 2) × (M → ZMod 2)) :
    norm (glue K₁ (twist (p + (Pi.single k 1, mark k c)) K₂)) = norm (glue K₁ (twist p K₂)) := by
  have hI : ∀ i c (K : Kernel I J), norm (actIn i c K) = norm K :=
    fun i c K => sum_shift_mul _ _ _ _
  have hJ : ∀ j c (K : Kernel I J), norm (actOut j c K) = norm K := fun j c K =>
    sum_shift_mul _ _ _ _
  let q : (I ⊕ M) ⊕ (M ⊕ J) → ℂ := fun y => norm (Sum.elim
    (fun s => glue (leave s K₁) (twist p K₂)) (fun s => glue K₁ (twist p (leave s K₂))) y)
  -- the multiplications at a sewn string, on the first and on the second surface
  have hl : ∀ k c, norm (glue (actOut k c K₁) (twist p K₂)) =
      norm (glue K₁ (twist (p + (Pi.single k 1, mark k c)) K₂)) := fun k c => by
    rw [glue_actOut, actIn_twist, glue_smul, norm_sgn_smul]
  have hr : ∀ k c, norm (glue K₁ (twist p (actIn k c K₂))) =
      norm (glue K₁ (twist (p + (Pi.single k 1, mark k c)) K₂)) := fun k c => by
    rw [twist_actIn, glue_smul, norm_sgn_smul]
  have hout : ∀ y ∈ Set.range outer, q y = norm (glue K₁ (twist p K₂)) := by
    rintro _ ⟨i | j, rfl⟩
    · have h3 : q (outer (.inl i)) = norm (glue (actIn i true K₁) (twist p K₂)) := rfl
      rw [h3, ← actIn_glue, hI]
    · have h3 : q (outer (.inr j)) = norm (glue K₁ (twist p (actOut j false K₂))) := rfl
      rw [h3, twist_actOut, ← actOut_glue, hJ]
  have hstep : ∀ y, q y = q (follow π₁ π₂ y) := by
    rintro (s | s)
    · have h3 : q (.inl s) = norm (glue (enter (π₁ s) K₁) (twist p K₂)) :=
        congrArg (fun K => norm (glue K (twist p K₂))) (h₁ s)
      have h4 : follow π₁ π₂ (.inl s) = exchange I J M (.inl (π₁ s)) := rfl
      rw [h3, h4]
      rcases π₁ s with i | k
      · have h5 : (enter (.inl i) K₁ : Kernel I M) = actIn i false K₁ := rfl
        rw [h5, ← actIn_glue, hI]
        exact (hout _ ⟨.inl i, rfl⟩).symm
      · have h5 : (enter (.inr k) K₁ : Kernel I M) = actOut k true K₁ := rfl
        have h6 : q (exchange I J M (.inl (.inr k))) =
          norm (glue K₁ (twist p (actIn k true K₂))) := rfl
        rw [h5, h6, hl, hr]
    · have h3 : q (.inr s) = norm (glue K₁ (twist p (enter (π₂ s) K₂))) :=
        congrArg (fun K => norm (glue K₁ (twist p K))) (h₂ s)
      have h4 : follow π₁ π₂ (.inr s) = exchange I J M (.inr (π₂ s)) := rfl
      rw [h3, h4]
      rcases π₂ s with k | j
      · have h5 : (enter (.inl k) K₂ : Kernel M J) = actIn k false K₂ := rfl
        have h6 : q (exchange I J M (.inr (.inl k))) =
          norm (glue (actOut k false K₁) (twist p K₂)) := rfl
        rw [h5, h6, hl, hr]
      · have h5 : (enter (.inr j) K₂ : Kernel M J) = actOut j true K₂ := rfl
        rw [h5, twist_actOut, ← actOut_glue, hJ]
        exact (hout _ ⟨.inr j, rfl⟩).symm
  have hq : ∀ (n : ℕ) y, (follow π₁ π₂ ^ n) y ∈ Set.range outer →
      q y = norm (glue K₁ (twist p K₂)) := by
    intro n
    induction n with
    | zero => exact hout
    | succ n ih =>
      intro y hy
      rw [pow_succ, Equiv.Perm.mul_apply] at hy
      rw [hstep, ih _ hy]
  cases c
  · obtain ⟨n, hn⟩ := hT (.inl (.inr k))
    have h6 : q (.inl (.inr k)) = norm (glue (actOut k false K₁) (twist p K₂)) := rfl
    rw [← hl, ← h6, hq n _ hn]
  · obtain ⟨n, hn⟩ := hT (.inr (.inl k))
    have h6 : q (.inr (.inl k)) = norm (glue K₁ (twist p (actIn k true K₂))) := rfl
    rw [← hr, ← h6, hq n _ hn]

/-- A function of pairs of tuples of bits which is not changed by these shifts is constant. -/
theorem eq_of_forall_mark {N : (M → ZMod 2) × (M → ZMod 2) → ℂ}
    (h : ∀ k c p, N (p + (Pi.single k 1, mark k c)) = N p) (p : (M → ZMod 2) × (M → ZMod 2)) :
    N p = N 0 := by
  let H : AddSubgroup ((M → ZMod 2) × (M → ZMod 2)) :=
    { carrier := {g | ∀ p, N (p + g) = N p}
      add_mem' := fun {a b} ha hb p => by rw [← add_assoc, hb, ha]
      zero_mem' := fun p => by rw [add_zero]
      neg_mem' := fun {a} ha p => by rw [← ha (p + -a), neg_add_cancel_right] }
  have hk : ∀ k c, (Pi.single k 1, mark k c) ∈ H := fun k c p => h k c p
  have h2 : ∀ k, ((0, Pi.single k 1) : (M → ZMod 2) × (M → ZMod 2)) ∈ H := fun k => by
    have e : (Pi.single k 1, mark k true) + (Pi.single k 1, mark k false) =
        ((0, Pi.single k 1) : (M → ZMod 2) × (M → ZMod 2)) := by
      refine Prod.ext (funext fun l => add_self _) (funext fun l => ?_)
      have h3 : mark k true l + mark k false l = if k = l then 1 else 0 := by
        simp only [mark, if_true, Bool.false_eq_true, if_false, add_zero]
        rw [← add_assoc, add_self, zero_add]
      exact h3.trans ((if_congr eq_comm rfl rfl).trans (Pi.single_apply _ _ _).symm)
    exact e ▸ H.add_mem (hk k true) (hk k false)
  have h2' : ∀ v : M → ZMod 2, ((0, v) : (M → ZMod 2) × (M → ZMod 2)) ∈ H := fun v => by
    have e : ∑ k, ((0, Pi.single k (v k)) : (M → ZMod 2) × (M → ZMod 2)) = (0, v) := by
      refine Prod.ext ?_ ?_
      · rw [Prod.fst_sum, sum_const_zero]
      · rw [Prod.snd_sum]
        exact univ_sum_single v
    refine e ▸ H.sum_mem fun k _ => ?_
    rcases eq_zero_or_one (v k) with hv | hv
    · rw [hv, Pi.single_zero]
      exact H.zero_mem
    · rw [hv]
      exact h2 k
  have h1 : ∀ u : M → ZMod 2, ((u, 0) : (M → ZMod 2) × (M → ZMod 2)) ∈ H := fun u => by
    have e : ∑ k, ((Pi.single k (u k), 0) : (M → ZMod 2) × (M → ZMod 2)) = (u, 0) := by
      refine Prod.ext ?_ ?_
      · rw [Prod.fst_sum]
        exact univ_sum_single u
      · rw [Prod.snd_sum, sum_const_zero]
    refine e ▸ H.sum_mem fun k _ => ?_
    rcases eq_zero_or_one (u k) with hu | hu
    · rw [hu, Pi.single_zero]
      exact H.zero_mem
    · have e2 : (Pi.single k 1, mark k true) + (0, mark k true) =
          ((Pi.single k 1, 0) : (M → ZMod 2) × (M → ZMod 2)) :=
        Prod.ext (add_zero _) (funext fun l => add_self _)
      rw [hu]
      exact e2 ▸ H.add_mem (hk k true) (h2' _)
  have h3 : p ∈ H := by
    have e : ((p.1, 0) : (M → ZMod 2) × (M → ZMod 2)) + (0, p.2) = p :=
      Prod.ext (add_zero _) (zero_add _)
    exact e ▸ H.add_mem (h1 _) (h2' _)
  have h4 := h3 0
  rwa [zero_add] at h4

/-- **The norm of the composite.** If the boundary of the sewn surface always comes to a string of
this surface, the norm of the composite is the product of the two norms, divided by the number of
states of the sewn strings. -/
theorem norm_glue (h₁ : ∀ s, leave s K₁ = enter (π₁ s) K₁)
    (h₂ : ∀ s, leave s K₂ = enter (π₂ s) K₂)
    (hT : ∀ y, ∃ n : ℕ, (follow π₁ π₂ ^ n) y ∈ Set.range outer) :
    2 ^ Fintype.card M * norm (glue K₁ K₂) = norm K₁ * norm K₂ := by
  have h3 := eq_of_forall_mark (N := fun p => norm (glue K₁ (twist p K₂)))
    fun k c p => norm_glue_twist h₁ h₂ hT k c p
  have h4 : twist 0 K₂ = K₂ := by
    funext ⟨y, z⟩
    rw [twist_apply]
    simp [bitPair]
  have h5 := sum_norm_glue_twist K₁ K₂
  rw [sum_congr rfl fun p _ => h3 p, sum_const, h4, card_univ, nsmul_eq_mul, Fintype.card_prod,
    Fintype.card_fun, ZMod.card] at h5
  push_cast at h5
  exact mul_left_cancel₀ (pow_ne_zero (Fintype.card M) (two_ne_zero (α := ℂ)))
    ((mul_assoc _ _ _).symm.trans h5)

end ComplementaryLemmas.Clifford
