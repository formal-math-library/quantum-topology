import Canon.FoamCategories.Webster.Proofs.RedKLR.ShuffleMove
import Mathlib.Data.Bool.Count

/-!
# A block of strands passes a block

The word that exchanges two blocks of strands takes a diagram of the two blocks below it to the
same diagram above it, up to combinations of the words of shuffles with fewer crossings. In each
of these a strand of the block that stood on the left ends in the left part above, before the
strands that stood on the right. So these terms vanish once the diagrams of the left part above
through such sequences are killed.

## Main definitions

* `FloerLinks.Webster.RedKLR.blockFlip`: the shuffle that exchanges two blocks.
* `FloerLinks.Webster.RedKLR.flipWord`: its word.

## Main results

* `FloerLinks.Webster.RedKLR.flipWord_mul_flipJuxtapose_sub_mem`: the exchange.
-/

noncomputable section

namespace FloerLinks.Webster.RedKLR

universe u v

open Canon.KLR
open scoped TensorProduct

variable {I : Type u} {D : Canon.CartanDatum I} {k : Type v} [Field k]
  {P : Canon.KLRParameters D k} {ν ν' : I →₀ ℕ}

/-! ### Targets of the strands of a shuffle -/

/-- The place above a shuffle of the strand at a place below. -/
def shuffleTarget (f : List Bool) (a : ℕ) : ℕ :=
  if f[a]? = some true then (f.take a).count true else f.count true + (f.take a).count false

/-- A list at a descent. -/
theorem exists_eq_of_isDescent {f : List Bool} {b : ℕ} (hd : IsDescent f b) :
    f = f.take b ++ false :: true :: f.drop (b + 2) ∧ b + 1 < f.length := by
  obtain ⟨h₁, h₂⟩ := hd
  obtain ⟨hb, hb'⟩ := List.getElem?_eq_some_iff.1 h₁
  obtain ⟨hc, hc'⟩ := List.getElem?_eq_some_iff.1 h₂
  refine ⟨?_, hc⟩
  conv_lhs => rw [← List.take_append_drop b f, List.drop_eq_getElem_cons hb,
    List.drop_eq_getElem_cons hc, hb', hc']

/-- A descent does not change the targets. -/
theorem shuffleTarget_swapAt {f : List Bool} {b : ℕ} (hd : IsDescent f b) (a : ℕ) :
    shuffleTarget (swapAt f b) (Equiv.swap b (b + 1) a) = shuffleTarget f a := by
  obtain ⟨hf, hb⟩ := exists_eq_of_isDescent hd
  obtain ⟨g₁, g₂⟩ := getElem?_swapAt (l := f) hb
  obtain ⟨h₁, h₂⟩ := hd
  have hperm := (swapAt_perm f b).count_eq true
  rcases lt_trichotomy a b with ha | rfl | ha
  · have htake : (swapAt f b).take a = f.take a := List.ext_getElem? fun q => by
      simp only [List.getElem?_take]
      split_ifs with hq
      · rw [swapAt_getElem? _ (by omega) (by omega)]
      · rfl
    rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega), shuffleTarget, shuffleTarget,
      swapAt_getElem? _ (by omega) (by omega), hperm, htake]
  · rw [Equiv.swap_apply_left, shuffleTarget, shuffleTarget, g₂, h₁, hperm,
      List.take_add_one, g₁, h₂]
    have htake : (swapAt f a).take a = f.take a := List.ext_getElem? fun q => by
      simp only [List.getElem?_take]
      split_ifs with hq
      · rw [swapAt_getElem? _ (by omega) (by omega)]
      · rfl
    simp [htake, List.count_append]
  rcases eq_or_ne a (b + 1) with rfl | ha'
  · have htake : (swapAt f b).take b = f.take b := List.ext_getElem? fun q => by
      simp only [List.getElem?_take]
      split_ifs with hq
      · rw [swapAt_getElem? _ (by omega) (by omega)]
      · rfl
    rw [Equiv.swap_apply_right, shuffleTarget, shuffleTarget, g₁, h₂, htake, List.take_add_one, h₁]
    simp [List.count_append]
  · have htake : ((swapAt f b).take a).Perm (f.take a) := by
      have hd' : (swapAt f b).drop a = f.drop a := List.ext_getElem? fun q => by
        simp only [List.getElem?_drop]
        rw [swapAt_getElem? _ (by omega) (by omega)]
      have h := swapAt_perm f b
      rw [← List.take_append_drop a (swapAt f b), hd'] at h
      rw [← List.perm_append_right_iff (f.drop a)]
      exact h.trans (List.Perm.of_eq (List.take_append_drop a f).symm)
    rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega), shuffleTarget, shuffleTarget,
      swapAt_getElem? _ (by omega) (by omega), hperm, htake.count_eq, htake.count_eq]

/-- In a sorted shuffle every strand stays. -/
theorem shuffleTarget_of_nil {f : List Bool} {o : ℕ} (h : shuffleLetters o f = []) {a : ℕ}
    (ha : a < f.length) : shuffleTarget f a = a := by
  have hT : (f.count true) ≤ f.length := List.count_le_length
  have key : ∀ q < f.length, f[q]? = some (decide (q < f.count true)) :=
    getElem?_of_shuffleLetters_eq_nil h
  have htake : ∀ q ≤ f.length, (f.take q).count true = min q (f.count true) := fun q => by
    induction q with
    | zero => simp
    | succ q ih =>
      intro hq
      rw [List.take_add_one, key q (by omega), List.count_append, ih (by omega)]
      by_cases h' : q < f.count true <;> simp [h'] <;> omega
  have hsum := List.count_false_add_count_true (f.take a)
  rw [List.length_take, htake a ha.le] at hsum
  rw [shuffleTarget, key a ha, htake a ha.le]
  by_cases h' : a < f.count true <;> simp [h'] <;> omega

/-- A dot passes the word of a shuffle to the place of its strand, up to shorter words. -/
theorem shuffleWord_mul_x_sub_mem : ∀ (f : List Bool), IsBlockShuffle ν ν' f →
    ∀ a < f.length, concatUnit P ν ν' * crossingWord P (ν + ν') (shuffleLetters 0 f) *
        x P (ν + ν') a - x P (ν + ν') (shuffleTarget f a) *
          (concatUnit P ν ν' * crossingWord P (ν + ν') (shuffleLetters 0 f)) ∈
      shuffleSpan P ν ν' (shuffleLetters 0 f).length := by
  intro f
  induction hn : (shuffleLetters 0 f).length using Nat.strong_induction_on generalizing f with
  | _ n ih =>
    intro hf a ha
    subst hn
    by_cases h0 : shuffleLetters 0 f = []
    · simp [h0, crossingWord, shuffleTarget_of_nil h0 ha, x_mul_concatUnit]
    obtain ⟨b, hb⟩ := exists_descent h0
    have hl := length_shuffleLetters_of_descent f b 0 hb
    have hb1 := (exists_eq_of_isDescent hb).2
    have hlen : (swapAt f b).length = f.length := (swapAt_perm f b).length_eq
    have hw := crossingWord_shuffleLetters_of_descent P (μ := ν + ν') f b 0 hb
    rw [Nat.zero_add] at hw
    have hB : TauBound P ν ν' (shuffleLetters 0 f).length :=
      fun g hg _ c => (shuffle_mul_mem _ g hg rfl).2.1 c
    have hσ : Equiv.swap b (b + 1) a < f.length := by
      simp only [Equiv.swap_apply_def]; split_ifs <;> omega
    have hp : tau P (ν + ν') b * x P (ν + ν') a -
        x P (ν + ν') (Equiv.swap b (b + 1) a) * tau P (ν + ν') b ∈ dotAlgebra P (ν + ν') := by
      rcases eq_or_ne a b with rfl | h
      · rw [Equiv.swap_apply_left]; exact (tau_mul_x_sub_mem_dotAlgebra P a).1
      rcases eq_or_ne a (b + 1) with rfl | h'
      · rw [Equiv.swap_apply_right, ← neg_sub]
        exact neg_mem (tau_mul_x_sub_mem_dotAlgebra P b).2
      rw [Equiv.swap_apply_of_ne_of_ne h h', tau_mul_x P h h', sub_self]
      exact zero_mem _
    have h₁ := hB.mul_tau_mem (by omega)
      (ih _ (by omega) (swapAt f b) rfl (hf.swapAt b) _ (hlen.symm ▸ hσ)) b
    rw [shuffleTarget_swapAt hb] at h₁
    have h₂ := (shuffle_mul_mem _ (swapAt f b) (hf.swapAt b) rfl).1 _ hp
    convert add_mem (shuffleSpan_mono (m' := (shuffleLetters 0 f).length) (by omega) h₁)
        (shuffleSpan_mono (m' := (shuffleLetters 0 f).length) (by omega) h₂) using 1
    rw [hw]
    noncomm_ring

/-- A crossing of neighbours that go to one block passes the word of a shuffle to their places, up
to shorter words. -/
theorem shuffleWord_mul_tau_sub_mem : ∀ (f : List Bool), IsBlockShuffle ν ν' f →
    ∀ a, a + 1 < f.length → f[a]? = f[a + 1]? →
      concatUnit P ν ν' * crossingWord P (ν + ν') (shuffleLetters 0 f) * tau P (ν + ν') a -
          tau P (ν + ν') (shuffleTarget f a) *
            (concatUnit P ν ν' * crossingWord P (ν + ν') (shuffleLetters 0 f)) ∈
        shuffleSpan P ν ν' (shuffleLetters 0 f).length := by
  intro f
  induction hn : (shuffleLetters 0 f).length using Nat.strong_induction_on generalizing f with
  | _ n ih =>
    intro hf a ha he
    subst hn
    by_cases h0 : shuffleLetters 0 f = []
    · have h1 := getElem?_of_shuffleLetters_eq_nil h0 a (by omega)
      rw [he, getElem?_of_shuffleLetters_eq_nil h0 (a + 1) ha, hf.2, Option.some.injEq] at h1
      simp [h0, crossingWord, shuffleTarget_of_nil h0 (show a < f.length by omega),
        tau_mul_concatUnit P ν ν' (a := a) (fun e => by simp [← e] at h1)]
    obtain ⟨b, hb⟩ := exists_descent h0
    have hl := length_shuffleLetters_of_descent f b 0 hb
    have hb1 := (exists_eq_of_isDescent hb).2
    have hlen : (swapAt f b).length = f.length := (swapAt_perm f b).length_eq
    have hw := crossingWord_shuffleLetters_of_descent P (μ := ν + ν') f b 0 hb
    rw [Nat.zero_add] at hw
    have hB : TauBound P ν ν' (shuffleLetters 0 f).length :=
      fun g hg _ c => (shuffle_mul_mem _ g hg rfl).2.1 c
    have hba : b ≠ a := fun e => by rw [← e, hb.1, hb.2] at he; simp at he
    obtain ⟨g1, g2⟩ := getElem?_swapAt (l := f) hb1
    rcases eq_or_ne b (a + 1) with rfl | hb'
    · have g0 := swapAt_getElem? f (a := a + 1) (b := a) (by omega) (by omega)
      have hd : IsDescent (swapAt f (a + 1)) a :=
        ⟨by rw [g0, he, hb.1], by rw [g1, hb.2]⟩
      obtain ⟨k1, k2⟩ := getElem?_swapAt (l := swapAt f (a + 1)) (a := a) (by omega)
      have k3 := swapAt_getElem? (swapAt f (a + 1)) (a := a) (b := a + 1 + 1) (by omega) (by omega)
      have hl' := length_shuffleLetters_of_descent _ a 0 hd
      have hw' := crossingWord_shuffleLetters_of_descent P (μ := ν + ν') _ a 0 hd
      rw [Nat.zero_add] at hw'
      have hf'' := (hf.swapAt (a + 1)).swapAt a
      have h₁ := hB.mul_tau_mem (by omega) (hB.mul_tau_mem (by omega)
        (ih _ (by omega) _ rfl hf'' (a + 1) (by rw [(swapAt_perm _ a).length_eq, hlen]; omega)
          (by rw [k2, k3, g0, g2, he])) a) (a + 1)
      have htarget : shuffleTarget (swapAt (swapAt f (a + 1)) a) (a + 1) = shuffleTarget f a := by
        rw [← shuffleTarget_swapAt hb a, ← shuffleTarget_swapAt hd,
          Equiv.swap_apply_of_ne_of_ne (show a ≠ a + 1 by omega) (show a ≠ a + 1 + 1 by omega),
          Equiv.swap_apply_left]
      rw [htarget] at h₁
      have h₂ := (shuffle_mul_mem _ _ hf'' rfl).1 _ (tau_braid_mem_dotAlgebra P a)
      convert add_mem (shuffleSpan_mono (m' := (shuffleLetters 0 f).length) (by omega) h₁)
        (shuffleSpan_mono (m' := (shuffleLetters 0 f).length) (by omega) h₂) using 1
      rw [hw, hw']
      noncomm_ring
    rcases eq_or_ne (b + 1) a with rfl | hb''
    · have g0 := swapAt_getElem? f (a := b) (b := b + 1 + 1) (by omega) (by omega)
      have hd : IsDescent (swapAt f b) (b + 1) :=
        ⟨by rw [g2, hb.1], by rw [g0, ← he, hb.2]⟩
      obtain ⟨k1, k2⟩ := getElem?_swapAt (l := swapAt f b) (a := b + 1) (by omega)
      have k3 := swapAt_getElem? (swapAt f b) (a := b + 1) (b := b) (by omega) (by omega)
      have hl' := length_shuffleLetters_of_descent _ (b + 1) 0 hd
      have hw' := crossingWord_shuffleLetters_of_descent P (μ := ν + ν') _ (b + 1) 0 hd
      rw [Nat.zero_add] at hw'
      have hf'' := (hf.swapAt b).swapAt (b + 1)
      have h₁ := hB.mul_tau_mem (by omega) (hB.mul_tau_mem (by omega)
        (ih _ (by omega) _ rfl hf'' b (by rw [(swapAt_perm _ _).length_eq, hlen]; omega)
          (by rw [k3, k1, g1, g0, ← he, hb.2])) (b + 1)) b
      have htarget : shuffleTarget (swapAt (swapAt f b) (b + 1)) b = shuffleTarget f (b + 1) := by
        rw [← shuffleTarget_swapAt hb (b + 1), ← shuffleTarget_swapAt hd, Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne (show b ≠ b + 1 by omega) (show b ≠ b + 1 + 1 by omega)]
      rw [htarget] at h₁
      have h₂ := (shuffle_mul_mem _ _ hf'' rfl).1 _ (neg_mem (tau_braid_mem_dotAlgebra P b))
      convert add_mem (shuffleSpan_mono (m' := (shuffleLetters 0 f).length) (by omega) h₁)
        (shuffleSpan_mono (m' := (shuffleLetters 0 f).length) (by omega) h₂) using 1
      rw [hw, hw']
      noncomm_ring
    · have h₁ := hB.mul_tau_mem (by omega) (ih _ (by omega) _ rfl (hf.swapAt b) a (by omega) (by
        rw [swapAt_getElem? f (by omega) (by omega), swapAt_getElem? f (by omega) (by omega),
          he])) b
      have htarget : shuffleTarget (swapAt f b) a = shuffleTarget f a := by
        rw [← shuffleTarget_swapAt hb a,
          Equiv.swap_apply_of_ne_of_ne (show a ≠ b by omega) (show a ≠ b + 1 by omega)]
      rw [htarget] at h₁
      convert shuffleSpan_mono (m' := (shuffleLetters 0 f).length) (by omega) h₁ using 1
      rw [hw]
      rcases lt_or_gt_of_ne hba with h' | h'
      · simp only [sub_mul, mul_assoc, tau_mul_tau P (show b + 1 < a by omega)]
      · simp only [sub_mul, mul_assoc, tau_mul_tau P (show a + 1 < b by omega)]

/-! ### The exchange of two blocks -/

variable (ν ν') in
/-- The shuffle that exchanges two blocks: the first strands go to the right. -/
def blockFlip : List Bool :=
  List.replicate (size ν') false ++ List.replicate (size ν) true

variable (P ν ν') in
/-- The word that exchanges two blocks. -/
def flipWord : KLRAlgebra P (ν + ν') := crossingWord P (ν + ν') (shuffleLetters 0 (blockFlip ν ν'))

variable (P ν ν') in
/-- The diagrams of two blocks in the order below the exchange. -/
def flipJuxtapose : KLRAlgebra P ν' ⊗[k] KLRAlgebra P ν →ₗ[k] KLRAlgebra P (ν + ν') :=
  (weightCast P (add_comm ν' ν)).toLinearMap ∘ₗ
    (juxtapose P ν' ν : KLRAlgebra P ν' ⊗[k] KLRAlgebra P ν →ₗ[k] KLRAlgebra P (ν' + ν))

/-- The exchange is a shuffle of the blocks. -/
theorem isBlockShuffle_blockFlip : IsBlockShuffle ν ν' (blockFlip ν ν') :=
  ⟨by simp [blockFlip, size_add, add_comm], by simp [blockFlip, List.count_replicate]⟩

/-- A shuffle has no more crossings than the exchange, and only the exchange has as many. -/
theorem length_shuffleLetters_le : ∀ (f : List Bool) (o : ℕ),
    (shuffleLetters o f).length ≤ f.count false * f.count true ∧
      ((shuffleLetters o f).length = f.count false * f.count true →
        f = List.replicate (f.count false) false ++ List.replicate (f.count true) true)
  | [], _ => by simp [shuffleLetters]
  | false :: f, o => by
    obtain ⟨h₁, h₂⟩ := length_shuffleLetters_le f (o + 1)
    simp only [shuffleLetters, List.length_append, length_passLetters, List.count_cons_self,
      List.count_cons_of_ne (show false ≠ true by simp), add_mul, one_mul]
    refine ⟨by omega, fun h => ?_⟩
    conv_lhs => rw [h₂ (by omega)]
    rfl
  | true :: f, o => by
    obtain ⟨h₁, h₂⟩ := length_shuffleLetters_le f (o + 1)
    simp only [shuffleLetters, List.count_cons_self,
      List.count_cons_of_ne (show true ≠ false by simp), mul_add, mul_one]
    refine ⟨by omega, fun h => ?_⟩
    have h0 : f.count false = 0 := by omega
    have hsum := List.count_false_add_count_true f
    rw [h0, Nat.zero_add] at hsum
    have hf : f = List.replicate f.length true := List.eq_replicate_iff.2
      ⟨rfl, fun x hx => by
        cases x
        · exact absurd hx (List.count_eq_zero.1 h0)
        · rfl⟩
    rw [h0, List.replicate_zero, List.nil_append, List.replicate_succ, hsum, ← hf]

/-- The length of the exchange. -/
theorem length_shuffleLetters_blockFlip :
    (shuffleLetters 0 (blockFlip ν ν')).length = size ν' * size ν := by
  have : ∀ (a b o : ℕ), (shuffleLetters o
      (List.replicate a false ++ List.replicate b true)).length = a * b := by
    intro a b
    induction a with
    | zero =>
      intro o
      induction b generalizing o with
      | zero => simp [shuffleLetters]
      | succ b ih => simpa [List.replicate_succ, shuffleLetters] using ih (o + 1)
    | succ a ih =>
      intro o
      simp [List.replicate_succ, shuffleLetters, length_passLetters, ih (o + 1),
        List.count_replicate, add_mul, add_comm]
  exact this _ _ _

/-- Other shuffles of the blocks are shorter than the exchange. -/
theorem length_lt_of_ne_blockFlip {f : List Bool} (hf : IsBlockShuffle ν ν' f)
    (hne : f ≠ blockFlip ν ν') :
    (shuffleLetters 0 f).length < (shuffleLetters 0 (blockFlip ν ν')).length := by
  have hsum := List.count_false_add_count_true f
  rw [hf.1, hf.2, size_add] at hsum
  obtain ⟨h₁, h₂⟩ := length_shuffleLetters_le f 0
  rw [hf.2, show f.count false = size ν' by omega] at h₁ h₂
  rw [length_shuffleLetters_blockFlip]
  exact lt_of_le_of_ne h₁ fun h => hne (h₂ h)

/-- A crossing inside one of the blocks below keeps the words shorter than the exchange. -/
theorem mul_tau_mem_shuffleSpan_blockFlip {a : ℕ} (ha : a + 1 ≠ size ν')
    {y : KLRAlgebra P (ν + ν')}
    (hy : y ∈ shuffleSpan P ν ν' (shuffleLetters 0 (blockFlip ν ν')).length) :
    y * tau P (ν + ν') a ∈ shuffleSpan P ν ν' (shuffleLetters 0 (blockFlip ν ν')).length := by
  induction hy using Submodule.span_induction with
  | zero => simp
  | add p q _ _ hp hq => rw [add_mul]; exact add_mem hp hq
  | smul c p _ hp => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hp
  | mem y hy =>
    obtain ⟨c, f, hf, hl, rfl⟩ := hy
    rw [← juxtapose_mul_concatUnit c, mul_assoc, mul_assoc, ← mul_assoc (concatUnit P ν ν')]
    refine juxtapose_mul_mem_shuffleSpan c ?_
    rcases le_or_gt f.length (a + 1) with h | h
    · rw [tau_out P (hf.1.symm.trans_le h), mul_zero]
      exact zero_mem _
    obtain ⟨u, hu⟩ : ∃ u, f[a]? = some u := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨w, hw⟩ : ∃ w, f[a + 1]? = some w := ⟨_, List.getElem?_eq_getElem h⟩
    rcases eq_or_ne u w with rfl | huw
    · exact ((shuffle_mul_mem _ f hf rfl).2.2 a h (hu.trans hw.symm)).mem hf hl
    cases u with
    | false =>
      obtain rfl : w = true := by simpa using huw.symm
      have hd : IsDescent f a := ⟨hu, hw⟩
      have hlen := length_shuffleLetters_of_descent f a 0 hd
      rw [crossingWord_shuffleLetters_of_descent P f a 0 hd, Nat.zero_add, ← mul_assoc, mul_assoc]
      exact shuffleSpan_mono (by omega)
        ((shuffle_mul_mem _ _ (hf.swapAt a) rfl).1 _ (tau_mul_self_mem_dotAlgebra P a))
    | true =>
      obtain rfl : w = false := by simpa using huw.symm
      obtain ⟨g₁, g₂⟩ := getElem?_swapAt h
      have hd : IsDescent (swapAt f a) a := ⟨g₁.trans hw, g₂.trans hu⟩
      have hlen := length_shuffleLetters_of_descent _ a 0 hd
      have e := crossingWord_shuffleLetters_of_descent P (μ := ν + ν') _ a 0 hd
      rw [swapAt_swapAt] at hlen e
      rw [Nat.zero_add] at e
      rw [mul_assoc, ← e]
      refine crossingWord_mem_shuffleSpan (hf.swapAt a) (length_lt_of_ne_blockFlip (hf.swapAt a) ?_)
      intro heq
      obtain ⟨d₁, d₂⟩ := hd
      rw [heq, blockFlip] at d₁ d₂
      simp [List.getElem?_append, List.getElem?_replicate] at d₁ d₂
      split_ifs at d₁ d₂ <;> first | omega | simp_all

/-- Dots and idempotents keep the words shorter. -/
theorem mul_dotAlgebra_mem_shuffleSpan {m : ℕ} {p y : KLRAlgebra P (ν + ν')}
    (hp : p ∈ dotAlgebra P (ν + ν')) (hy : y ∈ shuffleSpan P ν ν' m) :
    y * p ∈ shuffleSpan P ν ν' m := by
  induction hy using Submodule.span_induction with
  | zero => simp
  | add p q _ _ hp hq => rw [add_mul]; exact add_mem hp hq
  | smul c p _ hp => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hp
  | mem y hy =>
    obtain ⟨c, f, hf, hl, rfl⟩ := hy
    rw [← juxtapose_mul_concatUnit c, mul_assoc, mul_assoc, ← mul_assoc (concatUnit P ν ν')]
    exact juxtapose_mul_mem_shuffleSpan c
      (shuffleSpan_mono (by omega) ((shuffle_mul_mem _ f hf rfl).1 p hp))

/-- The unit of the two blocks below is a sum of idempotents. -/
theorem flipJuxtapose_one_mem :
    flipJuxtapose P ν ν' (1 ⊗ₜ 1) ∈ dotAlgebra P (ν + ν') := by
  rw [flipJuxtapose, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply]
  show weightCast P _ (juxtapose P ν' ν (1 ⊗ₜ 1)) ∈ _
  rw [juxtapose_one, concatUnit, map_sum]
  refine sum_mem fun t _ => ?_
  rw [map_sum]
  exact sum_mem fun u _ => by rw [weightCast_e]; exact e_mem_dotAlgebra P _

/-- The diagrams of the two blocks below multiply as tensors. -/
theorem flipJuxtapose_mul (d d' : KLRAlgebra P ν' ⊗[k] KLRAlgebra P ν) :
    flipJuxtapose P ν ν' (d * d') = flipJuxtapose P ν ν' d * flipJuxtapose P ν ν' d' := by
  simp [flipJuxtapose]

/-- A crossing of the left block below. -/
theorem flipJuxtapose_tau_one {a : ℕ} (ha : a + 1 < size ν') :
    flipJuxtapose P ν ν' (tau P ν' a ⊗ₜ 1) =
      tau P (ν + ν') a * flipJuxtapose P ν ν' (1 ⊗ₜ 1) := by
  simp [flipJuxtapose, juxtapose_tau_one P ha, juxtapose_one, map_mul, weightCast_tau]

/-- A crossing of the right block below. -/
theorem flipJuxtapose_one_tau (a : ℕ) :
    flipJuxtapose P ν ν' (1 ⊗ₜ tau P ν a) =
      tau P (ν + ν') (size ν' + a) * flipJuxtapose P ν ν' (1 ⊗ₜ 1) := by
  simp [flipJuxtapose, juxtapose_one_tau, juxtapose_one, map_mul, weightCast_tau]

/-- A dot of the left block below. -/
theorem flipJuxtapose_x_one {a : ℕ} (ha : a < size ν') :
    flipJuxtapose P ν ν' (x P ν' a ⊗ₜ 1) =
      x P (ν + ν') a * flipJuxtapose P ν ν' (1 ⊗ₜ 1) := by
  simp [flipJuxtapose, juxtapose_x_one P ha, juxtapose_one, map_mul, weightCast_x]

/-- A dot of the right block below. -/
theorem flipJuxtapose_one_x (a : ℕ) :
    flipJuxtapose P ν ν' (1 ⊗ₜ x P ν a) =
      x P (ν + ν') (size ν' + a) * flipJuxtapose P ν ν' (1 ⊗ₜ 1) := by
  simp [flipJuxtapose, juxtapose_one_x, juxtapose_one, map_mul, weightCast_x]

variable (P ν ν') in
/-- A diagram of the blocks below keeps the shorter words and passes the exchange up to them. -/
def Passes (d : KLRAlgebra P ν' ⊗[k] KLRAlgebra P ν) : Prop :=
  (∀ y ∈ shuffleSpan P ν ν' (shuffleLetters 0 (blockFlip ν ν')).length,
    y * flipJuxtapose P ν ν' d ∈
      shuffleSpan P ν ν' (shuffleLetters 0 (blockFlip ν ν')).length) ∧
  concatUnit P ν ν' * flipWord P ν ν' * flipJuxtapose P ν ν' d -
      juxtapose P ν ν' (TensorProduct.comm k _ _ d) * flipWord P ν ν' *
        flipJuxtapose P ν ν' (1 ⊗ₜ 1) ∈
    shuffleSpan P ν ν' (shuffleLetters 0 (blockFlip ν ν')).length

/-- Passing is additive. -/
theorem Passes.add {d d' : KLRAlgebra P ν' ⊗[k] KLRAlgebra P ν} (h : Passes P ν ν' d)
    (h' : Passes P ν ν' d') : Passes P ν ν' (d + d') := by
  refine ⟨fun y hy => by rw [map_add, mul_add]; exact add_mem (h.1 y hy) (h'.1 y hy), ?_⟩
  convert add_mem h.2 h'.2 using 1
  simp only [map_add, mul_add, add_mul]
  abel

/-- Passing is multiplicative. -/
theorem Passes.mul {d d' : KLRAlgebra P ν' ⊗[k] KLRAlgebra P ν} (h : Passes P ν ν' d)
    (h' : Passes P ν ν' d') : Passes P ν ν' (d * d') := by
  refine ⟨fun y hy => by rw [flipJuxtapose_mul, ← mul_assoc]; exact h'.1 _ (h.1 y hy), ?_⟩
  have hcomm : TensorProduct.comm k _ _ (d * d') =
      TensorProduct.comm k _ _ d * TensorProduct.comm k _ _ d' :=
    map_mul (Algebra.TensorProduct.comm k (KLRAlgebra P ν') (KLRAlgebra P ν)) d d'
  have h1 : flipJuxtapose P ν ν' (1 ⊗ₜ 1) * flipJuxtapose P ν ν' d' =
      flipJuxtapose P ν ν' d' := by
    rw [← flipJuxtapose_mul, ← Algebra.TensorProduct.one_def, one_mul]
  have hU : juxtapose P ν ν' (TensorProduct.comm k _ _ d) * concatUnit P ν ν' =
      juxtapose P ν ν' (TensorProduct.comm k _ _ d) := juxtapose_mul_concatUnit _
  convert add_mem (h'.1 _ h.2) (juxtapose_mul_mem_shuffleSpan (TensorProduct.comm k _ _ d) h'.2)
    using 1
  rw [flipJuxtapose_mul, hcomm, map_mul, mul_sub, sub_mul]
  conv_rhs => simp only [mul_assoc]; rw [h1]
  simp only [← mul_assoc, hU]
  abel

/-- Passing is linear. -/
theorem Passes.smul {d : KLRAlgebra P ν' ⊗[k] KLRAlgebra P ν} (c : k) (h : Passes P ν ν' d) :
    Passes P ν ν' (c • d) := by
  refine ⟨fun y hy => by rw [map_smul, mul_smul_comm]; exact Submodule.smul_mem _ c (h.1 y hy),
    ?_⟩
  convert Submodule.smul_mem _ c h.2 using 1
  simp only [map_smul, mul_smul_comm, smul_mul_assoc, smul_sub]

/-- The idempotents pass exactly. -/
theorem passes_e (t' : Canon.KLR.Seq ν') (t : Canon.KLR.Seq ν) :
    Passes P ν ν' (e P t' ⊗ₜ e P t) := by
  let s : Canon.KLR.Seq (ν + ν') := ⟨t'.1 ++ t.1, by
    rw [← Multiset.coe_add, t'.2, t.2, map_add, add_comm]⟩
  have hJ : flipJuxtapose P ν ν' (e P t' ⊗ₜ e P t) = e P s := by
    show weightCast P _ (juxtapose P ν' ν (e P t' ⊗ₜ e P t)) = e P s
    rw [juxtapose_e, weightCast_e]
    rfl
  refine ⟨fun y hy => by
    rw [hJ]; exact mul_dotAlgebra_mem_shuffleSpan (e_mem_dotAlgebra P s) hy, ?_⟩
  convert zero_mem (shuffleSpan P ν ν' (shuffleLetters 0 (blockFlip ν ν')).length) using 1
  have hlen : (blockFlip ν ν').length = s.1.length :=
    isBlockShuffle_blockFlip.1.trans s.length_eq.symm
  obtain ⟨hw, -⟩ := crossingWord_shuffleLetters_mem_degreePiece P (blockFlip ν ν') s.1 [] s hlen rfl
  have hl : ∀ (n m : ℕ) (L₁ L₂ : List I), L₁.length = n → L₂.length = m →
      leftPart (List.replicate n false ++ List.replicate m true) (L₁ ++ L₂) = L₂ ∧
        rightPart (List.replicate n false ++ List.replicate m true) (L₁ ++ L₂) = L₁ := by
    intro n m L₁ L₂
    induction L₁ generalizing n with
    | nil =>
      rintro rfl
      induction L₂ generalizing m with
      | nil => rintro rfl; simp [leftPart, rightPart]
      | cons i L₂ ih =>
        rintro rfl
        simpa [List.replicate_succ, leftPart, rightPart] using ih L₂.length rfl
    | cons i L₁ ih =>
      rintro rfl h
      simpa [List.replicate_succ, leftPart, rightPart] using ih L₁.length rfl h
  obtain ⟨e₁, e₂⟩ := hl (size ν') (size ν) t'.1 t.1 t'.length_eq t.length_eq
  have hs : wordSeq (shuffleLetters 0 (blockFlip ν ν')) s = t.append t' := Seq.ext (by
    rw [List.nil_append, List.length_nil] at hw
    rw [hw, Seq.append_val]
    exact congrArg₂ _ e₁ e₂)
  have hJ1 : e P s * flipJuxtapose P ν ν' (1 ⊗ₜ 1) = e P s := by
    rw [← hJ, ← flipJuxtapose_mul, ← Algebra.TensorProduct.one_def, mul_one]
  rw [TensorProduct.comm_tmul, juxtapose_e, hJ, sub_eq_zero, mul_assoc (concatUnit P ν ν'),
    flipWord, crossingWord_mul_e, hs, ← mul_assoc, concatUnit_mul_e_append, ← hs,
    ← crossingWord_mul_e, mul_assoc, hJ1]

/-- The targets of the exchange. -/
theorem shuffleTarget_blockFlip {a : ℕ} (ha : a < size ν' + size ν) :
    shuffleTarget (blockFlip ν ν') a = if a < size ν' then size ν + a else a - size ν' := by
  simp only [shuffleTarget, blockFlip, List.getElem?_append, List.getElem?_replicate,
    List.length_replicate, List.take_append, List.take_replicate, List.count_append,
    List.count_replicate]
  by_cases h : a < size ν'
  · simp [h]
    omega
  · simp [h, show a - size ν' < size ν by omega]
    omega

/-- The length of the exchange of two blocks. -/
theorem length_blockFlip : (blockFlip ν ν').length = size ν' + size ν := by simp [blockFlip]

/-- The unit passes. -/
theorem passes_one : Passes P ν ν' (1 ⊗ₜ 1) := by
  rw [← sum_e (P := P) (ν := ν'), ← sum_e (P := P) (ν := ν), TensorProduct.sum_tmul]
  simp only [TensorProduct.tmul_sum]
  exact Finset.sum_induction _ _ (fun _ _ => Passes.add) ⟨fun y _ => by simp, by simp⟩
    fun t' _ => Finset.sum_induction _ _ (fun _ _ => Passes.add) ⟨fun y _ => by simp, by simp⟩
      fun t _ => passes_e t' t

/-- A dot of the left block passes. -/
theorem passes_x_one (a : ℕ) : Passes P ν ν' (x P ν' a ⊗ₜ 1) := by
  rcases le_or_gt (size ν') a with h | h
  · rw [x_out P h, TensorProduct.zero_tmul]
    exact ⟨fun y _ => by simp, by simp⟩
  have hx : x P (ν + ν') a ∈ dotAlgebra P (ν + ν') := x_mem_dotAlgebra P a
  refine ⟨fun y hy => ?_, ?_⟩
  · rw [flipJuxtapose_x_one h]
    exact mul_dotAlgebra_mem_shuffleSpan (mul_mem hx flipJuxtapose_one_mem) hy
  · have hs := mul_dotAlgebra_mem_shuffleSpan flipJuxtapose_one_mem
      (shuffleWord_mul_x_sub_mem (P := P) (blockFlip ν ν') isBlockShuffle_blockFlip a
        (by rw [length_blockFlip]; omega))
    rw [shuffleTarget_blockFlip (by omega), if_pos h] at hs
    convert hs using 1
    rw [TensorProduct.comm_tmul, flipJuxtapose_x_one h, juxtapose_one_x, flipWord]
    noncomm_ring

/-- A dot of the right block passes. -/
theorem passes_one_x (a : ℕ) : Passes P ν ν' (1 ⊗ₜ x P ν a) := by
  rcases le_or_gt (size ν) a with h | h
  · rw [x_out P h, TensorProduct.tmul_zero]
    exact ⟨fun y _ => by simp, by simp⟩
  have hx : x P (ν + ν') (size ν' + a) ∈ dotAlgebra P (ν + ν') := x_mem_dotAlgebra P _
  refine ⟨fun y hy => ?_, ?_⟩
  · rw [flipJuxtapose_one_x]
    exact mul_dotAlgebra_mem_shuffleSpan (mul_mem hx flipJuxtapose_one_mem) hy
  · have hs := mul_dotAlgebra_mem_shuffleSpan flipJuxtapose_one_mem
      (shuffleWord_mul_x_sub_mem (P := P) (blockFlip ν ν') isBlockShuffle_blockFlip (size ν' + a)
        (by rw [length_blockFlip]; omega))
    rw [shuffleTarget_blockFlip (by omega), if_neg (by omega), Nat.add_sub_cancel_left] at hs
    convert hs using 1
    rw [TensorProduct.comm_tmul, flipJuxtapose_one_x, juxtapose_x_one P h, flipWord]
    noncomm_ring

/-- A crossing of the left block passes. -/
theorem passes_tau_one (a : ℕ) : Passes P ν ν' (tau P ν' a ⊗ₜ 1) := by
  rcases le_or_gt (size ν') (a + 1) with h | h
  · rw [tau_out P h, TensorProduct.zero_tmul]
    exact ⟨fun y _ => by simp, by simp⟩
  refine ⟨fun y hy => ?_, ?_⟩
  · rw [flipJuxtapose_tau_one h, ← mul_assoc]
    exact mul_dotAlgebra_mem_shuffleSpan flipJuxtapose_one_mem
      (mul_tau_mem_shuffleSpan_blockFlip (by omega) hy)
  · have hs := mul_dotAlgebra_mem_shuffleSpan flipJuxtapose_one_mem
      (shuffleWord_mul_tau_sub_mem (P := P) (blockFlip ν ν') isBlockShuffle_blockFlip a
        (by rw [length_blockFlip]; omega)
        (by simp [blockFlip, List.getElem?_append, h,
          show a < size ν' by omega]))
    rw [shuffleTarget_blockFlip (by omega), if_pos (by omega)] at hs
    convert hs using 1
    rw [TensorProduct.comm_tmul, flipJuxtapose_tau_one h, juxtapose_one_tau, flipWord]
    noncomm_ring

/-- A crossing of the right block passes. -/
theorem passes_one_tau (a : ℕ) : Passes P ν ν' (1 ⊗ₜ tau P ν a) := by
  rcases le_or_gt (size ν) (a + 1) with h | h
  · rw [tau_out P h, TensorProduct.tmul_zero]
    exact ⟨fun y _ => by simp, by simp⟩
  refine ⟨fun y hy => ?_, ?_⟩
  · rw [flipJuxtapose_one_tau, ← mul_assoc]
    exact mul_dotAlgebra_mem_shuffleSpan flipJuxtapose_one_mem
      (mul_tau_mem_shuffleSpan_blockFlip (by omega) hy)
  · have hs := mul_dotAlgebra_mem_shuffleSpan flipJuxtapose_one_mem
      (shuffleWord_mul_tau_sub_mem (P := P) (blockFlip ν ν') isBlockShuffle_blockFlip (size ν' + a)
        (by rw [length_blockFlip]; omega)
        (by simp [blockFlip, List.getElem?_append,
          show ¬ size ν' + a + 1 < size ν' by omega,
          show size ν' + a + 1 - size ν' < size ν by omega, show a < size ν by omega]))
    rw [shuffleTarget_blockFlip (by omega), if_neg (by omega), Nat.add_sub_cancel_left] at hs
    convert hs using 1
    rw [TensorProduct.comm_tmul, flipJuxtapose_one_tau, juxtapose_tau_one P h, flipWord]
    noncomm_ring

/-- All diagrams of the two blocks pass. -/
theorem passes (d : KLRAlgebra P ν' ⊗[k] KLRAlgebra P ν) : Passes P ν ν' d := by
  have hl : ∀ r : KLRAlgebra P ν', Passes P ν ν' (r ⊗ₜ 1) := fun r => by
    induction r using Canon.KLR.induction with
    | algebraMap c =>
      rw [Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul']
      exact passes_one.smul c
    | e t' =>
      rw [← sum_e (P := P) (ν := ν), TensorProduct.tmul_sum]
      exact Finset.sum_induction _ _ (fun _ _ => Passes.add) ⟨fun y _ => by simp, by simp⟩
        fun t _ => passes_e t' t
    | x a => exact passes_x_one a
    | tau a => exact passes_tau_one a
    | add p q hp hq => rw [TensorProduct.add_tmul]; exact hp.add hq
    | mul p q hp hq => simpa using hp.mul hq
  have hr : ∀ r : KLRAlgebra P ν, Passes P ν ν' (1 ⊗ₜ r) := fun r => by
    induction r using Canon.KLR.induction with
    | algebraMap c =>
      rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul]
      exact passes_one.smul c
    | e t =>
      rw [← sum_e (P := P) (ν := ν'), TensorProduct.sum_tmul]
      exact Finset.sum_induction _ _ (fun _ _ => Passes.add) ⟨fun y _ => by simp, by simp⟩
        fun t' _ => passes_e t' t
    | x a => exact passes_one_x a
    | tau a => exact passes_one_tau a
    | add p q hp hq => rw [TensorProduct.tmul_add]; exact hp.add hq
    | mul p q hp hq => simpa using hp.mul hq
  induction d using TensorProduct.induction_on with
  | zero => exact ⟨fun y _ => by simp, by simp⟩
  | add p q hp hq => exact hp.add hq
  | tmul p q => simpa using (hl p).mul (hr q)

/-- A shuffle other than the exchange puts a strand of the left block below first on the left
above. -/
theorem exists_mem_head?_leftPart : ∀ (L' L : List I) (f : List Bool),
    f.length = L'.length + L.length → f.count true = L.length →
    f ≠ List.replicate L'.length false ++ List.replicate L.length true →
    ∃ i ∈ L', (leftPart f (L' ++ L)).head? = some i
  | [], L, f, h1, h2, h3 => by
    refine absurd ?_ h3
    simp only [List.length_nil, Nat.zero_add, List.replicate_zero, List.nil_append] at h1 ⊢
    exact List.eq_replicate_iff.2 ⟨h1, List.count_eq_length.1 (h2.trans h1.symm) |>
      fun h x hx => (h x hx).symm⟩
  | i :: L', L, [], h1, _, _ => by simp at h1; omega
  | i :: L', L, true :: f, _, _, _ => ⟨i, List.mem_cons_self, by simp [leftPart]⟩
  | i :: L', L, false :: f, h1, h2, h3 => by
    obtain ⟨j, hj, hj'⟩ := exists_mem_head?_leftPart L' L f (by simp at h1; omega)
      (by simpa using h2) (fun e => h3 (by rw [e]; rfl))
    exact ⟨j, List.mem_cons_of_mem _ hj, by simpa [leftPart] using hj'⟩

variable {J : Submodule k (KLRAlgebra P ν)}

/-- If the diagrams of the left part above through sequences that begin with a colour of the other
block are killed, so are the words shorter than the exchange below the two blocks. -/
theorem mul_flipJuxtapose_one_mem_juxtaposeKilled
    (hJ : ∀ (u : Canon.KLR.Seq ν) (i : I), ν' i ≠ 0 → u.1.head? = some i → ∀ r, r * e P u ∈ J)
    {y : KLRAlgebra P (ν + ν')}
    (hy : y ∈ shuffleSpan P ν ν' (shuffleLetters 0 (blockFlip ν ν')).length) :
    y * flipJuxtapose P ν ν' (1 ⊗ₜ 1) ∈ juxtaposeKilled J (⊥ : Submodule k (KLRAlgebra P ν')) := by
  classical
  induction hy using Submodule.span_induction with
  | zero => simp
  | add p q _ _ hp hq => rw [add_mul]; exact add_mem hp hq
  | smul c p _ hp => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hp
  | mem y hy =>
    obtain ⟨c, f, hf, hl, rfl⟩ := hy
    rw [← sum_e (P := P) (ν := ν'), ← sum_e (P := P) (ν := ν), TensorProduct.sum_tmul, map_sum,
      Finset.mul_sum]
    refine sum_mem fun t' _ => ?_
    rw [TensorProduct.tmul_sum, map_sum, Finset.mul_sum]
    refine sum_mem fun t _ => ?_
    let s : Canon.KLR.Seq (ν + ν') := ⟨t'.1 ++ t.1, by
      rw [← Multiset.coe_add, t'.2, t.2, map_add, add_comm]⟩
    have hs : flipJuxtapose P ν ν' (e P t' ⊗ₜ e P t) = e P s := by
      show weightCast P _ (juxtapose P ν' ν (e P t' ⊗ₜ e P t)) = e P s
      rw [juxtapose_e, weightCast_e]
      rfl
    have hlen : f.length = s.1.length := hf.1.trans s.length_eq.symm
    obtain ⟨hw, -⟩ := crossingWord_shuffleLetters_mem_degreePiece P f s.1 [] s hlen rfl
    rw [hs, mul_assoc, crossingWord_mul_e, ← juxtapose_mul_concatUnit c, mul_assoc,
      ← mul_assoc (concatUnit P ν ν')]
    by_cases h : ∃ u v, wordSeq (shuffleLetters 0 f) s = Seq.append (ν := ν) (ν' := ν') u v
    · obtain ⟨u, v, huv⟩ := h
      rw [huv, concatUnit_mul_e_append, ← juxtapose_e, ← mul_assoc, ← map_mul]
      refine Submodule.subset_span ⟨_, _, ?_, rfl⟩
      have hu : u.1 = leftPart f s.1 := by
        rw [List.nil_append, List.length_nil, huv, Seq.append_val] at hw
        exact (List.append_inj hw (by rw [u.length_eq, length_leftPart hlen, hf.2])).1
      obtain ⟨i, hi, hi'⟩ := exists_mem_head?_leftPart t'.1 t.1 f
        (by rw [t'.length_eq, t.length_eq, hf.1, size_add, add_comm])
        (hf.2.trans t.length_eq.symm)
        (fun e' => hl.ne (by rw [e', t'.length_eq, t.length_eq]; rfl))
      have hν : ν' i ≠ 0 := by
        rw [← Finsupp.mem_support_iff, ← Finsupp.toFinset_toMultiset, Multiset.mem_toFinset,
          ← t'.2]
        exact hi
      have hJu := hJ u i hν (by rw [hu]; exact hi')
      clear hl hw huv hu hi'
      induction c using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq => rw [add_mul, map_add, hp, hq, add_zero]
      | tmul p q =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.map_tmul, Submodule.mkQ_apply,
          (Submodule.Quotient.mk_eq_zero J).2 (hJu p), TensorProduct.zero_tmul]
    · simp only [not_exists] at h
      have h0 : concatUnit P ν ν' * e P (wordSeq (shuffleLetters 0 f) s) = 0 := by
        simp only [concatUnit, Finset.sum_mul]
        exact Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ =>
          e_mul_of_ne P fun e' => h u v e'.symm
      rw [h0, zero_mul, mul_zero]
      exact zero_mem _

/-- A block passes a block: the word of their exchange takes a diagram of the blocks below to the
same diagram above, up to what is killed. -/
theorem flipWord_mul_flipJuxtapose_sub_mem
    (hJ : ∀ (u : Canon.KLR.Seq ν) (i : I), ν' i ≠ 0 → u.1.head? = some i → ∀ r, r * e P u ∈ J)
    (d : KLRAlgebra P ν' ⊗[k] KLRAlgebra P ν) :
    concatUnit P ν ν' * flipWord P ν ν' * flipJuxtapose P ν ν' d -
        juxtapose P ν ν' (TensorProduct.comm k _ _ d) * flipWord P ν ν' *
          flipJuxtapose P ν ν' (1 ⊗ₜ 1) ∈
      juxtaposeKilled J (⊥ : Submodule k (KLRAlgebra P ν')) := by
  have h1 : flipJuxtapose P ν ν' (1 ⊗ₜ 1) * flipJuxtapose P ν ν' (1 ⊗ₜ 1) =
      flipJuxtapose P ν ν' (1 ⊗ₜ 1) := by
    rw [← flipJuxtapose_mul, ← Algebra.TensorProduct.one_def, one_mul]
  have h2 : flipJuxtapose P ν ν' d * flipJuxtapose P ν ν' (1 ⊗ₜ 1) = flipJuxtapose P ν ν' d := by
    rw [← flipJuxtapose_mul, ← Algebra.TensorProduct.one_def, mul_one]
  convert mul_flipJuxtapose_one_mem_juxtaposeKilled hJ (passes d).2 using 1
  simp only [sub_mul, mul_assoc, h1, h2]

end FloerLinks.Webster.RedKLR

end
