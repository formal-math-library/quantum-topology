/-
The stack charts of the extensions of a chain by one step.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.StackChart
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.AgreeScheme

/-!
# The stack charts of the extensions of a chain

Charts of words agreeing below a letter have the same frames below it.  Over a field every chain
is framed by the stacks of a word, it extends, and every extension of a chain framed by a word
is a step in one of the two charts differing from that word in the next letter.

## Main results

* `CautisKamnitzer.Chain.exists_word_of_field`
* `CautisKamnitzer.Chain.exists_eq_step`: the two charts cover the line of extensions.
* `CautisKamnitzer.Chain.exists_truncate_eq`: extensions exist.
-/

noncomputable section

namespace CautisKamnitzer

open Submodule

variable {A : Type} [CommRing A] {N n : ℕ}

/-- The height of a stack depends only on the letters below. -/
theorem height_congr {w w' : ℕ → Fin 2} {k : ℕ} (h : ∀ l < k, w l = w' l) :
    height w k = height w' k := by
  funext c
  exact congrArg Finset.card (Finset.filter_congr fun j hj => by rw [h j (Finset.mem_range.1 hj)])

namespace Chain

/-- Over a field every chain is framed by the stacks of some word. -/
theorem exists_word_of_field {K : Type} [Field K] (hn : n ≤ N) (L : Chain K N n) :
    ∃ w : ℕ → Fin 2, L.IsFramedBy (stackFrame w hn) := by
  obtain ⟨g, hg, w, hw⟩ := exists_isFramedBy_stackFrame hn L ⟨⊥, Ideal.isPrime_bot⟩
  have hgu : IsUnit g := (Ne.isUnit fun h => hg (h ▸ (⊥ : Ideal K).zero_mem))
  refine ⟨w, ?_⟩
  have := hw.map (IsLocalization.Away.lift g (g := RingHom.id K) hgu : Localization.Away g →+* K)
  rwa [map_map, IsLocalization.Away.lift_comp, map_id] at this

section Step

variable {hn : n < N} {w : ℕ → Fin 2} {L : Chain A N n} {M : Matrix (Fin 2 × Fin N) (Fin n) A}

/-- The frame of a chain in a chart is one in every chart differing only in later letters. -/
theorem isFrameMatrix_congr {w' : ℕ → Fin 2} (h : ∀ l < n, w' l = w l)
    (hM : (L.space (Fin.last n)).IsFrameMatrix (stack w hn.le) M) :
    (L.space (Fin.last n)).IsFrameMatrix (stack w' hn.le) M := by
  rwa [stack_congr _ h]

/-- A chart is not changed by changing later letters. -/
theorem IsFramedBy.congr {w' : ℕ → Fin 2} (h : ∀ l < n, w' l = w l)
    (hL : L.IsFramedBy (stackFrame w hn.le)) : L.IsFramedBy (stackFrame w' hn.le) := fun i => by
  have := hL i
  rwa [stackFrame, ← stack_congr _ fun l hl =>
    h l (lt_of_lt_of_le hl (Nat.le_of_lt_succ i.2))] at this

end Step

variable {hn : n < N}

/-- Steps over the same chain with the same frame and coordinate are equal. -/
theorem step_congr {w : ℕ → Fin 2} {L L' : Chain A N n} {M M' : Matrix (Fin 2 × Fin N) (Fin n) A}
    {t t' : A} (hM : (L.space (Fin.last n)).IsFrameMatrix (stack w hn.le) M)
    (hM' : (L'.space (Fin.last n)).IsFrameMatrix (stack w hn.le) M') (hL : L = L') (h : M = M')
    (ht : t = t') : L.step (hn := hn) hM t = L'.step (hn := hn) hM' t' := by
  subst hL h ht
  rfl

/-- Over a field every extension of a framed chain is a step in one of the charts differing in the
last letter. -/
theorem exists_eq_step {K : Type} [Field K] {w : ℕ → Fin 2} {L : Chain K N (n + 1)}
    {M : Matrix (Fin 2 × Fin N) (Fin n) K}
    (hM : (L.truncate.space (Fin.last n)).IsFrameMatrix (stack w hn.le) M) :
    ∃ (c : Fin 2) (t : K), L = L.truncate.step (hn := hn)
      (isFrameMatrix_congr (hn := hn) (w' := Function.update w n c)
        (fun _ hl => Function.update_of_ne hl.ne _ _) hM) t := by
  have hlt : L.truncate.space (Fin.last n) < L.space (Fin.last (n + 1)) := by
    refine lt_of_le_of_ne L.truncate_last_le fun h => ?_
    have h1 := L.truncate.finrank_member (k := n) le_rfl
    have h2 := L.finrank_member (k := n + 1) le_rfl
    rw [member_eq_space _ (Nat.lt_succ_self _)] at h1 h2
    rw [show (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n from rfl, h] at h1
    rw [show (⟨n + 1, Nat.lt_succ_self _⟩ : Fin (n + 1 + 1)) = Fin.last (n + 1) from rfl, h1] at h2
    omega
  obtain ⟨v, hv, hv'⟩ := SetLike.exists_of_lt hlt
  let st := isStack_stack w hn
  let r := residual M (stack w hn.le) v
  have hr : r ∈ L.space (Fin.last (n + 1)) :=
    sub_mem hv (L.truncate_last_le (hM.mulVec_mem _))
  have hr0 : r ≠ 0 := fun h => hv' (by
    rw [sub_eq_zero.1 (show v - _ = 0 from h)]
    exact hM.mulVec_mem _)
  have hker : L.truncate.space (Fin.last n) ≤ LinearMap.ker (shift K N ^ n) := fun u hu => by
    simpa using L.truncate.space_le_ker_shift_pow (Fin.last n) hu
  have hlift := eq_lift_of_shift_mem st hM hker hn (L.shift_mem_truncate hr) (residual_comp hM v)
  obtain ⟨c, hc⟩ : ∃ c, r (top st c) ≠ 0 := by
    by_contra! h
    refine hr0 (hlift.trans ?_)
    rw [show (fun c => r (top st c)) = 0 from funext h, map_zero]
  let t : K := (r (top st c))⁻¹ * r (top st (1 - c))
  have hc' : ∀ l < n, Function.update w n c l = w l :=
    fun l hl => Function.update_of_ne hl.ne _ _
  refine ⟨c, t, ext_truncate (truncate_step _ _ _).symm ?_⟩
  have hvec : stepVector (Function.update w n c) hn M t = (r (top st c))⁻¹ • r := by
    rw [stepVector, stack_congr hn.le hc', height_congr hc', Function.update_self]
    refine Eq.trans ?_ (congrArg ((r (top st c))⁻¹ • ·) hlift.symm)
    rw [← map_smul]
    congr 1
    funext d
    rw [Pi.smul_apply, smul_eq_mul, stepValues]
    split_ifs with hd
    · subst hd; exact (inv_mul_cancel₀ hc).symm
    · obtain rfl : d = 1 - c := by omega
      rfl
  have hstep := isFrameMatrix_step (hn := hn) (isFrameMatrix_congr (hn := hn) hc' hM) t
  symm
  rw [step_space_last]
  refine eq_of_le_of_finrank_le (sup_le L.truncate_last_le ((span_singleton_le_iff_mem _ _).2
    (hvec ▸ smul_mem _ _ hr))) ?_
  have h2 := L.finrank_member (k := n + 1) le_rfl
  have h3 := (L.truncate.step (hn := hn) (isFrameMatrix_congr (hn := hn) hc' hM) t).finrank_member
    (k := n + 1) le_rfl
  rw [member_eq_space _ (Nat.lt_succ_self _)] at h2 h3
  rw [show (⟨n + 1, Nat.lt_succ_self _⟩ : Fin (n + 1 + 1)) = Fin.last (n + 1) from rfl] at h2 h3
  rw [step_space_last] at h3
  omega

/-- Every chain of length `n < N` over a field extends. -/
theorem exists_truncate_eq {K : Type} [Field K] (hn : n < N) (L : Chain K N n) :
    ∃ L' : Chain K N (n + 1), L'.truncate = L := by
  obtain ⟨w, hw⟩ := exists_word_of_field hn.le L
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin 2 × Fin N) (Fin n) K,
      (L.space (Fin.last n)).IsFrameMatrix (stack w hn.le) M := hw (Fin.last n)
  exact ⟨_, truncate_step (hn := hn) L hM 0⟩

end Chain

end CautisKamnitzer
