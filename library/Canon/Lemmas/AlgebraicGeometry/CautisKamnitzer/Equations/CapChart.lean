/-
Dropping a pair of steps in stack coordinates.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Equations.Cap
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Moves.Relations

/-!
# The cap correspondence in stack coordinates

Let the word `w'` arise from `w` by inserting two different letters at the places `j` and `j + 1`.
If `M` and `L` are related by the cap at `j` and `L (j+1)` is framed by the stacks of `w'`, then `M`
is framed by the stacks of `w` exactly when `L` is by those of `w'`, and then the coordinates of
`M` are those of `L` with the places `j` and `j + 1` left out.  So in these charts the projection of
the correspondence to the shorter chains forgets two coordinates, one of which is a polynomial in
the earlier ones.

## Main results

* `CautisKamnitzer.shift_stepVector`: `z` maps the next vector above the pair to the one below.
* `CautisKamnitzer.Chain.CapRel.isStepCoord_iff`: the coordinates of related chains.
* `CautisKamnitzer.Chain.CapRel.isFramedBy_right`: insertion keeps stack charts.
* `CautisKamnitzer.Chain.CapRel.isFramedBy_left`: deletion keeps stack charts.
-/

noncomputable section

namespace CautisKamnitzer

open Submodule Matrix

variable {A : Type} [CommRing A] {N n j k : ℕ} {w w' : ℕ → Fin 2}

/-- `w'` arises from `w` by inserting two different letters at the places `j` and `j + 1`. -/
def IsPairInsertion (j : ℕ) (w w' : ℕ → Fin 2) : Prop :=
  (∀ i < j, w' i = w i) ∧ w' (j + 1) ≠ w' j ∧ ∀ i, j ≤ i → w' (i + 2) = w i

namespace IsPairInsertion

/-- Either letter may come first. -/
theorem exists_of_letter (j : ℕ) (w : ℕ → Fin 2) (c : Fin 2) :
    ∃ w', IsPairInsertion j w w' ∧ w' j = c := by
  refine ⟨fun i => if i < j then w i else if i = j then c else if i = j + 1 then 1 - c
    else w (i - 2), ⟨fun i hi => if_pos hi, ?_, fun i hi => ?_⟩, by simp⟩
  · simp only [show ¬ j + 1 < j by omega, show ¬ j + 1 = j by omega, lt_irrefl, if_false, if_true]
    omega
  · simp only [show ¬ i + 2 < j by omega, show ¬ i + 2 = j by omega,
      show ¬ i + 2 = j + 1 by omega, if_false, Nat.add_sub_cancel]

/-- Below the pair the heights agree. -/
theorem height_of_le (h : IsPairInsertion j w w') (hk : k ≤ j) : height w' k = height w k := by
  funext c
  rw [height, height]
  refine congrArg Finset.card (Finset.filter_congr fun l hl => ?_)
  rw [h.1 l ((Finset.mem_range.1 hl).trans_le hk)]

/-- Above the pair both heights have grown by one. -/
theorem height_add_two (h : IsPairInsertion j w w') (hk : j ≤ k) (c : Fin 2) :
    height w' (k + 2) c = height w k c + 1 := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [height_succ, height_succ, congrFun (h.height_of_le le_rfl) c]
    have := h.2.1
    split_ifs <;> omega
  | succ k hk ih =>
    rw [show k + 1 + 2 = k + 2 + 1 by omega, height_succ w' (k + 2), ih, height_succ w k,
      h.2.2 k hk]
    omega

/-- Below the pair the stacks agree. -/
theorem stack_of_le (h : IsPairInsertion j w w') (hk : k ≤ j) (hkN : k ≤ N) :
    stack (N := N) w' hkN = stack w hkN := by
  funext l
  have hl : w' l = w l := h.1 l (l.2.trans_le hk)
  exact Prod.ext hl (Fin.ext (by
    show height w' l (w' l) = height w l (w l)
    rw [h.height_of_le ((le_of_lt l.2).trans hk), hl]))

end IsPairInsertion

/-- `z` maps the next vector above the pair to the next vector below it. -/
theorem shift_stepVector (h : IsPairInsertion j w w') (hk : j ≤ k) (hkN : k + 2 < N)
    {S S' : Submodule A (Fin 2 × Fin N → A)}
    {M : Matrix (Fin 2 × Fin N) (Fin k) A} {M' : Matrix (Fin 2 × Fin N) (Fin (k + 2)) A}
    (hM : S.IsFrameMatrix (stack w (show k ≤ N by omega)) M)
    (hM' : S'.IsFrameMatrix (stack w' hkN.le) M')
    (hS : S ≤ LinearMap.ker (shift A N ^ k)) (hS' : S' ≤ LinearMap.ker (shift A N ^ (k + 2)))
    (hSS' : S' ≤ S.comap (shift A N)) (t : A) :
    shift A N (Chain.stepVector w' hkN M' t) =
      Chain.stepVector w (show k < N by omega) M t := by
  set v := Chain.stepVector w' hkN M' t
  have hkN' : k < N := by omega
  have hs := isStack_stack w hkN'
  have hs' := isStack_stack w' hkN
  have h0 : shift A N v ∘ stack w hkN'.le = 0 := by
    funext l
    rcases hl : stack w hkN'.le l with ⟨c, i⟩
    have hlt : (i : ℕ) < height w k c := by simpa [hl] using hs.2.1 l
    have hi : (i : ℕ) + 1 < height w' (k + 2) c := by
      rw [h.height_add_two hk]
      omega
    rw [Function.comp_apply, Pi.zero_apply, hl,
      shift_apply_of_lt _ _ _ (lt_trans hi (hs'.1 c))]
    obtain ⟨l', hl'⟩ := hs'.2.2 c ⟨(i : ℕ) + 1, lt_trans hi (hs'.1 c)⟩ hi
    rw [← hl']
    exact congrFun (lift_comp hs' hM' _) l'
  have htop (c : Fin 2) : shift A N v (top hs c) = Chain.stepValues (w k) t c := by
    have hc := h.height_add_two hk c
    have hlt : height w k c + 1 < N := hc ▸ hs'.1 c
    rw [top, shift_apply_of_lt _ _ _ hlt,
      show (⟨height w k c + 1, hlt⟩ : Fin N) = ⟨height w' (k + 2) c, hs'.1 c⟩ from
        Fin.ext hc.symm,
      ← h.2.2 k hk]
    exact lift_top hs' hM' _ c
  rw [eq_lift_of_shift_mem hs hM hS hkN' (v := shift A N v)
    (hSS' (shift_lift_mem hM' hS' hkN _)) h0, funext htop]
  rfl

/-- A preimage grows with the submodule by one vector. -/
theorem comap_sup_span_apply {V W : Type} [AddCommGroup V] [Module A V] [AddCommGroup W]
    [Module A W] (f : V →ₗ[A] W) (S : Submodule A W) (v : V) :
    (S ⊔ span A {f v}).comap f = S.comap f ⊔ span A {v} := by
  refine le_antisymm (fun x hx => ?_)
    (sup_le (comap_mono le_sup_left) ((span_singleton_le_iff_mem _ _).2
      (mem_sup_right (mem_span_singleton_self _))))
  obtain ⟨s, hs, y, hy, he⟩ := mem_sup.1 (mem_comap.1 hx)
  obtain ⟨r, rfl⟩ := mem_span_singleton.1 hy
  refine mem_sup.2 ⟨x - r • v, ?_, r • v, smul_mem _ _ (mem_span_singleton_self _),
    sub_add_cancel _ _⟩
  rw [mem_comap, map_sub, map_smul, ← he, add_sub_cancel_right]
  exact hs

namespace Chain

/-- Members up to `k` lie in the kernel of `z ^ k`. -/
theorem member_le_ker_shift_pow (L : Chain A N n) (hk : k ≤ n) :
    L.member k ≤ LinearMap.ker (shift A N ^ k) :=
  fun _ hv => L.space_le_ker_shift_pow ⟨k, Nat.lt_succ_of_le hk⟩
    (L.member_eq_space (Nat.lt_succ_of_le hk) ▸ hv)

/-- The members of a framed chain are framed. -/
theorem IsFramedBy.isFramed_member {hn : n ≤ N} {L : Chain A N n}
    (hL : L.IsFramedBy (stackFrame w hn)) (hk : k ≤ n) :
    (L.member k).IsFramed (stack w (hk.trans hn)) := by
  rw [L.member_eq_space (Nat.lt_succ_of_le hk)]
  exact hL ⟨k, Nat.lt_succ_of_le hk⟩

/-- A chain whose members are framed by stacks is framed by them. -/
theorem isFramedBy_of_member {hn : n ≤ N} {L : Chain A N n}
    (h : ∀ k (hk : k ≤ n), (L.member k).IsFramed (stack w (hk.trans hn))) :
    L.IsFramedBy (stackFrame w hn) := fun i => by
  have := h i (Nat.le_of_lt_succ i.2)
  rw [L.member_eq_space i.2] at this
  exact this

/-- A framed member and a coordinate frame the next member. -/
theorem isFramed_succ_of_isStepCoord {L : Chain A N n} {hk : k < N} {t : A}
    (h : IsStepCoord w hk L t) : (L.member (k + 1)).IsFramed (stack w (Nat.succ_le_of_lt hk)) := by
  obtain ⟨M, hM, e⟩ := h
  rw [stack_succ w hk, e]
  exact ⟨_, isFrameMatrix_extend hM (lift_comp (isStack_stack w hk) hM _)
    (by rw [stepVector, lift_top (isStack_stack w hk) hM, stepValues, if_pos rfl])⟩

namespace CapRel

variable {M : Chain A N n} {L : Chain A N (n + 2)}

/-- Below the pair related chains have the same coordinates. -/
theorem isStepCoord_iff_of_lt (h : CapRel j M L) (hw : IsPairInsertion j w w') (hk : k < j)
    (hkN : k < N) {t : A} : IsStepCoord w' hkN L t ↔ IsStepCoord w hkN M t := by
  simp only [IsStepCoord, h.1 k hk.le, h.1 (k + 1) hk, hw.stack_of_le hk.le, stepVector,
    hw.height_of_le hk.le, hw.1 k hk]

/-- Above the pair related chains have the same coordinates. -/
theorem isStepCoord_iff (h : CapRel j M L) (hw : IsPairInsertion j w w') (hN : n + 2 ≤ N)
    (hk : j ≤ k) (hkn : k < n) (hM : (M.member k).IsFramed (stack w (show k ≤ N by omega)))
    (hL : (L.member (k + 2)).IsFramed (stack w' (show k + 2 ≤ N by omega))) {t : A} :
    IsStepCoord w' (show k + 2 < N by omega) L t ↔ IsStepCoord w (show k < N by omega) M t := by
  obtain ⟨P, hP⟩ := hM
  obtain ⟨P', hP'⟩ := hL
  have e := shift_stepVector hw hk (show k + 2 < N by omega) hP hP'
    (M.member_le_ker_shift_pow hkn.le) (L.member_le_ker_shift_pow (by omega))
    (h.2 k hk hkn.le).le t
  constructor
  · rintro ⟨Q, hQ, eQ⟩
    obtain rfl := hQ.unique hP'
    refine ⟨P, hP, ?_⟩
    rw [← h.map_shift hN (k := k + 1) (by omega) hkn, show k + 1 + 2 = k + 2 + 1 by omega, eQ,
      Submodule.map_sup, map_span, Set.image_singleton, h.map_shift hN hk hkn.le, e]
  · rintro ⟨Q, hQ, eQ⟩
    obtain rfl := hQ.unique hP
    refine ⟨P', hP', ?_⟩
    rw [show k + 2 + 1 = k + 1 + 2 by omega, h.2 (k + 1) (by omega) hkn, eQ, ← e,
      comap_sup_span_apply, h.2 k hk hkn.le]

/-- The member closing the pair is framed. -/
theorem isFramed_right_add_two (h : CapRel j M L) (hw : IsPairInsertion j w w') (hj : j ≤ n)
    (hN : n + 2 ≤ N) (hM : M.IsFramedBy (stackFrame w (show n ≤ N by omega)))
    (hP : (L.member (j + 1)).IsFramed (stack w' (show j + 1 ≤ N by omega))) :
    (L.member (j + 2)).IsFramed (stack w' (show j + 2 ≤ N by omega)) := by
  have hj1 : j + 1 < N := by omega
  let L₁ := L.take (show j + 1 ≤ n + 2 by omega)
  have hL₁ : L₁.IsFramedBy (stackFrame w' hj1.le) := isFramedBy_of_member fun i hi => by
    rw [L.member_take _ hi]
    rcases hi.eq_or_lt with rfl | hi'
    · exact hP
    · rw [h.1 i (by omega), hw.stack_of_le (by omega)]
      exact hM.isFramed_member (by omega)
  obtain ⟨P₁, hP₁⟩ : ∃ P₁ : Matrix (Fin 2 × Fin N) (Fin (j + 1)) A,
      (L₁.space (Fin.last (j + 1))).IsFrameMatrix (stack w' hj1.le) P₁ := hL₁ (Fin.last _)
  obtain ⟨P₀, hP₀⟩ := hL₁.isFramed_member (show j ≤ j + 1 by omega)
  let s := capEntry w' (show j < N by omega) P₀
  let K := L₁.step (hn := hj1) hP₁ s
  have hlow {i : ℕ} (hi : i ≤ j + 1) : K.member i = L₁.member i := by
    rw [← member_truncate K hi, truncate_step]
  have hlast : L₁.space (Fin.last (j + 1)) = L₁.member (j + 1) :=
    (L₁.member_eq_space (k := j + 1) (by omega)).symm
  have hK : K.IsFramedBy (stackFrame w' (show j + 1 + 1 ≤ N by omega)) := by
    refine (isFramedBy_stackFrame_succ w' hj1 K).2 ⟨(truncate_step _ hP₁ s).symm ▸ hL₁, ?_⟩
    rw [step_space_last _ hP₁]
    exact ⟨_, isFrameMatrix_step (hn := hj1) hP₁ _⟩
  have hs : IsStepCoord w' hj1 K s := by
    refine ⟨P₁, ?_, ?_⟩
    · rw [hlow le_rfl, ← hlast]
      exact hP₁
    · rw [hlow le_rfl, ← hlast, K.member_eq_space (k := j + 1 + 1) (by omega)]
      exact step_space_last _ hP₁ _
  have hz : (K.member (j + 2)).map (shift A N) ≤ K.member j :=
    (map_shift_member_le_iff_capEquation hK le_rfl (hlow (i := j) (by omega) ▸ hP₀) hs).2
      (by rw [capEquation_of_ne hw.2.1, sub_self])
  rw [hlow (i := j) (by omega), L.member_take _ (by omega), h.1 j le_rfl] at hz
  have e := K.member_eq_comap_of_le M le_rfl hj (by omega) hz
  rw [h.2 j le_rfl hj, ← e]
  exact hK.isFramed_member le_rfl

/-- **Inserting a pair keeps stack charts.** -/
theorem isFramedBy_right (h : CapRel j M L) (hw : IsPairInsertion j w w') (hj : j ≤ n)
    (hN : n + 2 ≤ N) (hM : M.IsFramedBy (stackFrame w (show n ≤ N by omega)))
    (hP : (L.member (j + 1)).IsFramed (stack w' (show j + 1 ≤ N by omega))) :
    L.IsFramedBy (stackFrame w' hN) := by
  have hup (k : ℕ) (hk : j ≤ k) : ∀ hkn : k ≤ n,
      (L.member (k + 2)).IsFramed (stack w' (show k + 2 ≤ N by omega)) := by
    induction k, hk using Nat.le_induction with
    | base => exact fun _ => h.isFramed_right_add_two hw hj hN hM hP
    | succ k hk ih =>
      intro hkn
      obtain ⟨t, ht⟩ := exists_isStepCoord hM (k := k) hkn
      exact isFramed_succ_of_isStepCoord
        ((h.isStepCoord_iff hw hN hk hkn (hM.isFramed_member (Nat.le_of_succ_le hkn))
          (ih (Nat.le_of_succ_le hkn))).2 ht)
  refine isFramedBy_of_member fun i hi => ?_
  rcases lt_trichotomy i (j + 1) with hi' | rfl | hi'
  · rw [h.1 i (by omega), hw.stack_of_le (by omega)]
    exact hM.isFramed_member (by omega)
  · exact hP
  · obtain ⟨k, rfl⟩ : ∃ k, i = k + 2 := ⟨i - 2, by omega⟩
    exact hup k (by omega) (by omega)

/-- **Dropping a pair keeps stack charts.** -/
theorem isFramedBy_left (h : CapRel j M L) (hw : IsPairInsertion j w w') (hj : j ≤ n)
    (hN : n + 2 ≤ N) (hL : L.IsFramedBy (stackFrame w' hN)) :
    M.IsFramedBy (stackFrame w (show n ≤ N by omega)) := by
  have hlow {k : ℕ} (hk : k ≤ j) : (M.member k).IsFramed (stack w (show k ≤ N by omega)) := by
    rw [← h.1 k hk, ← hw.stack_of_le hk]
    exact hL.isFramed_member (by omega)
  have hup (k : ℕ) (hk : j ≤ k) : ∀ hkn : k ≤ n,
      (M.member k).IsFramed (stack w (show k ≤ N by omega)) := by
    induction k, hk using Nat.le_induction with
    | base => exact fun _ => hlow le_rfl
    | succ k hk ih =>
      intro hkn
      obtain ⟨t, ht⟩ := exists_isStepCoord hL (k := k + 2) (by omega)
      exact isFramed_succ_of_isStepCoord
        ((h.isStepCoord_iff hw hN hk hkn (ih (Nat.le_of_succ_le hkn))
          (hL.isFramed_member (by omega))).1 ht)
  refine isFramedBy_of_member fun k hk => ?_
  rcases le_total k j with hkj | hkj
  · exact hlow hkj
  · exact hup k hkj hk

end CapRel

end Chain

end CautisKamnitzer
