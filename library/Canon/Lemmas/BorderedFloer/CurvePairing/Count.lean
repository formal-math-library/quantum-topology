/-
The dimension of the homology of morphisms between two arc systems.
-/
import Canon.Lemmas.BorderedFloer.CurvePairing.Diagonal
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

/-!
# The count

The homology of the morphisms between two arc systems has one block of size `n n'` for each pair of
interleaved arcs and for each run of parallel arcs whose two ends carry a class both or neither,
and twice the fixed vectors of the transport around each closed pair of parallel cycles.

## Main statements

* `BorderedFloer.CurvePairing.RunSystem.endEquivStart`: ends and starts of runs correspond.
* `BorderedFloer.CurvePairing.ArcSystem.finrank_morphismHomology`: the dimension.
-/

namespace BorderedFloer.CurvePairing

namespace RunSystem

universe u v

variable {K : Type v} [Field K] {X M : Type u} [AddCommGroup M] [Module K M] [Finite X]
  (R : RunSystem K X M)

omit [Finite X] in
/-- The number of matched points behind is determined by the run. -/
theorem back_eq {y : X} {n : ℕ} (h : ∀ i ≤ n, R.matched (R.step.symm^[i] y))
    (h' : ¬ R.matched (R.step.symm^[n + 1] y)) : R.back y = n := by
  classical
  have he : ∃ i, ¬ R.matched (R.step.symm^[i + 1] y) := ⟨n, h'⟩
  simp only [back, dif_pos he]
  exact (Nat.find_eq_iff he).2 ⟨h', fun i hi => not_not.2 (h _ hi)⟩

omit [Finite X] in
/-- The last point of a run ends it at once. -/
theorem last_eq_self {y : X} (h : ¬ R.matched (R.step y)) : R.last y = y := by
  classical
  have he : ∃ n, ¬ R.matched (R.step^[n + 1] y) := ⟨0, h⟩
  have : R.ahead y = 0 := by
    simp only [ahead, dif_pos he]
    exact (Nat.find_eq_zero he).2 h
  rw [last, this]
  rfl

/-- The first point of a run has the same last point. -/
theorem last_first {y : X} (hy : R.matched y) (hc : ¬ R.IsCyclic y) :
    R.last (R.first y) = R.last y := by
  obtain ⟨h₁, -⟩ := R.back_spec hy hc
  have := R.last_iterate (x := R.first y) (fun h' => hc (by
    have := R.isCyclic_iterate h' (R.back y)
    rwa [first, R.iterate_step_symm] at this)) (n := R.back y) (fun i hi => by
      rw [first, show R.back y = i + (R.back y - i) by omega, Function.iterate_add_apply,
        R.iterate_step_symm]
      exact h₁ _ (by omega))
  rw [first, R.iterate_step_symm] at this
  exact this.symm

/-- Runs have as many ends with a given property as starts whose ends have it. -/
noncomputable def endEquivStart (z : X → Prop) :
    {x // R.matched x ∧ ¬ R.matched (R.step x) ∧ z x} ≃
      {x // R.matched x ∧ ¬ R.matched (R.step.symm x) ∧ z (R.last x)} where
  toFun y :=
    have hc : ¬ R.IsCyclic y.1 := fun h => y.2.2.1 (h 1)
    ⟨R.first y.1, (R.back_spec y.2.1 hc).1 _ le_rfl,
      by rw [first, ← Function.iterate_succ_apply' R.step.symm]; exact (R.back_spec y.2.1 hc).2,
      by rw [R.last_first y.2.1 hc, R.last_eq_self y.2.2.1]; exact y.2.2.2⟩
  invFun s :=
    have hc : ¬ R.IsCyclic s.1 := R.not_isCyclic_of_start s.2.2.1
    ⟨R.last s.1, (R.ahead_spec s.2.1 hc).1 _ le_rfl,
      by rw [last, ← Function.iterate_succ_apply' R.step]; exact (R.ahead_spec s.2.1 hc).2,
      s.2.2.2⟩
  left_inv y := by
    have hc : ¬ R.IsCyclic y.1 := fun h => y.2.2.1 (h 1)
    exact Subtype.ext ((R.last_first y.2.1 hc).trans (R.last_eq_self y.2.2.1))
  right_inv s := by
    have hc : ¬ R.IsCyclic s.1 := R.not_isCyclic_of_start s.2.2.1
    obtain ⟨h₁, h₂⟩ := R.ahead_spec s.2.1 hc
    have hb : ∀ i ≤ R.ahead s.1,
        R.step.symm^[i] (R.step^[R.ahead s.1] s.1) = R.step^[R.ahead s.1 - i] s.1 := fun i hi => by
      conv_lhs => rw [show R.ahead s.1 = i + (R.ahead s.1 - i) by omega,
        Function.iterate_add_apply]
      exact (Function.LeftInverse.iterate R.step.symm_apply_apply i) _
    have hback : R.back (R.last s.1) = R.ahead s.1 := by
      refine R.back_eq (fun i hi => ?_) ?_
      · rw [last, hb i hi]
        exact h₁ _ (Nat.sub_le _ _)
      · rw [last, Function.iterate_succ_apply', hb _ le_rfl, Nat.sub_self]
        exact s.2.2.1
    refine Subtype.ext ?_
    show R.first (R.last s.1) = s.1
    rw [first, hback, last, hb _ le_rfl, Nat.sub_self]
    rfl

/-- The starts at which the two ends of the run carry a class both or neither. -/
abbrev LinkedStart : Type u :=
  {x // R.matched x ∧ ¬ R.matched (R.step.symm x) ∧ (R.zeroStart x ↔ R.zeroEnd (R.last x))}

/-- Matched points are steps inside runs or ends of runs, and ends are as many as starts. -/
theorem card_matched : Nat.card {x // R.matched x} =
    Nat.card {x // R.matched x ∧ R.matched (R.step x)} +
      Nat.card {x // R.matched x ∧ ¬ R.matched (R.step.symm x)} := by
  classical
  have he : Nat.card {x // R.matched x ∧ ¬ R.matched (R.step.symm x)} =
      Nat.card {x // R.matched x ∧ ¬ R.matched (R.step x)} := by
    refine (Nat.card_congr ?_).symm
    exact ((Equiv.subtypeEquivRight fun x => by simp).trans (R.endEquivStart fun _ => True)).trans
      (Equiv.subtypeEquivRight fun x => by simp)
  have : Fintype X := Fintype.ofFinite X
  rw [he]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : R.matched x <;> by_cases h' : R.matched (R.step x) <;> simp [h, h']

/-- The classes at the ends of the runs and the free starts count the linked runs. -/
theorem card_ends_add_free : Nat.card {x // R.matched x ∧ ¬ R.matched (R.step x) ∧ R.zeroEnd x} +
      Nat.card {x // R.matched x ∧ ¬ R.matched (R.step.symm x) ∧ R.zeroStart x} +
      2 * Nat.card R.FreeStart =
    Nat.card {x // R.matched x ∧ ¬ R.matched (R.step.symm x)} + Nat.card R.LinkedStart := by
  classical
  have : Fintype X := Fintype.ofFinite X
  rw [Nat.card_congr (R.endEquivStart R.zeroEnd)]
  unfold FreeStart LinkedStart
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : R.matched x <;> by_cases h' : R.matched (R.step.symm x) <;>
    by_cases h₀ : R.zeroStart x <;> by_cases h₁ : R.zeroEnd (R.last x) <;> simp [h, h', h₀, h₁]

end RunSystem

namespace ArcSystem

open CurveClassification

variable {n n' : ℕ} (B : ArcSystem n) (B' : ArcSystem n')

/-- Pairs of arcs with four different sides that keep a class: interleaved arcs. -/
abbrev CrossingPair : Type :=
  {P : B.Arc × B'.Arc // HasClass (B.pattern B' P) ∧ ∀ σ, ¬ B.IsEqualAt B' P σ}

/-- Equal pairs and slots of two matched points give equal points. -/
theorem eq_of_pairAt_eq {i i' : B.Pos} {j j' : B'.Pos} {c c' : Bool} {d d' : Bool}
    (hP : B.pairAt B' (i, c) (j, d) = B.pairAt B' (i', c') (j', d'))
    (hσ : B.slotAt B' (i, c) (j, d) = B.slotAt B' (i', c') (j', d')) :
    i = i' ∧ c = c' ∧ j = j' ∧ d = d' := by
  have h₁ := (B.endpoint_pairAt B' (i, c) (j, d))
  rw [hP, hσ, (B.endpoint_pairAt B' (i', c') (j', d')).1,
    (B.endpoint_pairAt B' (i', c') (j', d')).2] at h₁
  obtain ⟨e₁, e₂⟩ := h₁
  simp only [Prod.ext_iff] at e₁ e₂
  exact ⟨e₁.1.symm, e₁.2.symm, e₂.1.symm, e₂.2.symm⟩

/-- The pair of arcs at which a step, an end or a start of a run sits. -/
def pairOfPlace :
    {x // B.Matched B' x ∧ B.Matched B' (B.shift B' x)} ⊕
      ({x // B.Matched B' x ∧ ¬ B.Matched B' (B.shift B' x) ∧ (B.runSystem B').zeroEnd x} ⊕
        {x // B.Matched B' x ∧ ¬ B.Matched B' ((B.shift B').symm x) ∧
          (B.runSystem B').zeroStart x}) →
      {P : B.Arc × B'.Arc // HasClass (B.pattern B' P) ∧ ∃ σ, B.IsEqualAt B' P σ}
  | .inl x => ⟨B.pairAt B' (x.1.1, true) (x.1.2.1, x.1.2.2),
      (B.shared_spec B' ((B.isEqualAt_pairAt B' _ _).2 x.2.1)
        ((B.isEqualAt_opposite B' _ _).2 ((B.matched_shift_iff B' x.1).1 x.2.2))).1,
      _, (B.isEqualAt_pairAt B' _ _).2 x.2.1⟩
  | .inr (.inl x) => ⟨B.pairAt B' (x.1.1, true) (x.1.2.1, x.1.2.2),
      (B.single_spec B' ((B.isEqualAt_pairAt B' _ _).2 x.2.1) fun e => x.2.2.1
        ((B.matched_shift_iff B' x.1).2 ((B.isEqualAt_opposite B' _ _).1 e))).1.2 x.2.2.2,
      _, (B.isEqualAt_pairAt B' _ _).2 x.2.1⟩
  | .inr (.inr x) => ⟨B.pairAt B' (x.1.1, false) (x.1.2.1, !x.1.2.2),
      (B.single_spec B' ((B.isEqualAt_pairAt B' _ _).2 ((B.matched_iff_behind B' x.1).1 x.2.1))
        fun e => x.2.2.1
          ((B.matched_shift_symm_iff B' x.1).2 ((B.isEqualAt_opposite B' _ _).1 e))).1.2 x.2.2.2,
      _, (B.isEqualAt_pairAt B' _ _).2 ((B.matched_iff_behind B' x.1).1 x.2.1)⟩

/-- The first end of a slot and of its opposite slot are of different kinds. -/
theorem endpoint_opposite_snd (P : B.Arc × B'.Arc) (σ : Slot) :
    (B.endpoint (P.1, (oppositeSlot σ).1)).2 = !(B.endpoint (P.1, σ.1)).2 :=
  B.endpoint_snd _ _

/-- Every class at equal sides sits at exactly one step, end or start. -/
theorem bijective_pairOfPlace : Function.Bijective (B.pairOfPlace B') := by
  -- the slot of a place is singled out by the kind of its end
  have hfwd : ∀ (x : B.Point B'), B.Matched B' x →
      B.IsEqualAt B' (B.pairAt B' (x.1, true) (x.2.1, x.2.2))
          (B.slotAt B' (x.1, true) (x.2.1, x.2.2)) ∧
        (B.endpoint ((B.pairAt B' (x.1, true) (x.2.1, x.2.2)).1,
          (B.slotAt B' (x.1, true) (x.2.1, x.2.2)).1)).2 = true := fun x h =>
    ⟨(B.isEqualAt_pairAt B' _ _).2 h, by rw [(B.endpoint_pairAt B' _ _).1]⟩
  have hbwd : ∀ (x : B.Point B'), B.Matched B' x →
      B.IsEqualAt B' (B.pairAt B' (x.1, false) (x.2.1, !x.2.2))
          (B.slotAt B' (x.1, false) (x.2.1, !x.2.2)) ∧
        (B.endpoint ((B.pairAt B' (x.1, false) (x.2.1, !x.2.2)).1,
          (B.slotAt B' (x.1, false) (x.2.1, !x.2.2)).1)).2 = false := fun x h =>
    ⟨(B.isEqualAt_pairAt B' _ _).2 ((B.matched_iff_behind B' x).1 h),
      by rw [(B.endpoint_pairAt B' _ _).1]⟩
  have slot_eq : ∀ P σ τ, B.IsEqualAt B' P σ → B.IsEqualAt B' P τ →
      (B.endpoint (P.1, σ.1)).2 = (B.endpoint (P.1, τ.1)).2 → σ = τ := by
    intro P σ τ hσ hτ hk
    by_cases h' : B.IsEqualAt B' P (oppositeSlot σ)
    · rcases (B.shared_spec B' hσ h').2.2 τ hτ with rfl | rfl
      · rfl
      · rw [B.endpoint_opposite_snd B'] at hk
        simp at hk
    · exact ((B.single_spec B' hσ h').2 τ hτ).symm
  constructor
  · intro u w huw
    rcases u with ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨x, hx⟩ <;> rcases w with ⟨y, hy⟩ | ⟨y, hy⟩ | ⟨y, hy⟩ <;>
      simp only [pairOfPlace, Subtype.mk.injEq] at huw
    · have hs := slot_eq _ _ _ (hfwd x hx.1).1 (huw ▸ (hfwd y hy.1).1)
        ((hfwd x hx.1).2.trans (huw ▸ (hfwd y hy.1).2).symm)
      obtain ⟨e₁, -, e₂, e₃⟩ := B.eq_of_pairAt_eq B' huw hs
      exact congrArg Sum.inl (Subtype.ext (Prod.ext e₁ (Prod.ext e₂ e₃)))
    · exfalso
      have hs := slot_eq _ _ _ (hfwd x hx.1).1 (huw ▸ (hfwd y hy.1).1)
        ((hfwd x hx.1).2.trans (huw ▸ (hfwd y hy.1).2).symm)
      obtain ⟨e₁, -, e₂, e₃⟩ := B.eq_of_pairAt_eq B' huw hs
      exact hy.2.1 (Prod.ext e₁ (Prod.ext e₂ e₃) ▸ hx.2)
    · exfalso
      have hopp := (B.isEqualAt_opposite B' _ _).2 ((B.matched_shift_iff B' x).1 hx.2)
      have hns : ¬ B.IsEqualAt B' _ (oppositeSlot (B.slotAt B' (y.1, false) (y.2.1, !y.2.2))) :=
        fun e => hy.2.1 ((B.matched_shift_symm_iff B' y).2 ((B.isEqualAt_opposite B' _ _).1 e))
      have honly := (B.single_spec B' (hbwd y hy.1).1 hns).2
      rw [← huw] at honly
      have := (honly _ (hfwd x hx.1).1).trans (honly _ hopp).symm
      exact absurd (congrArg Prod.fst this) (by simp [oppositeSlot])
    · exfalso
      have hs := slot_eq _ _ _ (hfwd x hx.1).1 (huw ▸ (hfwd y hy.1).1)
        ((hfwd x hx.1).2.trans (huw ▸ (hfwd y hy.1).2).symm)
      obtain ⟨e₁, -, e₂, e₃⟩ := B.eq_of_pairAt_eq B' huw hs
      exact hx.2.1 ((Prod.ext e₁ (Prod.ext e₂ e₃)).symm ▸ hy.2)
    · have hs := slot_eq _ _ _ (hfwd x hx.1).1 (huw ▸ (hfwd y hy.1).1)
        ((hfwd x hx.1).2.trans (huw ▸ (hfwd y hy.1).2).symm)
      obtain ⟨e₁, -, e₂, e₃⟩ := B.eq_of_pairAt_eq B' huw hs
      exact congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext (Prod.ext e₁ (Prod.ext e₂ e₃)))
    · exfalso
      have hns : ¬ B.IsEqualAt B' _ (oppositeSlot (B.slotAt B' (x.1, true) (x.2.1, x.2.2))) :=
        fun e => hx.2.1 ((B.matched_shift_iff B' x).2 ((B.isEqualAt_opposite B' _ _).1 e))
      have hs := (B.single_spec B' (hfwd x hx.1).1 hns).2 _ (huw ▸ (hbwd y hy.1).1)
      obtain ⟨-, e, -, -⟩ := B.eq_of_pairAt_eq B' huw hs.symm
      simp at e
    · exfalso
      have hopp := (B.isEqualAt_opposite B' _ _).2 ((B.matched_shift_iff B' y).1 hy.2)
      have hns : ¬ B.IsEqualAt B' _ (oppositeSlot (B.slotAt B' (x.1, false) (x.2.1, !x.2.2))) :=
        fun e => hx.2.1 ((B.matched_shift_symm_iff B' x).2 ((B.isEqualAt_opposite B' _ _).1 e))
      have honly := (B.single_spec B' (hbwd x hx.1).1 hns).2
      rw [huw] at honly
      have := (honly _ (hfwd y hy.1).1).trans (honly _ hopp).symm
      exact absurd (congrArg Prod.fst this) (by simp [oppositeSlot])
    · exfalso
      have hns : ¬ B.IsEqualAt B' _ (oppositeSlot (B.slotAt B' (y.1, true) (y.2.1, y.2.2))) :=
        fun e => hy.2.1 ((B.matched_shift_iff B' y).2 ((B.isEqualAt_opposite B' _ _).1 e))
      have hs := (B.single_spec B' (hfwd y hy.1).1 hns).2 _ (huw.symm ▸ (hbwd x hx.1).1)
      obtain ⟨-, e, -, -⟩ := B.eq_of_pairAt_eq B' huw hs
      simp at e
    · have hs := slot_eq _ _ _ (hbwd x hx.1).1 (huw ▸ (hbwd y hy.1).1)
        ((hbwd x hx.1).2.trans (huw ▸ (hbwd y hy.1).2).symm)
      obtain ⟨e₁, -, e₂, e₃⟩ := B.eq_of_pairAt_eq B' huw hs
      exact congrArg (Sum.inr ∘ Sum.inr)
        (Subtype.ext (Prod.ext e₁ (Prod.ext e₂ (Bool.not_inj e₃))))
  · rintro ⟨P, hP, hex⟩
    obtain ⟨σ, hσ⟩ := hex
    by_cases hσ' : B.IsEqualAt B' P (oppositeSlot σ)
    · wlog hsnd : (B.endpoint (P.1, σ.1)).2 = true generalizing σ
      · exact this (oppositeSlot σ) hσ'
          (by rwa [show oppositeSlot (oppositeSlot σ) = σ by simp [oppositeSlot]])
          (by simpa [oppositeSlot, B.endpoint_snd] using hsnd)
      let x : B.Point B' := ((B.endpoint (P.1, σ.1)).1, (B'.endpoint (P.2, σ.2)).1,
        (B'.endpoint (P.2, σ.2)).2)
      have hz : ((x.1, true) : B.Pos × Bool) = B.endpoint (P.1, σ.1) := Prod.ext rfl hsnd.symm
      have hPeq : B.pairAt B' (x.1, true) (x.2.1, x.2.2) = P ∧
          B.slotAt B' (x.1, true) (x.2.1, x.2.2) = σ := by
        rw [hz]; simp [x, pairAt, slotAt]
      have hx : B.Matched B' x := by
        show B.side (x.1, true) = _
        rw [hz]; exact hσ
      have hx' : B.Matched B' (B.shift B' x) := by
        refine (B.matched_shift_iff B' x).2 ((B.isEqualAt_opposite B' _ _).1 ?_)
        rwa [hPeq.1, hPeq.2]
      exact ⟨.inl ⟨x, hx, hx'⟩, Subtype.ext hPeq.1⟩
    · obtain ⟨hiff, -⟩ := B.single_spec B' hσ hσ'
      by_cases hsnd : (B.endpoint (P.1, σ.1)).2 = true
      · let x : B.Point B' := ((B.endpoint (P.1, σ.1)).1, (B'.endpoint (P.2, σ.2)).1,
          (B'.endpoint (P.2, σ.2)).2)
        have hz : ((x.1, true) : B.Pos × Bool) = B.endpoint (P.1, σ.1) := Prod.ext rfl hsnd.symm
        have hPeq : B.pairAt B' (x.1, true) (x.2.1, x.2.2) = P ∧
            B.slotAt B' (x.1, true) (x.2.1, x.2.2) = σ := by
          rw [hz]; simp [x, pairAt, slotAt]
        have hx : B.Matched B' x := by
          show B.side (x.1, true) = _
          rw [hz]; exact hσ
        refine ⟨.inr (.inl ⟨x, hx, fun h => hσ' ?_, ?_⟩), Subtype.ext hPeq.1⟩
        · have := (B.isEqualAt_opposite B' _ _).2 ((B.matched_shift_iff B' x).1 h)
          rwa [hPeq.1, hPeq.2] at this
        · show B.coeffAt B' _ _ = 1
          rw [hPeq.1, hPeq.2]
          exact hiff.1 hP
      · let x : B.Point B' := ((B.endpoint (P.1, σ.1)).1, (B'.endpoint (P.2, σ.2)).1,
          !(B'.endpoint (P.2, σ.2)).2)
        have hz : ((x.1, false) : B.Pos × Bool) = B.endpoint (P.1, σ.1) :=
          Prod.ext rfl (by simpa using hsnd)
        have hz' : ((x.2.1, !x.2.2) : B'.Pos × Bool) = B'.endpoint (P.2, σ.2) :=
          Prod.ext rfl (Bool.not_not _)
        have hPeq : B.pairAt B' (x.1, false) (x.2.1, !x.2.2) = P ∧
            B.slotAt B' (x.1, false) (x.2.1, !x.2.2) = σ := by
          rw [hz, hz']; simp [pairAt, slotAt]
        have hx : B.Matched B' x := (B.matched_iff_behind B' x).2 (by rw [hz, hz']; exact hσ)
        refine ⟨.inr (.inr ⟨x, hx, fun h => hσ' ?_, ?_⟩), Subtype.ext hPeq.1⟩
        · have := (B.isEqualAt_opposite B' _ _).2 ((B.matched_shift_symm_iff B' x).1 h)
          rwa [hPeq.1, hPeq.2] at this
        · show B.coeffAt B' _ _ = 1
          rw [hPeq.1, hPeq.2]
          exact hiff.1 hP

/-- The classes are the interleaved pairs, the steps and the classes at ends of runs. -/
theorem card_classPair : Nat.card (ClassPair (B.pattern B')) =
    Nat.card (B.CrossingPair B') +
      (Nat.card {x // B.Matched B' x ∧ B.Matched B' (B.shift B' x)} +
        (Nat.card {x // B.Matched B' x ∧ ¬ B.Matched B' (B.shift B' x) ∧
            (B.runSystem B').zeroEnd x} +
          Nat.card {x // B.Matched B' x ∧ ¬ B.Matched B' ((B.shift B').symm x) ∧
            (B.runSystem B').zeroStart x})) := by
  classical
  rw [← Nat.card_sum, ← Nat.card_sum,
    Nat.card_eq_of_bijective _ (B.bijective_pairOfPlace B')]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun P _ => ?_
  by_cases h : HasClass (B.pattern B' P) <;> by_cases h' : ∃ σ, B.IsEqualAt B' P σ
  · have : ¬ ∀ σ, ¬ B.IsEqualAt B' P σ := fun hh => h'.elim hh
    rw [if_pos h, if_neg (fun hh => this hh.2), if_pos ⟨h, h'⟩]
  · have : ∀ σ, ¬ B.IsEqualAt B' P σ := not_exists.1 h'
    simp [h, this]
  · simp [h]
  · simp [h]

variable {B B'} {N : TypeD (B.Pos × Fin n)} {N' : TypeD (B'.Pos × Fin n')}

/-- The dimension of the homology of the morphisms between two arc systems. -/
theorem finrank_morphismHomology (hN : B.IsDefined N) (hN' : B'.IsDefined N') :
    Module.finrank (ZMod 2) (homology (morphismDiff N N')) =
      (Nat.card (B.CrossingPair B') + Nat.card (B.runSystem B').LinkedStart) * (n * n') +
        2 * ∑ᶠ c, Module.finrank (ZMod 2) ((B.runSystem B').fixed c) := by
  classical
  set R := B.runSystem B' with hR
  have : Fintype R.FreeStart := Fintype.ofFinite _
  have : Fintype R.MatchedCycle := Fintype.ofFinite _
  have hcomm := morphismCoords_diff hN hN'
  have hc : (squareDiff (Value n n') (B.pattern B')).comp (diagonalMap B B') = 0 := by
    refine LinearMap.ext fun v => ?_
    have h := congrArg (morphismCoords hN hN') (congrFun (congrArg DFunLike.coe
      (morphismDiff_comp_self N N')) ((morphismCoords hN hN').symm (v, 0)))
    rw [LinearMap.comp_apply, hcomm, hcomm, LinearEquiv.apply_symm_apply] at h
    simpa [coneMap] using congrArg Prod.snd h
  have key := finrank_homology_squares_add (B.pattern B') (B.isPattern_pattern B')
    (diagonalMap B B') hc
  rw [finrank_homology_congr (V := morphisms N N') (morphismCoords hN hN')
    (morphismDiff N N') (coneMap (diagonalMap B B') (squareDiff (Value n n') (B.pattern B'))) hcomm]
  have hker : Module.finrank (ZMod 2) (LinearMap.ker (B.classMap B')) =
      Nat.card R.FreeStart * (n * n') + ∑ c, Module.finrank (ZMod 2) (R.fixed c) := by
    rw [(B.diagonalKernelEquiv B').finrank_eq, R.finrank_compatible]
    simp [Module.finrank_matrix, Nat.card_eq_fintype_card]
  have hpoint : Nat.card (B.PairPoint B') = Nat.card {x // B.Matched B' x} := by
    refine Nat.card_eq_of_bijective
      (fun x => ⟨(x.1.1, x.1.2, (B.exists_matched B' x).choose),
        (B.exists_matched B' x).choose_spec⟩) ⟨fun x y h => ?_, ?_⟩
    · simp only [Subtype.mk.injEq, Prod.mk.injEq] at h
      exact Subtype.ext (Prod.ext h.1 h.2.1)
    · rintro ⟨⟨i, j, b⟩, h⟩
      refine ⟨⟨(i, j), B.idem_eq_of_matched B' h⟩, Subtype.ext ?_⟩
      exact congrArg (fun c => (i, j, c)) (B.eq_of_matched B'
        (B.exists_matched B' ⟨(i, j), B.idem_eq_of_matched B' h⟩).choose_spec h)
  rw [show LinearMap.ker ((squareProj (Value n n') (B.pattern B')).comp (diagonalMap B B')) =
    LinearMap.ker (B.classMap B') from rfl, hker] at key
  simp only [Module.finrank_pi_fintype, Module.finrank_matrix, Module.finrank_self,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
    ← Nat.card_eq_fintype_card, Nat.card_fin] at key
  have h₁ : Nat.card (B.PairPoint B') =
      Nat.card {x // B.Matched B' x ∧ B.Matched B' (B.shift B' x)} +
        Nat.card {x // B.Matched B' x ∧ ¬ B.Matched B' ((B.shift B').symm x)} :=
    hpoint.trans R.card_matched
  have h₂ := B.card_classPair B'
  rw [← hR] at h₂
  have h₃ : Nat.card {x // B.Matched B' x ∧ ¬ B.Matched B' (B.shift B' x) ∧ R.zeroEnd x} +
      Nat.card {x // B.Matched B' x ∧ ¬ B.Matched B' ((B.shift B').symm x) ∧ R.zeroStart x} +
      2 * Nat.card R.FreeStart =
      Nat.card {x // B.Matched B' x ∧ ¬ B.Matched B' ((B.shift B').symm x)} +
        Nat.card R.LinkedStart := R.card_ends_add_free
  rw [finsum_eq_sum_of_fintype]
  rw [h₁, h₂] at key
  have h₄ := congrArg (· * (n * n')) h₃
  simp only [add_mul, mul_assoc] at h₄ key ⊢
  omega

end ArcSystem

end BorderedFloer.CurvePairing
