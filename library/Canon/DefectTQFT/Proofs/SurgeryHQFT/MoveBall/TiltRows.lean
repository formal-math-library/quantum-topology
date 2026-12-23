/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.TiltOrder

/-!
# Rows of a drawing with turns from tables of its branches

A branch is named by the place its cell misses, the number of its leg and whether it is the first
branch of the leg.  So a row is a table of such names, and which branches cross a height is told
by finitely many numbers of the plan, with a lower bound on the peaks of the turns.  Which of two
branches is left of the other is a statement about the plan alone.

## Main definitions

* `DefectTQFT.MoveBall.PatternPlan.tiltKey`, `DefectTQFT.MoveBall.PatternPlan.branchAt`: names and
  branches.
* `DefectTQFT.MoveBall.PatternPlan.KeyCrosses`, `DefectTQFT.MoveBall.PatternPlan.KeyAvoids`: a
  named branch crosses or avoids a height, in numbers.
* `DefectTQFT.MoveBall.PatternPlan.IsLeftOn`: one named branch is left of another at the heights
  of a set.

## Main results

* `DefectTQFT.MoveBall.PatternPlan.isRowOf_keys`,
  `DefectTQFT.MoveBall.PatternPlan.row_word_keys`: the rows and their words.
-/

open Set Function CategoryTheory MonoidalCategory RibbonGraphB
open DefectTQFT.MoveBall (Bands EndTurns)

universe v u

noncomputable section

namespace DefectTQFT.MoveBall.PatternPlan

open DualModel (leg)

variable (plan : PatternPlan) (P : Finset (Fin 5)) (i : Bool)

/-- A name of a branch of a side: a cell of the side, a leg, and the first branch or, of a leg
that turns, the second. -/
def IsBranchKey (x : Fin 5 × Fin 4 × Bool) : Prop :=
  x.1 ∈ sideSet P i ∧ (x.2.2 = false → plan.IsTurned x.1 x.2.1)

/-- The parameters of a named branch, without the cut. -/
def keyTimes (x : Fin 5 × Fin 4 × Bool) : Set ℝ :=
  {u | u ∈ Icc (0 : ℝ) 1 ∧
    if x.2.2 then u ≤ plan.turnTime x.1 x.2.1 else plan.turnTime x.1 x.2.1 ≤ u}

/-- The place in the plane of a point of a named branch. -/
def keyPlane (x : Fin 5 × Fin 4 × Bool) (u : ℝ) : ℝ × ℝ :=
  ((plan.cellSpace x.1 (leg x.2.1 u)).1, (plan.cellSpace x.1 (leg x.2.1 u)).2.1)

/-- The height of a named leg above the middle level of its cell, towards its face. -/
def keyHeight (x : Fin 5 × Fin 4 × Bool) (z : ℝ) : ℝ :=
  plan.slotSign x.1 x.2.1 * (z - middleLevel (plan.places.symm x.1))

/-- The end of a named leg above the middle level of its cell, towards its face. -/
def keyEnd (x : Fin 5 × Fin 4 × Bool) : ℝ :=
  plan.keyHeight x (plan.endLevel P i x.1 x.2.1)

/-- The half height of the coupon of a named leg. -/
def keyRate (x : Fin 5 × Fin 4 × Bool) : ℝ :=
  |plan.couponRate (plan.places.symm x.1)| / 1000

/-- **A named branch crosses a height**: strictly between its ends, a turn at most `p` from the
middle level, or at the cut of the last branch to a face between the sides. -/
def KeyCrosses (p : Fin 5 → Fin 4 → ℝ) (z : ℝ) (x : Fin 5 × Fin 4 × Bool) : Prop :=
  (if x.2.2 then
      (¬ plan.IsTurned x.1 x.2.1 ∧ plan.keyRate x < plan.keyHeight x z ∧
          plan.keyHeight x z < plan.keyEnd P i x) ∨
        (plan.IsTurned x.1 x.2.1 ∧ plan.keyRate x < -plan.keyHeight x z ∧
          -plan.keyHeight x z < p x.1 x.2.1)
    else -p x.1 x.2.1 < plan.keyHeight x z ∧ plan.keyHeight x z < plan.keyEnd P i x) ∨
  (z = plan.endLevel P i x.1 x.2.1 ∧ x.1.succAbove x.2.1 ∉ sideSet P i ∧
    (x.2.2 = true ↔ ¬ plan.IsTurned x.1 x.2.1))

/-- **A named branch avoids a height**: the height is beyond its ends, the peaks of the turns
being at most `1 / 160`. -/
def KeyAvoids (p : Fin 5 → Fin 4 → ℝ) (z : ℝ) (x : Fin 5 × Fin 4 × Bool) : Prop :=
  if x.2.2 then
    (¬ plan.IsTurned x.1 x.2.1 ∧
        ((plan.keyHeight x z < plan.keyRate x ∧ plan.keyHeight x z < plan.keyEnd P i x) ∨
          (plan.keyEnd P i x < plan.keyHeight x z ∧ plan.keyRate x < plan.keyHeight x z))) ∨
      (plan.IsTurned x.1 x.2.1 ∧
        ((-plan.keyHeight x z < plan.keyRate x ∧ -plan.keyHeight x z < p x.1 x.2.1) ∨
          (1 / 160 < -plan.keyHeight x z ∧ plan.keyRate x < -plan.keyHeight x z)))
  else (plan.keyHeight x z < -(1 / 160) ∧ plan.keyHeight x z < plan.keyEnd P i x) ∨
    (plan.keyEnd P i x < plan.keyHeight x z ∧ -p x.1 x.2.1 < plan.keyHeight x z)

variable {plan}

/-- **One named branch is left of another** at the heights of a set. -/
def IsLeftOn (ht : plan.IsTurning) (I : Set ℝ) (x y : Fin 5 × Fin 4 × Bool) : Prop :=
  ∀ u ∈ plan.keyTimes x, ∀ u' ∈ plan.keyTimes y, plan.legZ x.1 x.2.1 u ∈ I →
    plan.legZ x.1 x.2.1 u = plan.legZ y.1 y.2.1 u' →
      (bands ht).along (plan.legZ x.1 x.2.1 u) (plan.keyPlane x u - plan.keyPlane y u') < 0

theorem IsLeftOn.mono {ht : plan.IsTurning} {I J : Set ℝ} {x y : Fin 5 × Fin 4 × Bool}
    (h : plan.IsLeftOn ht J x y) (hI : I ⊆ J) : plan.IsLeftOn ht I x y :=
  fun u hu u' hu' hz => h u hu u' hu' (hI hz)

variable {P i} (ho : ∀ m, plan.places m ∈ P ↔ layerSide m = false) (σ : Bool)

/-- The leg with a name. -/
def legAt {k : Fin 5} (hk : k ∈ sideSet P i) (j : Fin 4) :
    Fin ((squeezedCells plan.isTilt_tiltMap ho).system σ i).card × Fin 4 :=
  (((sideSet P i).orderIsoOfFin rfl).symm ⟨k, hk⟩, j)

theorem missed_legAt {k : Fin 5} (hk : k ∈ sideSet P i) (j : Fin 4) :
    missed P i (legAt ho σ hk j).1 = k := by
  rw [legAt, missed, ← Finset.coe_orderIsoOfFin_apply]
  exact congrArg Subtype.val (OrderIso.apply_symm_apply _ _)

/-- The name of a branch. -/
def tiltKey (a : TiltIndex ho σ i) : Fin 5 × Fin 4 × Bool :=
  (missed P i (tiltLeg ho a).1, (tiltLeg ho a).2, a.isLeft)

theorem tiltKey_injective : Function.Injective (tiltKey (i := i) ho σ) := by
  intro a b e
  obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
  obtain ⟨e₂, e₃⟩ := Prod.ext_iff.1 e₂
  have hleg : tiltLeg ho a = tiltLeg ho b := Prod.ext ((missed P i).injective e₁) e₂
  rcases a with a | a <;> rcases b with b | b <;> simp [tiltKey] at e₃ <;>
    simp only [tiltLeg, Sum.elim_inl, Sum.elim_inr, id_eq] at hleg
  · rw [hleg]
  · rw [Subtype.ext hleg]

theorem isBranchKey_tiltKey (a : TiltIndex ho σ i) : plan.IsBranchKey P i (tiltKey ho σ a) := by
  refine ⟨missed_mem P i _, fun h => ?_⟩
  rcases a with a | a
  · simp [tiltKey] at h
  · exact a.2

/-- **The branch with a name.** -/
def branchAt {x : Fin 5 × Fin 4 × Bool} (hx : plan.IsBranchKey P i x) : TiltIndex ho σ i :=
  if h : x.2.2 = true then Sum.inl (legAt ho σ hx.1 x.2.1)
  else Sum.inr ⟨legAt ho σ hx.1 x.2.1, by
    rw [missed_legAt]; exact hx.2 (Bool.eq_false_iff.2 h)⟩

theorem tiltKey_branchAt {x : Fin 5 × Fin 4 × Bool} (hx : plan.IsBranchKey P i x) :
    tiltKey ho σ (branchAt ho σ hx) = x := by
  obtain ⟨k, j, b⟩ := x
  cases b <;>
    exact Prod.ext (missed_legAt ho σ hx.1 j) (Prod.ext rfl rfl)

theorem eq_branchAt {a : TiltIndex ho σ i} {x : Fin 5 × Fin 4 × Bool}
    (hx : plan.IsBranchKey P i x) (h : tiltKey ho σ a = x) : a = branchAt ho σ hx :=
  tiltKey_injective ho σ (h.trans (tiltKey_branchAt ho σ hx).symm)

variable {σ} {ht : plan.IsTurning} {E : EndTurns}
  {cut : Fin ((squeezedCells plan.isTilt_tiltMap ho).system σ i).card × Fin 4 → ℝ}
  (hc : plan.IsCoreTilt) (hs : plan.IsSteep) (hrun : IsRunning ho σ i cut)

include hrun in
/-- The direction of a leg that does not turn is towards its face, of one that turns away. -/
theorem outward_outgoing_tiltKey (a : TiltIndex ho σ i) :
    (plan.IsTurned (tiltKey ho σ a).1 (tiltKey ho σ a).2.1 →
      outward (((squeezedCells plan.isTilt_tiltMap ho).system σ i).outgoing (tiltLeg ho a)) =
        -plan.slotSign (tiltKey ho σ a).1 (tiltKey ho σ a).2.1) ∧
    (¬ plan.IsTurned (tiltKey ho σ a).1 (tiltKey ho σ a).2.1 →
      outward (((squeezedCells plan.isTilt_tiltMap ho).system σ i).outgoing (tiltLeg ho a)) =
        plan.slotSign (tiltKey ho σ a).1 (tiltKey ho σ a).2.1) := by
  obtain ⟨h₁, h₀⟩ := slotSign_eq_outgoing ho hrun (tiltLeg ho a)
  exact ⟨fun h => by rw [show (tiltKey ho σ a).2.1 = (tiltLeg ho a).2 from rfl,
      show (tiltKey ho σ a).1 = missed P i (tiltLeg ho a).1 from rfl, h₁ h, neg_neg],
    fun h => (h₀ h).symm⟩

section Drawing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {d : ((squeezedCells plan.isTilt_tiltMap ho).system σ i).DualData C} {A B : Boundary C}
  (h : ((squeezedCells plan.isTilt_tiltMap ho).system σ i).IsDrawnBy
    ((bands ht).shape.turnedRead E) cut d A B)

include hc hs h in
theorem keyTimes_of_tiltTimes (a : TiltIndex ho σ i) {u : ℝ} (hu : u ∈ tiltTimes ho cut a) :
    u ∈ plan.keyTimes (tiltKey ho σ a) := by
  refine ⟨(tiltTimes_subset ho hc hs h a hu).1, ?_⟩
  rcases a with c | c
  · exact hu.2.trans (min_le_left _ _)
  · exact hu.1

variable [RightRigidCategory C] {p : Fin 5 → Fin 4 → ℝ}
  (hp : ∀ k ∈ sideSet P i, ∀ j, plan.IsTurned k j →
    p k j ≤ plan.loopHeight k j (plan.turnTime k j))

omit [RightRigidCategory C] in
include hc hs hrun h in
/-- The ends of a branch above the middle level of its cell, towards its face. -/
theorem keyHeight_tiltEnds (a : TiltIndex ho σ i) :
    let x := tiltKey ho σ a
    (¬ plan.IsTurned x.1 x.2.1 →
      plan.keyHeight x (tiltEnds ho cut a).1 = plan.keyRate x ∧
        plan.keyHeight x (tiltEnds ho cut a).2 = plan.keyEnd P i x) ∧
    (plan.IsTurned x.1 x.2.1 →
      if x.2.2 then plan.keyHeight x (tiltEnds ho cut a).1 = -plan.keyRate x ∧
        plan.keyHeight x (tiltEnds ho cut a).2 =
          -plan.loopHeight x.1 x.2.1 (plan.turnTime x.1 x.2.1)
      else plan.keyHeight x (tiltEnds ho cut a).1 =
          -plan.loopHeight x.1 x.2.1 (plan.turnTime x.1 x.2.1) ∧
        plan.keyHeight x (tiltEnds ho cut a).2 = plan.keyEnd P i x) := by
  intro x
  obtain ⟨hT, hS⟩ := outward_outgoing_tiltKey ho hrun a
  have hsq := plan.slotSign_mul_self x.1 x.2.1
  rcases a with c | c
  · refine ⟨fun hn => ?_, fun hn => ?_⟩
    · rw [tiltEnds_inl_straight ho hc hs hrun h (c := c) hn]
      have e := hS hn
      simp only [keyHeight, keyRate, keyEnd, x, tiltKey, tiltLeg, Sum.elim_inl, id_eq] at e hsq ⊢
      rw [e]
      exact ⟨by rw [add_sub_cancel_left]; linear_combination (|plan.couponRate
        (plan.places.symm (missed P i c.1))| / 1000) * hsq, trivial⟩
    · rw [tiltEnds_inl_turned ho hc hs hrun (c := c) hn]
      have e := hT hn
      simp only [keyHeight, keyRate, x, tiltKey, tiltLeg, Sum.elim_inl, id_eq, Sum.isLeft_inl,
        if_true] at e hsq ⊢
      rw [e]
      constructor <;> rw [add_sub_cancel_left]
      · linear_combination -(|plan.couponRate
          (plan.places.symm (missed P i c.1))| / 1000) * hsq
      · linear_combination -(plan.loopHeight (missed P i c.1) c.2
          (plan.turnTime (missed P i c.1) c.2)) * hsq
  · refine ⟨fun hn => absurd c.2 hn, fun hn => ?_⟩
    rw [tiltEnds_inr ho hrun]
    have e := hT hn
    simp only [keyHeight, keyEnd, x, tiltKey, tiltLeg, Sum.elim_inr, Sum.isLeft_inr,
      Bool.false_eq_true, if_false] at e hsq ⊢
    rw [e, add_sub_cancel_left]
    exact ⟨by linear_combination -(plan.loopHeight (missed P i c.1.1) c.1.2
      (plan.turnTime (missed P i c.1.1) c.1.2)) * hsq, trivial⟩

omit [RightRigidCategory C] h in
/-- Between two heights towards the face is between the heights. -/
theorem mem_Ioo_of_keyHeight {x : Fin 5 × Fin 4 × Bool} {z a b : ℝ}
    (h₀ : min (plan.keyHeight x a) (plan.keyHeight x b) < plan.keyHeight x z)
    (h₁ : plan.keyHeight x z < max (plan.keyHeight x a) (plan.keyHeight x b)) :
    z ∈ Ioo (min a b) (max a b) := by
  simp only [keyHeight] at h₀ h₁
  simp only [min_lt_iff, lt_max_iff, mem_Ioo] at h₀ h₁ ⊢
  rcases (abs_eq zero_le_one).1 (plan.abs_slotSign x.1 x.2.1) with e | e <;> rw [e] at h₀ h₁ <;>
    rcases h₀ with h₀ | h₀ <;> rcases h₁ with h₁ | h₁ <;>
    first
      | (exfalso; linarith)
      | exact ⟨Or.inl (by linarith), Or.inr (by linarith)⟩
      | exact ⟨Or.inr (by linarith), Or.inl (by linarith)⟩

omit [RightRigidCategory C] h in
/-- Beyond two heights towards the face is beyond the heights. -/
theorem notMem_of_keyHeight {x : Fin 5 × Fin 4 × Bool} {z a b : ℝ}
    (h₀ : (plan.keyHeight x z < plan.keyHeight x a ∧ plan.keyHeight x z < plan.keyHeight x b) ∨
      (plan.keyHeight x a < plan.keyHeight x z ∧ plan.keyHeight x b < plan.keyHeight x z)) :
    z < min a b ∨ max a b < z := by
  simp only [keyHeight] at h₀
  simp only [lt_min_iff, max_lt_iff]
  rcases (abs_eq zero_le_one).1 (plan.abs_slotSign x.1 x.2.1) with e | e <;> rw [e] at h₀ <;>
    rcases h₀ with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩ <;>
    first
      | exact Or.inl ⟨by linarith, by linarith⟩
      | exact Or.inr ⟨by linarith, by linarith⟩

include hc hs hrun h hp in
/-- **The numbers of a crossing.** -/
theorem crosses_key (a : TiltIndex ho σ i) {z : ℝ}
    (hz : plan.KeyCrosses P i p z (tiltKey ho σ a)) :
    (tiltBranch ho hc hs hrun h a).Crosses (columnLevel z) := by
  obtain ⟨hS, hT⟩ := keyHeight_tiltEnds ho hc hs hrun h a
  rcases hz with hz | ⟨rfl, hout, hlast⟩
  · refine crosses_tilt ho hc hs hrun h a ?_
    by_cases hn : plan.IsTurned (tiltKey ho σ a).1 (tiltKey ho σ a).2.1
    · have hpk := hp (tiltKey ho σ a).1 (missed_mem P i (tiltLeg ho a).1) _ hn
      have e := hT hn
      cases hb : (tiltKey ho σ a).2.2 <;>
        simp only [hb, hn, not_true, false_and, false_or, true_and, Bool.false_eq_true, if_false,
          if_true] at hz e <;>
        refine mem_Ioo_of_keyHeight (plan := plan) (x := tiltKey ho σ a) ?_ ?_ <;>
        rw [e.1, e.2] <;> simp only [min_lt_iff, lt_max_iff]
      · exact Or.inl (by linarith [hz.1])
      · exact Or.inr hz.2
      · exact Or.inr (by linarith [hz.2])
      · exact Or.inl (by linarith [hz.1])
    · obtain ⟨e₁, e₂⟩ := hS hn
      have hl : (tiltKey ho σ a).2.2 = true := by
        rcases a with c | c
        · rfl
        · exact (hn c.2).elim
      rw [if_pos hl] at hz
      obtain ⟨-, z₀, z₁⟩ := hz.resolve_right fun e => hn e.1
      refine mem_Ioo_of_keyHeight (plan := plan) (x := tiltKey ho σ a) ?_ ?_ <;> rw [e₁, e₂] <;>
        simp only [min_lt_iff, lt_max_iff]
      · exact Or.inl z₀
      · exact Or.inr z₁
  · have hm : ((squeezedCells plan.isTilt_tiltMap ho).system σ i).mate (tiltLeg ho a) = none :=
      dif_neg hout
    obtain ⟨b, hb, hbl, hcr⟩ := crosses_tilt_cut ho hc hs hrun h hm
    obtain rfl : b = a := by
      refine tiltKey_injective ho σ (Prod.ext (by simp [tiltKey, hb]) (Prod.ext ?_ ?_))
      · simp [tiltKey, hb]
      · exact Bool.eq_iff_iff.2 (hbl.trans hlast.symm)
    exact hcr

include hc hs hrun h hp in
/-- **The numbers of an avoided height.** -/
theorem notMem_key (a : TiltIndex ho σ i) {z : ℝ}
    (hz : plan.KeyAvoids P i p z (tiltKey ho σ a)) :
    columnLevel z ∉ Icc (tiltBranch ho hc hs hrun h a).bottom
      (tiltBranch ho hc hs hrun h a).top := by
  refine notMem_tilt ho hc hs hrun h a (notMem_of_keyHeight (plan := plan) (x := tiltKey ho σ a) ?_)
  obtain ⟨hS, hT⟩ := keyHeight_tiltEnds ho hc hs hrun h a
  by_cases hn : plan.IsTurned (tiltKey ho σ a).1 (tiltKey ho σ a).2.1
  · have hpk := hp (tiltKey ho σ a).1 (missed_mem P i (tiltLeg ho a).1) _ hn
    have hup := loopHeight_turnTime_le hc hs hn
    have e := hT hn
    revert hz e
    rw [KeyAvoids]
    cases (tiltKey ho σ a).2.2 <;> simp only [hn, not_true, false_and, false_or, true_and,
      Bool.false_eq_true, if_false, if_true] <;>
      rintro (⟨z₀, z₁⟩ | ⟨z₀, z₁⟩) ⟨e₁, e₂⟩ <;> rw [e₁, e₂] <;>
      first
        | exact Or.inl ⟨by linarith, by linarith⟩
        | exact Or.inr ⟨by linarith, by linarith⟩
  · obtain ⟨e₁, e₂⟩ := hS hn
    have hl : (tiltKey ho σ a).2.2 = true := by
      rcases a with c | c
      · rfl
      · exact absurd c.2 hn
    rw [KeyAvoids, if_pos hl] at hz
    rw [e₁, e₂]
    rcases (hz.resolve_right fun e => hn e.1).2 with ⟨z₀, z₁⟩ | ⟨z₀, z₁⟩
    · exact Or.inl ⟨z₀, z₁⟩
    · exact Or.inr ⟨z₁, z₀⟩

variable (hseen : ∀ c, ∀ u ∈ ((squeezedCells plan.isTilt_tiltMap ho).system σ i).legTimes cut c,
  ((bands ht).shape.turnedRead E (plan.cellSpace (missed P i c.1) (leg c.2 u))).2.1 =
    (bands ht).shape.sidePlace (plan.cellSpace (missed P i c.1) (leg c.2 u)))

include hc hs hrun h hp hseen in
/-- **The row of a table**: the named branches cross the height, the others avoid it, and
neighbours are in order. -/
theorem isRowOf_keys {z : ℝ} (hz : z ∈ Icc (1 / 4 : ℝ) (15 / 4)) {n : ℕ}
    (T : Fin n → Fin 5 × Fin 4 × Bool) (hT : ∀ a, plan.IsBranchKey P i (T a))
    (hcross : ∀ a, plan.KeyCrosses P i p z (T a))
    (hoff : ∀ x, plan.IsBranchKey P i x → x ∉ range T → plan.KeyAvoids P i p z x)
    (hadj : ∀ a a' : Fin n, a.1 + 1 = a'.1 → plan.IsLeftOn ht {z} (T a) (T a')) :
    h.drawing.IsRowOf (columnLevel z)
      (tiltBranch ho hc hs hrun h ∘ fun a => branchAt ho σ (hT a)) := by
  have hcr : ∀ a, (tiltBranch ho hc hs hrun h (branchAt ho σ (hT a))).Crosses (columnLevel z) :=
    fun a => crosses_key ho hc hs hrun h hp _ (by rw [tiltKey_branchAt]; exact hcross a)
  refine isRowOf_tilt_of_strictMono ho hc hs hrun h hseen hz _ hcr (fun b hb => ?_) fun v hv => ?_
  swap
  · cases n with
    | zero => exact fun a => a.elim0
    | succ n =>
      refine Fin.strictMono_iff_lt_succ.2 fun a => ?_
      have hl : plan.IsLeftOn ht {z} (tiltKey ho σ (branchAt ho σ (hT a.castSucc)))
          (tiltKey ho σ (branchAt ho σ (hT a.succ))) := by
        simpa only [tiltKey_branchAt] using hadj a.castSucc a.succ (by simp)
      have := hl _ (keyTimes_of_tiltTimes ho hc hs h _ (hv a.castSucc).1) _
        (keyTimes_of_tiltTimes ho hc hs h _ (hv a.succ).1) (hv a.castSucc).2
        ((hv a.castSucc).2.trans (hv a.succ).2.symm)
      simp only [keyPlane, tiltPlane, tiltKey, (hv a.castSucc).2, along_sub] at this ⊢
      linarith
  refine notMem_key ho hc hs hrun h hp b (hoff _ (isBranchKey_tiltKey ho σ b) ?_)
  rintro ⟨a, ha⟩
  exact hb ⟨a, (eq_branchAt ho σ (hT a) ha.symm).symm⟩

include hc hs hrun h in
/-- **The word of the row of a table.** -/
theorem row_word_keys {z : ℝ} {n : ℕ} {T : Fin n → Fin 5 × Fin 4 × Bool}
    {hT : ∀ a, plan.IsBranchKey P i (T a)}
    (hR : h.drawing.IsRowOf (columnLevel z)
      (tiltBranch ho hc hs hrun h ∘ fun a => branchAt ho σ (hT a)))
    {col : Fin 5 → Fin 4 → C}
    (hcol : ∀ c, d.obj c = col (missed P i c.1) c.2) :
    hR.row.word = List.ofFn fun a => (col (T a).1 (T a).2.1, (T a).2.2) := by
  rw [hR.row_word]
  refine congrArg List.ofFn (funext fun a => ?_)
  obtain ⟨hsign, hobj⟩ := sign_tiltBranch ho hc hs hrun h (branchAt ho σ (hT a))
  have e := tiltKey_branchAt ho σ (hT a)
  simp only [tiltKey, Prod.ext_iff] at e
  simp only [comp_apply, hsign, hobj, hcol, e.1, e.2.1, e.2.2]

end Drawing

end DefectTQFT.MoveBall.PatternPlan

end
