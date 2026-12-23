/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.StaticPlan
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.GermPatterns
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.StagedSlabs

/-!
# The germ of a window follows the table

The staged legs of a window, numbered by the rays, follow a plan: rows of the table, integers
that order the legs across at the start, and a list of crossings.  The branches in a row, their
order, the turns and the crossings are then decided on the plan, and each step from one level to
another of the germ is the cup, the cap or the crossing that is decided there.

## Main definitions

* `Cell.WindowPlan`: a plan, with its decidable rows, turns and crossings.
* `Cell.IsPlanned`: staged legs follow a plan.

## Main results

* `Cell.IsPlanned.of_rows`: legs with the rows of the plan follow it.
* `Cell.IsPlanned.isRow`, `joins`, `crossOnce`, `deriv_end_ne_zero`: the steps.
* `Cell.IsPlanned.window_notMem`, `plaque_notMem`: the slabs free of windows and plaques.
-/

open RibbonGraphB RibbonGraphB.Diagram Set
open RibbonGraphB.ScreenShear (state kept moved slopes Turns)
open TangleB.RibbonCat

universe v u

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Cell

/-- A plan for the legs of a window. -/
structure WindowPlan where
  /-- The flip of the table whose rows the legs have. -/
  index : Fin 9
  /-- Whether it is an inverse. -/
  back : Bool
  /-- Places of the legs across at the start. -/
  startPlace : Fin 4 → ℤ
  /-- The crossings: the stage, the leg behind and the leg in front. -/
  crossings : List (ℕ × Fin 4 × Fin 4)

namespace WindowPlan

variable (P : WindowPlan)

/-- The value of a row along a leg. -/
abbrev value (t : ℕ) (j : Fin 4) : ℤ :=
  planValue P.index P.back t j

/-- The height of the state `n` along a leg. -/
def height (n : ℕ) (j : Fin 4) : ℤ :=
  if n % 2 = 0 then P.value n j else P.value (n - 1) j

/-- The place across of the state `n` along a leg. -/
def across : ℕ → Fin 4 → ℤ
  | 0, j => P.startPlace j
  | n + 1, j => if n % 2 = 0 then P.value (n + 1) j else P.value n j

/-- The directions of the branches. -/
def up (j : Fin 4) (m : Fin 3) : Bool :=
  decide (0 < P.height (segState m) j)

/-- The sides of the passes behind the turns. -/
def right (j : Fin 4) (b : Fin 2) : Bool :=
  decide (0 < P.across (![3, 1] b) j)

/-- Whether a branch is there. -/
def IsSegment (p : Fin 4 × Fin 3) : Prop :=
  p.2 = 0 ∨ p.2 = 1 ∧ P.up p.1 0 ≠ P.up p.1 1 ∨ p.2 = 2 ∧ P.up p.1 1 ≠ P.up p.1 2

instance : DecidablePred P.IsSegment := fun _ => inferInstanceAs (Decidable (_ ∨ _))

/-- Whether the branch `p` is left of `q` at the level `n`. -/
def Before (n : ℕ) (p q : Fin 4 × Fin 3) : Prop :=
  outerRank (P.right p.1) n p.2 < outerRank (P.right q.1) n q.2 ∨
    outerRank (P.right p.1) n p.2 = 0 ∧ outerRank (P.right q.1) n q.2 = 0 ∧
      0 < P.height n p.1 * P.height n q.1 ∧
        P.across n p.1 * |P.height n q.1| < P.across n q.1 * |P.height n p.1|

instance (n : ℕ) : DecidableRel (P.Before n) := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

/-- The list `es` is the row at the level `n` of the side `σ`. -/
def IsRowList (σ : Bool) (n : ℕ) (es : List (Fin 4 × Fin 3)) : Prop :=
  n ≤ 4 ∧ (∀ p ∈ es, P.IsSegment p) ∧
    (∀ p, P.IsSegment p → (p ∈ es ↔ reachesLevel (P.up p.1) σ n p.2 = true)) ∧
      es.Pairwise (P.Before n)

instance (σ : Bool) (n : ℕ) (es : List (Fin 4 × Fin 3)) : Decidable (P.IsRowList σ n es) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- The side of the height of a turn. -/
def turnSide (j : Fin 4) (b : Fin 2) : Bool :=
  P.up j b.castSucc

/-- The turn `b` of the leg `j` is on the side `σ` between the levels `n'` and `n`. -/
def TurnsIn (σ : Bool) (n' n : ℕ) (j : Fin 4) (b : Fin 2) : Prop :=
  P.up j b.castSucc ≠ P.up j b.succ ∧ P.turnSide j b = σ ∧
    n' < ![4, 2] b ∧ ![4, 2] b ≤ n

instance (σ : Bool) (n' n : ℕ) (j : Fin 4) (b : Fin 2) : Decidable (P.TurnsIn σ n' n j b) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- No crossing is on the side `σ` between the levels `n'` and `n`. -/
def NoCrossing (σ : Bool) (n' n : ℕ) : Prop :=
  ∀ c ∈ P.crossings, decide (0 < P.height c.1 c.2.1) = σ → c.1 < n' ∨ n ≤ c.1

instance (σ : Bool) (n' n : ℕ) : Decidable (P.NoCrossing σ n' n) :=
  inferInstanceAs (Decidable (∀ _ ∈ _, _ → _))

/-- The turn `b` of the leg `j` is the only event on the side `σ` between the levels `n'` and
`n`. -/
def TurnsOnly (σ : Bool) (n' n : ℕ) (j : Fin 4) (b : Fin 2) : Prop :=
  n' < n ∧ n ≤ 4 ∧ P.TurnsIn σ n' n j b ∧
    (∀ j' b', P.TurnsIn σ n' n j' b' → j' = j ∧ b' = b) ∧ P.NoCrossing σ n' n

instance (σ : Bool) (n' n : ℕ) (j : Fin 4) (b : Fin 2) : Decidable (P.TurnsOnly σ n' n j b) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

/-- The branches before and after the turn `b` of the leg `j`. -/
def turnPair (j : Fin 4) (b : Fin 2) : (Fin 4 × Fin 3) × (Fin 4 × Fin 3) :=
  ((j, if b = 1 ∧ P.up j 0 ≠ P.up j 1 then 1 else 0), (j, b.succ))

/-- The legs of the branches `p` and `q` exchange their order only at the even stages outside the
levels `n'` and `n`, or at the stage `2` with only one of the branches behind the outer turn. -/
def KeepsOrder (n' n : ℕ) (p q : Fin 4 × Fin 3) : Prop :=
  p.1 = q.1 ∨ ∀ c ∈ P.crossings, (c.2 = (p.1, q.1) ∨ c.2 = (q.1, p.1)) →
    c.1 % 2 = 0 ∧ (c.1 + 1 ≤ n' ∨ n ≤ c.1 ∨ c.1 = 2 ∧ ¬(p.2 = 2 ↔ q.2 = 2))

instance (n' n : ℕ) (p q : Fin 4 × Fin 3) : Decidable (P.KeepsOrder n' n p q) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- The branches of `es` keep their order between the levels `n'` and `n` of the side `σ`, as it
is at one of them. -/
def KeepsRow (σ : Bool) (n' n : ℕ) (es : List (Fin 4 × Fin 3)) : Prop :=
  es.Pairwise fun p q => p ≠ q ∧ P.KeepsOrder n' n p q ∧
    (reachesLevel (P.up p.1) σ n p.2 = true ∧ reachesLevel (P.up p.1) σ n' p.2 = true) ∧
    (reachesLevel (P.up q.1) σ n q.2 = true ∧ reachesLevel (P.up q.1) σ n' q.2 = true) ∧
    (P.Before n p q ∨ P.Before n' p q)

instance (σ : Bool) (n' n : ℕ) (es : List (Fin 4 × Fin 3)) :
    Decidable (P.KeepsRow σ n' n es) := by
  unfold KeepsRow
  infer_instance

/-- The neighbours `i` and `j` among `l` and `r` cross between the levels `n'` and `n` of the side
`σ`, where all these branches pass and no other two of them cross: `i` is left of `j` at the lower
level and right of it at the upper one, and their legs have one crossing, which is between the
levels, with `i` in front for `x = true` and behind for `x = false`. -/
def CrossesOnly (σ : Bool) (n' n : ℕ) (l : List (Fin 4 × Fin 3)) (i j : Fin 4 × Fin 3)
    (r : List (Fin 4 × Fin 3)) (x : Bool) : Prop :=
  n' < n ∧ n ≤ 4 ∧
    (∀ p ∈ l ++ (i :: j :: r), P.IsSegment p ∧
      reachesLevel (P.up p.1) σ n p.2 = true ∧ reachesLevel (P.up p.1) σ n' p.2 = true) ∧
    (∀ j' b, ¬P.TurnsIn σ n' n j' b) ∧ P.KeepsRow σ n' n (l ++ i :: r) ∧
    P.KeepsRow σ n' n (l ++ j :: r) ∧ i ≠ j ∧
    (P.Before (if σ then n else n') i j ∧ P.Before (if σ then n' else n) j i) ∧
    ∃ c ∈ P.crossings, (n' ≤ c.1 ∧ c.1 < n) ∧ c.2 = (if x then (j.1, i.1) else (i.1, j.1)) ∧
      ∀ c' ∈ P.crossings, (c'.2 = (i.1, j.1) ∨ c'.2 = (j.1, i.1)) → c' = c

instance (σ : Bool) (n' n : ℕ) (l : List (Fin 4 × Fin 3)) (i j : Fin 4 × Fin 3)
    (r : List (Fin 4 × Fin 3)) (x : Bool) : Decidable (P.CrossesOnly σ n' n l i j r x) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

/-- The slab between the level `n` below and `n'` above is inside all turns and crossings of its
sides that are not further out. -/
def Middle (n n' : ℕ) : Prop :=
  n ≤ 4 ∧ n' ≤ 4 ∧
    (∀ j b, P.up j (Fin.castSucc b) ≠ P.up j b.succ →
      ![4, 2] b ≤ (if P.turnSide j b then n' else n)) ∧
    ∀ c ∈ P.crossings, c.1 < (if decide (0 < P.height c.1 c.2.1) then n' else n)

instance (n n' : ℕ) : Decidable (P.Middle n n') :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

end WindowPlan

variable {C : Type u} [CategoryTheory.Category.{v} C] [CategoryTheory.MonoidalCategory C]
  [CategoryTheory.RightRigidCategory C] {A B : Boundary C} {D : Diagram A B}

/-- **The staged legs follow the plan.** -/
structure IsPlanned (G : StagedGerm D) (P : WindowPlan) : Prop where
  up_eq : ∀ j m, G.up j m = P.up j m
  right_eq : ∀ j b, G.right j b = P.right j b
  slope : ∀ n ≤ 4, ∀ p q, 0 < P.height n p * P.height n q →
    P.across n p * |P.height n q| < P.across n q * |P.height n p| →
      (state G.forms (G.line p) n).2.1 / |(state G.forms (G.line p) n).2.2| <
        (state G.forms (G.line q) n).2.1 / |(state G.forms (G.line q) n).2.2|
  reversed : ∀ p q, p ≠ q → ∀ i, Reversed G.forms (G.line p) (G.line q) i → i < 4 →
    (i, p, q) ∈ P.crossings ∨ (i, q, p) ∈ P.crossings
  front : ∀ c ∈ P.crossings,
    (G.line c.2.1).1 / |kept c.1 (state G.forms (G.line c.2.1) c.1)| <
      (G.line c.2.2).1 / |kept c.1 (state G.forms (G.line c.2.2) c.1)|
  lt_four : ∀ c ∈ P.crossings, c.1 < 4

namespace IsPlanned

variable {G : StagedGerm D} {P : WindowPlan} (hG : IsPlanned G P)
include hG

theorem up_funext (j : Fin 4) : G.up j = P.up j :=
  funext (hG.up_eq j)

theorem right_funext (j : Fin 4) : G.right j = P.right j :=
  funext (hG.right_eq j)

theorem isSegment_iff (p : Fin 4 × Fin 3) : G.IsSegment p ↔ P.IsSegment p := by
  simp only [StagedLegs.IsSegment, WindowPlan.IsSegment, hG.up_eq]

end IsPlanned

/-- The index of a branch, that of the first branch of its leg if it is not there. -/
def branchIndex (G : StagedGerm D) (p : Fin 4 × Fin 3) : G.Index :=
  if h : G.IsSegment p then ⟨p, h⟩ else ⟨(p.1, 0), Or.inl rfl⟩

theorem branchIndex_coe {G : StagedGerm D} {p : Fin 4 × Fin 3} (h : G.IsSegment p) :
    (branchIndex G p).1 = p := by
  simp [branchIndex, h]

theorem branchIndex_eq_iff {G : StagedGerm D} {p : Fin 4 × Fin 3} (h : G.IsSegment p)
    (q : G.Index) : branchIndex G p = q ↔ p = q.1 := by
  rw [Subtype.ext_iff, branchIndex_coe h]

namespace IsPlanned

variable {G : StagedGerm D} {P : WindowPlan} (hG : IsPlanned G P) {σ : Bool} {n n' : ℕ}
include hG

theorem before_imp {p q : Fin 4 × Fin 3} (hn : n ≤ 4) (h : P.Before n p q) :
    outerRank (G.right p.1) n p.2 < outerRank (G.right q.1) n q.2 ∨
      outerRank (G.right p.1) n p.2 = 0 ∧ outerRank (G.right q.1) n q.2 = 0 ∧
        (state G.forms (G.line p.1) n).2.1 / |(state G.forms (G.line p.1) n).2.2| <
          (state G.forms (G.line q.1) n).2.1 / |(state G.forms (G.line q.1) n).2.2| := by
  rw [hG.right_funext, hG.right_funext]
  exact h.imp_right fun h => ⟨h.1, h.2.1, hG.slope n hn _ _ h.2.2.1 h.2.2.2⟩

/-- **A row of the germ.** -/
theorem isRow {es : List (Fin 4 × Fin 3)} (h : P.IsRowList σ n es) :
    G.toGerm.IsRow (G.rowHeight σ n) (es.map (branchIndex G)) := by
  obtain ⟨hn, hseg, hmem, hord⟩ := h
  have hseg' : ∀ p ∈ es, G.IsSegment p := fun p hp => (hG.isSegment_iff p).2 (hseg p hp)
  refine G.isRow σ hn _ (fun q => ?_) (List.pairwise_map.2 ?_)
  · rw [hG.up_funext, ← hmem q.1 ((hG.isSegment_iff _).1 q.2), List.mem_map]
    exact ⟨fun ⟨p, hp, e⟩ => (branchIndex_eq_iff (hseg' p hp) q).1 e ▸ hp,
      fun hq => ⟨q.1, hq, (branchIndex_eq_iff q.2 q).2 rfl⟩⟩
  · refine hord.imp_of_mem fun {p q} hp hq h => ?_
    rw [branchIndex_coe (hseg' p hp), branchIndex_coe (hseg' q hq)]
    exact hG.before_imp hn h

/-- The number of the turn at a stage. -/
theorem turns_iff (j : Fin 4) (i : ℕ) : Turns G.forms (G.line j) i ↔
    ∃ b : Fin 2, i = ![3, 1] b ∧ P.up j b.castSucc ≠ P.up j b.succ := by
  simp only [← hG.up_eq]
  constructor
  · intro hi
    obtain rfl | rfl : i = 1 ∨ i = 3 := by have := hi.1; have := hi.2.1; omega
    exacts [⟨1, rfl, (G.turns_one_iff j).1 hi⟩, ⟨0, rfl, (G.turns_three_iff j).1 hi⟩]
  · rintro ⟨b, rfl, h⟩
    fin_cases b
    exacts [(G.turns_three_iff j).2 h, (G.turns_one_iff j).2 h]

theorem turnSide_eq (j : Fin 4) (b : Fin 2) :
    G.turnSide j (![3, 1] b) = P.turnSide j b := by
  fin_cases b <;> simp [StagedGerm.turnSide, WindowPlan.turnSide, hG.up_eq]

/-- A turn of the germ in a slab is one of the plan. -/
theorem turnsIn {j : Fin 4} {i : ℕ} (hi : Turns G.forms (G.line j) i) (h₁ : n' < i + 1)
    (h₂ : i + 1 ≤ n) (hσ : G.turnSide j i = σ) :
    ∃ b, i = ![3, 1] b ∧ P.TurnsIn σ n' n j b := by
  obtain ⟨b, rfl, hb⟩ := (hG.turns_iff j i).1 hi
  refine ⟨b, rfl, hb, by rw [← hG.turnSide_eq]; exact hσ, ?_⟩
  fin_cases b <;> simp at h₁ h₂ ⊢ <;> omega

/-- **A turn is the join of the branches before and after it.** -/
theorem joins {j : Fin 4} {b : Fin 2} (h : P.TurnsOnly σ n' n j b) {p q : Fin 4 × Fin 3}
    (hpq : (p, q) = P.turnPair j b ∨ (q, p) = P.turnPair j b) {z z' : ℝ} (hz : z < z')
    (hzz : uIcc (G.rowHeight σ n) (G.rowHeight σ n') = Icc z z') :
    G.toGerm.Joins z z' (branchIndex G p) (branchIndex G q)
      ((G.leg j).time (G.turnTime j (![3, 1] b))) := by
  obtain ⟨hlt, hn, ⟨hne, hσ, h₁, h₂⟩, honly, -⟩ := h
  have hi : Turns G.forms (G.line j) (![3, 1] b) := (hG.turns_iff j _).2 ⟨b, rfl, hne⟩
  have e : (![4, 2] b : ℕ) = ![3, 1] b + 1 := by fin_cases b <;> rfl
  refine G.joins hn hlt.le hi ((hG.turnSide_eq j b).trans hσ) (e ▸ h₁) (e ▸ h₂)
    (fun j' i' hi' a a' hs => ?_) ?_ hz hzz
  · obtain ⟨b', rfl, hb'⟩ := hG.turnsIn hi' a a' hs
    obtain ⟨rfl, rfl⟩ := honly j' b' hb'
    exact ⟨rfl, rfl⟩
  have hb : (G.beforeTurn j (![3, 1] b), StagedGerm.afterTurn j (![3, 1] b)) = P.turnPair j b := by
    fin_cases b <;>
      simp [StagedGerm.beforeTurn, StagedGerm.afterTurn, WindowPlan.turnPair, hG.up_eq]
  have hseg : G.IsSegment (P.turnPair j b).1 ∧ G.IsSegment (P.turnPair j b).2 := by
    simp only [hG.isSegment_iff]
    fin_cases b <;> simp at hne <;>
      by_cases h₀ : P.up j 0 = P.up j 1 <;>
      simp_all [WindowPlan.turnPair, WindowPlan.IsSegment]
  rw [← hb] at hpq hseg
  refine hpq.imp (fun e => ?_) fun e => ?_ <;>
    (obtain rfl := congrArg Prod.fst e; obtain rfl := congrArg Prod.snd e;
     exact ⟨branchIndex_coe hseg.1, branchIndex_coe hseg.2⟩)

theorem deriv_end_ne_zero (hn : n ≤ 4) (hlt : n' ≤ n) (h : ∀ j b, ¬P.TurnsIn σ n' n j b)
    (k : G.Index) (s : ℝ) (hs : s = (G.toGerm.branch k).start ∨ s = (G.toGerm.branch k).stop)
    (hm : (G.toGerm.branch k).height s ∈ uIcc (G.rowHeight σ n) (G.rowHeight σ n')) :
    (deriv (D.strand (G.toGerm.branch k).ribbon) s).2.2 ≠ 0 :=
  G.deriv_end_ne_zero hn hlt (fun j i hi a a' hσ => by
    obtain ⟨b, -, hb⟩ := hG.turnsIn hi a a' hσ
    exact h j b hb) k s hs hm

theorem pairwise_leftOn {es : List (Fin 4 × Fin 3)} (hn : n ≤ 4) (hlt : n' ≤ n)
    (hturn : ∀ j b, ¬P.TurnsIn σ n' n j b) (hseg : ∀ p ∈ es, P.IsSegment p)
    (h : P.KeepsRow σ n' n es) :
    (es.map (branchIndex G)).Pairwise fun p q => (G.toGerm.branch p).LeftOn
      (uIcc (G.rowHeight σ n) (G.rowHeight σ n')) (G.toGerm.branch q) := by
  have hseg' : ∀ p ∈ es, G.IsSegment p := fun p hp => (hG.isSegment_iff p).2 (hseg p hp)
  refine List.pairwise_map.2 (h.imp_of_mem fun {p q} hp hq ⟨hne, hkeep, hrp, hrq, hord⟩ => ?_)
  have ep := branchIndex_coe (hseg' p hp)
  have eq := branchIndex_coe (hseg' q hq)
  refine G.leftOn_slab (p := branchIndex G p) (q := branchIndex G q) (fun e => hne ?_) hn hlt
    (fun i hi a a' hσ => ?_) (fun i hi4 hi => ?_) ?_ ?_ ?_
  · rw [← ep, ← eq, e]
  · obtain ⟨b, -, hb⟩ := hG.turnsIn hi a a' hσ
    exact hturn _ b hb
  · rw [ep, eq] at hi
    rcases hkeep with e | hkeep
    · rw [e] at hi
      exact absurd hi.2 (by simp)
    · by_cases hpq : p.1 = q.1
      · rw [hpq] at hi
        exact absurd hi.2 (by simp)
      · rw [ep, eq]
        rcases hG.reversed _ _ hpq i hi hi4 with hc | hc
        exacts [hkeep _ hc (Or.inl rfl), hkeep _ hc (Or.inr rfl)]
  · rintro k (rfl | rfl) <;> rw [ep, hG.up_funext]
    exacts [hrp.1, hrp.2]
  · rintro k (rfl | rfl) <;> rw [eq, hG.up_funext]
    exacts [hrq.1, hrq.2]
  · refine hord.imp (fun h => ?_) fun h => ?_
    · have := G.leftOn_segBranch (hseg' p hp) (hseg' q hq) σ hn (hG.before_imp hn h)
      show (G.segBranch _).LeftOn _ (G.segBranch _)
      rwa [ep, eq]
    · have := G.leftOn_segBranch (hseg' p hp) (hseg' q hq) σ (hlt.trans hn)
        (hG.before_imp (hlt.trans hn) h)
      show (G.segBranch _).LeftOn _ (G.segBranch _)
      rwa [ep, eq]

omit hG in
/-- A plaque in the inner middle is in no slab of one side. -/
theorem plaque_notMem (hn : n ≤ 4) (hlt : n' ≤ n)
    (hc : ∀ c, ∀ q ∈ unitSquare, (D.plaque c q).2.2 ∈ G.band →
      (D.plaque c q).2.2 ∈ Ioo (G.rowHeight false 4) (G.rowHeight true 4))
    (c : Fin D.graph.coupons) (q : ℝ × ℝ) (hq : q ∈ unitSquare) :
    (D.plaque c q).2.2 ∉ uIcc (G.rowHeight σ n) (G.rowHeight σ n') := fun hm => by
  have h := hc c q hq (uIcc_subset_Icc (G.rowHeight_mem σ n) (G.rowHeight_mem σ n') hm)
  obtain ⟨x, hx⟩ : ∃ x, (D.plaque c q).2.2 = G.centre.2 + G.scale.2 * x :=
    ⟨((D.plaque c q).2.2 - G.centre.2) / G.scale.2, by
      rw [mul_div_cancel₀ _ G.scale_pos.ne']
      ring⟩
  rw [hx, G.mem_slab_iff] at hm
  have h₁ := (G.mem_uIcc_level hlt hm).2.1
  simp only [hx, StagedPlaces.rowHeight, StagedPlaces.levelHeight, outward, Bool.false_eq_true,
    if_false, if_true, neg_one_mul, one_mul, mem_Ioo, add_lt_add_iff_left,
    mul_lt_mul_iff_right₀ G.scale_pos] at h
  exact ((G.level_anti hn).trans h₁).not_gt (abs_lt.2 h)

/-- **A crossing of the table is the only event of its slab.** -/
theorem crossOnce {l r : List (Fin 4 × Fin 3)} {i j : Fin 4 × Fin 3} {x : Bool}
    (h : P.CrossesOnly σ n' n l i j r x) {z z' : ℝ}
    (hzz : uIcc (G.rowHeight σ n) (G.rowHeight σ n') = Icc z z')
    (hc : ∀ c, ∀ q ∈ unitSquare, (D.plaque c q).2.2 ∈ G.band →
      (D.plaque c q).2.2 ∈ Ioo (G.rowHeight false 4) (G.rowHeight true 4)) :
    G.toGerm.CrossOnce z z' (l.map (branchIndex G)) (branchIndex G i) (branchIndex G j)
      (r.map (branchIndex G)) x := by
  obtain ⟨hlt, hn, hseg, hturn, hi, hj, hne, -, c, hc₀, -, he, honly⟩ := h
  have hmem : ∀ {p}, p ∈ l ++ (i :: j :: r) → G.IsSegment p := fun hp =>
    (hG.isSegment_iff _).2 (hseg _ hp).1
  have ei := branchIndex_coe (hmem (p := i) (by simp))
  have ej := branchIndex_coe (hmem (p := j) (by simp))
  have key : ∀ {k}, k ∈ [i, j] → P.KeepsRow σ n' n (l ++ k :: r) →
      (l.map (branchIndex G) ++ branchIndex G k :: r.map (branchIndex G)).Pairwise fun p q =>
        (G.toGerm.branch p).LeftOn (Icc z z') (G.toGerm.branch q) := fun {k} hk h => by
    have := hG.pairwise_leftOn hn hlt.le hturn (es := l ++ k :: r) (fun p hp => (hseg p (by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hk hp ⊢
      rcases hk with rfl | rfl <;> rcases hp with hp | hp | hp <;> simp [hp])).1) h
    rw [hzz, List.map_append, List.map_cons] at this
    exact this
  refine ⟨fun k q hq => hzz ▸ plaque_notMem hn hlt.le hc k q hq,
    fun k s hs hm => hG.deriv_end_ne_zero hn hlt.le hturn k s hs (hzz ▸ hm),
    key (by simp) hi, key (by simp) hj, fun s hs s' hs' hm e => ?_⟩
  rw [← hzz] at hm
  have hno : ∀ p : G.Index, ∀ i', Turns G.forms (G.line p.1.1) i' → n' < i' + 1 → i' + 1 ≤ n →
      G.turnSide p.1.1 i' ≠ σ := fun p i' hi' a a' hσ => by
    obtain ⟨b, -, hb⟩ := hG.turnsIn hi' a a' hσ
    exact hturn _ b hb
  have hpq : branchIndex G i ≠ branchIndex G j := fun h => hne (by rw [← ei, h, ej])
  have hij : i.1 ≠ j.1 := by
    have := (G.exists_reversed hpq hn hlt.le (hno _) hs hs' hm e).1
    rwa [ei, ej] at this
  have hf := hG.front c hc₀
  have hrev : ∀ k < 4, Reversed G.forms (G.line i.1) (G.line j.1) k → k = c.1 := fun k hk hr => by
    rcases hG.reversed _ _ hij k hr hk with hc' | hc'
    exacts [congrArg Prod.fst (honly _ hc' (Or.inl rfl)),
      congrArg Prod.fst (honly _ hc' (Or.inr rfl))]
  have h₁ := G.front_iff hpq hn hlt.le (hno _) (i₀ := c.1) (fun k hk hr => hrev k hk (by
    rwa [ei, ej] at hr)) hs hs' hm e
  have hm' : (G.toGerm.branch (branchIndex G j)).height s' ∈
      uIcc (G.rowHeight σ n) (G.rowHeight σ n') := by
    rw [Branch.height, ← e]
    exact hm
  have h₂ := G.front_iff hpq.symm hn hlt.le (hno _) (i₀ := c.1) (fun k hk hr => hrev k hk (by
    rw [ei, ej] at hr
    obtain ⟨a, b⟩ := hr
    exact ⟨by rwa [mul_comm], b.trans_le' (le_of_eq (by ring))⟩)) hs' hs hm' e.symm
  rw [ei, ej] at h₁ h₂
  cases x
  · rw [show c.2.1 = i.1 from congrArg Prod.fst he, show c.2.2 = j.1 from congrArg Prod.snd he]
      at hf
    simpa using h₁.2 hf
  · rw [show c.2.1 = j.1 from congrArg Prod.fst he, show c.2.2 = i.1 from congrArg Prod.snd he]
      at hf
    simpa using h₂.2 hf

/-- **The slab about the middle has no horizontal point** at an end of a branch. -/
theorem deriv_end_ne_zero_middle (h : P.Middle n n') (k : G.Index) (s : ℝ)
    (hs : s = (G.toGerm.branch k).start ∨ s = (G.toGerm.branch k).stop)
    (hm : (G.toGerm.branch k).height s ∈ Icc (G.rowHeight false n) (G.rowHeight true n')) :
    (deriv (D.strand (G.toGerm.branch k).ribbon) s).2.2 ≠ 0 := by
  obtain ⟨hn, hn', hturn, -⟩ := h
  -- the innermost of the two levels bounds a middle, outside it one side is left
  have hout : ∀ (σ : Bool) (a b : ℕ), a ≤ b → b ≤ 4 → (if σ then n' else n) = a →
      ∀ j b', ¬P.TurnsIn σ a b j b' := fun σ a b _ _ e j b' ⟨hne, hσ, h₁, _⟩ => by
    have := hturn j b' hne
    rw [hσ, e] at this
    omega
  have hmid : ∀ j i, Turns G.forms (G.line j) i → i + 1 ≤ max n n' := fun j i hi => by
    obtain ⟨b, rfl, hne⟩ := (hG.turns_iff j i).1 hi
    have := hturn j b hne
    fin_cases b <;> simp at this ⊢ <;> split_ifs at this <;> omega
  rcases le_or_gt ((G.toGerm.branch k).height s) (G.rowHeight true (max n n')) with h₁ | h₁
  · rcases le_or_gt (G.rowHeight false (max n n')) ((G.toGerm.branch k).height s) with h₀ | h₀
    · exact G.deriv_end_ne_zero_middle (max_le hn hn') hmid k s hs ⟨h₀, h₁⟩
    · exact hG.deriv_end_ne_zero (max_le hn hn') (le_max_left _ _)
        (hout false n _ (le_max_left _ _) (max_le hn hn') (if_neg Bool.false_ne_true)) k s hs
        (mem_uIcc.2 (Or.inr ⟨hm.1, h₀.le⟩))
  · exact hG.deriv_end_ne_zero (max_le hn hn') (le_max_right _ _)
      (hout true n' _ (le_max_right _ _) (max_le hn hn') (if_pos rfl)) k s hs
      (mem_uIcc.2 (Or.inl ⟨h₁.le, hm.2⟩))

omit hG in
/-- The height of a point of a slab of one side, scaled. -/
theorem level_mem_of_mem {x : ℝ} (hlt : n' ≤ n)
    (hm : x ∈ uIcc (G.rowHeight σ n) (G.rowHeight σ n')) :
    0 < outward σ * ((x - G.centre.2) / G.scale.2) ∧
      G.level n ≤ |(x - G.centre.2) / G.scale.2| ∧ |(x - G.centre.2) / G.scale.2| ≤ G.level n' :=
  G.mem_uIcc_level hlt (G.mem_slab_iff.1 (by
    rwa [mul_div_cancel₀ _ G.scale_pos.ne', add_sub_cancel]))

omit hG in
/-- **A slab of one side without crossings is off the windows**, which are in the slabs of the
crossings. -/
theorem window_notMem {W : Finset (ℝ × ℝ)}
    (hW : ∀ w ∈ W, ∀ x ∈ Icc w.1 w.2, x ∈ G.band → ∃ c ∈ P.crossings,
      0 < outward (decide (0 < P.height c.1 c.2.1)) * ((x - G.centre.2) / G.scale.2) ∧
        G.level (c.1 + 1) < |(x - G.centre.2) / G.scale.2| ∧
          |(x - G.centre.2) / G.scale.2| < G.level c.1)
    (hlt : n' ≤ n) (h : P.NoCrossing σ n' n) :
    ∀ x ∈ uIcc (G.rowHeight σ n) (G.rowHeight σ n'), ∀ w ∈ W, x ∉ Icc w.1 w.2 :=
  fun x hx w hw hxw => by
    obtain ⟨c, hc, hs, ha, hb⟩ := hW w hw x hxw
      (uIcc_subset_Icc (G.rowHeight_mem σ n) (G.rowHeight_mem σ n') hx)
    obtain ⟨hs', ha', hb'⟩ := level_mem_of_mem hlt hx
    rcases h c hc (StagedGerm.eq_of_outward hs hs') with e | e
    · exact (hb'.trans (G.level_anti e)).not_gt ha
    · exact ((G.level_anti e).trans ha').not_gt hb

omit hG in
/-- **The middle slab is off the windows.** -/
theorem window_notMem_middle {W : Finset (ℝ × ℝ)}
    (hW : ∀ w ∈ W, ∀ x ∈ Icc w.1 w.2, x ∈ G.band → ∃ c ∈ P.crossings,
      0 < outward (decide (0 < P.height c.1 c.2.1)) * ((x - G.centre.2) / G.scale.2) ∧
        G.level (c.1 + 1) < |(x - G.centre.2) / G.scale.2| ∧
          |(x - G.centre.2) / G.scale.2| < G.level c.1)
    (h : P.Middle n n') :
    ∀ x ∈ Icc (G.rowHeight false n) (G.rowHeight true n'), ∀ w ∈ W, x ∉ Icc w.1 w.2 :=
  fun x hx w hw hxw => by
    obtain ⟨c, hc, hs, ha, -⟩ := hW w hw x hxw
      ⟨(G.rowHeight_mem false n).1.trans hx.1, hx.2.trans (G.rowHeight_mem true n').2⟩
    obtain ⟨y, rfl⟩ : ∃ y, x = G.centre.2 + G.scale.2 * y :=
      ⟨(x - G.centre.2) / G.scale.2, by rw [mul_div_cancel₀ _ G.scale_pos.ne']; ring⟩
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ G.scale_pos.ne'] at hs ha
    simp only [StagedPlaces.rowHeight, StagedPlaces.levelHeight, outward, Bool.false_eq_true,
      if_false, if_true, neg_one_mul, one_mul, mem_Icc, add_le_add_iff_left,
      mul_le_mul_iff_right₀ G.scale_pos] at hx
    have hcm := h.2.2.2 c hc
    cases hσ : decide (0 < P.height c.1 c.2.1) <;>
      simp only [hσ, outward, Bool.false_eq_true, if_false, if_true, neg_one_mul, one_mul] at hs hcm
    · rw [abs_of_neg (neg_pos.1 hs)] at ha
      linarith [G.level_anti (Nat.succ_le_of_lt hcm), hx.1]
    · rw [abs_of_pos hs] at ha
      linarith [G.level_anti (Nat.succ_le_of_lt hcm), hx.2]

end IsPlanned

/-- A plan is proper: no value vanishes, and legs with one sign of a kept row exchange their
order at the stages of its crossings only. -/
def WindowPlan.IsProper (P : WindowPlan) : Prop :=
  (∀ t : Fin 5, ∀ j, P.value t j ≠ 0) ∧ (∀ c ∈ P.crossings, c.1 < 4) ∧
    ∀ (i : Fin 4) (p q : Fin 4), p ≠ q → 0 < P.value i p * P.value i q →
      (P.across 1 p * |P.value i q| - P.across 1 q * |P.value i p|) *
          (P.startPlace p * |P.value i q| - P.startPlace q * |P.value i p|) < 0 ∧ i.1 = 0 ∨
        (P.value (i + 1) p * |P.value i q| - P.value (i + 1) q * |P.value i p|) *
          (P.value (i - 1) p * |P.value i q| - P.value (i - 1) q * |P.value i p|) < 0 ∧ i.1 ≠ 0 →
        (i.1, p, q) ∈ P.crossings ∨ (i.1, q, p) ∈ P.crossings

instance (P : WindowPlan) : Decidable P.IsProper :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Two lines exchange their order exactly as their moved values, up to positive factors. -/
theorem reversed_iff_of_smul {g : ℕ → ℝ × ℝ} {v w : ℝ × ℝ × ℝ} {i : ℕ} {a b c : ℝ}
    {kv kw mv mw mv' mw' : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hkv : kept i (state g v i) = a * kv) (hkw : kept i (state g w i) = a * kw)
    (hmv : moved i (state g v i) = b * mv) (hmw : moved i (state g w i) = b * mw)
    (hmv' : moved i (state g v (i + 1)) = c * mv') (hmw' : moved i (state g w (i + 1)) = c * mw') :
    Reversed g v w i ↔ 0 < kv * kw ∧
      (mv' * |kw| - mw' * |kv|) * (mv * |kw| - mw * |kv|) < 0 := by
  have hv : moved i (state g v i) + ScreenShear.gain g v i = c * mv' := by
    rw [← (ScreenShear.moved_state_succ i).1, hmv']
  have hw : moved i (state g w i) + ScreenShear.gain g w i = c * mw' := by
    rw [← (ScreenShear.moved_state_succ i).1, hmw']
  have e : 0 < kept i (state g v i) * kept i (state g w i) ↔ 0 < kv * kw := by
    rw [hkv, hkw, show a * kv * (a * kw) = a * a * (kv * kw) by ring]
    exact mul_pos_iff_of_pos_left (mul_pos ha ha)
  rw [Reversed, e]
  refine and_congr_right fun hk => ?_
  have kv0 : 0 < |kv| := abs_pos.2 (left_ne_zero_of_mul hk.ne')
  have kw0 : 0 < |kw| := abs_pos.2 (right_ne_zero_of_mul hk.ne')
  simp only [slopes, hv, hw]
  simp only [hkv, hkw, hmv, hmw, abs_mul, abs_of_pos ha]
  rw [show (b * mv / (a * |kv|) - b * mw / (a * |kw|)) *
      (c * mv' / (a * |kv|) - c * mw' / (a * |kw|)) =
      b * c / (a * a * (|kv| * |kw|) ^ 2) *
        ((mv' * |kw| - mw' * |kv|) * (mv * |kw| - mw * |kv|)) by field_simp]
  exact ⟨fun h => neg_of_mul_neg_right h (by positivity),
    fun h => mul_neg_of_pos_of_neg (by positivity) h⟩

/-- **Legs with the rows of the plan follow it.** -/
theorem IsPlanned.of_rows {G : StagedGerm D} {P : WindowPlan} (hP : P.IsProper) {ν : ℕ → ℝ}
    (hν : ∀ t ≤ 4, 0 < ν t)
    (hrow : ∀ t < 4, ∀ j, kept t (state G.forms (G.line j) t) = ν t * P.value t j ∧
      moved t (state G.forms (G.line j) (t + 1)) = ν (t + 1) * P.value (t + 1) j ∧
      moved (t + 1) (state G.forms (G.line j) (t + 1)) = ν t * P.value t j)
    (hstart : ∀ p q, p ≠ q → 0 < P.value 0 p * P.value 0 q →
      (P.startPlace p * |P.value 0 q| < P.startPlace q * |P.value 0 p| ↔
        (G.line p).2.1 / |(G.line p).2.2| < (G.line q).2.1 / |(G.line q).2.2|))
    (hfront : ∀ c ∈ P.crossings,
      (G.line c.2.1).1 * |(P.value c.1 c.2.2 : ℝ)| < (G.line c.2.2).1 * |(P.value c.1 c.2.1 : ℝ)|) :
    IsPlanned G P := by
  obtain ⟨hne, hlt4, hrev⟩ := hP
  have hY : ∀ n, 1 ≤ n → n ≤ 4 → ∃ a > 0, ∀ j,
      (state G.forms (G.line j) n).2.1 = a * P.across n j := fun n h₁ h₂ => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rcases Nat.mod_two_eq_zero_or_one m with hm | hm
    · refine ⟨ν (m + 1), hν _ h₂, fun j => ?_⟩
      have := (hrow m (by omega) j).2.1
      simpa [moved, hm, WindowPlan.across] using this
    · refine ⟨ν m, hν _ (by omega), fun j => ?_⟩
      have := (hrow m (by omega) j).2.2
      simpa [moved, hm, WindowPlan.across, Nat.add_mod] using this
  have hH : ∀ n ≤ 4, ∃ a > 0, ∀ j,
      (state G.forms (G.line j) n).2.2 = a * P.height n j := fun n h₂ => by
    rcases n with _ | m
    · refine ⟨ν 0, hν 0 h₂, fun j => ?_⟩
      have := (hrow 0 (by omega) j).1
      simpa [kept, WindowPlan.height] using this
    rcases Nat.mod_two_eq_zero_or_one m with hm | hm
    · refine ⟨ν m, hν _ (by omega), fun j => ?_⟩
      have := (hrow m (by omega) j).2.2
      simpa [moved, hm, WindowPlan.height, Nat.add_mod] using this
    · refine ⟨ν (m + 1), hν _ h₂, fun j => ?_⟩
      have := (hrow m (by omega) j).2.1
      simpa [moved, hm, WindowPlan.height, Nat.add_mod] using this
  have sign : ∀ {a x : ℝ} {z : ℤ} {b : Bool}, 0 < a → x = a * z → 0 < outward b * x →
      b = decide (0 < z) := fun {a x z b} ha e h => by
    rw [e, mul_left_comm] at h
    have h := pos_of_mul_pos_right h ha.le
    cases b <;> simp [outward] at h ⊢
    · exact_mod_cast h.le
    · exact_mod_cast h
  refine ⟨fun j m => ?_, fun j b => ?_, fun n hn p q hpq h => ?_, fun p q hpq i hr hi => ?_,
    fun c hc => ?_, hlt4⟩
  · obtain ⟨a, ha, e⟩ := hH (segState m) (by fin_cases m <;> simp [segState])
    exact sign ha (e j) (G.up_spec j m)
  · obtain ⟨h₀, h₁⟩ := G.right_spec j
    obtain ⟨a, ha, e⟩ := hY (![3, 1] b) (by fin_cases b <;> simp) (by fin_cases b <;> simp)
    refine sign ha (e j) ?_
    fin_cases b
    exacts [h₀, h₁]
  · rcases n with _ | m
    · rcases eq_or_ne p q with rfl | hne'
      · exact absurd h (lt_irrefl _)
      exact (hstart p q hne' (by simpa [WindowPlan.height] using hpq)).1
        (by simpa [WindowPlan.height, WindowPlan.across] using h)
    obtain ⟨a, ha, eY⟩ := hY (m + 1) (by omega) hn
    obtain ⟨b, hb, eH⟩ := hH (m + 1) hn
    have hp : 0 < |(P.height (m + 1) p : ℝ)| :=
      abs_pos.2 (by exact_mod_cast left_ne_zero_of_mul hpq.ne')
    have hq : 0 < |(P.height (m + 1) q : ℝ)| :=
      abs_pos.2 (by exact_mod_cast right_ne_zero_of_mul hpq.ne')
    have hc := (Int.cast_lt (R := ℝ)).2 h
    push_cast at hc
    rw [eY, eY, eH, eH, abs_mul, abs_mul, abs_of_pos hb, div_lt_div_iff₀ (mul_pos hb hp)
      (mul_pos hb hq)]
    calc _ = a * b * (P.across (m + 1) p * |(P.height (m + 1) q : ℝ)|) := by ring
      _ < a * b * (P.across (m + 1) q * |(P.height (m + 1) p : ℝ)|) :=
        mul_lt_mul_of_pos_left hc (mul_pos ha hb)
      _ = _ := by ring
  · have k := fun j => (hrow i hi j).1
    have e₁ := fun j => (hrow i hi j).2.1
    rcases i with _ | m
    · rw [reversed_iff_of_smul (hν 0 hi.le) one_pos (hν 1 (by norm_num)) (k p) (k q)
        (mv := (G.line p).2.1) (mw := (G.line q).2.1) (by simp [moved, state])
        (by simp [moved, state]) (mv' := (P.across 1 p : ℝ)) (mw' := (P.across 1 q : ℝ))
        (by simpa [WindowPlan.across] using e₁ p) (by simpa [WindowPlan.across] using e₁ q)] at hr
      have hk : 0 < P.value 0 p * P.value 0 q := by exact_mod_cast hr.1
      have hst : ∀ p q, p ≠ q → 0 < P.value 0 p * P.value 0 q →
          (P.startPlace p * |P.value 0 q| < P.startPlace q * |P.value 0 p| ↔
            (G.line p).2.1 * |(P.value 0 q : ℝ)| < (G.line q).2.1 * |(P.value 0 p : ℝ)|) :=
        fun p q hne' hk => by
          have hl : ∀ j, (G.line j).2.2 = ν 0 * (P.value 0 j : ℝ) := fun j => by
            simpa [kept, state] using k j
          have hb : ∀ j, P.value 0 j ≠ 0 → 0 < ν 0 * |(P.value 0 j : ℝ)| := fun j hj =>
            mul_pos (hν 0 (by norm_num)) (abs_pos.2 (by exact_mod_cast hj))
          rw [hstart p q hne' hk, hl, hl, abs_mul, abs_mul, abs_of_pos (hν 0 (by norm_num)),
            div_lt_div_iff₀ (hb p (left_ne_zero_of_mul hk.ne'))
              (hb q (right_ne_zero_of_mul hk.ne')),
            mul_left_comm, mul_left_comm _ (ν 0),
            mul_lt_mul_iff_right₀ (hν 0 (by norm_num))]
      refine hrev 0 p q hpq hk (Or.inl ⟨?_, rfl⟩)
      show (P.across 1 p * |P.value 0 q| - P.across 1 q * |P.value 0 p|) *
        (P.startPlace p * |P.value 0 q| - P.startPlace q * |P.value 0 p|) < 0
      rcases mul_neg_iff.1 hr.2 with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact mul_neg_of_pos_of_neg (by exact_mod_cast h₁)
          (sub_neg.2 ((hst p q hpq hk).2 (sub_neg.1 h₂)))
      · exact mul_neg_of_neg_of_pos (by exact_mod_cast h₁)
          (sub_pos.2 ((hst q p hpq.symm (by rwa [mul_comm])).2 (sub_pos.1 h₂)))
    · rw [reversed_iff_of_smul (hν (m + 1) (by omega)) (hν m (by omega))
        (hν (m + 1 + 1) (by omega)) (k p) (k q) (hrow m (by omega) p).2.2
        (hrow m (by omega) q).2.2 (e₁ p) (e₁ q)] at hr
      refine hrev ⟨m + 1, hi⟩ p q hpq (by exact_mod_cast hr.1) (Or.inr ⟨?_, by simp⟩)
      exact_mod_cast hr.2
  · have k := fun j => (hrow c.1 (hlt4 c hc) j).1
    have ha := hν c.1 (hlt4 c hc).le
    have hb : ∀ j, 0 < |(P.value c.1 j : ℝ)| := fun j =>
      abs_pos.2 (by exact_mod_cast hne ⟨c.1, by have := hlt4 c hc; omega⟩ j)
    rw [k, k, abs_mul, abs_mul, abs_of_pos ha, div_lt_div_iff₀ (mul_pos ha (hb _))
      (mul_pos ha (hb _))]
    calc _ = ν c.1 * ((G.line c.2.1).1 * |(P.value c.1 c.2.2 : ℝ)|) := by ring
      _ < ν c.1 * ((G.line c.2.2).1 * |(P.value c.1 c.2.1 : ℝ)|) :=
        mul_lt_mul_of_pos_left (hfront c hc) ha
      _ = _ := by ring

/-- The levels fall strictly. -/
theorem level_lt (G : StagedGerm D) {m n : ℕ} (h : m < n) (hm : m ≤ 4) :
    G.level n < G.level m := by
  refine (G.level_anti (show m + 1 ≤ n from h)).trans_lt ?_
  have hP := (G.pass 0).one_lt_ratio
  have hξ := (G.pass 0).scale_pos
  have hw := fun i => ScreenShear.width_pos (g := G.forms) G.ratio_pos hξ i
  rcases m with _ | k
  · exact (div_lt_self (hw 0) hP).trans_le
      ((div_le_self hξ.le (one_le_pow₀ hP.le)).trans G.range_le_edge)
  · exact div_lt_div_of_pos_right (div_lt_div_of_pos_left hξ (pow_pos G.ratio_pos _)
      (pow_lt_pow_right₀ hP (by omega))) G.ratio_pos

/-- The heights of the levels: those below the middle climb towards it, those above away from
it. -/
theorem rowHeight_lt (G : StagedGerm D) {m n : ℕ} (h : m < n) (hm : m ≤ 4) :
    G.rowHeight false m < G.rowHeight false n ∧ G.rowHeight true n < G.rowHeight true m := by
  have := level_lt G h hm
  simp only [StagedPlaces.rowHeight, StagedPlaces.levelHeight, outward, Bool.false_eq_true,
    if_false, if_true, neg_one_mul, one_mul, add_lt_add_iff_left,
    mul_lt_mul_iff_right₀ G.scale_pos]
  constructor <;> linarith

theorem rowHeight_false_lt_true (G : StagedGerm D) (m n : ℕ) :
    G.rowHeight false m < G.rowHeight true n := by
  simp only [StagedPlaces.rowHeight, StagedPlaces.levelHeight, outward, Bool.false_eq_true,
    if_false, if_true, neg_one_mul, one_mul, add_lt_add_iff_left,
    mul_lt_mul_iff_right₀ G.scale_pos]
  linarith [G.level_pos m, G.level_pos n]

end DefectTQFT.SurgeryHQFT.OpenBook.Cell

end
