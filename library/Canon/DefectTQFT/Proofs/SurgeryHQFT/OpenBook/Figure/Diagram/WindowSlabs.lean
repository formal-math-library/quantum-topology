/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.WindowPlan

/-!
# The value of the germ of a window

The plan of a window is that of its flip of a crossing or at rest.  When the staged legs follow it
and meet in one coupon, the span between the levels outside all shears has the value of the coupon
with legs turned round and crossed as the plan says: the slab about the middle is the coupon, and
each further slab adds turns or a crossing.

## Main definitions

* `Cell.windowPlan`, `Cell.restPlan`: the plans.
* `Cell.IsWindowCut`: the levels are cuts and the windows are at the crossings.
* `Cell.IsCouponOf`: the four legs meet in one coupon.

## Main results

* `Cell.isProper_windowPlan`, `Cell.isProper_restPlan`, `Cell.hasRows_windowPlan`,
  `Cell.hasRows_restPlan`: the plans are proper and have their rows.
* `Cell.IsPlanned.exists_crossingWindow`: a window with all double points of a slab.
* `Cell.IsWindowCut.hasSpanValue_middle`, `turnRight`, `turnLeft`, `crossing_below`,
  `crossing_above`, `saddle`, `cupBeside`: the steps.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonGraphB.Diagram
open TangleB.RibbonCat Autonomous DefectTQFT.SurgeryHQFT

universe v u

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Cell

/-! ### The plans -/

/-- Places across at the start with the order of the table, per flip of a crossing. -/
def startPlace : Fin 9 → Fin 4 → ℤ
  | 0 => ![1, -2, -1, -2]
  | 1 => ![2, 1, 1, -2]
  | 2 | 5 | 6 => ![1, 1, 2, -2]
  | 3 | 7 | 8 => ![1, -3, -1, -1]
  | 4 => ![-3, 1, -1, 1]

/-- The plan of the flip `k` of a crossing, or of its inverse. -/
def windowPlan (k : Fin 9) (back : Bool) : WindowPlan :=
  ⟨k, back, startPlace k, crossings k⟩

/-- Places across at the start with the order at rest, per kind. -/
def RestKind.startPlace {n : ℕ} : RestKind n → Fin 4 → ℤ
  | .cornerLeft _ => ![1, -1, -3, -1]
  | .cornerRight _ => ![1, 2, 1, -2]
  | .middle => ![1, -3, 1, -1]
  | .lowRight | .sideRight => ![1, -3, -1, -1]
  | .highLeft | .sideLeft => ![1, 1, 2, -2]
  | .lowLeft => ![1, -1, -2, -2]
  | .highRight => ![2, 1, 1, -2]

/-- The plan of a flip at rest, or of its inverse. -/
def restPlan {n : ℕ} (s : RestKind n) (back : Bool) : WindowPlan :=
  ⟨s.planIndex, s.planBack back, s.startPlace, s.crossing.map fun c => (0, c)⟩

/-- The plan of a crossing is proper. -/
theorem isProper_windowPlan : ∀ (k : Fin 9) (back : Bool), (windowPlan k back).IsProper := by
  decide +kernel

/-- The plan of a flip at rest is proper. -/
theorem isProper_restPlan {n : ℕ} (s : RestKind n) : ∀ back, (restPlan s back).IsProper := by
  cases s
  case cornerLeft =>
    change ∀ back, (restPlan (RestKind.cornerLeft 0) back).IsProper
    decide +kernel
  case cornerRight =>
    change ∀ back, (restPlan (RestKind.cornerRight 0) back).IsProper
    decide +kernel
  all_goals decide +kernel

/-- The branches that reach a level, from left to right. -/
def WindowPlan.rowAt (P : WindowPlan) (σ : Bool) (n : ℕ) : List (Fin 4 × Fin 3) :=
  ((([0, 1, 2, 3] : List (Fin 4)).flatMap fun j => [(j, 0), (j, 1), (j, 2)]).filter fun p =>
    decide (P.IsSegment p) && reachesLevel (P.up p.1) σ n p.2).insertionSort (P.Before n)

/-- Every level has its row. -/
def WindowPlan.HasRows (P : WindowPlan) : Prop :=
  ∀ σ : Bool, ∀ n : Fin 5, P.IsRowList σ n (P.rowAt σ n)

/-- The branches that reach a level are its row when they are in order. -/
theorem WindowPlan.isRowList_rowAt {P : WindowPlan} {σ : Bool} {n : Fin 5}
    (h : (P.rowAt σ n).Pairwise (P.Before n)) : P.IsRowList σ n (P.rowAt σ n) := by
  have hmem (p : Fin 4 × Fin 3) : p ∈ P.rowAt σ n ↔
      P.IsSegment p ∧ reachesLevel (P.up p.1) σ n p.2 = true := by
    rw [WindowPlan.rowAt, List.mem_insertionSort, List.mem_filter, Bool.and_eq_true,
      decide_eq_true_iff]
    exact and_iff_right (by revert p; decide)
  exact ⟨Nat.le_of_lt_succ n.2, fun p hp => ((hmem p).1 hp).1,
    fun p hp => (hmem p).trans (and_iff_right hp), h⟩

/-- The plan of a crossing has its rows. -/
theorem hasRows_windowPlan (k : Fin 9) (back : Bool) : (windowPlan k back).HasRows := by
  refine fun σ n => WindowPlan.isRowList_rowAt ?_
  revert k back σ n
  decide +kernel

/-- A plan has its rows when those of the level `0` are in order: the others are those of the
crossing with its rows of the table. -/
theorem WindowPlan.hasRows_of_zero {P : WindowPlan}
    (h : ∀ σ, (P.rowAt σ 0).Pairwise (P.Before 0)) : P.HasRows := by
  intro σ n
  refine isRowList_rowAt ?_
  induction n using Fin.cases with
  | zero => exact h σ
  | succ n =>
    have hr : P.right = (windowPlan P.index P.back).right := by
      funext j b
      fin_cases b <;> rfl
    have e : P.Before n.succ = (windowPlan P.index P.back).Before n.succ := by
      funext p q
      simp only [WindowPlan.Before, hr]
      rfl
    have := (hasRows_windowPlan P.index P.back σ n.succ).2.2.2
    rw [← e] at this
    convert this using 1
    unfold WindowPlan.rowAt
    congr! 1

/-- The plan of a flip at rest has its rows. -/
theorem hasRows_restPlan {n : ℕ} (s : RestKind n) (back : Bool) : (restPlan s back).HasRows := by
  refine WindowPlan.hasRows_of_zero ?_
  revert back
  cases s
  case cornerLeft =>
    change ∀ back, ∀ σ, ((restPlan (RestKind.cornerLeft 0) back).rowAt σ 0).Pairwise
      ((restPlan (RestKind.cornerLeft 0) back).Before 0)
    decide +kernel
  case cornerRight =>
    change ∀ back, ∀ σ, ((restPlan (RestKind.cornerRight 0) back).rowAt σ 0).Pairwise
      ((restPlan (RestKind.cornerRight 0) back).Before 0)
    decide +kernel
  all_goals decide +kernel

/-! ### The slabs of a window -/

/-- The turn of the leg of `p` on the side `σ` between the levels `n'` and `n` is the only event
there, and `p` and `q` are the branches about it. -/
def WindowPlan.JoinsIn (P : WindowPlan) (σ : Bool) (n' n : ℕ) (p q : Fin 4 × Fin 3) : Prop :=
  ∃ b, P.TurnsOnly σ n' n p.1 b ∧ ((p, q) = P.turnPair p.1 b ∨ (q, p) = P.turnPair p.1 b)

instance (P : WindowPlan) (σ : Bool) (n' n : ℕ) (p q : Fin 4 × Fin 3) :
    Decidable (P.JoinsIn σ n' n p q) :=
  inferInstanceAs (Decidable (∃ _, _ ∧ _))

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} {D : Diagram A B}

/-- **The levels of a germ are cuts**, with windows only inside the slabs of the crossings of its
plan and plaques only in the middle. -/
structure IsWindowCut (G : StagedGerm D) (P : WindowPlan) (W : Finset (ℝ × ℝ)) (L : Set ℝ) :
    Prop where
  planned : IsPlanned G P
  subset : L ⊆ Ioo 0 1
  level_mem : ∀ σ, ∀ n ≤ 4, G.rowHeight σ n ∈ L
  window : ∀ w ∈ W, ∀ x ∈ Icc w.1 w.2, x ∈ G.band → ∃ c ∈ P.crossings,
    0 < outward (decide (0 < P.height c.1 c.2.1)) * ((x - G.centre.2) / G.scale.2) ∧
      G.level (c.1 + 1) < |(x - G.centre.2) / G.scale.2| ∧
        |(x - G.centre.2) / G.scale.2| < G.level c.1
  plaque : ∀ c, ∀ q ∈ unitSquare, (D.plaque c q).2.2 ∈ G.band →
    (D.plaque c q).2.2 ∈ Ioo (G.rowHeight false 4) (G.rowHeight true 4)

/-- **The four legs meet in the coupon `c₀`**, `a` and `b` from below, `c` and `d` from above, all
pointing up at it, and `col` are their colours. -/
structure IsCouponOf (G : StagedGerm D) (c₀ : Fin D.graph.coupons) (col : Fin 4 → C)
    (a b c d : Fin 4) : Prop where
  legs : ∀ top, D.graph.legs c₀ top =
    (if top then [c, d] else [a, b]).map fun j => ((G.leg j).ribbon, !top)
  colour : ∀ j, D.colouring.ribbon (G.leg j).ribbon = col j
  dir : ∀ j, D.graph.dir (G.leg j).ribbon = true
  forward : ∀ j, (G.leg j).forward = G.up j 0
  stop : ∀ j ∈ [a, b], (G.core j).stop = 1 ∧
    (D.strand (G.leg j).ribbon 1).2.2 ∈ Ioo (G.rowHeight false 4) (G.rowHeight true 4)
  only : ∀ k, ∀ q ∈ unitSquare, (D.plaque k q).2.2 ∈ G.band → k = c₀
  mem : ∀ q ∈ unitSquare, (D.plaque c₀ q).2.2 ∈ Ioo (G.rowHeight false 4) (G.rowHeight true 4)

variable {G : StagedGerm D} {P : WindowPlan} {W : Finset (ℝ × ℝ)} {L : Set ℝ}
  {c₀ : Fin D.graph.coupons} {col : Fin 4 → C} {a b c d : Fin 4}

/-- The direction of a branch of a staged leg. -/
theorem segBranch_up (G : StagedGerm D) (p : Fin 4 × Fin 3) :
    (G.segBranch p).up = ((G.leg p.1).forward == G.up p.1 p.2) := by
  unfold StagedLegs.segBranch
  split_ifs with h₀ hf
  · show (G.core p.1).up = _
    rw [G.core_up, h₀]
  · rfl
  · rfl

/-- The last time of the branch from the coupon of a leg that arrives there. -/
theorem segBranch_stop (G : StagedGerm D) {j : Fin 4} (h : (G.leg j).forward = false) :
    (G.segBranch (j, 0)).stop = (G.core j).stop := by
  unfold StagedLegs.segBranch
  rw [dif_pos rfl, dif_neg (by simp [h])]
  rfl

/-- **The letter of a branch**: up exactly when it runs as the branch at the coupon. -/
theorem IsCouponOf.letter_eq (hK : IsCouponOf G c₀ col a b c d) (hG : IsPlanned G P)
    {p : Fin 4 × Fin 3} {s : Bool}
    (h : P.IsSegment p ∧ (P.up p.1 0 == P.up p.1 p.2) = s) :
    G.toGerm.letter (branchIndex G p) = (col p.1, s) := by
  show Branch.letter (G.segBranch (branchIndex G p).1) = _
  rw [branchIndex_coe ((hG.isSegment_iff p).2 h.1), Branch.letter, Branch.sign, segBranch_up,
    G.segBranch_ribbon, hK.colour, hK.dir, hK.forward, hG.up_eq, hG.up_eq, ← h.2]
  cases P.up p.1 0 <;> cases P.up p.1 p.2 <;> rfl

/-- **A window of a slab of one stage**: it is strictly inside and has all double points of the
slab. -/
theorem IsPlanned.exists_crossingWindow (hG : IsPlanned G P) (hP : P.HasRows) (σ : Bool) {n : ℕ}
    (hn : n < 4) : ∃ w : ℝ × ℝ, w.1 < w.2 ∧
      (∀ x ∈ Icc w.1 w.2, 0 < outward σ * ((x - G.centre.2) / G.scale.2) ∧
        G.level (n + 1) < |(x - G.centre.2) / G.scale.2| ∧
          |(x - G.centre.2) / G.scale.2| < G.level n) ∧
      ∀ r r', ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
        (D.strand r s).2 = (D.strand r' s').2 → (r, s) ≠ (r', s') →
          (D.strand r s).2.2 ∈ uIcc (G.rowHeight σ (n + 1)) (G.rowHeight σ n) →
            (D.strand r s).2.2 ∈ Ioo w.1 w.2 := by
  have hrow : ∀ m : Fin 5, G.toGerm.IsRow (G.rowHeight σ m)
      ((P.rowAt σ m).map (branchIndex G)) := fun m => hG.isRow (hP σ m)
  have h₀ := hrow ⟨n, by omega⟩
  have h₁ := hrow ⟨n + 1, by omega⟩
  have hlev := level_lt G (Nat.lt_succ_self n) hn.le
  have hpos := G.level_pos (n + 1)
  have hlt := rowHeight_lt G (Nat.lt_succ_self n) hn.le
  cases σ
  · obtain ⟨w, hw₁, hw, hw₂, hdouble⟩ := G.toGerm.exists_meetWindow h₀ h₁ hlt.1
    refine ⟨w, hw, fun x hx => ?_, fun r r' s hs s' hs' e hne hm =>
      hdouble r r' s hs s' hs' e hne (by rwa [uIcc_of_ge hlt.1.le] at hm)⟩
    have ha := hw₁.trans_le hx.1
    have hb := hx.2.trans_lt hw₂
    obtain ⟨y, rfl⟩ : ∃ y, x = G.centre.2 + G.scale.2 * y :=
      ⟨(x - G.centre.2) / G.scale.2, by rw [mul_div_cancel₀ _ G.scale_pos.ne']; ring⟩
    simp only [StagedPlaces.rowHeight, StagedPlaces.levelHeight, outward, Bool.false_eq_true,
      if_false, neg_one_mul, add_lt_add_iff_left, mul_lt_mul_iff_right₀ G.scale_pos] at ha hb
    have hy : y < 0 := by linarith
    simp only [add_sub_cancel_left, mul_div_cancel_left₀ _ G.scale_pos.ne', outward,
      Bool.false_eq_true, if_false, neg_one_mul, abs_of_neg hy]
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  · obtain ⟨w, hw₁, hw, hw₂, hdouble⟩ := G.toGerm.exists_meetWindow h₁ h₀ hlt.2
    refine ⟨w, hw, fun x hx => ?_, fun r r' s hs s' hs' e hne hm =>
      hdouble r r' s hs s' hs' e hne (by rwa [uIcc_of_le hlt.2.le] at hm)⟩
    have ha := hw₁.trans_le hx.1
    have hb := hx.2.trans_lt hw₂
    obtain ⟨y, rfl⟩ : ∃ y, x = G.centre.2 + G.scale.2 * y :=
      ⟨(x - G.centre.2) / G.scale.2, by rw [mul_div_cancel₀ _ G.scale_pos.ne']; ring⟩
    simp only [StagedPlaces.rowHeight, StagedPlaces.levelHeight, outward, if_true, one_mul,
      add_lt_add_iff_left, mul_lt_mul_iff_right₀ G.scale_pos] at ha hb
    have hy : 0 < y := hpos.trans ha
    simp only [add_sub_cancel_left, mul_div_cancel_left₀ _ G.scale_pos.ne', outward, if_true,
      one_mul, abs_of_pos hy]
    exact ⟨hy, ha, hb⟩

namespace IsWindowCut

variable (hS : IsWindowCut G P W L) {σ : Bool} {n n' n₀ n₁ n₂ n₃ n₄ : ℕ}
  {l r : List (Fin 4 × Fin 3)} {i j v v' w w' : Fin 4 × Fin 3}
include hS

omit hS in
/-- The heights of a slab below the middle. -/
theorem slab_below (hn : n' < n) (hn' : n ≤ 4) :
    uIcc (G.rowHeight false n) (G.rowHeight false n') =
      Icc (G.rowHeight false n') (G.rowHeight false n) :=
  uIcc_of_ge (rowHeight_lt G hn (hn.le.trans hn')).1.le

omit hS in
/-- The heights of a slab above the middle. -/
theorem slab_above (hn : n' < n) (hn' : n ≤ 4) :
    uIcc (G.rowHeight true n) (G.rowHeight true n') =
      Icc (G.rowHeight true n) (G.rowHeight true n') :=
  uIcc_of_le (rowHeight_lt G hn (hn.le.trans hn')).2.le

/-- A turn below the middle, with its slab free of windows and plaques. -/
theorem exists_cup (h : P.JoinsIn false n' n v w) :
    (∃ e, G.toGerm.Joins (G.rowHeight false n') (G.rowHeight false n) (branchIndex G v)
      (branchIndex G w) e) ∧
      (∀ x ∈ Icc (G.rowHeight false n') (G.rowHeight false n), ∀ w ∈ W, x ∉ Icc w.1 w.2) ∧
        ∀ k, ∀ q ∈ unitSquare,
          (D.plaque k q).2.2 ∉ Icc (G.rowHeight false n') (G.rowHeight false n) := by
  obtain ⟨t, ht, hvw⟩ := h
  have e := slab_below (G := G) ht.1 ht.2.1
  refine ⟨⟨_, hS.planned.joins ht hvw (rowHeight_lt G ht.1 (ht.1.le.trans ht.2.1)).1 e⟩, ?_, ?_⟩
  · exact e ▸ IsPlanned.window_notMem hS.window ht.1.le ht.2.2.2.2
  · exact e ▸ IsPlanned.plaque_notMem ht.2.1 ht.1.le hS.plaque

/-- A turn above the middle, with its slab free of windows and plaques. -/
theorem exists_cap (h : P.JoinsIn true n' n v w) :
    (∃ e, G.toGerm.Joins (G.rowHeight true n) (G.rowHeight true n') (branchIndex G v)
      (branchIndex G w) e) ∧
      (∀ x ∈ Icc (G.rowHeight true n) (G.rowHeight true n'), ∀ w ∈ W, x ∉ Icc w.1 w.2) ∧
        ∀ k, ∀ q ∈ unitSquare,
          (D.plaque k q).2.2 ∉ Icc (G.rowHeight true n) (G.rowHeight true n') := by
  obtain ⟨t, ht, hvw⟩ := h
  have e := slab_above (G := G) ht.1 ht.2.1
  refine ⟨⟨_, hS.planned.joins ht hvw (rowHeight_lt G ht.1 (ht.1.le.trans ht.2.1)).2 e⟩, ?_, ?_⟩
  · exact e ▸ IsPlanned.window_notMem hS.window ht.1.le ht.2.2.2.2
  · exact e ▸ IsPlanned.plaque_notMem ht.2.1 ht.1.le hS.plaque

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {hθ : TensorCat.IsRibbon θ}

/-- **The middle slab is the coupon.** -/
theorem hasSpanValue_middle (hK : IsCouponOf G c₀ col a b c d) (hM : P.Middle n n')
    (hP : P.IsRowList false n (l ++ ([(a, 0), (b, 0)] ++ r)))
    (hQ : P.IsRowList true n' (l ++ ([(c, 0), (d, 0)] ++ r)))
    (hup : P.up a 0 = false ∧ P.up b 0 = false)
    (t : signedObj (col a, true) ⊗ signedObj (col b, true) ⟶
      signedObj (col c, true) ⊗ signedObj (col d, true))
    (ht : Arrow.mk t = Arrow.mk (D.colouring.coupon c₀)) :
    G.toGerm.HasSpanValue hθ W L (G.rowHeight false n) (G.rowHeight true n')
      (l.map (branchIndex G)) [branchIndex G (a, 0), branchIndex G (b, 0)]
      [branchIndex G (c, 0), branchIndex G (d, 0)] (r.map (branchIndex G))
      (Mc := [(col a, true), (col b, true)]) (Mc' := [(col c, true), (col d, true)]) t := by
  have hP' := hS.planned.isRow hP
  have hQ' := hS.planned.isRow hQ
  simp only [List.map_append, List.map_cons, List.map_nil] at hP' hQ'
  have hsub : Ioo (G.rowHeight false 4) (G.rowHeight true 4) ⊆
      Ioo (G.rowHeight false n) (G.rowHeight true n') := by
    refine Ioo_subset_Ioo ?_ ?_
    · rcases hM.1.lt_or_eq with h | rfl
      exacts [(rowHeight_lt G h hM.1).1.le, le_rfl]
    · rcases hM.2.1.lt_or_eq with h | rfl
      exacts [(rowHeight_lt G h hM.2.1).2.le, le_rfl]
  have hl : ∀ j, G.toGerm.letter (branchIndex G (j, 0)) = (col j, true) := fun j =>
    hK.letter_eq hS.planned ⟨Or.inl rfl, beq_self_eq_true _⟩
  refine Germ.hasSpanValue_coupon hP' hQ' (rowHeight_false_lt_true G n n')
    (IsPlanned.window_notMem_middle hS.window hM)
    (fun k s hs hm => hS.planned.deriv_end_ne_zero_middle hM k s hs hm) (c₀ := c₀)
    (fun r e top hr => ?_) (fun q hq => hsub (hK.mem q hq))
    (fun k q hq hm => hK.only k q hq ⟨(G.rowHeight_mem false n).1.trans hm.1,
      hm.2.trans (G.rowHeight_mem true n').2⟩)
    (Mc := [(col a, true), (col b, true)]) (Mc' := [(col c, true), (col d, true)])
    t ht (fun top => ?_) (List.cons_ne_nil _ _) (by simp [hl]) (by simp [hl]) fun i hi => ?_
  · rw [hK.legs, List.mem_map] at hr
    obtain ⟨j, -, e'⟩ := hr
    simp only [Prod.mk.injEq] at e'
    exact ⟨e'.2.symm, e'.1 ▸ hK.dir j⟩
  · rw [hK.legs]
    cases top <;> simp [hK.colour]
  · obtain ⟨j, hj, rfl⟩ : ∃ j ∈ [a, b], i = branchIndex G (j, 0) := by simpa using hi
    have hup₀ : P.up j 0 = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl
      exacts [hup.1, hup.2]
    have e : (branchIndex G (j, 0)).1 = (j, 0) := branchIndex_coe (Or.inl rfl)
    have hf : (G.leg j).forward = false := (hK.forward j).trans ((hS.planned.up_eq j 0).trans hup₀)
    show ((G.segBranch _).ribbon, true) ∈ _ ∧ (G.segBranch _).stop = 1 ∧
      (D.strand (G.segBranch _).ribbon 1).2.2 ∈ _
    rw [e, G.segBranch_ribbon, segBranch_stop G hf, hK.legs]
    exact ⟨List.mem_map.2 ⟨j, hj, rfl⟩, (hK.stop j hj).1,
      Ioo_subset_Icc_self (hsub (hK.stop j hj).2)⟩

variable {U V : C} {e f : Bool} {x : Bool} {y t p q : C × Bool}

/-- **A leg turned on each side**: a cup on the right and a cap on the left. -/
theorem turnRight {g : signedObj y ⊗ signedObj (U, f) ⟶ signedObj (V, e) ⊗ signedObj t}
    (h : G.toGerm.HasSpanValue hθ W L (G.rowHeight false n₁) (G.rowHeight true n₂)
      (l.map (branchIndex G) ++ [branchIndex G v']) [branchIndex G i, branchIndex G w]
      [branchIndex G v, branchIndex G j] (branchIndex G w' :: r.map (branchIndex G))
      (Mc := [y, (U, f)]) (Mc' := [(V, e), t]) g)
    (hv : G.toGerm.letter (branchIndex G v') = (V, !e))
    (hw : G.toGerm.letter (branchIndex G w') = (U, !f))
    (hcup : P.JoinsIn false n₀ n₁ w w') (hcap : P.JoinsIn true n₃ n₂ v' v)
    (hP : P.IsRowList false n₀ (l ++ ([v', i] ++ r)))
    (hQ : P.IsRowList true n₃ (l ++ ([j, w'] ++ r))) :
    G.toGerm.HasSpanValue hθ W L (G.rowHeight false n₀) (G.rowHeight true n₃)
      (l.map (branchIndex G)) [branchIndex G v', branchIndex G i]
      [branchIndex G j, branchIndex G w'] (r.map (branchIndex G))
      (Mc := [(V, !e), y]) (Mc' := [t, (U, !f)])
      (BookPicture.turnRight g (cupPair θ U f) (capPair θ V e)) := by
  obtain ⟨⟨_, hJ₀⟩, hW₀, hc₀⟩ := hS.exists_cup hcup
  obtain ⟨⟨_, hJ₂⟩, hW₂, hc₂⟩ := hS.exists_cap hcap
  obtain ⟨_, ⟨h₀, hn₁, -⟩, -⟩ := hcup
  obtain ⟨_, ⟨h₃, hn₂, -⟩, -⟩ := hcap
  exact h.turnRight hv hw (by simpa using hS.planned.isRow hP) (by simpa using hS.planned.isRow hQ)
    hJ₀ hJ₂ hW₀ hW₂ hc₀ hc₂ hS.subset (Or.inr (hS.level_mem _ _ hP.1)) (hS.level_mem _ _ hn₁)
    (hS.level_mem _ _ hn₂) (Or.inr (hS.level_mem _ _ hQ.1)) (rowHeight_lt G h₀ hP.1).1
    (rowHeight_false_lt_true G _ _) (rowHeight_lt G h₃ hQ.1).2

/-- **A leg turned on each side**: a cup on the left and a cap on the right. -/
theorem turnLeft {g : signedObj (V, !f) ⊗ signedObj y ⟶ signedObj t ⊗ signedObj (U, !e)}
    (h : G.toGerm.HasSpanValue hθ W L (G.rowHeight false n₁) (G.rowHeight true n₂)
      (l.map (branchIndex G) ++ [branchIndex G v]) [branchIndex G v', branchIndex G i]
      [branchIndex G j, branchIndex G w'] (branchIndex G w :: r.map (branchIndex G))
      (Mc := [(V, !f), y]) (Mc' := [t, (U, !e)]) g)
    (hv : G.toGerm.letter (branchIndex G v) = (V, f))
    (hw : G.toGerm.letter (branchIndex G w) = (U, e))
    (hcup : P.JoinsIn false n₀ n₁ v v') (hcap : P.JoinsIn true n₃ n₂ w' w)
    (hP : P.IsRowList false n₀ (l ++ ([i, w] ++ r)))
    (hQ : P.IsRowList true n₃ (l ++ ([v, j] ++ r))) :
    G.toGerm.HasSpanValue hθ W L (G.rowHeight false n₀) (G.rowHeight true n₃)
      (l.map (branchIndex G)) [branchIndex G i, branchIndex G w]
      [branchIndex G v, branchIndex G j] (r.map (branchIndex G))
      (Mc := [y, (U, e)]) (Mc' := [(V, f), t])
      (BookPicture.turnLeft g (cupPair θ V f) (capPair θ U e)) := by
  obtain ⟨⟨_, hJ₀⟩, hW₀, hc₀⟩ := hS.exists_cup hcup
  obtain ⟨⟨_, hJ₂⟩, hW₂, hc₂⟩ := hS.exists_cap hcap
  obtain ⟨_, ⟨h₀, hn₁, -⟩, -⟩ := hcup
  obtain ⟨_, ⟨h₃, hn₂, -⟩, -⟩ := hcap
  exact h.turnLeft hv hw (by simpa using hS.planned.isRow hP) (by simpa using hS.planned.isRow hQ)
    hJ₀ hJ₂ hW₀ hW₂ hc₀ hc₂ hS.subset (Or.inr (hS.level_mem _ _ hP.1)) (hS.level_mem _ _ hn₁)
    (hS.level_mem _ _ hn₂) (Or.inr (hS.level_mem _ _ hQ.1)) (rowHeight_lt G h₀ hP.1).1
    (rowHeight_false_lt_true G _ _) (rowHeight_lt G h₃ hQ.1).2

/-- **A crossing below.** -/
theorem crossing_below {g : signedObj t ⊗ signedObj y ⟶ signedObj p ⊗ signedObj q}
    {es' : List G.Index}
    (h : G.toGerm.HasSpanValue hθ W L (G.rowHeight false n₁) (G.rowHeight true n₂)
      (l.map (branchIndex G)) [branchIndex G j, branchIndex G i] es' (r.map (branchIndex G))
      (Mc := [t, y]) (Mc' := [p, q]) g) (hn : n₂ ≤ 4)
    (hX : P.CrossesOnly false n₀ n₁ l i j r x)
    (hP : P.IsRowList false n₀ (l ++ ([i, j] ++ r))) :
    G.toGerm.HasSpanValue hθ W L (G.rowHeight false n₀) (G.rowHeight true n₂)
      (l.map (branchIndex G)) [branchIndex G i, branchIndex G j] es' (r.map (branchIndex G))
      (Mc := [y, t]) (Mc' := [p, q]) (crossMap x (signedObj y) (signedObj t) ≫ g) :=
  h.crossing_below (hS.planned.crossOnce hX (slab_below hX.1 hX.2.1) hS.plaque)
    (by simpa using hS.planned.isRow hP) hS.subset (Or.inr (hS.level_mem _ _ hP.1))
    (hS.level_mem _ _ hX.2.1) (Or.inr (hS.level_mem _ _ hn)) (rowHeight_lt G hX.1 hP.1).1
    (rowHeight_false_lt_true G _ _)

/-- **A crossing above.** -/
theorem crossing_above {g : signedObj p ⊗ signedObj q ⟶ signedObj y ⊗ signedObj t}
    {es : List G.Index}
    (h : G.toGerm.HasSpanValue hθ W L (G.rowHeight false n₁) (G.rowHeight true n₂)
      (l.map (branchIndex G)) es [branchIndex G i, branchIndex G j] (r.map (branchIndex G))
      (Mc := [p, q]) (Mc' := [y, t]) g) (hn : n₁ ≤ 4)
    (hX : P.CrossesOnly true n₃ n₂ l i j r x)
    (hQ : P.IsRowList true n₃ (l ++ ([j, i] ++ r))) :
    G.toGerm.HasSpanValue hθ W L (G.rowHeight false n₁) (G.rowHeight true n₃)
      (l.map (branchIndex G)) es [branchIndex G j, branchIndex G i] (r.map (branchIndex G))
      (Mc := [p, q]) (Mc' := [t, y]) (g ≫ crossMap x (signedObj y) (signedObj t)) :=
  h.crossing_above (hS.planned.crossOnce hX (slab_above hX.1 hX.2.1) hS.plaque)
    (by simpa using hS.planned.isRow hQ) hS.subset (Or.inr (hS.level_mem _ _ hn))
    (hS.level_mem _ _ hX.2.1) (Or.inr (hS.level_mem _ _ hQ.1))
    (rowHeight_false_lt_true G _ _) (rowHeight_lt G hX.1 hQ.1).2

/-- **A saddle.** -/
theorem saddle {g : signedObj y ⊗ signedObj (U, f) ⟶ signedObj t ⊗ signedObj (V, !e)}
    (h : G.toGerm.HasSpanValue hθ W L (G.rowHeight false n₂) (G.rowHeight true n₃)
      (l.map (branchIndex G)) [branchIndex G i, branchIndex G w]
      [branchIndex G j, branchIndex G v']
      (branchIndex G v :: branchIndex G w' :: r.map (branchIndex G))
      (Mc := [y, (U, f)]) (Mc' := [t, (V, !e)]) g)
    (hv : G.toGerm.letter (branchIndex G v) = (V, e))
    (hw : G.toGerm.letter (branchIndex G w') = (U, !f))
    (hcup : P.JoinsIn false n₀ n₁ w w')
    (hX : P.CrossesOnly false n₁ n₂ (l ++ [i]) v w (w' :: r) x)
    (hcap : P.JoinsIn true n₄ n₃ v' v)
    (hP : P.IsRowList false n₀ (l ++ ([i, v] ++ r)))
    (hP₁ : P.IsRowList false n₁ (l ++ ([i, v, w, w'] ++ r)))
    (hQ : P.IsRowList true n₄ (l ++ ([j, w'] ++ r))) :
    G.toGerm.HasSpanValue hθ W L (G.rowHeight false n₀) (G.rowHeight true n₄)
      (l.map (branchIndex G)) [branchIndex G i, branchIndex G v]
      [branchIndex G j, branchIndex G w'] (r.map (branchIndex G))
      (Mc := [y, (V, e)]) (Mc' := [t, (U, !f)])
      (BookPicture.saddle g (crossMap x (signedObj (V, e)) (signedObj (U, f))) (cupPair θ U f)
        (capPair θ V e)) := by
  obtain ⟨⟨_, hJ₀⟩, hW₀, hc₀⟩ := hS.exists_cup hcup
  obtain ⟨⟨_, hJ₃⟩, hW₃, hc₃⟩ := hS.exists_cap hcap
  obtain ⟨_, ⟨h₀, -, -⟩, -⟩ := hcup
  obtain ⟨_, ⟨h₄, hn₃, -⟩, -⟩ := hcap
  exact h.saddle hv hw (by simpa using hS.planned.isRow hP)
    (by simpa using hS.planned.isRow hP₁) (by simpa using hS.planned.isRow hQ) hJ₀
    (by simpa using hS.planned.crossOnce hX (slab_below hX.1 hX.2.1) hS.plaque) hJ₃
    hW₀ hW₃ hc₀ hc₃ hS.subset (Or.inr (hS.level_mem _ _ hP.1)) (hS.level_mem _ _ hP₁.1)
    (hS.level_mem _ _ hX.2.1) (hS.level_mem _ _ hn₃) (Or.inr (hS.level_mem _ _ hQ.1))
    (rowHeight_lt G h₀ hP.1).1 (rowHeight_lt G hX.1 hP₁.1).1
    (rowHeight_false_lt_true G _ _) (rowHeight_lt G h₄ hQ.1).2

/-- **A saddle with the cup beside the coupon.** -/
theorem cupBeside {g : signedObj y ⊗ signedObj (U, f) ⟶ signedObj t ⊗ signedObj (V, !e)}
    (h : G.toGerm.HasSpanValue hθ W L (G.rowHeight false n₁) (G.rowHeight true n₂)
      (l.map (branchIndex G)) [branchIndex G i, branchIndex G w]
      [branchIndex G j, branchIndex G v']
      (branchIndex G w' :: branchIndex G v :: r.map (branchIndex G))
      (Mc := [y, (U, f)]) (Mc' := [t, (V, !e)]) g)
    (hv : G.toGerm.letter (branchIndex G v) = (V, e))
    (hw : G.toGerm.letter (branchIndex G w') = (U, !f))
    (hcup : P.JoinsIn false n₀ n₁ w w')
    (hX : P.CrossesOnly true n₃ n₂ (l ++ [j]) v' w' (v :: r) x)
    (hcap : P.JoinsIn true n₄ n₃ v' v)
    (hP : P.IsRowList false n₀ (l ++ ([i, v] ++ r)))
    (hP₃ : P.IsRowList true n₃ (l ++ ([j, w', v', v] ++ r)))
    (hQ : P.IsRowList true n₄ (l ++ ([j, w'] ++ r))) :
    G.toGerm.HasSpanValue hθ W L (G.rowHeight false n₀) (G.rowHeight true n₄)
      (l.map (branchIndex G)) [branchIndex G i, branchIndex G v]
      [branchIndex G j, branchIndex G w'] (r.map (branchIndex G))
      (Mc := [y, (V, e)]) (Mc' := [t, (U, !f)])
      (BookPicture.saddle g (crossMap x (signedObj (V, e)) (signedObj (U, f))) (cupPair θ U f)
        (capPair θ V e)) := by
  obtain ⟨⟨_, hJ₀⟩, hW₀, hc₀⟩ := hS.exists_cup hcup
  obtain ⟨⟨_, hJ₃⟩, hW₃, hc₃⟩ := hS.exists_cap hcap
  obtain ⟨_, ⟨h₀, hn₁, -⟩, -⟩ := hcup
  obtain ⟨_, ⟨h₄, -, -⟩, -⟩ := hcap
  exact h.cupBeside hv hw (by simpa using hS.planned.isRow hP)
    (by simpa using hS.planned.isRow hP₃) (by simpa using hS.planned.isRow hQ) hJ₀
    (by simpa using hS.planned.crossOnce hX (slab_above hX.1 hX.2.1) hS.plaque) hJ₃
    hW₀ hW₃ hc₀ hc₃ hS.subset (Or.inr (hS.level_mem _ _ hP.1)) (hS.level_mem _ _ hn₁)
    (hS.level_mem _ _ hX.2.1) (hS.level_mem _ _ hP₃.1) (Or.inr (hS.level_mem _ _ hQ.1))
    (rowHeight_lt G h₀ hP.1).1 (rowHeight_false_lt_true G _ _)
    (rowHeight_lt G hX.1 hP₃.1).2 (rowHeight_lt G h₄ hQ.1).2

end IsWindowCut

/-! ### The shapes of the plans -/

/-- Between the levels `m` below and `m'` above the coupon has a leg turned on each side, to the
right below and to the left above. -/
def WindowPlan.IsTurnRight (P : WindowPlan) (a b c d : Fin 4) (m m' : ℕ) : Prop :=
  P.Middle 2 2 ∧ (P.up a 0 = false ∧ P.up b 0 = false) ∧
    P.IsRowList false 2 ([(c, 2)] ++ ([(a, 0), (b, 0)] ++ [(b, 2)])) ∧
    P.IsRowList true 2 ([(c, 2)] ++ ([(c, 0), (d, 0)] ++ [(b, 2)])) ∧
    (P.IsSegment (c, 2) ∧ (P.up c 0 == P.up c 2) = false) ∧
    (P.IsSegment (b, 2) ∧ (P.up b 0 == P.up b 2) = false) ∧
    P.JoinsIn false m 2 (b, 0) (b, 2) ∧ P.JoinsIn true m' 2 (c, 2) (c, 0) ∧
    P.IsRowList false m [(c, 2), (a, 0)] ∧ P.IsRowList true m' [(d, 0), (b, 2)]

instance (P : WindowPlan) (a b c d : Fin 4) (m m' : ℕ) :
    Decidable (P.IsTurnRight a b c d m m') := by
  unfold WindowPlan.IsTurnRight
  infer_instance

/-- Between the levels `m` below and `m'` above the coupon has a leg turned on each side, to the
left below and to the right above. -/
def WindowPlan.IsTurnLeft (P : WindowPlan) (a b c d : Fin 4) (m m' : ℕ) : Prop :=
  P.Middle 2 2 ∧ (P.up a 0 = false ∧ P.up b 0 = false) ∧
    P.IsRowList false 2 ([(a, 2)] ++ ([(a, 0), (b, 0)] ++ [(d, 2)])) ∧
    P.IsRowList true 2 ([(a, 2)] ++ ([(c, 0), (d, 0)] ++ [(d, 2)])) ∧
    (P.IsSegment (a, 2) ∧ (P.up a 0 == P.up a 2) = false) ∧
    (P.IsSegment (d, 2) ∧ (P.up d 0 == P.up d 2) = false) ∧
    P.JoinsIn false m 2 (a, 2) (a, 0) ∧ P.JoinsIn true m' 2 (d, 0) (d, 2) ∧
    P.IsRowList false m [(b, 0), (d, 2)] ∧ P.IsRowList true m' [(a, 2), (c, 0)]

instance (P : WindowPlan) (a b c d : Fin 4) (m m' : ℕ) :
    Decidable (P.IsTurnLeft a b c d m m') := by
  unfold WindowPlan.IsTurnLeft
  infer_instance

/-- Between the levels `m` below and `m'` above all four legs turn round the coupon. -/
def WindowPlan.IsTurnTwice (P : WindowPlan) (a b c d : Fin 4) (m m' : ℕ) : Prop :=
  P.Middle 4 4 ∧ (P.up a 0 = false ∧ P.up b 0 = false) ∧
    P.IsRowList false 4 ([(d, 2), (c, 1)] ++ ([(a, 0), (b, 0)] ++ [(b, 1), (a, 2)])) ∧
    P.IsRowList true 4 ([(d, 2), (c, 1)] ++ ([(c, 0), (d, 0)] ++ [(b, 1), (a, 2)])) ∧
    ((P.IsSegment (c, 1) ∧ (P.up c 0 == P.up c 1) = false) ∧
      (P.IsSegment (b, 1) ∧ (P.up b 0 == P.up b 1) = false) ∧
      (P.IsSegment (a, 2) ∧ (P.up a 0 == P.up a 2) = false) ∧
      (P.IsSegment (d, 2) ∧ (P.up d 0 == P.up d 2) = false)) ∧
    P.JoinsIn false 2 4 (b, 0) (b, 1) ∧ P.JoinsIn true 2 4 (c, 1) (c, 0) ∧
    P.IsRowList false 2 ([(d, 2)] ++ ([(c, 1), (a, 0)] ++ [(a, 2)])) ∧
    P.IsRowList true 2 ([(d, 2)] ++ ([(d, 0), (b, 1)] ++ [(a, 2)])) ∧
    P.JoinsIn false m 2 (a, 0) (a, 2) ∧ P.JoinsIn true m' 2 (d, 2) (d, 0) ∧
    P.IsRowList false m [(d, 2), (c, 1)] ∧ P.IsRowList true m' [(b, 1), (a, 2)]

instance (P : WindowPlan) (a b c d : Fin 4) (m m' : ℕ) :
    Decidable (P.IsTurnTwice a b c d m m') := by
  unfold WindowPlan.IsTurnTwice
  infer_instance

/-- The flips of a crossing with one turn to the right, and their legs. -/
theorem isTurnRight_windowPlan :
    (windowPlan 2 true).IsTurnRight 2 0 1 3 0 0 ∧ (windowPlan 3 true).IsTurnRight 2 0 1 3 0 0 ∧
    (windowPlan 4 false).IsTurnRight 1 3 2 0 0 0 ∧ (windowPlan 6 false).IsTurnRight 2 0 1 3 0 0 ∧
      (windowPlan 8 false).IsTurnRight 2 0 1 3 0 0 := by
  decide +kernel

/-- The flips of a crossing with one turn to the left, and their legs. -/
theorem isTurnLeft_windowPlan :
    (windowPlan 2 false).IsTurnLeft 1 3 2 0 0 0 ∧ (windowPlan 3 false).IsTurnLeft 1 3 2 0 0 0 ∧
    (windowPlan 4 true).IsTurnLeft 2 0 1 3 0 0 ∧ (windowPlan 6 true).IsTurnLeft 1 3 2 0 0 0 ∧
      (windowPlan 8 true).IsTurnLeft 1 3 2 0 0 0 := by
  decide +kernel

/-- The flip of a crossing that turns all legs, and its legs. -/
theorem isTurnTwice_windowPlan :
    (windowPlan 5 false).IsTurnTwice 1 3 2 0 0 0 ∧ (windowPlan 5 true).IsTurnTwice 2 0 1 3 0 0 := by
  decide +kernel

/-- The middle flip at rest turns to the right on its way out and to the left back. -/
theorem isTurn_middle :
    (restPlan .middle false).IsTurnRight 2 0 1 3 0 0 ∧
      (restPlan .middle true).IsTurnLeft 1 3 2 0 0 0 := by
  decide +kernel

/-- The flips at rest of one slit with one turn, and their legs. -/
theorem isTurn_rest :
    (restPlan .lowRight false).IsTurnLeft 1 3 2 0 0 0 ∧
    (restPlan .lowRight true).IsTurnRight 2 0 1 3 0 0 ∧
    (restPlan .highLeft false).IsTurnLeft 1 3 2 0 0 0 ∧
    (restPlan .highLeft true).IsTurnRight 2 0 1 3 0 0 ∧
    (restPlan .sideLeft false).IsTurnRight 2 0 1 3 0 0 ∧
    (restPlan .sideLeft true).IsTurnLeft 1 3 2 0 0 0 ∧
    (restPlan .sideRight false).IsTurnRight 2 0 1 3 0 0 ∧
      (restPlan .sideRight true).IsTurnLeft 1 3 2 0 0 0 := by
  decide +kernel

/-- A corner turns inside its crossing, which is below it on the way out and above it back. -/
theorem isTurn_corner {n : ℕ} {s : RestKind n} (hs : s = .cornerLeft n ∨ s = .cornerRight n) :
    (restPlan s false).IsTurnLeft 2 0 1 3 1 0 ∧ (restPlan s true).IsTurnRight 1 3 2 0 0 1 := by
  rcases hs with rfl | rfl
  · change (restPlan (.cornerLeft 0) false).IsTurnLeft 2 0 1 3 1 0 ∧
      (restPlan (.cornerLeft 0) true).IsTurnRight 1 3 2 0 0 1
    decide +kernel
  · change (restPlan (.cornerRight 0) false).IsTurnLeft 2 0 1 3 1 0 ∧
      (restPlan (.cornerRight 0) true).IsTurnRight 1 3 2 0 0 1
    decide +kernel

/-- The crossing of a corner. -/
theorem crossesOnly_corner {n : ℕ} {s : RestKind n}
    (hs : s = .cornerLeft n ∨ s = .cornerRight n) : ∀ back : Bool,
    if back then (restPlan s back).CrossesOnly true 0 1 [] (0, 0) (3, 2) [] false ∧
      (restPlan s back).IsRowList true 0 [(3, 2), (0, 0)]
    else (restPlan s back).CrossesOnly false 0 1 [] (3, 2) (0, 0) [] true ∧
      (restPlan s back).IsRowList false 0 [(3, 2), (0, 0)] := by
  rcases hs with rfl | rfl <;> intro back <;> cases back
  · change (restPlan (.cornerLeft 0) false).CrossesOnly false 0 1 [] (3, 2) (0, 0) [] true ∧
      (restPlan (.cornerLeft 0) false).IsRowList false 0 [(3, 2), (0, 0)]
    decide +kernel
  · change (restPlan (.cornerLeft 0) true).CrossesOnly true 0 1 [] (0, 0) (3, 2) [] false ∧
      (restPlan (.cornerLeft 0) true).IsRowList true 0 [(3, 2), (0, 0)]
    decide +kernel
  · change (restPlan (.cornerRight 0) false).CrossesOnly false 0 1 [] (3, 2) (0, 0) [] true ∧
      (restPlan (.cornerRight 0) false).IsRowList false 0 [(3, 2), (0, 0)]
    decide +kernel
  · change (restPlan (.cornerRight 0) true).CrossesOnly true 0 1 [] (0, 0) (3, 2) [] false ∧
      (restPlan (.cornerRight 0) true).IsRowList true 0 [(3, 2), (0, 0)]
    decide +kernel

/-- The low left flip at rest turns all legs inside its crossing. -/
theorem isTurnTwice_lowLeft :
    (restPlan .lowLeft false).IsTurnTwice 1 3 2 0 1 0 ∧
      (restPlan .lowLeft true).IsTurnTwice 2 0 1 3 0 1 := by
  decide +kernel

namespace IsWindowCut

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {hθ : TensorCat.IsRibbon θ}

/-- **The span of a turn to the right.** -/
theorem hasSpanValue_turnRight (hS : IsWindowCut G P W L) (hK : IsCouponOf G c₀ col a b c d)
    {m m' : ℕ} (h : P.IsTurnRight a b c d m m')
    (t : signedObj (col a, true) ⊗ signedObj (col b, true) ⟶
      signedObj (col c, true) ⊗ signedObj (col d, true))
    (ht : Arrow.mk t = Arrow.mk (D.colouring.coupon c₀)) :
    G.toGerm.HasSpanValue hθ W L (G.rowHeight false m) (G.rowHeight true m') []
      [branchIndex G (c, 2), branchIndex G (a, 0)] [branchIndex G (d, 0), branchIndex G (b, 2)] []
      (Mc := [(col c, !true), (col a, true)]) (Mc' := [(col d, true), (col b, !true)])
      (BookPicture.turnRight t (cupPair θ (col b) true) (capPair θ (col c) true)) := by
  obtain ⟨hM, hup, h₁, h₂, hv, hw, hcup, hcap, hP, hQ⟩ := h
  exact hS.turnRight (l := []) (r := []) (hS.hasSpanValue_middle hK hM h₁ h₂ hup t ht)
    (hK.letter_eq hS.planned hv) (hK.letter_eq hS.planned hw) hcup hcap hP hQ

/-- **The span of a turn to the left.** -/
theorem hasSpanValue_turnLeft (hS : IsWindowCut G P W L) (hK : IsCouponOf G c₀ col a b c d)
    {m m' : ℕ} (h : P.IsTurnLeft a b c d m m')
    (t : signedObj (col a, true) ⊗ signedObj (col b, true) ⟶
      signedObj (col c, true) ⊗ signedObj (col d, true))
    (ht : Arrow.mk t = Arrow.mk (D.colouring.coupon c₀)) :
    G.toGerm.HasSpanValue hθ W L (G.rowHeight false m) (G.rowHeight true m') []
      [branchIndex G (b, 0), branchIndex G (d, 2)] [branchIndex G (a, 2), branchIndex G (c, 0)] []
      (Mc := [(col b, true), (col d, false)]) (Mc' := [(col a, false), (col c, true)])
      (BookPicture.turnLeft t (cupPair θ (col a) false) (capPair θ (col d) false)) := by
  obtain ⟨hM, hup, h₁, h₂, hv, hw, hcup, hcap, hP, hQ⟩ := h
  exact hS.turnLeft (l := []) (r := []) (f := false) (e := false)
    (hS.hasSpanValue_middle hK hM h₁ h₂ hup t ht)
    (hK.letter_eq hS.planned hv) (hK.letter_eq hS.planned hw) hcup hcap hP hQ

/-- **The span of the coupon turned round.** -/
theorem hasSpanValue_turnTwice (hS : IsWindowCut G P W L) (hK : IsCouponOf G c₀ col a b c d)
    {m m' : ℕ} (h : P.IsTurnTwice a b c d m m')
    (t : signedObj (col a, true) ⊗ signedObj (col b, true) ⟶
      signedObj (col c, true) ⊗ signedObj (col d, true))
    (ht : Arrow.mk t = Arrow.mk (D.colouring.coupon c₀)) :
    G.toGerm.HasSpanValue hθ W L (G.rowHeight false m) (G.rowHeight true m') []
      [branchIndex G (d, 2), branchIndex G (c, 1)] [branchIndex G (b, 1), branchIndex G (a, 2)] []
      (Mc := [(col d, !true), (col c, !true)]) (Mc' := [(col b, !true), (col a, !true)])
      (BookPicture.turnRight
        (BookPicture.turnRight t (cupPair θ (col b) true) (capPair θ (col c) true))
        (cupPair θ (col a) true) (capPair θ (col d) true)) := by
  obtain ⟨hM, hup, h₁, h₂, ⟨hc, hb, ha, hd⟩, hcup, hcap, hP₁, hQ₁, hcup', hcap', hP, hQ⟩ := h
  exact hS.turnRight (l := []) (r := [])
    (hS.turnRight (l := [(d, 2)]) (r := [(a, 2)])
      (hS.hasSpanValue_middle (l := [(d, 2), (c, 1)]) (r := [(b, 1), (a, 2)]) hK hM h₁ h₂ hup t ht)
      (hK.letter_eq hS.planned hc) (hK.letter_eq hS.planned hb) hcup hcap hP₁ hQ₁)
    (hK.letter_eq hS.planned hd) (hK.letter_eq hS.planned ha) hcup' hcap' hP hQ

/-- **The first flip of a crossing**: a turn to the left, a crossing and a turn to the left, with
a crossing below. -/
theorem hasSpanValue_lowZero (hS : IsWindowCut G (windowPlan 0 false) W L)
    (hK : IsCouponOf G c₀ col 2 0 1 3)
    (t : signedObj (col 2, true) ⊗ signedObj (col 0, true) ⟶
      signedObj (col 1, true) ⊗ signedObj (col 3, true))
    (ht : Arrow.mk t = Arrow.mk (D.colouring.coupon c₀)) :
    G.toGerm.HasSpanValue hθ W L (G.rowHeight false 0) (G.rowHeight true 0) []
      [branchIndex G (1, 2), branchIndex G (0, 0)] [branchIndex G (3, 2), branchIndex G (2, 1)] []
      (Mc := [(col 1, false), (col 0, true)]) (Mc' := [(col 3, true), (col 2, false)])
      (crossMap true (signedObj (col 1, false)) (signedObj (col 0, true)) ≫
        BookPicture.turnLeft
          (crossMap true (signedObj (col 3, false)) (signedObj (col 0, true)) ≫
            BookPicture.turnLeft t (cupPair θ (col 2) false) (capPair θ (col 3) false))
          (cupPair θ (col 3) true) (capPair θ (col 1) false)) := by
  have hp := hS.planned
  exact hS.crossing_below (l := []) (r := [])
    (hS.turnLeft (l := []) (r := []) (v := (3, 2)) (v' := (3, 1)) (w' := (1, 0)) (w := (1, 2))
      (f := true) (e := false) (n₀ := 1)
      (hS.crossing_below (l := [(3, 2)]) (r := [(1, 2)]) (n₀ := 2)
        (hS.turnLeft (l := [(3, 2)]) (r := [(1, 2)]) (v := (2, 1)) (w := (3, 1)) (f := false)
          (e := false) (n₀ := 3) (n₃ := 3)
          (hS.hasSpanValue_middle (n := 4) (n' := 4) (l := [(3, 2), (2, 1)])
            (r := [(3, 1), (1, 2)]) hK (by decide +kernel) (by decide +kernel) (by decide +kernel)
            (by decide +kernel) t ht)
          (hK.letter_eq hp (by decide +kernel)) (hK.letter_eq hp (by decide +kernel))
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
        (by norm_num) (by decide +kernel) (by decide +kernel))
      (hK.letter_eq hp (by decide +kernel)) (hK.letter_eq hp (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by norm_num) (by decide +kernel) (by decide +kernel)

/-- **The first flip of a crossing run backwards**: turns to the right and crossings above. -/
theorem hasSpanValue_lowZeroBack (hS : IsWindowCut G (windowPlan 0 true) W L)
    (hK : IsCouponOf G c₀ col 1 3 2 0)
    (t : signedObj (col 1, true) ⊗ signedObj (col 3, true) ⟶
      signedObj (col 2, true) ⊗ signedObj (col 0, true))
    (ht : Arrow.mk t = Arrow.mk (D.colouring.coupon c₀)) :
    G.toGerm.HasSpanValue hθ W L (G.rowHeight false 0) (G.rowHeight true 0) []
      [branchIndex G (3, 2), branchIndex G (2, 1)] [branchIndex G (1, 2), branchIndex G (0, 0)] []
      (Mc := [(col 3, true), (col 2, false)]) (Mc' := [(col 1, false), (col 0, true)])
      (BookPicture.turnRight
          (BookPicture.turnRight t (cupPair θ (col 3) true) (capPair θ (col 2) true) ≫
            crossMap false (signedObj (col 0, true)) (signedObj (col 3, false)))
          (cupPair θ (col 1) true) (capPair θ (col 3) false) ≫
        crossMap false (signedObj (col 0, true)) (signedObj (col 1, false))) := by
  have hp := hS.planned
  exact hS.crossing_above (l := []) (r := [])
    (hS.turnRight (l := []) (r := []) (v' := (3, 2)) (w := (1, 0)) (w' := (1, 2)) (v := (3, 1))
      (f := true) (e := false) (n₃ := 1)
      (hS.crossing_above (l := [(3, 2)]) (r := [(1, 2)]) (n₃ := 2)
        (hS.turnRight (l := [(3, 2)]) (r := [(1, 2)]) (v' := (2, 1)) (w' := (3, 1)) (f := true)
          (e := true) (n₀ := 2) (n₃ := 3)
          (hS.hasSpanValue_middle (n := 4) (n' := 4) (l := [(3, 2), (2, 1)])
            (r := [(3, 1), (1, 2)]) hK (by decide +kernel) (by decide +kernel) (by decide +kernel)
            (by decide +kernel) t ht)
          (hK.letter_eq hp (by decide +kernel)) (hK.letter_eq hp (by decide +kernel))
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
        (by norm_num) (by decide +kernel) (by decide +kernel))
      (hK.letter_eq hp (by decide +kernel)) (hK.letter_eq hp (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by norm_num) (by decide +kernel) (by decide +kernel)

/-- **The second flip of a crossing**: a saddle with the cup beside the coupon, and a crossing
below. -/
theorem hasSpanValue_lowOne (hS : IsWindowCut G (windowPlan 1 false) W L)
    (hK : IsCouponOf G c₀ col 2 0 1 3)
    (t : signedObj (col 2, true) ⊗ signedObj (col 0, true) ⟶
      signedObj (col 1, true) ⊗ signedObj (col 3, true))
    (ht : Arrow.mk t = Arrow.mk (D.colouring.coupon c₀)) :
    G.toGerm.HasSpanValue hθ W L (G.rowHeight false 0) (G.rowHeight true 0) []
      [branchIndex G (3, 2), branchIndex G (2, 0)] [branchIndex G (1, 0), branchIndex G (0, 1)] []
      (Mc := [(col 3, false), (col 2, true)]) (Mc' := [(col 1, true), (col 0, !true)])
      (crossMap true (signedObj (col 3, false)) (signedObj (col 2, true)) ≫
        BookPicture.saddle t (crossMap true (signedObj (col 3, false)) (signedObj (col 0, true)))
          (cupPair θ (col 0) true) (capPair θ (col 3) false)) := by
  have hp := hS.planned
  exact hS.crossing_below (l := []) (r := [])
    (hS.cupBeside (l := []) (r := []) (v := (3, 2)) (w' := (0, 1)) (f := true) (e := false)
      (n₀ := 1) (n₃ := 2) (x := true)
      (hS.hasSpanValue_middle (n := 4) (n' := 4) (l := []) (r := [(0, 1), (3, 2)]) hK
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) t ht)
      (hK.letter_eq hp (by decide +kernel)) (hK.letter_eq hp (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel))
    (by norm_num) (by decide +kernel) (by decide +kernel)

/-- **The second flip of a crossing run backwards**: a saddle and a crossing above. -/
theorem hasSpanValue_lowOneBack (hS : IsWindowCut G (windowPlan 1 true) W L)
    (hK : IsCouponOf G c₀ col 1 3 2 0)
    (t : signedObj (col 1, true) ⊗ signedObj (col 3, true) ⟶
      signedObj (col 2, true) ⊗ signedObj (col 0, true))
    (ht : Arrow.mk t = Arrow.mk (D.colouring.coupon c₀)) :
    G.toGerm.HasSpanValue hθ W L (G.rowHeight false 0) (G.rowHeight true 0) []
      [branchIndex G (1, 0), branchIndex G (0, 1)] [branchIndex G (3, 2), branchIndex G (2, 0)] []
      (Mc := [(col 1, true), (col 0, false)]) (Mc' := [(col 3, false), (col 2, true)])
      (BookPicture.saddle t (crossMap false (signedObj (col 0, false)) (signedObj (col 3, true)))
          (cupPair θ (col 3) true) (capPair θ (col 0) false) ≫
        crossMap false (signedObj (col 2, true)) (signedObj (col 3, false))) := by
  have hp := hS.planned
  exact hS.crossing_above (l := []) (r := [])
    (hS.saddle (l := []) (r := []) (v := (0, 1)) (w' := (3, 2)) (f := true) (e := false)
      (n₁ := 2) (n₄ := 1) (x := false)
      (hS.hasSpanValue_middle (n := 4) (n' := 4) (l := []) (r := [(0, 1), (3, 2)]) hK
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) t ht)
      (hK.letter_eq hp (by decide +kernel)) (hK.letter_eq hp (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel))
    (by norm_num) (by decide +kernel) (by decide +kernel)

/-- **The seventh flip of a crossing** is the coupon. -/
theorem hasSpanValue_lowSeven (hS : IsWindowCut G (windowPlan 7 false) W L)
    (hK : IsCouponOf G c₀ col 1 3 2 0)
    (t : signedObj (col 1, true) ⊗ signedObj (col 3, true) ⟶
      signedObj (col 2, true) ⊗ signedObj (col 0, true))
    (ht : Arrow.mk t = Arrow.mk (D.colouring.coupon c₀)) :
    G.toGerm.HasSpanValue hθ W L (G.rowHeight false 0) (G.rowHeight true 0) []
      [branchIndex G (1, 0), branchIndex G (3, 0)] [branchIndex G (2, 0), branchIndex G (0, 0)] []
      (Mc := [(col 1, true), (col 3, true)]) (Mc' := [(col 2, true), (col 0, true)]) t :=
  hS.hasSpanValue_middle (l := []) (r := []) hK (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) t ht

/-- **The seventh flip of a crossing run backwards** is the coupon. -/
theorem hasSpanValue_lowSevenBack (hS : IsWindowCut G (windowPlan 7 true) W L)
    (hK : IsCouponOf G c₀ col 2 0 1 3)
    (t : signedObj (col 2, true) ⊗ signedObj (col 0, true) ⟶
      signedObj (col 1, true) ⊗ signedObj (col 3, true))
    (ht : Arrow.mk t = Arrow.mk (D.colouring.coupon c₀)) :
    G.toGerm.HasSpanValue hθ W L (G.rowHeight false 0) (G.rowHeight true 0) []
      [branchIndex G (2, 0), branchIndex G (0, 0)] [branchIndex G (1, 0), branchIndex G (3, 0)] []
      (Mc := [(col 2, true), (col 0, true)]) (Mc' := [(col 1, true), (col 3, true)]) t :=
  hS.hasSpanValue_middle (l := []) (r := []) hK (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) t ht

/-- **The high right flip at rest**: the coupon and a crossing below. -/
theorem hasSpanValue_highRight (hS : IsWindowCut G (restPlan .highRight false) W L)
    (hK : IsCouponOf G c₀ col 1 3 2 0)
    (t : signedObj (col 1, true) ⊗ signedObj (col 3, true) ⟶
      signedObj (col 2, true) ⊗ signedObj (col 0, true))
    (ht : Arrow.mk t = Arrow.mk (D.colouring.coupon c₀)) :
    G.toGerm.HasSpanValue hθ W L (G.rowHeight false 0) (G.rowHeight true 0) []
      [branchIndex G (3, 0), branchIndex G (1, 0)] [branchIndex G (2, 0), branchIndex G (0, 0)] []
      (Mc := [(col 3, true), (col 1, true)]) (Mc' := [(col 2, true), (col 0, true)])
      (crossMap true (signedObj (col 3, true)) (signedObj (col 1, true)) ≫ t) :=
  hS.crossing_below (l := []) (r := []) (n₁ := 1)
    (hS.hasSpanValue_middle (l := []) (r := []) hK (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) t ht)
    (by norm_num) (by decide +kernel) (by decide +kernel)

/-- **The high right flip at rest run backwards**: the coupon and a crossing above. -/
theorem hasSpanValue_highRightBack (hS : IsWindowCut G (restPlan .highRight true) W L)
    (hK : IsCouponOf G c₀ col 2 0 1 3)
    (t : signedObj (col 2, true) ⊗ signedObj (col 0, true) ⟶
      signedObj (col 1, true) ⊗ signedObj (col 3, true))
    (ht : Arrow.mk t = Arrow.mk (D.colouring.coupon c₀)) :
    G.toGerm.HasSpanValue hθ W L (G.rowHeight false 0) (G.rowHeight true 0) []
      [branchIndex G (2, 0), branchIndex G (0, 0)] [branchIndex G (3, 0), branchIndex G (1, 0)] []
      (Mc := [(col 2, true), (col 0, true)]) (Mc' := [(col 3, true), (col 1, true)])
      (t ≫ crossMap false (signedObj (col 1, true)) (signedObj (col 3, true))) :=
  hS.crossing_above (l := []) (r := []) (n₂ := 1)
    (hS.hasSpanValue_middle (l := []) (r := []) hK (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) t ht)
    (by norm_num) (by decide +kernel) (by decide +kernel)

/-- **A corner**: a turn to the left and a crossing below. -/
theorem hasSpanValue_corner {k : ℕ} {s : RestKind k}
    (hs : s = .cornerLeft k ∨ s = .cornerRight k) (hS : IsWindowCut G (restPlan s false) W L)
    (hK : IsCouponOf G c₀ col 2 0 1 3)
    (t : signedObj (col 2, true) ⊗ signedObj (col 0, true) ⟶
      signedObj (col 1, true) ⊗ signedObj (col 3, true))
    (ht : Arrow.mk t = Arrow.mk (D.colouring.coupon c₀)) :
    G.toGerm.HasSpanValue hθ W L (G.rowHeight false 0) (G.rowHeight true 0) []
      [branchIndex G (3, 2), branchIndex G (0, 0)] [branchIndex G (2, 2), branchIndex G (1, 0)] []
      (Mc := [(col 3, false), (col 0, true)]) (Mc' := [(col 2, false), (col 1, true)])
      (crossMap true (signedObj (col 3, false)) (signedObj (col 0, true)) ≫
        BookPicture.turnLeft t (cupPair θ (col 2) false) (capPair θ (col 3) false)) := by
  have hX := crossesOnly_corner hs false
  exact hS.crossing_below (l := []) (r := [])
    (hS.hasSpanValue_turnLeft hK (isTurn_corner hs).1 t ht) (by norm_num) hX.1 hX.2

/-- **A corner run backwards**: a turn to the right and a crossing above. -/
theorem hasSpanValue_cornerBack {k : ℕ} {s : RestKind k}
    (hs : s = .cornerLeft k ∨ s = .cornerRight k) (hS : IsWindowCut G (restPlan s true) W L)
    (hK : IsCouponOf G c₀ col 1 3 2 0)
    (t : signedObj (col 1, true) ⊗ signedObj (col 3, true) ⟶
      signedObj (col 2, true) ⊗ signedObj (col 0, true))
    (ht : Arrow.mk t = Arrow.mk (D.colouring.coupon c₀)) :
    G.toGerm.HasSpanValue hθ W L (G.rowHeight false 0) (G.rowHeight true 0) []
      [branchIndex G (2, 2), branchIndex G (1, 0)] [branchIndex G (3, 2), branchIndex G (0, 0)] []
      (Mc := [(col 2, !true), (col 1, true)]) (Mc' := [(col 3, !true), (col 0, true)])
      (BookPicture.turnRight t (cupPair θ (col 3) true) (capPair θ (col 2) true) ≫
        crossMap false (signedObj (col 0, true)) (signedObj (col 3, !true))) := by
  have hX := crossesOnly_corner hs true
  exact hS.crossing_above (l := []) (r := [])
    (hS.hasSpanValue_turnRight hK (isTurn_corner hs).2 t ht) (by norm_num) hX.1 hX.2

/-- **The low left flip at rest**: the coupon turned round and a crossing below. -/
theorem hasSpanValue_lowLeft (hS : IsWindowCut G (restPlan .lowLeft false) W L)
    (hK : IsCouponOf G c₀ col 1 3 2 0)
    (t : signedObj (col 1, true) ⊗ signedObj (col 3, true) ⟶
      signedObj (col 2, true) ⊗ signedObj (col 0, true))
    (ht : Arrow.mk t = Arrow.mk (D.colouring.coupon c₀)) :
    G.toGerm.HasSpanValue hθ W L (G.rowHeight false 0) (G.rowHeight true 0) []
      [branchIndex G (2, 1), branchIndex G (0, 2)] [branchIndex G (3, 1), branchIndex G (1, 2)] []
      (Mc := [(col 2, !true), (col 0, !true)]) (Mc' := [(col 3, !true), (col 1, !true)])
      (crossMap true (signedObj (col 2, !true)) (signedObj (col 0, !true)) ≫
        BookPicture.turnRight
          (BookPicture.turnRight t (cupPair θ (col 3) true) (capPair θ (col 2) true))
          (cupPair θ (col 1) true) (capPair θ (col 0) true)) :=
  hS.crossing_below (l := []) (r := [])
    (hS.hasSpanValue_turnTwice hK isTurnTwice_lowLeft.1 t ht) (by norm_num) (by decide +kernel)
    (by decide +kernel)

/-- **The low left flip at rest run backwards**: the coupon turned round and a crossing above. -/
theorem hasSpanValue_lowLeftBack (hS : IsWindowCut G (restPlan .lowLeft true) W L)
    (hK : IsCouponOf G c₀ col 2 0 1 3)
    (t : signedObj (col 2, true) ⊗ signedObj (col 0, true) ⟶
      signedObj (col 1, true) ⊗ signedObj (col 3, true))
    (ht : Arrow.mk t = Arrow.mk (D.colouring.coupon c₀)) :
    G.toGerm.HasSpanValue hθ W L (G.rowHeight false 0) (G.rowHeight true 0) []
      [branchIndex G (3, 2), branchIndex G (1, 1)] [branchIndex G (2, 2), branchIndex G (0, 1)] []
      (Mc := [(col 3, !true), (col 1, !true)]) (Mc' := [(col 2, !true), (col 0, !true)])
      (BookPicture.turnRight
          (BookPicture.turnRight t (cupPair θ (col 0) true) (capPair θ (col 1) true))
          (cupPair θ (col 2) true) (capPair θ (col 3) true) ≫
        crossMap false (signedObj (col 0, !true)) (signedObj (col 2, !true))) :=
  hS.crossing_above (l := []) (r := [])
    (hS.hasSpanValue_turnTwice hK isTurnTwice_lowLeft.2 t ht) (by norm_num) (by decide +kernel)
    (by decide +kernel)

end IsWindowCut

end DefectTQFT.SurgeryHQFT.OpenBook.Cell

end
