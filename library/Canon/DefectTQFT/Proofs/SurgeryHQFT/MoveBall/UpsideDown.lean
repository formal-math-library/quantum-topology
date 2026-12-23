/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.Mirror
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.Branches
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Pictures upside down

A picture is another one upside down when its ribbons are those of the other one reflected in
the middle height and run backwards, in the same colours, and its coupons lie at the reflected
heights.  Branches go to branches that point the same way, rows to rows at the opposite heights
with the same words, a cup gives a cap, a cap a cup, and a crossing the inverse crossing: so what
is read off one picture is read off the other without looking at it again.

## Main definitions

* `RibbonGraphB.Diagram.IsUpsideDown`: one picture is another one upside down.
* `RibbonGraphB.Diagram.IsUpsideDown.branch`: the branch over a branch.

## Main results

* `RibbonGraphB.Diagram.IsUpsideDown.isRowOf`, `RibbonGraphB.Diagram.IsUpsideDown.row_word`: the
  rows.
* `RibbonGraphB.Diagram.IsUpsideDown.hasOneHorizontalBetween`: slabs with one turn.
* `RibbonGraphB.Diagram.IsUpsideDown.hasSlabValue_cap`,
  `RibbonGraphB.Diagram.IsUpsideDown.hasSlabValue_cup`,
  `RibbonGraphB.Diagram.IsUpsideDown.hasSlabValue_crossing`: the slabs.
-/

open Set Function CategoryTheory MonoidalCategory Autonomous
open TangleB.RibbonCat
open DefectTQFT.MoveBall (upsideDown)
open DefectTQFT.FrobeniusNetwork (HasOneHorizontalBetween)
open scoped ContDiff

universe v u

noncomputable section

namespace RibbonGraphB.Diagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B A' B' : Boundary C}

/-- Branches with the same ribbon, times and way are the same. -/
theorem Branch.eq_of_fields {D : Diagram A B} {β β' : D.Branch}
    (hr : β.ribbon = β'.ribbon) (h₀ : β.start = β'.start) (h₁ : β.stop = β'.stop)
    (hu : β.up = β'.up) : β = β' := by
  cases β
  cases β'
  simp only at hr h₀ h₁ hu
  subst hr h₀ h₁ hu
  rfl

/-- **A picture is another one upside down**, its ribbons run backwards. -/
structure IsUpsideDown (D' : Diagram A' B') (D : Diagram A B)
    (ρ : Fin D'.graph.ribbons ≃ Fin D.graph.ribbons) : Prop where
  strand : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, D'.strand r s = upsideDown (D.strand (ρ r) (1 - s))
  dir : ∀ r, D'.graph.dir r = D.graph.dir (ρ r)
  colour : ∀ r, D'.colouring.ribbon r = D.colouring.ribbon (ρ r)
  plaque : ∀ c, ∀ q ∈ unitSquare, ∃ c₀, ∃ q₀ ∈ unitSquare,
    (D'.plaque c q).2.2 = 1 - (D.plaque c₀ q₀).2.2

namespace IsUpsideDown

variable {D' : Diagram A' B'} {D : Diagram A B} {ρ : Fin D'.graph.ribbons ≃ Fin D.graph.ribbons}
  (hU : D'.IsUpsideDown D ρ)
include hU

theorem eqOn_height (r : Fin D'.graph.ribbons) :
    EqOn (fun s => (D'.strand r s).2.2) (fun s => 1 - (D.strand (ρ r) (1 - s)).2.2)
      (Icc (0 : ℝ) 1) :=
  fun s hs => congrArg (fun x : ℝ × ℝ × ℝ => x.2.2) (hU.strand r s hs)

/-- The heights rise and fall as in the picture. -/
theorem deriv_height (r : Fin D'.graph.ribbons) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (deriv (D'.strand r) s).2.2 = (deriv (D.strand (ρ r)) (1 - s)).2.2 := by
  have h : ∀ {A B : Boundary C} (D : Diagram A B) (r : Fin D.graph.ribbons) (s : ℝ),
      HasDerivAt (fun t => (D.strand r t).2.2) (deriv (D.strand r) s).2.2 s := fun D r s =>
    (hasFDerivAt_snd.comp_hasDerivAt s (hasFDerivAt_snd.comp_hasDerivAt s
      ((D.strand_contDiff r).differentiable (by simp) s).hasDerivAt) :)
  have hd : HasDerivAt (fun t => 1 - (D.strand (ρ r) (1 - t)).2.2)
      ((deriv (D.strand (ρ r)) (1 - s)).2.2) s := by
    simpa [Function.comp_def] using
      (((h D (ρ r) (1 - s)).comp s ((hasDerivAt_id s).const_sub 1)).const_sub 1)
  exact (uniqueDiffOn_Icc zero_lt_one s hs).eq_deriv _ (h D' r s).hasDerivWithinAt
    (hd.hasDerivWithinAt.congr (fun t ht => hU.eqOn_height r ht) (hU.eqOn_height r hs))

/-- The second derivative of a height changes its sign. -/
theorem iteratedDeriv_height (r : Fin D'.graph.ribbons) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    iteratedDeriv 2 (fun t => (D'.strand r t).2.2) s =
      -iteratedDeriv 2 (fun t => (D.strand (ρ r) t).2.2) (1 - s) := by
  have h : ∀ {A B : Boundary C} (D : Diagram A B) (r : Fin D.graph.ribbons),
      ContDiff ℝ ∞ fun t => (D.strand r t).2.2 := fun D r =>
    (D.strand_contDiff r).snd.snd
  have hu := uniqueDiffOn_Icc (zero_lt_one' ℝ)
  have h₂ : ((2 : ℕ) : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  have hg : ContDiff ℝ (2 : ℕ) fun t => 1 - (D.strand (ρ r) (1 - t)).2.2 :=
    contDiff_const.sub (((h D (ρ r)).of_le h₂).comp (contDiff_const.sub contDiff_id))
  rw [← iteratedDerivWithin_eq_iteratedDeriv hu ((h D' r).of_le h₂).contDiffAt hs,
    iteratedDerivWithin_congr (hU.eqOn_height r) hs,
    iteratedDerivWithin_eq_iteratedDeriv hu hg.contDiffAt hs,
    iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one,
    show deriv (fun t => 1 - (D.strand (ρ r) (1 - t)).2.2) =
      fun t => deriv (fun t => (D.strand (ρ r) t).2.2) (1 - t) from funext fun t => by
        rw [deriv_const_sub, deriv_comp_const_sub (f := fun t => (D.strand (ρ r) t).2.2), neg_neg],
    deriv_comp_const_sub]

/-- Where nothing is horizontal, nothing is upside down. -/
theorem deriv_height_ne_zero {a b : ℝ}
    (hmono : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (D.strand r s).2.2 ∈ Icc a b →
      (deriv (D.strand r) s).2.2 ≠ 0)
    (r : Fin D'.graph.ribbons) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1)
    (hz : (D'.strand r s).2.2 ∈ Icc (1 - b) (1 - a)) : (deriv (D'.strand r) s).2.2 ≠ 0 := by
  rw [hU.deriv_height r hs]
  refine hmono (ρ r) (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ ?_
  rw [hU.strand r s hs] at hz
  simp only [upsideDown, mem_Icc] at hz ⊢
  constructor <;> linarith [hz.1, hz.2]

/-- The coupons stay away from the opposite heights. -/
theorem plaque_notMem {a b : ℝ} (hc : ∀ c, ∀ q ∈ unitSquare, (D.plaque c q).2.2 ∉ Icc a b)
    (c : Fin D'.graph.coupons) (q : ℝ × ℝ) (hq : q ∈ unitSquare) :
    (D'.plaque c q).2.2 ∉ Icc (1 - b) (1 - a) := fun hz => by
  obtain ⟨c₀, q₀, hq₀, e⟩ := hU.plaque c q hq
  rw [e] at hz
  exact hc c₀ q₀ hq₀ ⟨by linarith [hz.2], by linarith [hz.1]⟩

/-- **One turn**, upside down. -/
theorem hasOneHorizontalBetween {a b : ℝ} (h : HasOneHorizontalBetween D a b) :
    HasOneHorizontalBetween D' (1 - b) (1 - a) := by
  have key : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (D'.strand r s).2.2 ∈ Icc (1 - b) (1 - a) →
      (deriv (D'.strand r) s).2.2 = 0 → (1 - s) ∈ Icc (0 : ℝ) 1 ∧
        (D.strand (ρ r) (1 - s)).2.2 ∈ Icc a b ∧ (deriv (D.strand (ρ r)) (1 - s)).2.2 = 0 :=
    fun r s hs hz h0 => by
      rw [hU.strand r s hs] at hz
      simp only [upsideDown, mem_Icc] at hz
      exact ⟨⟨by linarith [hs.2], by linarith [hs.1]⟩, ⟨by linarith [hz.2], by linarith [hz.1]⟩,
        (hU.deriv_height r hs).symm.trans h0⟩
  intro r s hs hz h0
  obtain ⟨hs₁, hz₁, h₁⟩ := key r s hs hz h0
  obtain ⟨hin, h2, hall⟩ := h _ _ hs₁ hz₁ h₁
  refine ⟨?_, ?_, fun r' s' hs' hz' h0' => ?_⟩
  · rw [hU.strand r s hs]
    exact ⟨sub_lt_sub_left hin.2 1, sub_lt_sub_left hin.1 1⟩
  · rwa [hU.iteratedDeriv_height r hs, ne_eq, neg_eq_zero]
  · obtain ⟨hs₂, hz₂, h₂⟩ := key r' s' hs' hz' h0'
    obtain ⟨hr, he⟩ := hall _ _ hs₂ hz₂ h₂
    exact ⟨ρ.injective hr, by linarith⟩

/-! ### Branches -/

/-- **The branch over a branch.** -/
def branch (β : D.Branch) : D'.Branch where
  ribbon := ρ.symm β.ribbon
  start := 1 - β.stop
  stop := 1 - β.start
  start_lt_stop := by linarith [β.start_lt_stop]
  subset := by
    have h₀ := β.subset (left_mem_Icc.2 β.start_lt_stop.le)
    have h₁ := β.subset (right_mem_Icc.2 β.start_lt_stop.le)
    exact Icc_subset_Icc (by linarith [h₁.2]) (by linarith [h₀.1])
  up := β.up
  height_deriv s hs := by
    have h₀ := β.subset (left_mem_Icc.2 β.start_lt_stop.le)
    have h₁ := β.subset (right_mem_Icc.2 β.start_lt_stop.le)
    rw [hU.deriv_height _ ⟨by linarith [hs.1, h₁.2], by linarith [hs.2, h₀.1]⟩,
      ρ.apply_symm_apply]
    exact β.height_deriv (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩

theorem mem_branch_iff (β : D.Branch) {s : ℝ} :
    s ∈ Icc (hU.branch β).start (hU.branch β).stop ↔ 1 - s ∈ Icc β.start β.stop :=
  ⟨fun h => ⟨by linarith [show s ≤ 1 - β.start from h.2],
      by linarith [show 1 - β.stop ≤ s from h.1]⟩,
    fun h => ⟨show 1 - β.stop ≤ s by linarith [h.2], show s ≤ 1 - β.start by linarith [h.1]⟩⟩

theorem mem_unit_of_mem_branch {β : D.Branch} {s : ℝ}
    (hs : s ∈ Icc (hU.branch β).start (hU.branch β).stop) : s ∈ Icc (0 : ℝ) 1 :=
  (hU.branch β).subset hs

theorem strand_branch (β : D.Branch) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    D'.strand (hU.branch β).ribbon s = upsideDown (D.strand β.ribbon (1 - s)) :=
  (hU.strand _ s hs).trans (congrArg (fun r => upsideDown (D.strand r (1 - s)))
    (ρ.apply_symm_apply _))

theorem height_branch (β : D.Branch) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (hU.branch β).height s = 1 - β.height (1 - s) :=
  congrArg (fun x : ℝ × ℝ × ℝ => x.2.2) (hU.strand_branch β hs)

theorem bottom_branch (β : D.Branch) : (hU.branch β).bottom = 1 - β.top := by
  have h₀ := β.subset (left_mem_Icc.2 β.start_lt_stop.le)
  have h₁ := β.subset (right_mem_Icc.2 β.start_lt_stop.le)
  show (hU.branch β).height (if β.up then 1 - β.stop else 1 - β.start) =
    1 - β.height (if β.up then β.stop else β.start)
  cases β.up <;> simp only [Bool.false_eq_true, if_false, if_true] <;>
    rw [hU.height_branch β ⟨by linarith [h₀.2, h₁.2], by linarith [h₀.1, h₁.1]⟩, sub_sub_cancel]

theorem top_branch (β : D.Branch) : (hU.branch β).top = 1 - β.bottom := by
  have h₀ := β.subset (left_mem_Icc.2 β.start_lt_stop.le)
  have h₁ := β.subset (right_mem_Icc.2 β.start_lt_stop.le)
  show (hU.branch β).height (if β.up then 1 - β.start else 1 - β.stop) =
    1 - β.height (if β.up then β.start else β.stop)
  cases β.up <;> simp only [Bool.false_eq_true, if_false, if_true] <;>
    rw [hU.height_branch β ⟨by linarith [h₀.2, h₁.2], by linarith [h₀.1, h₁.1]⟩, sub_sub_cancel]

theorem sign_branch (β : D.Branch) : (hU.branch β).sign = β.sign := by
  show (if β.up then D'.graph.dir (ρ.symm β.ribbon) else !D'.graph.dir (ρ.symm β.ribbon)) = _
  rw [hU.dir, ρ.apply_symm_apply]
  rfl

theorem colour_branch (β : D.Branch) :
    D'.colouring.ribbon (hU.branch β).ribbon = D.colouring.ribbon β.ribbon :=
  (hU.colour _).trans (congrArg _ (ρ.apply_symm_apply _))

theorem crosses_branch {β : D.Branch} {z : ℝ} (h : β.Crosses z) :
    (hU.branch β).Crosses (1 - z) := by
  obtain ⟨⟨t, ht, e⟩, hd⟩ := h
  have hm : 1 - t ∈ Icc (hU.branch β).start (hU.branch β).stop :=
    (hU.mem_branch_iff β).2 (by simpa using ht)
  refine ⟨⟨1 - t, hm, ?_⟩, fun s hs es => ?_⟩
  · rw [hU.height_branch β (hU.mem_unit_of_mem_branch hm), sub_sub_cancel, e]
  · rw [hU.height_branch β (hU.mem_unit_of_mem_branch hs), sub_right_inj] at es
    refine lt_of_lt_of_eq (hd _ ((hU.mem_branch_iff β).1 hs) es) ?_
    rw [hU.deriv_height _ (hU.mem_unit_of_mem_branch hs)]
    exact congrArg (fun r => outward β.up * (deriv (D.strand r) (1 - s)).2.2)
      (ρ.apply_symm_apply _).symm

/-- **The branches over covering branches cover.** -/
theorem isCoveredBy {a b : ℝ} {ι : Type*} {β : ι → D.Branch} (h : D.IsCoveredBy a b β) :
    D'.IsCoveredBy (1 - b) (1 - a) (hU.branch ∘ β) := by
  intro r s hs hz
  rw [hU.strand r s hs] at hz
  simp only [upsideDown, mem_Icc] at hz
  obtain ⟨i, hi, hs'⟩ := h (ρ r) (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    ⟨by linarith [hz.2], by linarith [hz.1]⟩
  exact ⟨i, (congrArg ρ.symm hi).trans (ρ.symm_apply_apply r), (hU.mem_branch_iff _).2 hs'⟩

variable {z z' : ℝ} {n m : ℕ} {γ : Fin n → D.Branch} {γ' : Fin m → D.Branch}

/-- **A row upside down** at the opposite height. -/
theorem isRowOf (h : D.IsRowOf z γ) : D'.IsRowOf (1 - z) (hU.branch ∘ γ) := by
  refine ⟨fun i => hU.crosses_branch (h.crosses i), fun r s hs hr => ?_,
    fun i j hij s hs s' hs' hzs hzs' => ?_⟩
  · rw [hU.strand r s hs] at hr
    obtain ⟨i, hi, hs'⟩ := h.all (ρ r) (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
      (sub_right_inj.1 hr)
    exact ⟨i, (congrArg ρ.symm hi).trans (ρ.symm_apply_apply r), (hU.mem_branch_iff _).2 hs'⟩
  · have hI := hU.mem_unit_of_mem_branch hs
    have hI' := hU.mem_unit_of_mem_branch hs'
    have := h.ordered i j hij _ ((hU.mem_branch_iff _).1 hs) _ ((hU.mem_branch_iff _).1 hs')
      (sub_right_injective ((hU.height_branch _ hI).symm.trans hzs))
      (sub_right_injective ((hU.height_branch _ hI').symm.trans hzs'))
    exact lt_of_eq_of_lt (congrArg (fun x : ℝ × ℝ × ℝ => x.2.1) (hU.strand_branch (γ i) hI))
      (lt_of_lt_of_eq this
        (congrArg (fun x : ℝ × ℝ × ℝ => x.2.1) (hU.strand_branch (γ j) hI')).symm)

/-- **A row upside down has the word of the row.** -/
theorem row_word (h : D.IsRowOf z γ) : (hU.isRowOf h).row.word = h.row.word := by
  rw [Diagram.IsRowOf.row_word, Diagram.IsRowOf.row_word]
  exact congrArg List.ofFn
    (funext fun i => Prod.ext (hU.colour_branch (γ i)) (hU.sign_branch (γ i)))

/-- Two branches that join do so upside down. -/
theorem join {β β' : D.Branch}
    (h : β.ribbon = β'.ribbon ∧ ∃ c, c ∈ Icc β.start β.stop ∧ c ∈ Icc β'.start β'.stop ∧
      β.height c ∈ Icc z z') :
    (hU.branch β).ribbon = (hU.branch β').ribbon ∧ ∃ c,
      c ∈ Icc (hU.branch β).start (hU.branch β).stop ∧
        c ∈ Icc (hU.branch β').start (hU.branch β').stop ∧
          (hU.branch β).height c ∈ Icc (1 - z') (1 - z) := by
  obtain ⟨hr, c, hc, hc', hz⟩ := h
  have hm : 1 - c ∈ Icc (hU.branch β).start (hU.branch β).stop :=
    (hU.mem_branch_iff β).2 (by simpa using hc)
  refine ⟨congrArg ρ.symm hr, 1 - c, hm, (hU.mem_branch_iff β').2 (by simpa using hc'), ?_⟩
  rw [hU.height_branch β (hU.mem_unit_of_mem_branch hm), sub_sub_cancel]
  exact ⟨sub_le_sub_left hz.2 1, sub_le_sub_left hz.1 1⟩

/-! ### Slabs -/

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {hθ : TensorCat.IsRibbon θ} {W : Finset (ℝ × ℝ)} {L : Set ℝ}
  (hP : D.IsRowOf z γ) (hQ : D.IsRowOf z' γ') (hlt : z < z')
  (hc : ∀ c, ∀ q ∈ unitSquare, (D.plaque c q).2.2 ∉ Icc z z')
  {Lc Rc : List (C × Bool)}
include hlt hc

/-- **A cup gives a cap.** -/
theorem hasSlabValue_cap (hW : ∀ x ∈ Icc (1 - z') (1 - z), ∀ w ∈ W, x ∉ Icc w.1 w.2)
    (hone : HasOneHorizontalBetween D z z') (V : C) (d : Bool)
    (hp : hP.row.word = Lc ++ ([] ++ Rc)) (hq : hQ.row.word = Lc ++ ([(V, !d), (V, d)] ++ Rc))
    (hjoin : ∀ i j : Fin m, i.1 = Lc.length → j.1 = Lc.length + 1 →
      (γ' i).ribbon = (γ' j).ribbon ∧ ∃ c, c ∈ Icc (γ' i).start (γ' i).stop ∧
        c ∈ Icc (γ' j).start (γ' j).stop ∧ (γ' i).height c ∈ Icc z z') :
    HasSlabValue hθ D' W L (hU.isRowOf hQ).row (hU.isRowOf hP).row
      ((castIso signedObj ((hU.row_word hQ).trans hq)).hom ≫
        listWhiskerLeft signedObj Lc ((appIso signedObj [(V, !d), (V, d)] Rc).hom ≫
          ((valuation θ V).gen (.cap d) : listObj signedObj [(V, !d), (V, d)] ⟶
              listObj signedObj []) ▷ listObj signedObj Rc ≫
            (appIso signedObj [] Rc).inv) ≫
          (castIso signedObj ((hU.row_word hP).trans hp)).inv) :=
  hasSlabValue_cap_of_branches _ _ (sub_lt_sub_left hlt 1) hW (hU.plaque_notMem hc)
    (hU.hasOneHorizontalBetween hone) V d _ _ fun i j hi hj => hU.join (hjoin i j hi hj)

/-- **A cap gives a cup.** -/
theorem hasSlabValue_cup (hW : ∀ x ∈ Icc (1 - z') (1 - z), ∀ w ∈ W, x ∉ Icc w.1 w.2)
    (hone : HasOneHorizontalBetween D z z') (V : C) (d : Bool)
    (hp : hP.row.word = Lc ++ ([(V, d), (V, !d)] ++ Rc)) (hq : hQ.row.word = Lc ++ ([] ++ Rc))
    (hjoin : ∀ i j : Fin n, i.1 = Lc.length → j.1 = Lc.length + 1 →
      (γ i).ribbon = (γ j).ribbon ∧ ∃ c, c ∈ Icc (γ i).start (γ i).stop ∧
        c ∈ Icc (γ j).start (γ j).stop ∧ (γ i).height c ∈ Icc z z') :
    HasSlabValue hθ D' W L (hU.isRowOf hQ).row (hU.isRowOf hP).row
      ((castIso signedObj ((hU.row_word hQ).trans hq)).hom ≫
        listWhiskerLeft signedObj Lc ((appIso signedObj [] Rc).hom ≫
          ((valuation θ V).gen (.cup d) : listObj signedObj [] ⟶
              listObj signedObj [(V, d), (V, !d)]) ▷ listObj signedObj Rc ≫
            (appIso signedObj [(V, d), (V, !d)] Rc).inv) ≫
          (castIso signedObj ((hU.row_word hP).trans hp)).inv) :=
  hasSlabValue_cup_of_branches _ _ (sub_lt_sub_left hlt 1) hW (hU.plaque_notMem hc)
    (hU.hasOneHorizontalBetween hone) V d _ _ fun i j hi hj => hU.join (hjoin i j hi hj)

/-- **A crossing gives the inverse crossing.** -/
theorem hasSlabValue_crossing
    (hmono : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (D.strand r s).2.2 ∈ Icc z z' →
      (deriv (D.strand r) s).2.2 ≠ 0)
    (p : Bool) {y t : C × Bool}
    (hp : hP.row.word = Lc ++ y :: t :: Rc) (hq : hQ.row.word = Lc ++ t :: y :: Rc)
    (hswap : ∀ (i : Fin n) (j : Fin m),
      j.1 = Equiv.swap Lc.length (Lc.length + 1) i.1 → γ' j = γ i)
    (hfront : ∀ i i' : Fin n, ∀ s ∈ Icc (γ i).start (γ i).stop,
      ∀ s' ∈ Icc (γ i').start (γ i').stop, (γ i).height s ∈ Icc z z' →
        (D.strand (γ i).ribbon s).2 = (D.strand (γ i').ribbon s').2 →
          (D.strand (γ i).ribbon s).1 < (D.strand (γ i').ribbon s').1 →
            i.1 = (if p then Lc.length + 1 else Lc.length) ∧
              i'.1 = if p then Lc.length else Lc.length + 1) :
    HasSlabValue hθ D' W L (hU.isRowOf hQ).row (hU.isRowOf hP).row
      ((castIso signedObj ((hU.row_word hQ).trans hq)).hom ≫
        listWhiskerLeft signedObj Lc (passMap signedObj (!p) t [y] Rc) ≫
          (castIso signedObj ((hU.row_word hP).trans hp)).inv) := by
  have hn : Lc.length + 2 + Rc.length = n := by
    have := congrArg List.length hp
    simp [Diagram.IsRowOf.row_word] at this
    omega
  have hm : Lc.length + 2 + Rc.length = m := by
    have := congrArg List.length hq
    simp [Diagram.IsRowOf.row_word] at this
    omega
  have hidx : ∀ b : Fin m, ∃ a : Fin n, a.1 = Equiv.swap Lc.length (Lc.length + 1) b.1 ∧
      γ' b = γ a := fun b => by
    have hlt' : Equiv.swap Lc.length (Lc.length + 1) b.1 < n := by
      simp only [Equiv.swap_apply_def]
      split_ifs <;> omega
    exact ⟨⟨_, hlt'⟩, rfl, hswap _ b (by simp)⟩
  refine hasSlabValue_crossing_of_branches _ _ (sub_lt_sub_left hlt 1) (hU.plaque_notMem hc)
    (hU.deriv_height_ne_zero hmono) (!p) _ _ (fun b a hab => ?_)
    fun b b' s hs s' hs' hz heq hlt' => ?_
  · obtain ⟨a', ha', he⟩ := hidx b
    obtain rfl : a = a' := Fin.ext (hab.trans ha'.symm)
    exact (congrArg hU.branch he).symm
  · obtain ⟨a, ha, he⟩ := hidx b
    obtain ⟨a', ha', he'⟩ := hidx b'
    simp only [Function.comp_apply, he, he'] at hs hs' hz heq hlt'
    have hI := hU.mem_unit_of_mem_branch hs
    have hI' := hU.mem_unit_of_mem_branch hs'
    rw [hU.height_branch _ hI] at hz
    rw [hU.strand_branch _ hI, hU.strand_branch _ hI'] at heq hlt'
    obtain ⟨hA, hA'⟩ := hfront a a' _ ((hU.mem_branch_iff _).1 hs) _
      ((hU.mem_branch_iff _).1 hs') ⟨by linarith [hz.2], by linarith [hz.1]⟩
      (Prod.ext (congrArg Prod.fst heq :) (sub_right_injective (congrArg Prod.snd heq :))) hlt'
    rw [ha, Equiv.swap_apply_eq_iff] at hA
    rw [ha', Equiv.swap_apply_eq_iff] at hA'
    cases p <;> simp_all

end IsUpsideDown

end RibbonGraphB.Diagram

end
