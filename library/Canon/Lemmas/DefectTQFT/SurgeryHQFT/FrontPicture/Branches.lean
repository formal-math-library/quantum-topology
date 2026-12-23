/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.Events
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Branches of front pictures

A branch is a stretch of a ribbon along which the height strictly increases or strictly
decreases.  When branches cover a picture between two heights, the rows there are read from the
branches that reach them, the only horizontal points are ends of branches, and the hypotheses of
slabs with one event are conditions on branches: two of them that join in a turn, two that cross,
or those that end at a coupon.

## Main definitions

* `RibbonGraphB.Diagram.Branch`: a branch.
* `RibbonGraphB.Diagram.IsCoveredBy`: branches covering a picture between two heights.
* `RibbonGraphB.Diagram.IsRowOf.row`: the row of branches at a height.

## Main results

* `RibbonGraphB.Diagram.IsRowOf.row_word`: its word.
* `RibbonGraphB.Diagram.IsCoveredBy.deriv_height_ne_zero`,
  `RibbonGraphB.Diagram.IsCoveredBy.hasOneHorizontalBetween`: where a picture is horizontal.
* `RibbonGraphB.Diagram.hasSlabValue_cup_of_branches` and its companions for a cap, a coupon and
  crossings in layers.
-/

open CategoryTheory MonoidalCategory Set Autonomous
open TangleB.RibbonCat
open DefectTQFT.FrobeniusNetwork (HasOneHorizontalBetween)
open scoped ContDiff

universe v u

noncomputable section

namespace RibbonGraphB.Diagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

/-- **A branch**: a stretch of a ribbon along which the height is strictly monotone. -/
structure Branch (D : Diagram A B) where
  /-- The ribbon. -/
  ribbon : Fin D.graph.ribbons
  /-- The first time. -/
  start : ℝ
  /-- The last time. -/
  stop : ℝ
  start_lt_stop : start < stop
  subset : Icc start stop ⊆ Icc (0 : ℝ) 1
  /-- Whether the height increases. -/
  up : Bool
  height_deriv : ∀ s ∈ Ioo start stop, 0 < outward up * (deriv (D.strand ribbon) s).2.2

namespace Branch

variable {D : Diagram A B} (β : Branch D)

/-- The height along a branch. -/
def height (s : ℝ) : ℝ :=
  (D.strand β.ribbon s).2.2

/-- The least height. -/
def bottom : ℝ :=
  β.height (if β.up then β.start else β.stop)

/-- The greatest height. -/
def top : ℝ :=
  β.height (if β.up then β.stop else β.start)

/-- The direction of the ribbon along the branch, `true` when it points up. -/
def sign : Bool :=
  if β.up then D.graph.dir β.ribbon else !D.graph.dir β.ribbon

theorem hasDerivAt_height (s : ℝ) :
    HasDerivAt β.height (deriv (D.strand β.ribbon) s).2.2 s :=
  (hasFDerivAt_snd.comp_hasDerivAt s (hasFDerivAt_snd.comp_hasDerivAt s
    ((D.strand_contDiff β.ribbon).differentiable (by simp) s).hasDerivAt) :)

theorem continuous_height : Continuous β.height :=
  continuous_iff_continuousAt.2 fun s => (β.hasDerivAt_height s).continuousAt

theorem strictMonoOn : StrictMonoOn (fun s => outward β.up * β.height s) (Icc β.start β.stop) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (continuous_const.mul β.continuous_height).continuousOn fun s hs => ?_
  rw [interior_Icc] at hs
  rw [((β.hasDerivAt_height s).const_mul _).deriv]
  exact β.height_deriv s hs

theorem injOn : InjOn β.height (Icc β.start β.stop) := fun _ hs _ hs' e =>
  β.strictMonoOn.injOn hs hs' (congrArg (outward β.up * ·) e)

theorem height_mem {s : ℝ} (hs : s ∈ Icc β.start β.stop) :
    β.height s ∈ Icc β.bottom β.top := by
  have h₀ := β.strictMonoOn.monotoneOn (left_mem_Icc.2 β.start_lt_stop.le) hs hs.1
  have h₁ := β.strictMonoOn.monotoneOn hs (right_mem_Icc.2 β.start_lt_stop.le) hs.2
  cases hu : β.up <;>
    simp only [hu, outward, bottom, top, Bool.false_eq_true, if_false, if_true, neg_one_mul,
      one_mul, neg_le_neg_iff, mem_Icc] at h₀ h₁ ⊢ <;>
    constructor <;> assumption

/-- Between two times of a branch with heights in an interval the height stays in it. -/
theorem height_mem_of_mem_uIcc {a b s t t' : ℝ} (ht : t ∈ Icc β.start β.stop)
    (ht' : t' ∈ Icc β.start β.stop) (h : β.height t ∈ Icc a b) (h' : β.height t' ∈ Icc a b)
    (hs : s ∈ uIcc t t') : β.height s ∈ Icc a b := by
  have hsub : uIcc t t' ⊆ Icc β.start β.stop := uIcc_subset_Icc ht ht'
  have hm := β.strictMonoOn.monotoneOn.mono hsub |>.image_uIcc_subset ⟨s, hs, rfl⟩
  cases hu : β.up <;>
    simp only [hu, outward, Bool.false_eq_true, if_false, if_true, neg_one_mul, one_mul,
      mem_uIcc, mem_Icc, neg_le_neg_iff] at hm h h' ⊢ <;>
    rcases hm with hm | hm <;> constructor <;> linarith [hm.1, hm.2, h.1, h.2, h'.1, h'.2]

/-- Every height strictly between the ends is passed. -/
theorem exists_time {z : ℝ} (hz : z ∈ Ioo β.bottom β.top) :
    ∃ s ∈ Ioo β.start β.stop, β.height s = z := by
  have h := β.continuous_height.continuousOn (s := Icc β.start β.stop)
  cases hu : β.up <;> simp only [bottom, top, hu, Bool.false_eq_true, if_false, if_true] at hz
  · exact intermediate_value_Ioo' β.start_lt_stop.le h hz
  · exact intermediate_value_Ioo β.start_lt_stop.le h hz

theorem rowSign_eq {s : ℝ} (h : 0 < outward β.up * (deriv (D.strand β.ribbon) s).2.2) :
    D.rowSign β.ribbon s = β.sign := by
  cases hu : β.up <;>
    simp only [hu, outward, Bool.false_eq_true, if_false, if_true, neg_one_mul, one_mul,
      neg_pos] at h <;>
    simp only [rowSign, sign, hu, Bool.false_eq_true, if_false, if_true]
  · rw [if_neg h.not_gt]
  · rw [if_pos h]

end Branch

variable {D : Diagram A B} {ι : Type*} {β : ι → Branch D} {a b : ℝ}

/-- The branches cover the picture between two heights. -/
def IsCoveredBy (D : Diagram A B) (a b : ℝ) {ι : Type*} (β : ι → Branch D) : Prop :=
  ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (D.strand r s).2.2 ∈ Icc a b →
    ∃ i, (β i).ribbon = r ∧ s ∈ Icc (β i).start (β i).stop

theorem IsCoveredBy.mono (h : D.IsCoveredBy a b β) {a' b' : ℝ} (ha : a ≤ a') (hb : b' ≤ b) :
    D.IsCoveredBy a' b' β :=
  fun r s hs hz => h r s hs (Icc_subset_Icc ha hb hz)

/-- **The horizontal points are ends of branches.** -/
theorem IsCoveredBy.eq_start_or_stop (h : D.IsCoveredBy a b β) {r : Fin D.graph.ribbons} {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hz : (D.strand r s).2.2 ∈ Icc a b)
    (h0 : (deriv (D.strand r) s).2.2 = 0) :
    ∃ i, (β i).ribbon = r ∧ (s = (β i).start ∨ s = (β i).stop) := by
  obtain ⟨i, rfl, hi⟩ := h r s hs hz
  refine ⟨i, rfl, ?_⟩
  by_contra hne
  push Not at hne
  have := (β i).height_deriv s ⟨lt_of_le_of_ne hi.1 hne.1.symm, lt_of_le_of_ne hi.2 hne.2⟩
  rw [h0, mul_zero] at this
  exact lt_irrefl _ this

/-- Between heights that avoid the horizontal ends nothing is horizontal. -/
theorem IsCoveredBy.deriv_height_ne_zero (h : D.IsCoveredBy a b β)
    (hends : ∀ i, ∀ s, s = (β i).start ∨ s = (β i).stop → (β i).height s ∈ Icc a b →
      (deriv (D.strand (β i).ribbon) s).2.2 ≠ 0)
    (r : Fin D.graph.ribbons) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1)
    (hz : (D.strand r s).2.2 ∈ Icc a b) : (deriv (D.strand r) s).2.2 ≠ 0 := fun h0 => by
  obtain ⟨i, rfl, hi⟩ := h.eq_start_or_stop hs hz h0
  exact hends i s hi hz h0

/-- **One turn**: one end is inside and nondegenerate and the others are not horizontal. -/
theorem IsCoveredBy.hasOneHorizontalBetween (h : D.IsCoveredBy a b β)
    {r₀ : Fin D.graph.ribbons} {s₀ : ℝ} (hin : (D.strand r₀ s₀).2.2 ∈ Ioo a b)
    (h2 : iteratedDeriv 2 (fun s => (D.strand r₀ s).2.2) s₀ ≠ 0)
    (hends : ∀ i, ∀ s, s = (β i).start ∨ s = (β i).stop → (β i).height s ∈ Icc a b →
      (deriv (D.strand (β i).ribbon) s).2.2 = 0 → (β i).ribbon = r₀ ∧ s = s₀) :
    HasOneHorizontalBetween D a b := by
  have key : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (D.strand r s).2.2 ∈ Icc a b →
      (deriv (D.strand r) s).2.2 = 0 → r = r₀ ∧ s = s₀ := fun r s hs hz h0 => by
    obtain ⟨i, rfl, hi⟩ := h.eq_start_or_stop hs hz h0
    exact hends i s hi hz h0
  intro r s hs hz h0
  obtain ⟨rfl, rfl⟩ := key r s hs hz h0
  exact ⟨hin, h2, key⟩

/-! ### Rows -/

/-- A branch crosses a height inside or at an end where it is not horizontal. -/
def Branch.Crosses (β : Branch D) (z : ℝ) : Prop :=
  (∃ s ∈ Icc β.start β.stop, β.height s = z) ∧ ∀ s ∈ Icc β.start β.stop, β.height s = z →
    0 < outward β.up * (deriv (D.strand β.ribbon) s).2.2

/-- A branch crosses the heights strictly between its ends. -/
theorem Branch.crosses_of_mem (β : Branch D) {z : ℝ} (hz : z ∈ Ioo β.bottom β.top) :
    β.Crosses z := by
  obtain ⟨t, ht, e⟩ := β.exists_time hz
  refine ⟨⟨t, Ioo_subset_Icc_self ht, e⟩, fun s hs e' => ?_⟩
  rw [β.injOn hs (Ioo_subset_Icc_self ht) (e'.trans e.symm)]
  exact β.height_deriv t ht

/-- The branches through a height, from left to right. -/
structure IsRowOf (D : Diagram A B) (z : ℝ) {n : ℕ} (β : Fin n → Branch D) : Prop where
  crosses : ∀ i, (β i).Crosses z
  all : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (D.strand r s).2.2 = z →
    ∃ i, (β i).ribbon = r ∧ s ∈ Icc (β i).start (β i).stop
  ordered : ∀ i j, i < j → ∀ s ∈ Icc (β i).start (β i).stop,
    ∀ s' ∈ Icc (β j).start (β j).stop, (β i).height s = z → (β j).height s' = z →
      (D.strand (β i).ribbon s).2.1 < (D.strand (β j).ribbon s').2.1

/-- Among branches that cover, those that reach a height are a row there. -/
theorem IsCoveredBy.isRowOf (h : D.IsCoveredBy a b β) {z : ℝ} (hz : z ∈ Icc a b) {n : ℕ}
    (e : Fin n → ι) (hcross : ∀ i, (β (e i)).Crosses z)
    (hoff : ∀ j, j ∉ range e → z ∉ Icc (β j).bottom (β j).top)
    (hord : ∀ i j, i < j → ∀ s ∈ Icc (β (e i)).start (β (e i)).stop,
      ∀ s' ∈ Icc (β (e j)).start (β (e j)).stop, (β (e i)).height s = z →
        (β (e j)).height s' = z →
          (D.strand (β (e i)).ribbon s).2.1 < (D.strand (β (e j)).ribbon s').2.1) :
    D.IsRowOf z (β ∘ e) := by
  refine ⟨hcross, fun r s hs hr => ?_, hord⟩
  obtain ⟨j, rfl, hj⟩ := h r s hs (hr ▸ hz)
  by_cases hje : j ∈ range e
  · obtain ⟨i, rfl⟩ := hje
    exact ⟨i, rfl, hj⟩
  · exact absurd (hr ▸ (β j).height_mem hj) (hoff j hje)

variable {z : ℝ} {n : ℕ} {γ : Fin n → Branch D}

/-- **The row of branches** at a height. -/
def IsRowOf.row (h : D.IsRowOf z γ) : D.Row where
  height := z
  card := n
  ribbon i := (γ i).ribbon
  time i := (h.crosses i).1.choose
  isRow :=
    { mem := fun i => (γ i).subset (h.crosses i).1.choose_spec.1
      height := fun i => (h.crosses i).1.choose_spec.2
      ordered := fun i j hij => h.ordered i j hij _ (h.crosses i).1.choose_spec.1 _
        (h.crosses j).1.choose_spec.1 (h.crosses i).1.choose_spec.2 (h.crosses j).1.choose_spec.2
      all := fun r s hs hr => by
        obtain ⟨i, rfl, hi⟩ := h.all r s hs hr
        exact ⟨i, rfl, (γ i).injOn hi (h.crosses i).1.choose_spec.1
          (hr.trans (h.crosses i).1.choose_spec.2.symm)⟩ }

theorem IsRowOf.time_mem (h : D.IsRowOf z γ) (i : Fin n) :
    h.row.time i ∈ Icc (γ i).start (γ i).stop :=
  (h.crosses i).1.choose_spec.1

theorem IsRowOf.height_time (h : D.IsRowOf z γ) (i : Fin n) :
    (γ i).height (h.row.time i) = z :=
  (h.crosses i).1.choose_spec.2

/-- **The word of a row of branches.** -/
theorem IsRowOf.row_word (h : D.IsRowOf z γ) :
    h.row.word = List.ofFn fun i => (D.colouring.ribbon (γ i).ribbon, (γ i).sign) :=
  congrArg List.ofFn (funext fun i => Prod.ext rfl
    ((γ i).rowSign_eq ((h.crosses i).2 _ (h.time_mem i) (h.height_time i))))

/-- The passes of a row of branches are not horizontal. -/
theorem IsRowOf.deriv_height_ne_zero (h : D.IsRowOf z γ) (r : Fin D.graph.ribbons) (s : ℝ)
    (hs : s ∈ Icc (0 : ℝ) 1) (hz : (D.strand r s).2.2 = z) :
    (deriv (D.strand r) s).2.2 ≠ 0 := fun h0 => by
  obtain ⟨i, rfl, hi⟩ := h.all r s hs hz
  have := (h.crosses i).2 s hi hz
  rw [h0, mul_zero] at this
  exact lt_irrefl _ this

/-- Along two branches that join at `c` the height between two times of them stays in an
interval that contains the three heights. -/
theorem Branch.height_mem_of_join {β β' : Branch D} (hr : β.ribbon = β'.ribbon) {c t t' : ℝ}
    (hc : c ∈ Icc β.start β.stop) (hc' : c ∈ Icc β'.start β'.stop)
    (ht : t ∈ Icc β.start β.stop) (ht' : t' ∈ Icc β'.start β'.stop)
    (h : β.height t ∈ Icc a b) (h' : β'.height t' ∈ Icc a b) (hcz : β.height c ∈ Icc a b)
    {s : ℝ} (hs : s ∈ uIcc t t') : (D.strand β.ribbon s).2.2 ∈ Icc a b := by
  rcases uIcc_subset_uIcc_union_uIcc (b := c) hs with hs | hs
  · exact β.height_mem_of_mem_uIcc ht hc h hcz hs
  · rw [hr]
    exact β'.height_mem_of_mem_uIcc hc' ht' (by simpa only [Branch.height, hr] using hcz) h' hs

/-! ### Slabs with one event -/

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {hθ : TensorCat.IsRibbon θ} {W : Finset (ℝ × ℝ)} {L : Set ℝ} {z' : ℝ} {m : ℕ}
  {γ' : Fin m → Branch D}

/-- **A slab with one cup**, where two branches of the upper row join. -/
theorem hasSlabValue_cup_of_branches (hP : D.IsRowOf z γ) (hQ : D.IsRowOf z' γ') (hlt : z < z')
    (hW : ∀ x ∈ Icc z z', ∀ w ∈ W, x ∉ Icc w.1 w.2)
    (hc : ∀ c, ∀ q ∈ unitSquare, (D.plaque c q).2.2 ∉ Icc z z')
    (hone : HasOneHorizontalBetween D z z') {Lc Rc : List (C × Bool)} (V : C) (d : Bool)
    (hp : hP.row.word = Lc ++ ([] ++ Rc)) (hq : hQ.row.word = Lc ++ ([(V, d), (V, !d)] ++ Rc))
    (hjoin : ∀ i j : Fin m, i.1 = Lc.length → j.1 = Lc.length + 1 →
      (γ' i).ribbon = (γ' j).ribbon ∧ ∃ c, c ∈ Icc (γ' i).start (γ' i).stop ∧
        c ∈ Icc (γ' j).start (γ' j).stop ∧ (γ' i).height c ∈ Icc z z') :
    HasSlabValue hθ D W L hP.row hQ.row ((castIso signedObj hp).hom ≫
      listWhiskerLeft signedObj Lc ((appIso signedObj [] Rc).hom ≫
        ((valuation θ V).gen (.cup d) : listObj signedObj [] ⟶
            listObj signedObj [(V, d), (V, !d)]) ▷ listObj signedObj Rc ≫
          (appIso signedObj [(V, d), (V, !d)] Rc).inv) ≫ (castIso signedObj hq).inv) :=
  hasSlabValue_cup (P := hP.row) (Q := hQ.row) hlt hW hc hone V d hp hq fun i j hi hj => by
    obtain ⟨hr, c, hci, hcj, hcz⟩ := hjoin i j hi hj
    exact ⟨hr, fun s hs => Branch.height_mem_of_join hr hci hcj
      (hQ.time_mem i) (hQ.time_mem j)
      ((hQ.height_time i).symm ▸ right_mem_Icc.2 hlt.le)
      ((hQ.height_time j).symm ▸ right_mem_Icc.2 hlt.le) hcz hs⟩

/-- **A slab with one cap**, where two branches of the lower row join. -/
theorem hasSlabValue_cap_of_branches (hP : D.IsRowOf z γ) (hQ : D.IsRowOf z' γ') (hlt : z < z')
    (hW : ∀ x ∈ Icc z z', ∀ w ∈ W, x ∉ Icc w.1 w.2)
    (hc : ∀ c, ∀ q ∈ unitSquare, (D.plaque c q).2.2 ∉ Icc z z')
    (hone : HasOneHorizontalBetween D z z') {Lc Rc : List (C × Bool)} (V : C) (d : Bool)
    (hp : hP.row.word = Lc ++ ([(V, !d), (V, d)] ++ Rc)) (hq : hQ.row.word = Lc ++ ([] ++ Rc))
    (hjoin : ∀ i j : Fin n, i.1 = Lc.length → j.1 = Lc.length + 1 →
      (γ i).ribbon = (γ j).ribbon ∧ ∃ c, c ∈ Icc (γ i).start (γ i).stop ∧
        c ∈ Icc (γ j).start (γ j).stop ∧ (γ i).height c ∈ Icc z z') :
    HasSlabValue hθ D W L hP.row hQ.row ((castIso signedObj hp).hom ≫
      listWhiskerLeft signedObj Lc ((appIso signedObj [(V, !d), (V, d)] Rc).hom ≫
        ((valuation θ V).gen (.cap d) : listObj signedObj [(V, !d), (V, d)] ⟶
            listObj signedObj []) ▷ listObj signedObj Rc ≫
          (appIso signedObj [] Rc).inv) ≫ (castIso signedObj hq).inv) :=
  hasSlabValue_cap (P := hP.row) (Q := hQ.row) hlt hW hc hone V d hp hq fun i j hi hj => by
    obtain ⟨hr, c, hci, hcj, hcz⟩ := hjoin i j hi hj
    exact ⟨hr, fun s hs => Branch.height_mem_of_join hr hci hcj
      (hP.time_mem i) (hP.time_mem j)
      ((hP.height_time i).symm ▸ left_mem_Icc.2 hlt.le)
      ((hP.height_time j).symm ▸ left_mem_Icc.2 hlt.le) hcz hs⟩

/-- **A slab with one coupon**, to which two outer branches below it lead: each ends there or
joins a branch that ends there. -/
theorem hasSlabValue_coupon_of_branches (hP : D.IsRowOf z γ) (hQ : D.IsRowOf z' γ') (hlt : z < z')
    (hW : ∀ x ∈ Icc z z', ∀ w ∈ W, x ∉ Icc w.1 w.2)
    (hmono : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (D.strand r s).2.2 ∈ Icc z z' →
      (deriv (D.strand r) s).2.2 ≠ 0)
    {c₀ : Fin D.graph.coupons}
    (hends : ∀ r e top, (r, e) ∈ D.graph.legs c₀ top → e = !top ∧ D.graph.dir r = true)
    (hin : ∀ q ∈ unitSquare, (D.plaque c₀ q).2.2 ∈ Ioo z z')
    (honly : ∀ c, ∀ q ∈ unitSquare, (D.plaque c q).2.2 ∈ Icc z z' → c = c₀)
    {Lc Mc Mc' Rc : List (C × Bool)}
    (f : tensorList (Mc.map signedObj) ⟶ tensorList (Mc'.map signedObj))
    (hf : Arrow.mk f = Arrow.mk (D.colouring.coupon c₀))
    (hlegs : ∀ top, (D.graph.legs c₀ top).map (fun p => (D.colouring.ribbon p.1, true)) =
      if top then Mc' else Mc)
    (hMc : Mc ≠ []) (hp : hP.row.word = Lc ++ (Mc ++ Rc)) (hq : hQ.row.word = Lc ++ (Mc' ++ Rc))
    (hend : ∀ i : Fin n, i.1 = Lc.length ∨ i.1 + 1 = Lc.length + Mc.length →
      ((γ i).ribbon, true) ∈ D.graph.legs c₀ false ∧ ((γ i).stop = 1 ∨
        ∃ β : Branch D, β.ribbon = (γ i).ribbon ∧ β.stop = 1 ∧ ∃ c ∈ Icc (γ i).start (γ i).stop,
          c ∈ Icc β.start β.stop ∧ (γ i).height c ∈ Icc z z') ∧
        (D.strand (γ i).ribbon 1).2.2 ∈ Icc z z') :
    HasSlabValue hθ D W L hP.row hQ.row ((castIso signedObj hp).hom ≫
      listWhiskerLeft signedObj Lc ((appIso signedObj Mc Rc).hom ≫
        ((tensorListIso signedObj Mc).inv ≫ f ≫ (tensorListIso signedObj Mc').hom) ▷
          listObj signedObj Rc ≫ (appIso signedObj Mc' Rc).inv) ≫
      (castIso signedObj hq).inv) :=
  hasSlabValue_coupon (P := hP.row) (Q := hQ.row) hlt hW hmono hends hin honly f hf hlegs hMc hp hq
    fun i hi => by
      obtain ⟨hleg, h1 | ⟨β, hr, h1, c, hc, hc', hcz⟩, hz1⟩ := hend i hi
      · exact ⟨hleg, fun s hs => (γ i).height_mem_of_mem_uIcc
          (hP.time_mem i) (h1 ▸ right_mem_Icc.2 (γ i).start_lt_stop.le)
          ((hP.height_time i).symm ▸ left_mem_Icc.2 hlt.le) hz1 (Icc_subset_uIcc hs)⟩
      · exact ⟨hleg, fun s hs => Branch.height_mem_of_join hr.symm hc hc' (hP.time_mem i)
          (h1 ▸ right_mem_Icc.2 β.start_lt_stop.le)
          ((hP.height_time i).symm ▸ left_mem_Icc.2 hlt.le)
          (by rw [Branch.height, hr]; exact hz1) hcz (Icc_subset_uIcc hs)⟩

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] in
/-- The word of an upper row that has the branches of the lower one in the order of a word of
crossings. -/
theorem IsRowOf.braidList_word (hP : D.IsRowOf z γ) (hQ : D.IsRowOf z' γ') (hmn : m = n)
    {w : List (ℕ × Bool)}
    (htop : ∀ (i : Fin n) (j : Fin m), (braidList w (List.finRange n))[j.1]? = some i →
      γ' j = γ i) :
    braidList w hP.row.word = hQ.row.word := by
  subst hmn
  rw [hP.row_word, hQ.row_word, List.ofFn_eq_map, braidList_map]
  refine List.ext_getElem (by simp) fun j hj _ => ?_
  simp only [List.length_map] at hj
  rw [List.getElem_map, List.getElem_ofFn,
    htop _ ⟨j, by simpa using hj⟩ (List.getElem?_eq_getElem hj)]

/-- **A slab of crossings in layers**: the branches of the upper row are those of the lower one in
the order of a word of crossings, layered for depths of the branches, and of two of them seen at
one point the one of smaller depth is in front.  A branch that crosses a run of neighbours is the
word of its passing. -/
theorem hasSlabValue_braid_of_branches (hP : D.IsRowOf z γ) (hQ : D.IsRowOf z' γ') (hlt : z < z')
    (hc : ∀ c, ∀ q ∈ unitSquare, (D.plaque c q).2.2 ∉ Icc z z')
    (hmono : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (D.strand r s).2.2 ∈ Icc z z' →
      (deriv (D.strand r) s).2.2 ≠ 0)
    {d : Fin n → ℕ} {w : List (ℕ × Bool)} (hw : IsLayered d w (List.finRange n) = true)
    (hy : braidList w hP.row.word = hQ.row.word)
    (htop : ∀ (i : Fin n) (j : Fin m), (braidList w (List.finRange n))[j.1]? = some i →
      γ' j = γ i)
    (hfront : ∀ i i' : Fin n, ∀ s ∈ Icc (γ i).start (γ i).stop,
      ∀ s' ∈ Icc (γ i').start (γ i').stop, (γ i).height s ∈ Icc z z' →
        (D.strand (γ i).ribbon s).2 = (D.strand (γ i').ribbon s').2 →
          (D.strand (γ i).ribbon s).1 < (D.strand (γ i').ribbon s').1 → d i' < d i) :
    HasSlabValue hθ D W L hP.row hQ.row (braidTo signedObj w hy) := by
  have hsub : ∀ (i : Fin n) (j : Fin m), (braidList w (List.finRange n))[j.1]? = some i →
      (γ' j).ribbon = (γ i).ribbon ∧ ∀ s ∈ uIcc (hP.row.time i) (hQ.row.time j),
        s ∈ Icc (γ i).start (γ i).stop ∧ (γ i).height s ∈ Icc z z' := fun i j hij => by
    have e := htop i j hij
    have hj := hQ.time_mem j
    have hz := hQ.height_time j
    rw [e] at hj hz
    have hi := hP.time_mem i
    exact ⟨by rw [e], fun s hs => ⟨uIcc_subset_Icc hi hj hs, (γ i).height_mem_of_mem_uIcc hi hj
      ((hP.height_time i).symm ▸ left_mem_Icc.2 hlt.le) (hz.symm ▸ right_mem_Icc.2 hlt.le) hs⟩⟩
  refine hasSlabValue_braid (P := hP.row) (Q := hQ.row) hlt hc hmono hw hy
    (fun i j hij => ⟨(hsub i j hij).1.symm, fun s hs => ((hsub i j hij).2 s hs).2⟩)
    fun i i' j j' hij hij' s hs s' hs' e hx => ?_
  exact hfront i i' s ((hsub i j hij).2 s hs).1 s' ((hsub i' j' hij').2 s' hs').1
    ((hsub i j hij).2 s hs).2 e hx

/-- **A slab with one crossing** of neighbours: the branches of the lower row, reordered, are
those of the upper one. -/
theorem hasSlabValue_crossing_of_branches (hP : D.IsRowOf z γ) (hQ : D.IsRowOf z' γ') (hlt : z < z')
    (hc : ∀ c, ∀ q ∈ unitSquare, (D.plaque c q).2.2 ∉ Icc z z')
    (hmono : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (D.strand r s).2.2 ∈ Icc z z' →
      (deriv (D.strand r) s).2.2 ≠ 0)
    (p : Bool) {Lc Rc : List (C × Bool)} {y t : C × Bool}
    (hp : hP.row.word = Lc ++ y :: t :: Rc) (hq : hQ.row.word = Lc ++ t :: y :: Rc)
    (hswap : ∀ (i : Fin n) (j : Fin m),
      j.1 = Equiv.swap Lc.length (Lc.length + 1) i.1 → γ' j = γ i)
    (hfront : ∀ i i' : Fin n, ∀ s ∈ Icc (γ i).start (γ i).stop,
      ∀ s' ∈ Icc (γ i').start (γ i').stop, (γ i).height s ∈ Icc z z' →
        (D.strand (γ i).ribbon s).2 = (D.strand (γ i').ribbon s').2 →
          (D.strand (γ i).ribbon s).1 < (D.strand (γ i').ribbon s').1 →
            i.1 = (if p then Lc.length + 1 else Lc.length) ∧
              i'.1 = if p then Lc.length else Lc.length + 1) :
    HasSlabValue hθ D W L hP.row hQ.row ((castIso signedObj hp).hom ≫
      listWhiskerLeft signedObj Lc (passMap signedObj p y [t] Rc) ≫
        (castIso signedObj hq).inv) := by
  set k := Lc.length with hk
  let d : Fin n → ℕ := fun i => if i.1 = (if p then k + 1 else k) then 1 else 0
  have hn : k + 1 < n := by
    have := congrArg List.length hp
    simp only [List.length_append, List.length_cons, hP.row_word, List.length_ofFn] at this
    omega
  -- the two neighbours among the places
  have hl : List.finRange n = (List.finRange n).take k ++ ⟨k, by omega⟩ :: ⟨k + 1, hn⟩ ::
      (List.finRange n).drop (k + 2) := by
    conv_lhs => rw [← List.take_append_drop k (List.finRange n)]
    rw [List.drop_eq_getElem_cons (by simp; omega), List.drop_eq_getElem_cons (by simp; omega)]
    simp
  have hlk : ((List.finRange n).take k).length = k := by simp; omega
  have hw : IsLayered d [(k, p)] (List.finRange n) = true := by
    rw [hl, IsLayered, List.drop_left' hlk]
    cases p <;> simp [IsLayered, d]
  have hy : braidList [(k, p)] hP.row.word = hQ.row.word := by
    rw [hp, hq]
    exact swapAt_append Lc y t Rc
  have key : ∀ {u v : List (C × Bool)} (hu : u = Lc ++ y :: t :: Rc) (hv : v = Lc ++ t :: y :: Rc)
      (h : braidList [(k, p)] u = v), braidTo signedObj [(k, p)] h = (castIso signedObj hu).hom ≫
        listWhiskerLeft signedObj Lc (passMap signedObj p y [t] Rc) ≫
          (castIso signedObj hv).inv := by
    intro u v hu hv h
    subst hu hv
    simp [hk, braidTo_singleton signedObj p h]
  rw [← key hp hq hy]
  refine hasSlabValue_braid_of_branches hP hQ hlt hc hmono hw hy (fun i j hij => hswap i j ?_)
    fun i i' s hs s' hs' hz e hx => ?_
  · have h := getElem?_exchange ((List.finRange n).take k) (⟨k, by omega⟩ : Fin n) ⟨k + 1, hn⟩
      ((List.finRange n).drop (k + 2)) j.1
    rw [← hl, hlk] at h
    have e : braidList [(k, p)] (List.finRange n) = (List.finRange n).take k ++
        ⟨k + 1, hn⟩ :: ⟨k, by omega⟩ :: (List.finRange n).drop (k + 2) := by
      conv_lhs => rw [hl]
      show swapAt k _ = _
      conv_lhs => arg 1; rw [← hlk]
      exact swapAt_append _ _ _ _
    rw [e, h] at hij
    obtain ⟨_, hij⟩ := List.getElem?_eq_some_iff.1 hij
    rw [List.getElem_finRange] at hij
    rw [← hij]
    simp
  · obtain ⟨h₁, h₂⟩ := hfront i i' s hs s' hs' hz e hx
    cases p <;> simp only [Bool.false_eq_true, if_false, if_true] at h₁ h₂ <;> simp [d, h₁, h₂]

end RibbonGraphB.Diagram

end
