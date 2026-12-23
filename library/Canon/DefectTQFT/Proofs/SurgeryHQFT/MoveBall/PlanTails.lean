/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.PlanDrawing

/-!
# The tails of a plan outside its column

Outside the column the leg to a face between the sides runs vertically over the middle of the
face to its level, framed in the plane by the framing of the face.  The two cells at the face
see one framing of it, so their legs have the same coloured points there, although they pass
these heights at different times.

## Main results

* `DefectTQFT.MoveBall.PatternPlan.faceSpread_comm`: the two cells at a face see one framing.
* `DefectTQFT.MoveBall.PatternPlan.legPoints_tail_subset`: the tails at a face are one.
* `DefectTQFT.MoveBall.PatternPlan.freeTail_system`: both sides have one figure of tails.
-/

open Set Filter Function CategoryTheory MonoidalCategory RibbonGraphB
open scoped ContDiff Topology

universe v u

noncomputable section

namespace DefectTQFT.MoveBall

open DualModel (bary vertex leg legFraming)
open TetraSystem (legPoints place_succAbove succAbove_place succAbove_place_comm)

namespace PatternPlan

variable {plan : PatternPlan}

/-- A vertex of a cell goes to its point of the pentagon. -/
theorem cellSpread_vertex (k : Fin 5) (v : Fin 4) : cellSpread plan.places k (vertex v) =
    position (plan.places.symm (k.succAbove v)) - place (plan.places.symm k) 0 := by
  have h := place_reslot plan.places k (vertex v)
  rw [reslot_vertex, place, Finset.sum_eq_single (faceSlot plan.places k v)
    (fun a _ ha => by rw [DualModel.bary_vertex, if_neg (Ne.symm ha), zero_smul]) (by simp),
    DualModel.bary_vertex, if_pos rfl, one_smul] at h
  have hq := succAbove_corner plan.places k (faceSlot plan.places k v)
  rw [corner_faceSlot] at hq
  rw [hq, Equiv.symm_apply_apply, h, add_sub_cancel_left]

/-- The framing of a face in the pentagon. -/
theorem faceSpread_eq (k : Fin 5) (j : Fin 4) : plan.faceSpread k j = (2 : ℝ)⁻¹ •
    (position (plan.places.symm (k.succAbove (j.succAbove 0))) -
      position (plan.places.symm (k.succAbove (j.succAbove 2)))) := by
  have hf : ∀ i : Fin 4, DualModel.firstVertex i = i.succAbove 0 ∧
      DualModel.lastVertex i = i.succAbove 2 := by decide
  rw [faceSpread, faceFraming, cellSpread_smul,
    sub_eq_add_neg (vertex (DualModel.firstVertex j)), cellSpread_add,
    ← neg_one_smul ℝ (vertex (DualModel.lastVertex j)), cellSpread_smul, cellSpread_vertex,
    cellSpread_vertex, (hf j).1, (hf j).2]
  module

/-- **The two cells at a face see one framing of it.** -/
theorem faceSpread_comm {k m : Fin 5} (h : m ≠ k) :
    plan.faceSpread k (TetraSystem.place k m) = plan.faceSpread m (TetraSystem.place m k) := by
  rw [faceSpread_eq, faceSpread_eq, succAbove_place_comm h, succAbove_place_comm h]

variable {C : Type u}

/-- **Legs to one face have one tail**: from a height in the band on, each point of one leg is a
point of the other with the same direction and class of framing. -/
theorem legPoints_tail_subset {k k' : Fin 5} {j j' : Fin 4} {far far' : ℝ}
    (hspot : plan.faceSpot k j = plan.faceSpot k' j')
    (hspread : plan.faceSpread k j = plan.faceSpread k' j')
    (hsign : plan.slotSign k j = plan.slotSign k' j')
    (hend : plan.legZ k j 1 = plan.legZ k' j' 1)
    (hfar : plan.legZ k j far = plan.legZ k' j' far')
    (hb : 1 - band < shareAt far) (hb' : 1 - band < shareAt far') (hlt : far' ≤ 1)
    {o : ℝ} (ho : o ^ 2 = 1) (X : C) :
    legPoints (plan.cellSpace k) j o X (Ico far 1) ⊆
      legPoints (plan.cellSpace k') j' o X (Ico far' 1) := by
  rintro z ⟨u, hu, a, ha, b, hb₀, c, hz⟩
  have hσ := plan.slotSign_mul_self k j
  have hbu : 1 - band < shareAt u := hb.trans_le (strictMono_shareAt.monotone hu.1)
  have h₀' := mem_of_band_lt_shareAt hb'.le
  have hlow : plan.slotSign k j * plan.legZ k j far ≤ plan.slotSign k j * plan.legZ k j u := by
    rcases hu.1.lt_or_eq with h | h
    exacts [(slotSign_mul_legZ_lt hb.le h hu.2.le).le, (by rw [h])]
  have htop := slotSign_mul_legZ_lt (plan := plan) (k := k) (j := j) hbu.le hu.2 le_rfl
  obtain ⟨u', hu', he⟩ := intermediate_value_Ico
    (f := fun x => plan.slotSign k j * plan.legZ k' j' x)
    hlt (continuousOn_const.mul
      ((plan.continuousOn_legZ k' j').mono (Icc_subset_Icc (by linarith) le_rfl)))
    (show plan.slotSign k j * plan.legZ k j u ∈ _ from
      ⟨by rw [← hfar]; exact hlow, by rw [← hend]; exact htop⟩)
  replace he : plan.legZ k' j' u' = plan.legZ k j u :=
    mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hσ) he
  have hbu' : 1 - band < shareAt u' := hb'.trans_le (strictMono_shareAt.monotone hu'.1)
  have key : ∀ (l : Fin 5) (i : Fin 4) (v : ℝ), 15 / 17 < v → v < 1 → 1 - band < shareAt v →
      plan.cellSpace l (leg i v) =
          ((plan.faceSpot l i).1, (plan.faceSpot l i).2, plan.legZ l i v) ∧
        deriv (fun x => plan.cellSpace l (leg i x)) v = (0, 0, deriv (plan.legZ l i) v) ∧
        0 < plan.slotSign l i * deriv (plan.legZ l i) v ∧
        ((fderiv ℝ (plan.cellSpace l) (leg i v) (legFraming i v)).1,
          (fderiv ℝ (plan.cellSpace l) (leg i v) (legFraming i v)).2.1) =
            plan.faceSpread l i := by
    intro l i v hv₀ hv₁ hv
    obtain ⟨h₁, h₂, h₃, h₄⟩ := plan.fderiv_cellSpace_band l i hv₁ hv
    have hd := TetraSystem.hasDerivAt_leg_image (differentiableAt_cellSpace (plan := plan)
      (k := l) (Or.inr (mem_iUnion.2 ⟨i, v, ⟨by linarith, hv₁⟩, rfl⟩)))
    refine ⟨Prod.ext (congrArg Prod.fst h₁ :) (Prod.ext (congrArg Prod.snd h₁ :) rfl),
      hd.deriv.trans (Prod.ext h₃ (Prod.ext h₄ ?_)),
      slotSign_mul_deriv_band ⟨by linarith, hv₁⟩ hv.le, h₂⟩
    exact (hasFDerivAt_snd.comp_hasDerivAt v (hasFDerivAt_snd.comp_hasDerivAt v hd)).unique
      (differentiableAt_legZ (plan := plan) ⟨by linarith, hv₁⟩).hasDerivAt
  obtain ⟨p₁, v₁, s₁, n₁⟩ := key k j u (mem_of_band_lt_shareAt hbu.le) hu.2 hbu
  obtain ⟨p₂, v₂, s₂, n₂⟩ := key k' j' u' (mem_of_band_lt_shareAt hbu'.le) hu'.2 hbu'
  rw [← hsign] at s₂
  set d := deriv (plan.legZ k j) u
  set d' := deriv (plan.legZ k' j') u'
  have hd' : d' ≠ 0 := fun e => by simp [e] at s₂
  refine mem_ribbonSet_of_eq (γ := fun x => plan.cellSpace k (leg j x))
    (ν := fun x => fderiv ℝ (plan.cellSpace k) (leg j x) (legFraming j x)) (t := u) (d := o)
    (k := d / d') (b' := 1) (t' := u')
    (c' := ((fderiv ℝ (plan.cellSpace k) (leg j u) (legFraming j u)).2.2 -
      (fderiv ℝ (plan.cellSpace k') (leg j' u') (legFraming j' u')).2.2) / d')
    hu' ?_ ?_ ho ?_ one_pos ?_ ha hb₀ hz
  · show plan.cellSpace k' (leg j' u') = plan.cellSpace k (leg j u)
    rw [p₁, p₂, hspot, he]
  · rw [mul_assoc, ← sq, ho, mul_one, div_pos_iff]
    rcases lt_trichotomy (plan.slotSign k j) 0 with h | h | h
    · exact Or.inr ⟨by nlinarith, by nlinarith⟩
    · simp [h] at s₂
    · exact Or.inl ⟨by nlinarith, by nlinarith⟩
  · simp only [v₁, v₂, Prod.smul_mk, smul_eq_mul, mul_zero, div_mul_cancel₀ _ hd']
  · have e := n₁.trans (hspread.trans n₂.symm)
    simp only [v₂]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simpa using congrArg Prod.fst e
    · simpa using congrArg Prod.snd e
    · simp [div_mul_cancel₀ _ hd']

section System

variable [Category.{v} C] [MonoidalCategory C] {P : Finset (Fin 5)}
  {spotOf : Fin 5 → Fin 5 → Bool × Fin 3} {ht : plan.IsTurning} {E : EndTurns} {σ : Bool}
  (hd : plan.IsDrawable P spotOf σ ht E) (ho : ∀ m, plan.places m ∈ P ↔ layerSide m = false)
include hd

omit [Category.{v} C] [MonoidalCategory C] in
/-- The tail of a leg in a system is that of the cell of the plan. -/
theorem legPoints_spaceChart {i : Bool} {a : Fin (sideSet P i).card × Fin 4} {o : ℝ} {X : C}
    (ha : ((squeezedCells plan.isTilt_tiltMap ho).system σ i).mate a = none) :
    legPoints (((squeezedCells plan.isTilt_tiltMap ho).system σ i).spaceChart a.1) a.2 o X
        (Ico (plan.fars P spotOf i a) 1) =
      legPoints (plan.cellSpace (missed P i a.1)) a.2 o X (Ico (plan.fars P spotOf i a) 1) := by
  have hpos : ∀ u ∈ Ico (plan.fars P spotOf i a) 1, u ∈ Ico (0 : ℝ) 1 := fun u hu =>
    ⟨(legTime_spec hd.coreTilt hd.steep.slow (isReached_cutHeight hd.reaching
      (outer_of_mate_eq_none ho ha)).2).1.1.le.trans hu.1, hu.2⟩
  refine ribbonSet_congr (fun u hu => ?_) fun u hu => ⟨1, one_pos, 0, ?_⟩
  · exact (DualModel.contDiff_leg a.2).continuous.continuousAt.eventually
      (plan.cellChart_squeezedCells_eventuallyEq (missed P i a.1) ho
        (DualModel.leg_mem_openTetrahedron a.2 (hpos u hu)))
  · rw [one_smul, zero_smul, add_zero]
    exact congrArg (fun L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ => L (legFraming a.2 u))
      (plan.cellChart_squeezedCells_eventuallyEq (missed P i a.1) ho
        (DualModel.leg_mem_openTetrahedron a.2 (hpos u hu))).fderiv_eq

/-- **Both sides have one figure of tails.** -/
theorem freeTail_system
    (d : ∀ i, ((squeezedCells plan.isTilt_tiltMap ho).system σ i).DualData C)
    (hobj : ∀ i i' e, (d i).obj (FiveCells.outer i e) = (d i').obj (FiveCells.outer i' e))
    (i i' : Bool) :
    (d i).freeTail (plan.fars P spotOf i) = (d i').freeTail (plan.fars P spotOf i') := by
  suffices h : ∀ i i', ((d i).freeTail (plan.fars P spotOf i)).1 ⊆
      ((d i').freeTail (plan.fars P spotOf i')).1 from
    Prod.ext ((h i i').antisymm (h i' i)) rfl
  intro i i' z hz
  simp only [TetraSystem.DualData.freeTail, mem_iUnion] at hz ⊢
  obtain ⟨a, ha, hz⟩ := hz
  obtain ⟨e, rfl⟩ := (FiveCells.mate_eq_none_iff _ σ i a).1 ha
  have ha' := (FiveCells.mate_eq_none_iff (squeezedCells plan.isTilt_tiltMap ho) σ i'
    (FiveCells.outer i' e)).2 ⟨e, rfl⟩
  refine ⟨_, ha', ?_⟩
  rw [legPoints_spaceChart hd ho ha] at hz
  rw [legPoints_spaceChart hd ho ha', ← hobj i i' e, FiveCells.outgoing_outer _ σ i' i e]
  have hout := outer_of_mate_eq_none ho ha
  have hout' := outer_of_mate_eq_none ho ha'
  obtain ⟨-, hz₁, hb₁, -⟩ :=
    legTime_spec hd.coreTilt hd.steep.slow (isReached_cutHeight hd.reaching hout).2
  obtain ⟨hm₂, hz₂, hb₂, -⟩ :=
    legTime_spec hd.coreTilt hd.steep.slow (isReached_cutHeight hd.reaching hout').2
  obtain ⟨s₁, -, L₁⟩ := hd.reaching.outer _ _ hout
  obtain ⟨s₂, -, L₂⟩ := hd.reaching.outer _ _ hout'
  have σ₁ := slotSign_of_outer hd.reaching hout
  have σ₂ := slotSign_of_outer hd.reaching hout'
  simp only [hd.reaching.spotAt_eq] at hz₁ hz₂ hb₁ hb₂ s₁ s₂ L₁ L₂ σ₁ σ₂ hm₂
  have hsq : ∀ b, outward b ^ 2 = 1 := fun b => by cases b <;> simp [outward]
  refine legPoints_tail_subset (s₁.trans s₂.symm) ?_ (σ₁.trans σ₂.symm) ?_ ?_ ?_ ?_ ?_
    (hsq _) _ hz
  · simp only [FiveCells.outer, missed_slot]
    rcases eq_or_ne i i' with rfl | hne
    · rfl
    obtain rfl : i' = !i := by cases i <;> cases i' <;> simp at hne ⊢
    rw [Bool.not_not]
    exact faceSpread_comm (freeEnd_ne P i e)
  · rw [plan.legZ_one, plan.legZ_one, L₁, L₂]
  · simp only [fars, farTime, hd.reaching.spotAt_eq]
    rw [hz₁, hz₂]
  · simpa only [fars, farTime, hd.reaching.spotAt_eq] using hb₁
  · simpa only [fars, farTime, hd.reaching.spotAt_eq] using hb₂
  · simpa only [fars, farTime, hd.reaching.spotAt_eq] using hm₂.2.le

end System

end PatternPlan

end DefectTQFT.MoveBall

end
