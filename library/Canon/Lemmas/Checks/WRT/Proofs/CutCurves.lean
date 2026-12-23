/-
Curves which cross a strip, cut at its sides, as smooth arcs of a planar matching.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.BentArcs
import Canon.Lemmas.Analysis.SmoothReparam
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# Curves cut at the sides of a strip

Disjoint curves of the plane which enter and leave a strip upright are cut at its sides.  Run
through at suitable speeds, the pieces are smooth arcs of the matching of their ends.

## Main definitions

* `Canon.Skein.curveFrom`: a curve run through from one of its two ends.

## Main results

* `Canon.Skein.exists_isArcSystem_of_curves`
-/

noncomputable section

open Function Set Sum
open scoped ContDiff

namespace Canon.Skein

/-- A smooth increasing function from the line to `(0, 1)` with given values near its ends. -/
theorem exists_clock {δ s₀ s₁ : ℝ} (hδ : δ < 1 / 2) (h₀ : s₀ ∈ Ioo 0 δ) (h₁ : s₁ ∈ Ioo 0 δ) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t, 0 < deriv φ t) ∧ (∀ t, φ t ∈ Ioo (0 : ℝ) 1) ∧
      φ 0 = s₀ ∧ φ (1 / 6) = δ ∧ φ (5 / 6) = 1 - δ ∧ φ 1 = 1 - s₁ := by
  have hr : ∀ r ∈ Ioo (0 : ℝ) 1, ∃ t, Real.sigmoid t = r := fun r hr => by
    rwa [← Real.range_sigmoid] at hr
  obtain ⟨a, ha⟩ := hr s₀ ⟨h₀.1, by linarith [h₀.2]⟩
  obtain ⟨b, hb⟩ := hr δ ⟨h₀.1.trans h₀.2, by linarith⟩
  obtain ⟨b', hb'⟩ := hr (1 - δ) ⟨by linarith, by linarith [h₀.1, h₀.2]⟩
  obtain ⟨a', ha'⟩ := hr (1 - s₁) ⟨by linarith [h₁.2], by linarith [h₁.1]⟩
  have hab : a < b := Real.sigmoid_lt_iff.1 (by rw [ha, hb]; exact h₀.2)
  have hbb : b < b' := Real.sigmoid_lt_iff.1 (by rw [hb, hb']; linarith)
  have hba : b' < a' := Real.sigmoid_lt_iff.1 (by rw [hb', ha']; linarith [h₁.2])
  obtain ⟨L, hL, hL', hl, hr⟩ := SmoothReparam.exists_contDiff_deriv_pos_eq_affine
    (a := 1 / 6) (b := 5 / 6) (α₀ := 6 * (b - a)) (β₀ := a) (α₁ := 6 * (a' - b'))
    (β₁ := 6 * b' - 5 * a') (by norm_num) (by linarith) (by linarith) (by linarith)
  have hd : ∀ t, HasDerivAt (fun t => Real.sigmoid (L t))
      (Real.sigmoid (L t) * (1 - Real.sigmoid (L t)) * deriv L t) t := fun t =>
    (Real.hasDerivAt_sigmoid _).comp t (hL.differentiable (by simp) t).hasDerivAt
  refine ⟨fun t => Real.sigmoid (L t), (contDiff_sigmoid.of_le le_top).comp hL, fun t => ?_,
    fun t => ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩, ?_, ?_, ?_, ?_⟩
  · rw [(hd t).deriv]
    exact mul_pos (mul_pos (Real.sigmoid_pos _) (sub_pos.2 (Real.sigmoid_lt_one _))) (hL' t)
  · rw [← ha]
    exact congrArg _ ((hl 0 (by norm_num)).trans (by ring))
  · rw [← hb]
    exact congrArg _ ((hl _ le_rfl).trans (by ring))
  · rw [← hb']
    exact congrArg _ ((hr _ le_rfl).trans (by ring))
  · rw [← ha']
    exact congrArg _ ((hr 1 (by norm_num)).trans (by ring))

/-- The curve `g` of the times from `0` to `1`, run through from its start, or backwards. -/
def curveFrom (g : ℝ → ℝ × ℝ) (e : Bool) (s : ℝ) : ℝ × ℝ := g (if e then 1 - s else s)

theorem curveFrom_not (g : ℝ → ℝ × ℝ) (e : Bool) (s : ℝ) :
    curveFrom g (!e) s = curveFrom g e (1 - s) := by
  cases e <;> simp [curveFrom]

/-- **Curves cut at the sides of a strip.**  Disjoint curves whose ends `E` are upright up to the
depth `δ`, and which are inside the strip otherwise, have arcs of their matching as their parts in
the strip. -/
theorem exists_isArcSystem_of_curves {k l : ℕ} {x : Fin k → ℝ} {y : Fin l → ℝ}
    {lo hi c w δ u v : ℝ} {D : PlanarMatching k l} {ι : Type*} {g : ι → ℝ → ℝ × ℝ} (hlh : lo ≤ hi)
    {E : Fin k ⊕ Fin l ≃ ι × Bool} (hD : ∀ z, E (D.partner z) = ((E z).1, !(E z).2))
    (hg : ∀ j, ∀ s ∈ Ioo (0 : ℝ) 1, ContDiffAt ℝ ∞ (g j) s)
    (hg' : ∀ j, ∀ s ∈ Ioo (0 : ℝ) 1, deriv (g j) s ≠ 0)
    (hinj : ∀ j j', ∀ s ∈ Ioo (0 : ℝ) 1, ∀ s' ∈ Ioo (0 : ℝ) 1, g j s = g j' s' → j = j' ∧ s = s')
    (hw : ∀ j, ∀ s ∈ Ioo (0 : ℝ) 1, |(g j s).1 - c| < w) (hδ : δ < 1 / 2) (hu : u ∈ Ioo 0 δ)
    (hv : v ∈ Ioo 0 δ)
    (hx : ∀ i, ∀ s ∈ Ioc 0 δ, (curveFrom (g (E (inl i)).1) (E (inl i)).2 s).1 = x i)
    (hy : ∀ i, ∀ s ∈ Ioc 0 δ, (curveFrom (g (E (inr i)).1) (E (inr i)).2 s).1 = y i)
    (hlo : ∀ i, StrictMonoOn (fun s => (curveFrom (g (E (inl i)).1) (E (inl i)).2 s).2) (Ioc 0 δ) ∧
      (curveFrom (g (E (inl i)).1) (E (inl i)).2 u).2 = lo)
    (hhi : ∀ i, StrictAntiOn (fun s => (curveFrom (g (E (inr i)).1) (E (inr i)).2 s).2) (Ioc 0 δ) ∧
      (curveFrom (g (E (inr i)).1) (E (inr i)).2 v).2 = hi)
    (hmid : ∀ j, ∀ s ∈ Icc δ (1 - δ), (g j s).2 ∈ Ioo lo hi) :
    ∃ γ, IsArcSystem x y lo hi c w D γ ∧
      ⋃ z, γ z '' Icc 0 1 = (⋃ j, g j '' Ioo 0 1) ∩ {p | p.2 ∈ Icc lo hi} := by
  have hδ0 : 0 < δ := hu.1.trans hu.2
  -- the depth of the side at an end, and the clocks
  let d : Fin k ⊕ Fin l → ℝ := Sum.elim (fun _ => u) fun _ => v
  have hd : ∀ z, d z ∈ Ioo 0 δ := by rintro (i | i) <;> assumption
  choose φ hφ hφ' hφI hφ0 hφ1 hφ2 hφ3 using fun j =>
    exists_clock hδ (hd (E.symm (j, false))) (hd (E.symm (j, true)))
  have hφm : ∀ j, StrictMono (φ j) := fun j => strictMono_of_deriv_pos (hφ' j)
  let ψ : Fin k ⊕ Fin l → ℝ → ℝ := fun z t =>
    if (E z).2 then 1 - φ (E z).1 (1 - t) else φ (E z).1 t
  have hψ : ∀ z, ContDiff ℝ ∞ (ψ z) ∧ (∀ t, deriv (ψ z) t ≠ 0) ∧ (∀ t, ψ z t ∈ Ioo (0 : ℝ) 1) ∧
      StrictMono (ψ z) ∧ ψ z 0 = d z ∧ ψ z (1 / 6) = δ ∧ ψ z (5 / 6) = 1 - δ := fun z => by
    have hz : E.symm ((E z).1, (E z).2) = z := E.symm_apply_apply z
    have h1 : ContDiff ℝ ∞ fun t : ℝ => 1 - φ (E z).1 (1 - t) :=
      contDiff_const.sub ((hφ _).comp (contDiff_const.sub contDiff_id))
    have h2 : ∀ t, HasDerivAt (fun t : ℝ => 1 - φ (E z).1 (1 - t)) (deriv (φ (E z).1) (1 - t)) t :=
      fun t => by
        simpa using (((hφ (E z).1).differentiable (by simp) (1 - t)).hasDerivAt.comp t
          ((hasDerivAt_id t).const_sub 1)).const_sub 1
    rcases he : (E z).2 with _ | _
    · rw [he] at hz
      simp only [ψ, he, Bool.false_eq_true, if_false]
      exact ⟨hφ _, fun t => (hφ' _ t).ne', hφI _, hφm _, by rw [hφ0, hz], hφ1 _, hφ2 _⟩
    · rw [he] at hz
      simp only [ψ, he, if_true]
      refine ⟨h1, fun t => ?_, fun t => ?_, fun s t hst => ?_, ?_, ?_, ?_⟩
      · rw [(h2 t).deriv]
        exact (hφ' _ _).ne'
      · have := hφI (E z).1 (1 - t)
        exact ⟨by linarith [this.2], by linarith [this.1]⟩
      · have := hφm (E z).1 (show 1 - t < 1 - s by linarith)
        linarith
      · rw [sub_zero, hφ3, hz]
        ring
      · rw [show (1 : ℝ) - 1 / 6 = 5 / 6 by norm_num, hφ2]
        ring
      · rw [show (1 : ℝ) - 5 / 6 = 1 / 6 by norm_num, hφ1]
  have hψD : ∀ z t, ψ (D.partner z) t = 1 - ψ z (1 - t) := fun z t => by
    simp only [ψ, hD]
    rcases (E z).2 with _ | _ <;> simp
  have hγD : ∀ z t, curveFrom (g (E (D.partner z)).1) (E (D.partner z)).2 (ψ (D.partner z) t) =
      curveFrom (g (E z).1) (E z).2 (ψ z (1 - t)) := fun z t => by
    rw [hψD, hD, curveFrom_not, sub_sub_cancel]
  have hψ1 : ∀ z, ψ z 1 = 1 - d (D.partner z) := fun z => by
    have h := hψD z 0
    rw [(hψ _).2.2.2.2.1, sub_zero] at h
    linarith
  have hC : ∀ z, ∀ s ∈ Ioo (0 : ℝ) 1, ContDiffAt ℝ ∞ (curveFrom (g (E z).1) (E z).2) s ∧
      deriv (curveFrom (g (E z).1) (E z).2) s ≠ 0 := fun z s hs => by
    rcases (E z).2 with _ | _
    · exact ⟨hg _ s hs, hg' _ s hs⟩
    · have hs' : 1 - s ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
      have h1 : curveFrom (g (E z).1) true = fun s => g (E z).1 (1 - s) := rfl
      rw [h1]
      refine ⟨(hg _ _ hs').comp s (contDiffAt_const.sub contDiffAt_id), ?_⟩
      rw [deriv_comp_const_sub, neg_ne_zero]
      exact hg' _ _ hs'
  -- the levels at the depths up to `δ`
  have hlev : ∀ z, ∀ s ∈ Ioc (d z) δ, (curveFrom (g (E z).1) (E z).2 s).2 ∈ Ioo lo hi := by
    have hδm : ∀ z, (curveFrom (g (E z).1) (E z).2 δ).2 ∈ Ioo lo hi := fun z => by
      refine hmid _ _ ?_
      split_ifs <;> constructor <;> linarith
    rintro (i | i) s hs
    · have hs' : s ∈ Ioc 0 δ := ⟨hu.1.trans hs.1, hs.2⟩
      exact ⟨(hlo i).2.symm.trans_lt ((hlo i).1 ⟨hu.1, hu.2.le⟩ hs' hs.1),
        ((hlo i).1.monotoneOn hs' ⟨hδ0, le_rfl⟩ hs.2).trans_lt (hδm _).2⟩
    · have hs' : s ∈ Ioc 0 δ := ⟨hv.1.trans hs.1, hs.2⟩
      exact ⟨(hδm _).1.trans_le ((hhi i).1.antitoneOn hs' ⟨hδ0, le_rfl⟩ hs.2),
        ((hhi i).1 ⟨hv.1, hv.2.le⟩ hs' hs.1).trans_eq (hhi i).2⟩
  have hout : ∀ z, ∀ s ∈ Ioo 0 (d z), (curveFrom (g (E z).1) (E z).2 s).2 ∉ Icc lo hi := by
    rintro (i | i) s hs h
    · exact h.1.not_gt (((hlo i).1 ⟨hs.1, hs.2.le.trans hu.2.le⟩ ⟨hu.1, hu.2.le⟩ hs.2).trans_eq
        (hlo i).2)
    · exact h.2.not_gt ((hhi i).2.symm.trans_lt
        ((hhi i).1 ⟨hs.1, hs.2.le.trans hv.2.le⟩ ⟨hv.1, hv.2.le⟩ hs.2))
  have hzero : ∀ z, curveFrom (g (E z).1) (E z).2 (d z) = stripEnd x y lo hi z := by
    rintro (i | i)
    · exact Prod.ext (hx i u ⟨hu.1, hu.2.le⟩) (hlo i).2
    · exact Prod.ext (hy i v ⟨hv.1, hv.2.le⟩) (hhi i).2
  have hin : ∀ z, ∀ t ∈ Ioo (0 : ℝ) 1, (curveFrom (g (E z).1) (E z).2 (ψ z t)).2 ∈ Ioo lo hi := by
    have half : ∀ z, ∀ t ∈ Ioo (0 : ℝ) 1, ψ z t ≤ 1 - δ →
        (curveFrom (g (E z).1) (E z).2 (ψ z t)).2 ∈ Ioo lo hi := fun z t ht h => by
      obtain ⟨-, -, -, hm, h0, -⟩ := hψ z
      rcases le_total (ψ z t) δ with h' | h'
      · exact hlev z _ ⟨h0.symm.trans_lt (hm ht.1), h'⟩
      · refine hmid _ _ ?_
        split_ifs <;> constructor <;> linarith
    intro z t ht
    rcases le_total (ψ z t) (1 - δ) with h | h
    · exact half z t ht h
    · have h1 := hγD z (1 - t)
      rw [sub_sub_cancel] at h1
      rw [← h1]
      refine half _ _ ⟨by linarith [ht.2], by linarith [ht.1]⟩ ?_
      rw [hψD, sub_sub_cancel]
      linarith
  have hmem : ∀ z t, (if (E z).2 then 1 - ψ z t else ψ z t) ∈ Ioo (0 : ℝ) 1 := fun z t => by
    have := (hψ z).2.2.1 t
    split_ifs
    exacts [⟨by linarith [this.2], by linarith [this.1]⟩, this]
  refine ⟨fun z t => curveFrom (g (E z).1) (E z).2 (ψ z t),
    ⟨fun z => ?_, fun z t => ?_, fun z => ?_, hγD, fun z t ht => ?_, ⟨fun i => ?_, fun i => ?_⟩,
      fun z t => ?_, hin, fun z z' s t hs ht h => ?_⟩, ?_⟩
  · exact contDiff_iff_contDiffAt.2 fun t =>
      (hC z _ ((hψ z).2.2.1 t)).1.comp t (hψ z).1.contDiffAt
  · have h1 := hC z _ ((hψ z).2.2.1 t)
    have h2 := (h1.1.differentiableAt (by simp)).hasDerivAt.scomp t
      ((hψ z).1.differentiable (by simp) t).hasDerivAt
    rw [show (fun t => curveFrom (g (E z).1) (E z).2 (ψ z t)) =
      curveFrom (g (E z).1) (E z).2 ∘ ψ z from rfl, h2.deriv]
    exact smul_ne_zero ((hψ z).2.1 t) h1.2
  · rw [(hψ z).2.2.2.2.1, hzero]
  · have h1 : ψ z t ∈ Ioc 0 δ :=
      ⟨((hψ z).2.2.1 t).1, ((hψ z).2.2.2.1.monotone ht).trans_eq (hψ z).2.2.2.2.2.1⟩
    rcases z with i | i
    exacts [hx i _ h1, hy i _ h1]
  · exact fun s hs t ht hst => (hlo i).1 ⟨((hψ _).2.2.1 s).1,
      ((hψ _).2.2.2.1.monotone hs).trans_eq (hψ _).2.2.2.2.2.1⟩ ⟨((hψ _).2.2.1 t).1,
      ((hψ _).2.2.2.1.monotone ht).trans_eq (hψ _).2.2.2.2.2.1⟩ ((hψ _).2.2.2.1 hst)
  · exact fun s hs t ht hst => (hhi i).1 ⟨((hψ _).2.2.1 s).1,
      ((hψ _).2.2.2.1.monotone hs).trans_eq (hψ _).2.2.2.2.2.1⟩ ⟨((hψ _).2.2.1 t).1,
      ((hψ _).2.2.2.1.monotone ht).trans_eq (hψ _).2.2.2.2.2.1⟩ ((hψ _).2.2.2.1 hst)
  · exact hw _ _ (hmem z t)
  · obtain ⟨e1, e2⟩ := hinj _ _ _ (hmem z s) _ (hmem z' t) h
    by_cases he : (E z').2 = (E z).2
    · obtain rfl : z' = z := E.injective (Prod.ext e1.symm he)
      refine Or.inl ⟨rfl, (hψ z').2.2.2.1.injective ?_⟩
      revert e2
      split_ifs <;> intro e2 <;> linarith
    · have hz : E z' = ((E z).1, !(E z).2) := Prod.ext e1.symm (Bool.eq_not.2 he)
      obtain rfl : z' = D.partner z := E.injective (hz.trans (hD z).symm)
      refine Or.inr ⟨rfl, ?_⟩
      have h1 : 1 - t = s := (hψ z).2.2.2.1.injective (by
        have h2 := hψD z t
        revert e2
        rw [hD]
        rcases (E z).2 with _ | _ <;> simp <;> intro e2 <;> linarith)
      linarith
  · ext p
    simp only [mem_iUnion, mem_image, mem_inter_iff]
    constructor
    · rintro ⟨z, t, ht, rfl⟩
      refine ⟨⟨_, _, hmem z t, rfl⟩, ?_⟩
      rcases eq_or_lt_of_le ht.1 with rfl | h0
      · rw [(hψ z).2.2.2.2.1, hzero]
        rcases z with i | i
        exacts [⟨le_rfl, hlh⟩, ⟨hlh, le_rfl⟩]
      rcases eq_or_lt_of_le ht.2 with rfl | h1
      · have h1 := hγD z 0
        rw [sub_zero, (hψ _).2.2.2.2.1, hzero] at h1
        rw [← h1]
        rcases D.partner z with i | i
        exacts [⟨le_rfl, hlh⟩, ⟨hlh, le_rfl⟩]
      · exact Ioo_subset_Icc_self (hin z t ⟨h0, h1⟩)
    · rintro ⟨⟨j, s, hs, rfl⟩, hp⟩
      have hz : E (E.symm (j, false)) = (j, false) := E.apply_symm_apply _
      have h1 : curveFrom (g (E (E.symm (j, false))).1) (E (E.symm (j, false))).2 s = g j s := by
        rw [hz]
        rfl
      have h2 : curveFrom (g (E (D.partner (E.symm (j, false)))).1)
          (E (D.partner (E.symm (j, false)))).2 (1 - s) = g j s := by
        rw [hD, curveFrom_not, sub_sub_cancel, h1]
      have h3 : s ∈ Icc (ψ (E.symm (j, false)) 0) (ψ (E.symm (j, false)) 1) := by
        rw [(hψ _).2.2.2.2.1, hψ1]
        constructor
        · by_contra! hc
          exact hout _ s ⟨hs.1, hc⟩ (h1 ▸ hp)
        · by_contra! hc
          exact hout _ (1 - s) ⟨by linarith [hs.2], by linarith⟩ (h2 ▸ hp)
      obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc zero_le_one
        (hψ (E.symm (j, false))).1.continuous.continuousOn h3
      exact ⟨_, t, ht, h1⟩

end Canon.Skein
