/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.SquashedLevels
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.ThreadPieces

/-!
# The legs at the strand of a squashed triangle

The old leg with the stem below it, and the fresh leg up to the described end, are paths from the
coupon.  Such a path leaves the band of the triangle once, towards the middle or away from it, and
it turns before at most once, inside the band.

## Main definitions

* `FurtherProofs.Orbifold.strandLeg`: the old or the fresh leg.
* `FurtherProofs.Orbifold.SquashedPicture.IsChain`: the path of a leg at the strand.

## Main results

* `FurtherProofs.Orbifold.SquashedPicture.exists_legTurn`: a leg at the strand.
* `FurtherProofs.Orbifold.SquashedPicture.exists_chain`: its path.
-/

open CategoryTheory MonoidalCategory Set Filter Topology RibbonGraphB DefectTQFT
open FieldTheoryResults.Orbifold RibbonGraphB.Diagram
open scoped ContDiff

universe v u

noncomputable section

namespace FurtherProofs.Orbifold

/-- The leg at the strand away from the middle (`true`) or towards it. -/
def strandLeg {g : ℕ} (x : RegionIndex g) (up : Bool) : Fin 4 :=
  bif up then freshLeg x else oldLeg x

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {g : ℕ}
  {A B : Boundary C} {E : Diagram A B} {T : C} {sl : Fin g → C} {R : ℝ × ℝ → ℝ × ℝ} {N : ℕ}
  {coupon : RegionIndex g → Bool → Arrow C}

/-- Both are legs at the strand. -/
theorem strandLeg_or (x : RegionIndex g) (up : Bool) :
    strandLeg x up = oldLeg x ∨ strandLeg x up = freshLeg x := by
  cases up
  · exact .inl rfl
  · exact .inr rfl

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The direction of a leg at the strand. -/
theorem strandLeg_dir (T : C) (sl : Fin g → C) (x : RegionIndex g) (c up : Bool) :
    let k := legCorner x c (strandLeg x up)
    outward k.1 = outward c * outward up * (if cornerBent T sl c x k then -1 else 1) := by
  have key : ∀ a b e : Bool, (a == b) = e →
      outward a = outward e * (if b then 1 else -1) := by
    intro a b e h
    cases a <;> cases b <;> cases e <;> simp [outward] at h ⊢
  obtain ⟨h₁, h₂, -⟩ := vertical_corner T sl x c
  cases up
  · simp only [strandLeg, cond_false]
    rw [key _ _ _ h₁]
    by_cases hb : cornerBent T sl c x (legCorner x c (oldLeg x)) = true <;> simp [hb, outward]
  · simp only [strandLeg, cond_true]
    rw [key _ _ _ h₂]
    by_cases hb : cornerBent T sl c x (legCorner x c (freshLeg x)) = true <;> cases c <;>
      simp [hb, outward]

namespace SquashedPicture

variable (P : SquashedPicture E.figure T sl R N coupon)

/-- Out of its room a side leg is beyond its coupon in time. -/
theorem coupon_before (x : RegionIndex g) (c out : Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hr : (P.leg x c (outLeg x out) t).2.1 ∈ Icc P.first P.last)
    (hf : P.room ≤ |(P.leg x c (outLeg x out) t).2.1 - rayPlace (.inl x)|) :
    0 < outward out * (sheetTime c (P.leg x c (outLeg x out) t).2.2 -
      sheetTime c (P.leg x c (outLeg x out) 0).2.2) := by
  obtain ⟨te, h⟩ := P.exists_arm x c out
  have hte : t ≤ te := h.covers t ht fun _ => by
    cases out
    · simpa using ((P.times _).1.trans (P.side_time x c false t ht hr).1).le
    · simpa using hr.2
  have h0 : 0 < t := ht.1.lt_of_ne fun e => by
    rw [← e] at hf
    exact hf.not_gt (P.side_start x c out).2
  have hd : ∀ s ∈ Icc 0 t, DifferentiableAt ℝ (P.leg x c (outLeg x out)) s := fun s hs =>
    P.differentiableAt_of_ne fun e => by
      have := h.rises s ⟨hs.1, hs.2.trans hte⟩
      rw [e] at this
      simp at this
  have := strictMonoOn_of_sign (f := fun s => (P.leg x c (outLeg x out) s).2.2)
    (c := outward out * outward c)
    (fun s hs => (hasDerivAt_components (hd s hs)).2.differentiableAt)
    (fun s hs => by
      rw [(hasDerivAt_components (hd s (Ioo_subset_Icc_self hs))).2.deriv]
      exact h.rises s ⟨hs.1.le, hs.2.le.trans hte⟩)
    (left_mem_Icc.2 h0.le) (right_mem_Icc.2 h0.le) h0
  simp only [sheetTime] at this ⊢
  linarith

/-- **A leg at the strand turns at most once, in the band of its triangle**, and then goes on
towards its side. -/
theorem exists_legTurn (c : Bool) {x : RegionIndex g} (m : Fin (regionOrder g).length)
    (hm : (regionOrder g)[m] = .inl x) (up : Bool) :
    let k := legCorner x c (strandLeg x up)
    let L := P.leg x c (strandLeg x up)
    ∃ t₀ ∈ Ico (0 : ℝ) 1,
      (cornerBent T sl c x k = false → t₀ = 0 ∧
        ∀ t ∈ Icc (0 : ℝ) 1, 0 < outward k.1 * (deriv L t).2.2) ∧
      (cornerBent T sl c x k = true → 0 < t₀ ∧
        (deriv L t₀).2.2 = 0 ∧ iteratedDeriv 2 (fun t => (L t).2.2) t₀ ≠ 0 ∧
        ∀ j', (legCorner x c j').2 = k.2 → ∀ t ∈ Ioc t₀ 1,
          ∀ t' ∈ Icc 0 (if j' = strandLeg x up then t₀ else 1),
            (P.leg x c j' t').2.1 ∈ Icc P.first P.last →
            (P.leg x c j' t').2.2 = (L t).2.2 →
              outward k.2 * (P.leg x c j' t').2.1 < outward k.2 * (L t).2.1) ∧
      (∀ t ∈ Ico 0 t₀, 0 < outward k.1 * (deriv L t).2.2) ∧
      (∀ t ∈ Ioc t₀ 1, 0 < outward up * outward c * (deriv L t).2.2) ∧
      (∀ t ∈ Icc 0 t₀, P.levelSheet c (layerOf x) m < sheetTime c (L t).2.2 ∧
        sheetTime c (L t).2.2 < P.levelSheet c (layerOf x) (m + 1)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
        (P.leg x c (outLeg x !up) t').2.1 ∈ Icc P.first P.last →
        P.room ≤ |(P.leg x c (outLeg x !up) t').2.1 - rayPlace (.inl x)| →
          0 < outward (!up) *
            (sheetTime c (P.leg x c (outLeg x !up) t').2.2 - sheetTime c (L t).2.2)) ∧
      ∀ t ∈ Icc t₀ 1, ∀ t' ∈ Icc t₀ 1, t < t' →
        0 < outward up * (sheetTime c (L t').2.2 - sheetTime c (L t).2.2) := by
  intro k L
  have hdir : outward k.1 = outward c * outward up *
      (if cornerBent T sl c x k then -1 else 1) := strandLeg_dir T sl x c up
  have hj := strandLeg_or x up
  have hsign : ∀ {t₀ t t' : ℝ}, t₀ ∈ Icc (0 : ℝ) 1 →
      (∀ t ∈ Ioc t₀ 1, 0 < outward up * outward c * (deriv L t).2.2) → t ∈ Icc t₀ 1 →
      t' ∈ Icc t₀ 1 → t < t' →
      0 < outward up * (sheetTime c (L t').2.2 - sheetTime c (L t).2.2) := by
    intro t₀ t t' ht₀ hpos ht ht' hlt
    have hcont : ContinuousOn (fun s => outward up * outward c * (L s).2.2) (Icc t₀ 1) :=
      continuousOn_const.mul ((P.leg_continuous x c _).mono (Icc_subset_Icc ht₀.1 le_rfl)).snd.snd
    have hmono : StrictMonoOn (fun s => outward up * outward c * (L s).2.2) (Icc t₀ 1) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont fun s hs => ?_
      rw [interior_Icc] at hs
      have hd : DifferentiableAt ℝ L s := P.differentiableAt_of_ne fun h0 => by
        have := hpos s (Ioo_subset_Ioc_self hs)
        rw [show (deriv L s).2.2 = 0 from h0] at this
        simp at this
      rw [((hasDerivAt_components hd).2.const_mul (outward up * outward c)).deriv]
      exact hpos s (Ioo_subset_Ioc_self hs)
    have := hmono ht ht' hlt
    simp only [sheetTime] at this ⊢
    linarith
  have order : ∀ {t₀ : ℝ}, t₀ ∈ Icc (0 : ℝ) 1 →
      (∀ t ∈ Ioc t₀ 1, 0 < outward up * outward c * (deriv L t).2.2) →
      (∀ t ∈ Icc 0 t₀, ∀ t' ∈ Icc (0 : ℝ) 1,
        (P.leg x c (outLeg x !up) t').2.1 ∈ Icc P.first P.last →
        P.room ≤ |(P.leg x c (outLeg x !up) t').2.1 - rayPlace (.inl x)| →
          0 < outward (!up) *
            (sheetTime c (P.leg x c (outLeg x !up) t').2.2 - sheetTime c (L t).2.2)) →
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
        (P.leg x c (outLeg x !up) t').2.1 ∈ Icc P.first P.last →
        P.room ≤ |(P.leg x c (outLeg x !up) t').2.1 - rayPlace (.inl x)| →
          0 < outward (!up) *
            (sheetTime c (P.leg x c (outLeg x !up) t').2.2 - sheetTime c (L t).2.2) := by
    intro t₀ ht₀ hpos hb t ht t' ht' hr hf
    rcases le_or_gt t t₀ with h | h
    · exact hb t ⟨ht.1, h⟩ t' ht' hr hf
    · have h₁ := hb t₀ ⟨ht₀.1, le_rfl⟩ t' ht' hr hf
      have h₂ := hsign ht₀ hpos ⟨le_rfl, ht₀.2⟩ ⟨h.le, ht.2⟩ h
      rw [outward_not] at h₁ ⊢
      linarith
  cases hb : cornerBent T sl c x k
  · have hs := P.vertical_straight x c _ hj hb
    rw [hb] at hdir
    simp only [Bool.false_eq_true, if_false, mul_one] at hdir
    have hpos : ∀ t ∈ Ioc (0 : ℝ) 1, 0 < outward up * outward c * (deriv L t).2.2 := fun t ht => by
      have := hs t (Ioc_subset_Icc_self ht)
      rw [hdir] at this
      linarith
    refine ⟨0, ⟨le_rfl, one_pos⟩, fun _ => ⟨rfl, hs⟩, fun h => absurd h Bool.false_ne_true,
      fun t ht => absurd ht.2 ht.1.not_gt, hpos, fun t ht => ?_, ?_,
      fun t ht t' ht' hlt => hsign ⟨le_rfl, zero_le_one⟩ hpos ht ht' hlt⟩
    swap
    · refine order ⟨le_rfl, zero_le_one⟩ hpos fun t ht t' ht' hr hf => ?_
      obtain rfl : t = 0 := le_antisymm ht.2 ht.1
      have h₁ := P.coupon_before x c (!up) ht' hr hf
      have h₂ := (P.coupon_sheet x c).2.1 (strandLeg x up)
      simp only [L]
      cases up <;> simp [outward] at h₁ ⊢ <;> linarith [h₂.1, h₂.2]
    obtain rfl : t = 0 := le_antisymm ht.2 ht.1
    exact P.band_of_between c m hm rfl (.inr ((P.coupon_sheet x c).2.1 _))
  · obtain ⟨t₀, ht₀, hup, hdown, hturn, hbetween, hclause⟩ := P.vertical_bent x c _ hj hb
    rw [hb] at hdir
    simp only [if_true] at hdir
    have hpos : ∀ t ∈ Ioc t₀ 1, 0 < outward up * outward c * (deriv L t).2.2 := fun t ht => by
      have := hdown t ht
      rw [hdir] at this
      linarith
    have hband : ∀ t ∈ Icc 0 t₀, P.levelSheet c (layerOf x) m < sheetTime c (L t).2.2 ∧
        sheetTime c (L t).2.2 < P.levelSheet c (layerOf x) (m + 1) := fun t ht =>
      P.band_of_between c m hm rfl (.inl fun out t' ht' hr hf => by
        have := hbetween t ht out t' ht' hr hf
        simp only [sheetTime]
        linarith)
    refine ⟨t₀, ⟨ht₀.1.le, ht₀.2⟩, fun h => absurd h.symm Bool.false_ne_true,
      fun _ => ⟨ht₀.1, ?_, hturn, hclause⟩, hup, hpos, hband,
      order ⟨ht₀.1.le, ht₀.2.le⟩ hpos fun t ht t' ht' hr hf => by
        have := hbetween t ht (!up) t' ht' hr hf
        simp only [sheetTime]
        linarith,
      fun t ht t' ht' hlt => hsign ⟨ht₀.1.le, ht₀.2.le⟩ hpos ht ht' hlt⟩
    -- at the turn the height rests
    have hd : DifferentiableAt ℝ L t₀ := by
      refine (P.leg_smooth ⟨ht₀.1.le, ht₀.2.le⟩
        (P.window_of_sheet (c := c) ?_ ?_)).differentiableAt (by simp)
      · linarith [(hband t₀ ⟨ht₀.1.le, le_rfl⟩).1, (P.levelSheet_mem c (layerOf x) m.2.le).1,
          (P.cutTime_lt (layerOf x)).2, P.lev_pos]
      · linarith [(hband t₀ ⟨ht₀.1.le, le_rfl⟩).2,
          (P.levelSheet_mem c (layerOf x) (m := (m : ℕ) + 1) m.2).2, (P.times (layerOf x)).2.2]
    have hf := (hasDerivAt_components hd).2
    have hmax : IsLocalMax (fun t => outward k.1 * (L t).2.2) t₀ := by
      have hc : ContinuousOn (fun t => outward k.1 * (L t).2.2) (Icc 0 1) :=
        continuousOn_const.mul (P.leg_continuous x c _).snd.snd
      have hdiff : ∀ t ∈ Icc (0 : ℝ) 1, t ≠ t₀ → DifferentiableAt ℝ L t := fun t ht hne =>
        P.differentiableAt_of_ne fun h0 => by
          rcases lt_or_gt_of_ne hne with h | h
          · have := hup t ⟨ht.1, h⟩
            rw [show (deriv (P.leg x c (strandLeg x up)) t).2.2 = 0 from h0] at this
            simp at this
          · have := hdown t ⟨h, ht.2⟩
            rw [show (deriv (P.leg x c (strandLeg x up)) t).2.2 = 0 from h0] at this
            simp at this
      have h₁ : MonotoneOn (fun t => outward k.1 * (L t).2.2) (Icc 0 t₀) :=
        (strictMonoOn_of_deriv_pos (convex_Icc _ _) (hc.mono (Icc_subset_Icc le_rfl ht₀.2.le))
          fun t ht => by
            rw [interior_Icc] at ht
            rw [((hasDerivAt_components
              (hdiff t ⟨ht.1.le, (ht.2.trans ht₀.2).le⟩ ht.2.ne)).2.const_mul _).deriv]
            exact hup t ⟨ht.1.le, ht.2⟩).monotoneOn
      have h₂ : AntitoneOn (fun t => outward k.1 * (L t).2.2) (Icc t₀ 1) :=
        (strictAntiOn_of_deriv_neg (convex_Icc _ _) (hc.mono (Icc_subset_Icc ht₀.1.le le_rfl))
          fun t ht => by
            rw [interior_Icc] at ht
            rw [((hasDerivAt_components
              (hdiff t ⟨(ht₀.1.trans ht.1).le, ht.2.le⟩ ht.1.ne')).2.const_mul _).deriv]
            exact hdown t ⟨ht.1, ht.2.le⟩).antitoneOn
      filter_upwards [Icc_mem_nhds ht₀.1 ht₀.2] with t ht
      rcases le_total t t₀ with h | h
      · exact h₁ ⟨ht.1, h⟩ ⟨ht₀.1.le, le_rfl⟩ h
      · exact h₂ ⟨le_rfl, ht₀.2.le⟩ ⟨h, ht.2⟩ h
    have h0 := hmax.deriv_eq_zero
    rw [(hf.const_mul (outward k.1)).deriv] at h0
    exact (mul_eq_zero.1 h0).resolve_left (by cases k.1 <;> simp [outward])

/-- **The path of a leg at the strand**: from the coupon to the core or to the described end. -/
structure IsChain (c : Bool) (x : RegionIndex g) (m : ℕ) (up : Bool) (γ : ℝ → ℝ × ℝ × ℝ)
    (t₀ : ℝ) : Prop where
  shows : ShowsPath E.figure T (legCorner x c (strandLeg x up)).1 γ (Icc 0 1)
  start : γ 0 = P.leg x c (strandLeg x up) 0
  turn_mem : t₀ ∈ Ico (0 : ℝ) 1
  straight : cornerBent T sl c x (legCorner x c (strandLeg x up)) = false →
    ∀ u ∈ Icc (0 : ℝ) 1, 0 < outward (legCorner x c (strandLeg x up)).1 * (deriv γ u).2.2
  bent : cornerBent T sl c x (legCorner x c (strandLeg x up)) = true → 0 < t₀ ∧
    iteratedDeriv 2 (fun u => (γ u).2.2) t₀ ≠ 0 ∧
    ∀ u ∈ Ioc t₀ 1,
      (∀ u' ∈ Icc 0 t₀, (γ u').2.2 = (γ u).2.2 →
        outward (legCorner x c (strandLeg x up)).2 * (γ u').2.1 <
          outward (legCorner x c (strandLeg x up)).2 * (γ u).2.1) ∧
      ∀ t' ∈ Icc (0 : ℝ) 1,
        let j' := outLeg x !(legCorner x c (strandLeg x up)).2
        (P.leg x c j' t').2.1 ∈ Icc P.first P.last → (P.leg x c j' t').2.2 = (γ u).2.2 →
          outward (legCorner x c (strandLeg x up)).2 * (P.leg x c j' t').2.1 <
            outward (legCorner x c (strandLeg x up)).2 * (γ u).2.1
  before : ∀ u ∈ Ico 0 t₀,
    0 < outward (legCorner x c (strandLeg x up)).1 * (deriv γ u).2.2
  after : ∀ u ∈ Ioc t₀ 1, 0 < outward up * outward c * (deriv γ u).2.2
  inside : ∀ u ∈ Icc 0 t₀, P.levelSheet c (layerOf x) m < sheetTime c (γ u).2.2 ∧
    sheetTime c (γ u).2.2 < P.levelSheet c (layerOf x) (m + 1)
  order : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
    (P.leg x c (outLeg x !up) t').2.1 ∈ Icc P.first P.last →
    P.room ≤ |(P.leg x c (outLeg x !up) t').2.1 - rayPlace (.inl x)| →
      0 < outward (!up) *
        (sheetTime c (P.leg x c (outLeg x !up) t').2.2 - sheetTime c (γ u).2.2)
  stop : sheetTime c (γ 1).2.2 = if up then P.fin else P.lev
  joins : up = true → P.endLine (.inl x) c (γ 1).2.2 = γ 1
  points : ∀ u ∈ Icc (0 : ℝ) 1,
    (∃ t ∈ Icc (0 : ℝ) 1, γ u = P.leg x c (strandLeg x up) t) ∨
      up = false ∧ ∃ z, sheetTime c z ∈ Icc P.lev (sheetTime c (P.leg x c (oldLeg x) 1).2.2) ∧
        γ u = P.stem x c z
  off_box : ∀ u ∈ Ioc (0 : ℝ) 1, ∀ a, (P.box x c a).2 ≠ (γ u).2
  covers : (∀ t ∈ Icc (0 : ℝ) 1, (P.leg x c (strandLeg x up) t).2.2 ∈
      Icc (1 / 2 - P.fin) (1 / 2 + P.fin) →
      ∃ u ∈ Icc (0 : ℝ) 1, γ u = P.leg x c (strandLeg x up) t) ∧
    (up = false → ∀ z, sheetTime c z ∈ Icc P.lev (sheetTime c (P.leg x c (oldLeg x) 1).2.2) →
      ∃ u ∈ Icc (0 : ℝ) 1, γ u = P.stem x c z)

/-- Off its start a leg misses its coupon. -/
theorem leg_off_box (x : RegionIndex g) (c : Bool) (j : Fin 4) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1)
    (a : unitSquare) : (P.box x c a).2 ≠ (P.leg x c j t).2 := by
  obtain ⟨-, l, r, lo, hi, hlr, hlh, -, hfun, hleg⟩ := P.box_mem x c
  intro e
  refine (hleg j).2 t ht (e ▸ ?_)
  rw [hfun]
  exact ⟨⟨by nlinarith [a.2.1.1], by nlinarith [a.2.1.2]⟩,
    ⟨by nlinarith [a.2.2.1], by nlinarith [a.2.2.2]⟩⟩

/-- A point is where its time says. -/
theorem height_eq_of_sheet {c : Bool} {z z' : ℝ} (h : sheetTime c z = sheetTime c z') : z = z' := by
  cases c <;> simp [sheetTime, outward] at h <;> linarith

/-- **The path of the fresh leg.** -/
theorem exists_chain_up (c : Bool) {x : RegionIndex g} (m : Fin (regionOrder g).length)
    (hm : (regionOrder g)[m] = .inl x) : ∃ γ t₀, P.IsChain c x m true γ t₀ := by
  obtain ⟨t₀, ht₀, hstr, hbent, hbefore, hafter, hband, horder, hmono⟩ :=
    P.exists_legTurn c m hm true
  set j := strandLeg x true with hjdef
  set L := P.leg x c j with hL
  obtain ⟨tf, htf, hfin, hend⟩ := P.end_join x c
  have hlow : P.lev < P.levelSheet c (layerOf x) m := by
    linarith [(P.levelSheet_mem c (layerOf x) m.2.le).1, (P.cutTime_lt (layerOf x)).2]
  have hhigh : P.levelSheet c (layerOf x) ((m : ℕ) + 1) < P.fin := by
    linarith [(P.levelSheet_mem c (layerOf x) (m := (m : ℕ) + 1) m.2).2, (P.times (layerOf x)).2.2]
  have hfin' : sheetTime c (L tf).2.2 = P.fin := hfin
  have htf₀ : t₀ < tf := by
    refine not_le.1 fun h => ?_
    linarith [(hband tf ⟨htf.1, h⟩).2]
  have hlin : ∀ u ∈ Icc (0 : ℝ) 1, tf * u ∈ Icc 0 tf := fun u hu =>
    ⟨mul_nonneg htf.1 hu.1, mul_le_of_le_one_right htf.1 hu.2⟩
  have hwin : ∀ t ∈ Icc 0 tf, (L t).2.2 ∈ Icc (1 / 2 - P.fin) (1 / 2 + P.fin) := fun t ht => by
    rcases le_or_gt t t₀ with h | h
    · obtain ⟨h₁, h₂⟩ := hband t ⟨ht.1, h⟩
      exact P.window_of_sheet (by linarith [P.lev_pos]) (by linarith)
    · have h₂ := hmono t₀ ⟨le_rfl, ht₀.2.le⟩ t ⟨h.le, ht.2.trans htf.2⟩ h
      have h₁ := (hband t₀ ⟨ht₀.1, le_rfl⟩).1
      simp only [outward, if_true, one_mul, sub_pos] at h₂
      refine P.window_of_sheet (by linarith [P.lev_pos]) ?_
      rcases ht.2.eq_or_lt with e | e
      · rw [e, hfin']
      · have := hmono t ⟨h.le, ht.2.trans htf.2⟩ tf ⟨htf₀.le, htf.2⟩ e
        simp only [outward, if_true, one_mul, sub_pos] at this
        linarith
  have hshow : ShowsPath E.figure T (legCorner x c j).1 (fun u => L (tf * u)) (Icc 0 1) := by
    refine (P.leg_shows x c j).comp (θ := fun u => tf * u) fun u hu => ⟨by fun_prop,
      ⟨⟨(hlin u hu).1, (hlin u hu).2.trans htf.2⟩, hwin _ (hlin u hu)⟩, ?_⟩
    rw [outward_mul_self, one_mul, deriv_const_mul _ differentiableAt_fun_id, deriv_id'', mul_one]
    linarith [ht₀.1]
  have htf0 : 0 < tf := ht₀.1.trans_lt htf₀
  have hd : ∀ u ∈ Icc (0 : ℝ) 1,
      deriv (fun u => L (tf * u)) u = tf • deriv L (tf * u) := fun u hu => by
    have hd : HasDerivAt (fun u : ℝ => tf * u) tf u := by
      simpa using (hasDerivAt_id u).const_mul tf
    exact (((P.leg_smooth ⟨(hlin u hu).1, (hlin u hu).2.trans htf.2⟩
      (hwin _ (hlin u hu))).differentiableAt (by simp)).hasDerivAt.scomp u hd).deriv
  have scale : ∀ {a : ℝ} {u : ℝ}, u ∈ Icc (0 : ℝ) 1 → 0 < a * (deriv L (tf * u)).2.2 →
      0 < a * (deriv (fun u => L (tf * u)) u).2.2 := fun {a u} hu h => by
    rw [hd u hu, Prod.smul_snd, Prod.smul_snd, smul_eq_mul, mul_left_comm]
    exact mul_pos htf0 h
  have hdiv : tf * (t₀ / tf) = t₀ := mul_div_cancel₀ _ htf0.ne'
  have hle : ∀ {u : ℝ}, (u ≤ t₀ / tf ↔ tf * u ≤ t₀) ∧ (t₀ / tf < u ↔ t₀ < tf * u) := fun {u} => by
    rw [le_div_iff₀ htf0, div_lt_iff₀ htf0, mul_comm u]
    exact ⟨Iff.rfl, Iff.rfl⟩
  refine ⟨fun u => L (tf * u), t₀ / tf, ⟨hshow, by simp [hL, hjdef], ?_, fun hb u hu => ?_,
    fun hb => ⟨?_, ?_, fun u hu => ⟨fun u' hu' e => ?_, fun t' ht' hr e => ?_⟩⟩,
    fun u hu => scale ⟨hu.1, ?_⟩ (hbefore _ ⟨(hlin u ⟨hu.1, ?_⟩).1, ?_⟩),
    fun u hu => scale ⟨?_, hu.2⟩ (hafter _ ⟨hle.2.1 hu.1, (hlin u ⟨?_, hu.2⟩).2.trans htf.2⟩),
    fun u hu => hband _ ⟨(hlin u ⟨hu.1, ?_⟩).1, hle.1.1 hu.2⟩,
    fun u hu => horder _ ⟨(hlin u hu).1, (hlin u hu).2.trans htf.2⟩, ?_, fun _ => ?_,
    fun u hu => .inl ⟨_, ⟨(hlin u hu).1, (hlin u hu).2.trans htf.2⟩, rfl⟩,
    fun u hu a => P.leg_off_box x c _ ⟨mul_pos htf0 hu.1,
      (hlin u (Ioc_subset_Icc_self hu)).2.trans htf.2⟩ a,
    fun t ht hw => ?_, fun h => absurd h.symm Bool.false_ne_true⟩⟩
  · exact ⟨div_nonneg ht₀.1 htf0.le, (div_lt_one htf0).2 htf₀⟩
  · exact scale hu ((hstr hb).2 _ ⟨(hlin u hu).1, (hlin u hu).2.trans htf.2⟩)
  · exact div_pos (hbent hb).1 htf0
  · have := iteratedDeriv_two_affine (fun t => (L t).2.2) 0 tf (t₀ / tf)
    simp only [zero_add] at this
    rw [this, hdiv]
    exact mul_ne_zero (by positivity) (hbent hb).2.2.1
  · refine (hbent hb).2.2.2 j rfl _ ⟨hle.2.1 hu.1, (hlin u ⟨?_, hu.2⟩).2.trans htf.2⟩ _
      ⟨(hlin u' ⟨hu'.1, ?_⟩).1, ?_⟩ (P.mem_range_of_near (s := .inl x) ?_) e
    · exact (div_nonneg ht₀.1 htf0.le).trans hu.1.le
    · exact hu'.2.trans ((div_lt_one htf0).2 htf₀).le
    · rw [if_pos rfl]; exact hle.1.1 hu'.2
    · refine ((P.vertical_place x c j (strandLeg_or x true) _ ⟨?_, ?_⟩).le.trans P.room_lt.le)
      · exact mul_nonneg htf0.le hu'.1
      · exact ((hle.1.1 hu'.2).trans ht₀.2.le)
  · have hj' : (legCorner x c (outLeg x !(legCorner x c j).2)).2 = (legCorner x c j).2 := by
      rw [(corner_pairs T sl x c).2 j (strandLeg_or x true) hb]
    refine (hbent hb).2.2.2 _ hj' _ ⟨hle.2.1 hu.1, (hlin u ⟨?_, hu.2⟩).2.trans htf.2⟩ t' ?_ hr e
    · exact (div_nonneg ht₀.1 htf0.le).trans hu.1.le
    · rw [if_neg fun h => ((leg_ne x).2.1 _).2 (h.trans hjdef)]; exact ht'
  · exact hu.2.le.trans ((div_lt_one htf0).2 htf₀).le
  · exact hu.2.le.trans ((div_lt_one htf0).2 htf₀).le
  · exact (mul_lt_mul_of_pos_left hu.2 htf0).trans_eq hdiv
  · exact (div_nonneg ht₀.1 htf0.le).trans hu.1.le
  · exact (div_nonneg ht₀.1 htf0.le).trans hu.1.le
  · exact hu.2.trans ((div_lt_one htf0).2 htf₀).le
  · simpa using hfin'
  · simpa [hL, hjdef, strandLeg] using hend
  · refine ⟨t / tf, ⟨div_nonneg ht.1 htf0.le, (div_le_one htf0).2 ?_⟩, ?_⟩
    · by_contra hn
      have := hmono tf ⟨htf₀.le, htf.2⟩ t ⟨(htf₀.trans (not_le.1 hn)).le, ht.2⟩ (not_le.1 hn)
      simp only [outward, if_true, one_mul, sub_pos, hfin'] at this
      have hle' : sheetTime c (L t).2.2 ≤ P.fin := by
        unfold sheetTime
        cases c <;> simp only [outward, Bool.false_eq_true, if_false, if_true] <;>
          linarith [hw.1, hw.2]
      linarith
    · simp only [mul_div_cancel₀ _ htf0.ne', hL, hjdef]

/-- **The path of the old leg with its stem.** -/
theorem exists_chain_down (c : Bool) {x : RegionIndex g} (m : Fin (regionOrder g).length)
    (hm : (regionOrder g)[m] = .inl x) : ∃ γ t₀, P.IsChain c x m false γ t₀ := by
  obtain ⟨t₀, ht₀, hstr, hbent, hbefore, hafter, hband, horder, hmono⟩ :=
    P.exists_legTurn c m hm false
  set j := strandLeg x false with hjdef
  set L := P.leg x c j with hL
  set top := sheetTime c (P.leg x c (oldLeg x) 1).2.2 with htopdef
  have htop : P.lev < top := P.lev_lt_top x c
  have hj0 : j = oldLeg x := rfl
  have hwin : ∀ t ∈ Icc (0 : ℝ) 1, (L t).2.2 ∈ Icc (1 / 2 - P.fin) (1 / 2 + P.fin) := by
    intro t ht
    have hh := (P.levelSheet_mem c (layerOf x) (m := (m : ℕ) + 1) m.2).2
    have hl := (P.levelSheet_mem c (layerOf x) m.2.le).1
    have := (P.cutTime_lt (layerOf x)).2
    have := (P.times (layerOf x)).2.2
    have := P.lev_pos
    rcases le_or_gt t t₀ with h | h
    · obtain ⟨h₁, h₂⟩ := hband t ⟨ht.1, h⟩
      exact P.window_of_sheet (by linarith) (by linarith)
    · have h₁ := hmono t₀ ⟨le_rfl, ht₀.2.le⟩ t ⟨h.le, ht.2⟩ h
      have h₂ := (hband t₀ ⟨ht₀.1, le_rfl⟩).2
      simp only [outward, Bool.false_eq_true, if_false] at h₁
      refine P.window_of_sheet ?_ (by linarith)
      rcases ht.2.eq_or_lt with e | e
      · rw [e, hL, hj0]; linarith
      · have h₃ := hmono t ⟨h.le, ht.2⟩ 1 ⟨ht₀.2.le, le_rfl⟩ e
        simp only [outward, Bool.false_eq_true, if_false, hL, hj0] at h₃ ⊢
        linarith
  have hs₁ : ShowsPath E.figure T (legCorner x c j).1 L (Icc 0 1) :=
    (P.leg_shows x c j).mono fun t ht => ⟨ht, hwin t ht⟩
  -- the stem from its top to the core
  set ψ : ℝ → ℝ := fun u => 1 / 2 + outward c * (top + (P.lev - top) * u) with hψdef
  have hψs : ∀ u, sheetTime c (ψ u) = top + (P.lev - top) * u := fun u => by
    simp only [sheetTime, hψdef]
    linear_combination (top + (P.lev - top) * u) * outward_mul_self c
  have hψmem : ∀ u ∈ Icc (0 : ℝ) 1, sheetTime c (ψ u) ∈ Icc P.lev top := fun u hu => by
    rw [hψs]
    constructor <;> nlinarith [hu.1, hu.2]
  have hψ0 : ψ 0 = (P.leg x c (oldLeg x) 1).2.2 := height_eq_of_sheet (c := c) (by
    rw [hψs, mul_zero, add_zero])
  have hS := P.stem_shows x c
  have hcol : regionFactor T sl (.inl x) = (T, !cornerBent T sl c x (legCorner x c j)) :=
    (vertical_corner T sl x c).2.2 j (.inl rfl)
  rw [hcol] at hS
  have hdir : outward (legCorner x c j).1 = outward c * outward false *
      (if cornerBent T sl c x (legCorner x c j) then -1 else 1) := strandLeg_dir T sl x c false
  have hψd : ∀ u, deriv ψ u = outward c * (P.lev - top) := fun u => by simp [hψdef]
  have hs₂ : ShowsPath E.figure T (legCorner x c j).1 (fun u => P.stem x c (ψ u)) (Icc 0 1) := by
    refine hS.1.comp (θ := ψ) fun u hu => ⟨by simp only [hψdef]; fun_prop, hψmem u hu, ?_⟩
    rw [hψd, hdir]
    cases cornerBent T sl c x (legCorner x c j) <;> cases c <;> simp [outward] <;> linarith
  have hm₂ : L 1 = P.stem x c (ψ 0) := by rw [hψ0, P.stem_top x c, hL, hj0]
  have hfree : IsFree E (L 1) :=
    ShowsPath.isFree zero_le_one hs₁ (left_mem_Icc.2 zero_le_one) (P.leg_free x c j)
      (right_mem_Icc.2 zero_le_one)
  obtain ⟨γ, σ, φ₁, φ₂, hγ, hJ⟩ := exists_joined hs₁ hs₂ hm₂ hfree
  obtain ⟨u₀, hu₀, eu₀⟩ := hJ.surj₁.superset (show t₀ ∈ Icc (0 : ℝ) 1 from ⟨ht₀.1, ht₀.2.le⟩)
  have hφσ : φ₁ σ = 1 := by
    obtain ⟨u, hu, e⟩ := hJ.surj₁.superset (right_mem_Icc.2 (zero_le_one (α := ℝ)))
    exact le_antisymm (hJ.surj₁.subset (mem_image_of_mem _ (right_mem_Icc.2 hJ.mem.1.le))).2
      (e ▸ hJ.mono₁.monotoneOn hu (right_mem_Icc.2 hJ.mem.1.le) hu.2)
  have hu₀σ : u₀ < σ := hu₀.2.lt_of_ne fun e => by
    rw [e, hφσ] at eu₀
    linarith [ht₀.2]
  have hu₀1 : u₀ < 1 := hu₀σ.trans hJ.mem.2
  -- where the path is on the leg
  have first : ∀ {u}, u ∈ Icc 0 σ → φ₁ u ∈ Icc (0 : ℝ) 1 ∧ γ u = L (φ₁ u) ∧
      (u ≤ u₀ → φ₁ u ≤ t₀) ∧ (u₀ < u → t₀ < φ₁ u) ∧ (u < u₀ → φ₁ u < t₀) := fun {u} hu =>
    ⟨hJ.surj₁.subset (mem_image_of_mem _ hu), (hJ.follows₁ u hu).eq,
      fun h => eu₀ ▸ hJ.mono₁.monotoneOn hu hu₀ h, fun h => eu₀ ▸ hJ.mono₁ hu₀ hu h,
      fun h => eu₀ ▸ hJ.mono₁ hu hu₀ h⟩
  have second : ∀ {u}, u ∈ Icc σ 1 → φ₂ u ∈ Icc (0 : ℝ) 1 ∧ γ u = P.stem x c (ψ (φ₂ u)) :=
    fun {u} hu => ⟨hJ.surj₂.subset (mem_image_of_mem _ hu), (hJ.follows₂ u hu).eq⟩
  have hstemd : ∀ u ∈ Icc (0 : ℝ) 1,
      0 < outward false * outward c * (deriv (fun u => P.stem x c (ψ u)) u).2.2 := fun u hu => by
    have hψh : HasDerivAt ψ (outward c * (P.lev - top)) u := by
      rw [← hψd u]
      exact (by simp only [hψdef]; fun_prop : DifferentiableAt ℝ ψ u).hasDerivAt
    rw [show deriv (fun u => P.stem x c (ψ u)) u = deriv (P.stem x c ∘ ψ) u from rfl,
      (((hS.1 _ (hψmem u hu)).1.differentiableAt (by simp)).hasDerivAt.scomp u hψh).deriv,
      Prod.smul_snd, Prod.smul_snd]
    have h1 : (deriv (P.stem x c) (ψ u)).2.2 = 1 := by
      have hsub : Icc (min (ψ 0) (ψ 1)) (max (ψ 0) (ψ 1)) ⊆
          {z | sheetTime c z ∈ Icc P.lev top} := fun z hz => by
        obtain ⟨s, hs, rfl⟩ := exists_mem_of_lift zero_le_one
          (by simp only [hψdef]; fun_prop : ContinuousOn ψ (Icc 0 1)) (hz : z ∈ uIcc (ψ 0) (ψ 1))
        exact hψmem s hs
      refine hS.height_deriv (min_lt_max.2 fun e => ?_) hsub ?_
      · have := congrArg (sheetTime c) e
        rw [hψs, hψs] at this
        linarith
      · rw [show ψ u = ψ 0 + (ψ 1 - ψ 0) * u by simp only [hψdef]; ring]
        exact affine_mem hu
    rw [h1]
    simp only [outward, Bool.false_eq_true, if_false, smul_eq_mul, mul_one]
    cases c <;> simp <;> linarith
  have hinner : ∀ j', j' ≠ oldLeg x → ∀ t ∈ Icc (0 : ℝ) 1,
      |(P.leg x c j' t).2.1 - rayPlace (.inl x)| ≤ P.room →
        ∀ v, v ∈ Icc σ 1 → sheetTime c (γ v).2.2 < sheetTime c (P.leg x c j' t).2.2 :=
    fun j' hj' t ht hroom v hv => by
    obtain ⟨hp, e⟩ := second hv
    rw [e, hS.2 _ (hψmem _ hp)]
    exact (hψmem _ hp).2.trans_lt (P.stem_inner x c j' hj' t ht hroom)
  have hlow : top < sheetTime c (P.leg x c (outLeg x false) 0).2.2 :=
    P.stem_inner x c _ ((leg_ne x).2.1 false).1 0 (left_mem_Icc.2 zero_le_one)
      (P.side_start x c false).2.le
  refine ⟨γ, u₀, ⟨hγ, hJ.start.2, ⟨hu₀.1, hu₀1⟩, fun hb u hu => ?_,
    fun hb => ⟨?_, ?_, fun u hu => ⟨fun u' hu' e => ?_, fun t' ht' hr e => ?_⟩⟩,
    fun u hu => ?_, fun u hu => ?_, fun u hu => ?_, fun u hu t' ht' hr hf => ?_, ?_,
    fun h => absurd h Bool.false_ne_true,
    fun u hu => ?_, fun u hu a => ?_, fun t ht _ => ?_, fun _ z hz => ?_⟩⟩
  · rcases le_or_gt u σ with h | h
    · obtain ⟨hφ, -⟩ := first ⟨hu.1, h⟩
      exact (hJ.follows₁ u ⟨hu.1, h⟩).height_pos ((hstr hb).2 _ hφ)
    · obtain ⟨hφ, -⟩ := second ⟨h.le, hu.2⟩
      refine (hJ.follows₂ u ⟨h.le, hu.2⟩).height_pos ?_
      have hdir' := hdir
      rw [hb] at hdir'
      simp only [Bool.false_eq_true, if_false, mul_one] at hdir'
      rw [hdir', mul_comm (outward c)]
      exact hstemd _ hφ
  · refine hu₀.1.lt_of_ne fun e => ?_
    have h := eu₀
    rw [← e, hJ.start.1] at h
    linarith [(hbent hb).1]
  · obtain ⟨h0, hrest, hit, -⟩ := hbent hb
    exact (hJ.follows₁ u₀ hu₀).turn (eu₀ ▸ ⟨h0, ht₀.2⟩) (eu₀ ▸ hrest) (eu₀ ▸ hit)
  · obtain ⟨hφ', e', hle', -⟩ := first ⟨hu'.1, hu'.2.trans hu₀σ.le⟩
    rcases le_or_gt u σ with h | h
    · obtain ⟨hφ, e₁, -, hgt, -⟩ := first ⟨hu₀.1.trans hu.1.le, h⟩
      rw [e', e₁] at e ⊢
      refine (hbent hb).2.2.2 j rfl _ ⟨hgt hu.1, hφ.2⟩ _ ⟨hφ'.1, ?_⟩ (P.mem_range_of_near
        ((P.vertical_place x c j (strandLeg_or x false) _ hφ').le.trans P.room_lt.le)) e
      rw [if_pos rfl]
      exact hle' hu'.2
    · -- before the turn the leg is farther from the middle than the stem
      exfalso
      obtain ⟨hp, e₂⟩ := second ⟨h.le, hu.2⟩
      have hge : sheetTime c (L 0).2.2 ≤ sheetTime c (γ u').2.2 := by
        rw [e']
        rcases hφ'.1.eq_or_lt with e0 | e0
        · rw [← e0]
        · have hle₀ := hle' hu'.2
          have hsub : ∀ s ∈ Icc 0 (φ₁ u'), s ∈ Icc (0 : ℝ) 1 := fun s hs =>
            ⟨hs.1, hs.2.trans hφ'.2⟩
          have hm' := strictMonoOn_of_sign (f := fun s => (L s).2.2)
            (c := outward (legCorner x c j).1) (a := 0) (b := φ₁ u')
            (fun s hs => (hasDerivAt_components ((hs₁ s (hsub s hs)).1.differentiableAt
              (by simp))).2.differentiableAt)
            (fun s hs => by
              rw [(hasDerivAt_components ((hs₁ s (hsub s (Ioo_subset_Icc_self hs))).1
                |>.differentiableAt (by simp))).2.deriv]
              exact hbefore s ⟨hs.1.le, hs.2.trans_le hle₀⟩)
            (left_mem_Icc.2 e0.le) (right_mem_Icc.2 e0.le) e0
          simp only [hdir, show cornerBent T sl c x (legCorner x c j) = true from hb,
            if_true] at hm'
          unfold sheetTime
          cases c <;> simp [outward] at hm' ⊢ <;> linarith
      have h0 := (P.coupon_sheet x c).2.1 j
      rw [e, e₂, hS.2 _ (hψmem _ hp)] at hge
      linarith [(hψmem _ hp).2, h0.1, hlow]
  · have hj' : (legCorner x c (outLeg x !(legCorner x c j).2)).2 = (legCorner x c j).2 := by
      rw [(corner_pairs T sl x c).2 j (strandLeg_or x false) hb]
    rcases le_or_gt u σ with h | h
    · obtain ⟨hφ, e₁, -, hgt, -⟩ := first ⟨hu₀.1.trans hu.1.le, h⟩
      rw [e₁] at e ⊢
      refine (hbent hb).2.2.2 _ hj' _ ⟨hgt hu.1, hφ.2⟩ t' ?_ hr e
      rw [if_neg fun h => ((leg_ne x).2.1 _).1 (h.trans hj0)]
      exact ht'
    · replace hr : (P.leg x c (outLeg x !(legCorner x c j).2) t').2.1 ∈ Icc P.first P.last := hr
      obtain ⟨hp, e₂⟩ := second ⟨h.le, hu.2⟩
      have hpl := abs_lt.1 (P.stem_place x c _ (hψmem _ hp)).1
      rw [← e₂] at hpl
      by_cases hroom :
          |(P.leg x c (outLeg x !(legCorner x c j).2) t').2.1 - rayPlace (.inl x)| ≤ P.room
      · exact absurd (congrArg (sheetTime c) e)
          (hinner _ ((leg_ne x).2.1 _).1 t' ht' hroom u ⟨h.le, hu.2⟩).ne'
      · -- out of the room the side leg is on the other side
        obtain ⟨te, harm⟩ := P.exists_arm x c !(legCorner x c j).2
        have hte : t' ≤ te := harm.covers t' ht' fun _ => by
          revert hr
          cases (legCorner x c j).2 <;> intro hr <;> simp only [Bool.not_false, Bool.not_true,
            if_true, Bool.false_eq_true, if_false] at hr ⊢
          · exact hr.2
          · exact ((P.times _).1.trans (P.side_time x c false t' ht' hr).1).le
        rcases harm.across t' ⟨ht'.1, hte⟩ with h' | ⟨h', -⟩
        · exact absurd h'.le hroom
        · revert h' hroom
          cases (legCorner x c j).2 <;> intro hroom h' <;> simp [outward] at h' ⊢ <;>
            linarith [hpl.1, hpl.2]
  · have hu' : u ∈ Icc 0 σ := ⟨hu.1, (hu.2.trans hu₀σ).le⟩
    obtain ⟨hφ, -, -, -, hlt⟩ := first hu'
    exact (hJ.follows₁ u hu').height_pos (hbefore _ ⟨hφ.1, hlt hu.2⟩)
  · rcases le_or_gt u σ with h | h
    · have hu' : u ∈ Icc 0 σ := ⟨hu₀.1.trans hu.1.le, h⟩
      obtain ⟨hφ, -, -, hgt, -⟩ := first hu'
      exact (hJ.follows₁ u hu').height_pos (hafter _ ⟨hgt hu.1, hφ.2⟩)
    · exact (hJ.follows₂ u ⟨h.le, hu.2⟩).height_pos (hstemd _ (second ⟨h.le, hu.2⟩).1)
  · obtain ⟨hφ, e, hle, -⟩ := first ⟨hu.1, hu.2.trans hu₀σ.le⟩
    rw [e]
    exact hband _ ⟨hφ.1, hle hu.2⟩
  · rcases le_or_gt u σ with h | h
    · obtain ⟨hφ, e, -⟩ := first ⟨hu.1, h⟩
      rw [e]
      exact horder _ hφ t' ht' hr hf
    · obtain ⟨hp, e⟩ := second ⟨h.le, hu.2⟩
      have h₁ := horder 1 (right_mem_Icc.2 zero_le_one) t' ht' hr hf
      rw [e, hS.2 _ (hψmem _ hp)]
      simp only [Bool.not_false, outward, if_true, one_mul, hL, hj0, sub_pos] at h₁ ⊢
      exact (hψmem _ hp).2.trans_lt h₁
  · rw [hJ.stop.2, hS.2 _ (hψmem _ (right_mem_Icc.2 zero_le_one)), hψs]
    simp
  · rcases le_or_gt u σ with h | h
    · obtain ⟨hφ, e, -⟩ := first ⟨hu.1, h⟩
      exact .inl ⟨_, hφ, e⟩
    · obtain ⟨hp, e⟩ := second ⟨h.le, hu.2⟩
      exact .inr ⟨rfl, _, hψmem _ hp, e⟩
  · rcases le_or_gt u σ with h | h
    · obtain ⟨hφ, e, -⟩ := first ⟨hu.1.le, h⟩
      rw [e]
      refine P.leg_off_box x c j ⟨?_, hφ.2⟩ a
      exact hJ.start.1 ▸ hJ.mono₁ (left_mem_Icc.2 hJ.mem.1.le) ⟨hu.1.le, h⟩ hu.1
    · obtain ⟨hp, e⟩ := second ⟨h.le, hu.2⟩
      rw [e]
      intro hb
      have := ((P.coupon_sheet x c).2.2 a).1
      rw [show (P.box x c a).2.2 = (P.stem x c (ψ (φ₂ u))).2.2 from congrArg Prod.snd hb,
        hS.2 _ (hψmem _ hp)] at this
      linarith [(hψmem _ hp).2]
  · obtain ⟨u, hu, e⟩ := hJ.surj₁.superset ht
    exact ⟨u, ⟨hu.1, hu.2.trans hJ.mem.2.le⟩, by rw [(hJ.follows₁ u hu).eq, e]⟩
  · have hne : P.lev - top ≠ 0 := by linarith
    obtain ⟨u, hu, e⟩ := hJ.surj₂.superset
      (show (sheetTime c z - top) / (P.lev - top) ∈ Icc (0 : ℝ) 1 from
        ⟨div_nonneg_of_nonpos (by linarith [hz.2]) (by linarith),
          (div_le_one_of_neg (by linarith)).2 (by linarith [hz.1])⟩)
    refine ⟨u, ⟨hJ.mem.1.le.trans hu.1, hu.2⟩, ?_⟩
    rw [(hJ.follows₂ u hu).eq, e]
    refine congrArg (P.stem x c) (height_eq_of_sheet (c := c) ?_)
    rw [hψs]
    field_simp
    ring

/-- **Each leg at the strand has its path.** -/
theorem exists_chain (c : Bool) {x : RegionIndex g} (m : Fin (regionOrder g).length)
    (hm : (regionOrder g)[m] = .inl x) (up : Bool) : ∃ γ t₀, P.IsChain c x m up γ t₀ := by
  cases up
  · exact P.exists_chain_down c m hm
  · exact P.exists_chain_up c m hm

variable {P}

/-- **A path at the strand leaves the band of its triangle once**, to its side, and moves on. -/
theorem IsChain.exists_exit {c up : Bool} {x : RegionIndex g} {m : Fin (regionOrder g).length}
    {γ : ℝ → ℝ × ℝ × ℝ} {t₀ : ℝ} (h : P.IsChain c x m up γ t₀) :
    ∃ θ ∈ Ioo t₀ 1,
      sheetTime c (γ θ).2.2 = P.levelSheet c (layerOf x) (if up then (m : ℕ) + 1 else m) ∧
      (∀ u ∈ Ico 0 θ, P.levelSheet c (layerOf x) m < sheetTime c (γ u).2.2 ∧
        sheetTime c (γ u).2.2 < P.levelSheet c (layerOf x) (m + 1)) ∧
      ∀ u ∈ Icc θ 1,
        0 ≤ outward up * (sheetTime c (γ u).2.2 - sheetTime c (γ θ).2.2) := by
  set F : ℝ → ℝ := fun u => sheetTime c (γ u).2.2 with hF
  set edge := P.levelSheet c (layerOf x) (if up then (m : ℕ) + 1 else m) with hedge
  have hc : ContinuousOn F (Icc 0 1) := by
    simp only [hF, sheetTime]
    exact continuousOn_const.mul ((ContinuousOn.snd (ContinuousOn.snd fun t ht =>
      (h.shows t ht).1.continuousAt.continuousWithinAt)).sub continuousOn_const)
  have hmono : StrictMonoOn (fun u => outward up * F u) (Icc t₀ 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (continuousOn_const.mul (hc.mono (Icc_subset_Icc h.turn_mem.1 le_rfl))) fun u hu => ?_
    rw [interior_Icc] at hu
    have := (hasDerivAt_components ((h.shows u ⟨h.turn_mem.1.trans hu.1.le, hu.2.le⟩).1
      |>.differentiableAt (by simp))).2
    simp only [hF, sheetTime]
    rw [(((this.sub_const _).const_mul (outward c)).const_mul (outward up)).deriv, ← mul_assoc]
    exact h.after u (Ioo_subset_Ioc_self hu)
  have h₀ := h.inside t₀ ⟨h.turn_mem.1, le_rfl⟩
  have h₁ : F 1 = if up then P.fin else P.lev := h.stop
  have hbeyond : outward up * F t₀ < outward up * edge ∧ outward up * edge < outward up * F 1 := by
    have l₁ := (P.levelSheet_mem c (layerOf x) m.2.le).1
    have l₂ := (P.levelSheet_mem c (layerOf x) (m := (m : ℕ) + 1) m.2).2
    have := (P.cutTime_lt (layerOf x)).2
    have := (P.times (layerOf x)).2.2
    simp only [hedge]
    cases up <;> simp [outward] at h₁ ⊢ <;> rw [h₁] <;> constructor <;>
      linarith [h₀.1, h₀.2]
  obtain ⟨θ, hθ, eθ⟩ := intermediate_value_Icc h.turn_mem.2.le
    (continuousOn_const.mul (hc.mono (Icc_subset_Icc h.turn_mem.1 le_rfl)))
    ⟨hbeyond.1.le, hbeyond.2.le⟩
  replace eθ : outward up * F θ = outward up * edge := eθ
  have hθ' : θ ∈ Ioo t₀ 1 :=
    ⟨hθ.1.lt_of_ne fun e => hbeyond.1.ne (by rw [e]; exact eθ),
      hθ.2.lt_of_ne fun e => hbeyond.2.ne (by rw [← eθ, e])⟩
  have eF : F θ = edge := mul_left_cancel₀ (by cases up <;> simp [outward]) eθ
  refine ⟨θ, hθ', eF, fun u hu => ?_, fun u hu => ?_⟩
  · rcases le_or_gt u t₀ with hle | hgt
    · exact h.inside u ⟨hu.1, hle⟩
    · have a₁ := hmono ⟨le_rfl, h.turn_mem.2.le⟩ ⟨hgt.le, (hu.2.trans_le hθ.2).le⟩ hgt
      have a₂ := hmono ⟨hgt.le, (hu.2.trans_le hθ.2).le⟩ hθ hu.2
      simp only [eF, hedge] at a₁ a₂
      cases up <;> simp [outward] at a₁ a₂ <;> constructor <;>
        linarith [h₀.1, h₀.2]
  · have := hmono.monotoneOn hθ ⟨hθ.1.trans hu.1, hu.2⟩ hu.1
    rw [mul_sub]
    linarith

end SquashedPicture

end FurtherProofs.Orbifold

end
