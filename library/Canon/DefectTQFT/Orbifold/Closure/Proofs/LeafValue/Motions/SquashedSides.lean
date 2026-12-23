/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.SquashedLevels
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.ThreadPieces

/-!
# The sides and the turns of the squashed layers

The two legs at a rim meet at the middle time and are one thread between the ends of the two runs
there; on the right the run turns before, between the last level and the same height beyond it.

## Main results

* `FurtherProofs.Orbifold.SquashedPicture.exists_leftSide`: the left side of a layer.
* `FurtherProofs.Orbifold.SquashedPicture.exists_rightSide`: the right side with the two turns.
-/

open CategoryTheory MonoidalCategory Set Filter Topology RibbonGraphB DefectTQFT
open FieldTheoryResults.Orbifold RibbonGraphB.Diagram
open scoped ContDiff

universe v u

noncomputable section

namespace FurtherProofs.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {g : ℕ}
  {A B : Boundary C} {E : Diagram A B} {T : C} {sl : Fin g → C} {R : ℝ × ℝ → ℝ × ℝ} {N : ℕ}
  {coupon : RegionIndex g → Bool → Arrow C}

/-- A layer has one triangle at each rim. -/
theorem rim_unique {x x' : RegionIndex g} {out : Bool} (h : IsRim x out) (h' : IsRim x' out)
    (e : layerOf x = layerOf x') : x = x' := by
  have h₁ := rim_outermost h x' e.symm
  have h₂ := rim_outermost h' x e
  refine Sum.inl_injective (rayPlace_injective ?_)
  cases out <;> simp only [outward, Bool.false_eq_true, if_false, if_true] at h₁ h₂ <;> linarith

namespace SquashedPicture

variable (P : SquashedPicture E.figure T sl R N coupon)

/-- **What a side is**: a thread between the ends of the two runs, beyond all strands, at the depth
of its layer, and in the core not deep under the surface and far across. -/
structure IsSide (i : Fin 2) (right : Bool) (z₀ z₁ : ℝ) (δ : ℝ → ℝ × ℝ × ℝ) : Prop where
  shows : ShowsThread E.figure (T, !right) δ (Icc z₀ z₁)
  beyond : ∀ z ∈ Icc z₀ z₁, if right then P.last < (δ z).2.1 else (δ z).2.1 < P.first
  depth : ∀ z ∈ Icc z₀ z₁,
    layerSide i * (1 / 2 - (δ z).1) ∈ Icc (1 / 32 : ℝ) (1 / 10)
  core : ∀ z ∈ Icc z₀ z₁, |z - 1 / 2| ≤ P.cutTime 0 →
    HasExcess R g N (δ z) (· < P.η / 2) ∧ P.reach < outward right * ((δ z).2.1 - 1 / 2)

/-- A point of a leg out of the room of its triangle is at the depth of its layer. -/
theorem leg_depth_of_far {x : RegionIndex g} {c : Bool} {j : Fin 4} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (h : P.room ≤ |(P.leg x c j t).2.1 - rayPlace (.inl x)|) :
    layerSide (layerOf x) * (1 / 2 - (P.leg x c j t).1) ∈ Icc (1 / 32 : ℝ) (1 / 10) :=
  (P.leg_depth x c j t ht).resolve_right fun h' => absurd h'.1 h.not_gt

/-- **The two legs at a rim as one thread**, from the times `e` on. -/
theorem exists_rimThread {x : RegionIndex g} {out : Bool} (hx : IsRim x out) (e : Bool → ℝ)
    (he : ∀ c, e c ∈ Ioo (0 : ℝ) 1)
    (hwin : ∀ c, ∀ t ∈ Icc (e c) 1,
      sheetTime c (P.leg x c (outLeg x out) t).2.2 ∈ Icc 0 P.fin)
    (hfall : ∀ c, ∀ t ∈ Icc (e c) 1,
      outward c * (deriv (P.leg x c (outLeg x out)) t).2.2 < 0) :
    let z₀ := (P.leg x false (outLeg x out) (e false)).2.2
    let z₁ := (P.leg x true (outLeg x out) (e true)).2.2
    ∃ δ, ShowsThread E.figure (T, !out) δ (Icc z₀ z₁) ∧
      (∀ c, ∀ t ∈ Icc (e c) 1, (P.leg x c (outLeg x out) t).2.2 ∈ Icc z₀ z₁ ∧
        δ (P.leg x c (outLeg x out) t).2.2 = P.leg x c (outLeg x out) t) ∧
      ∀ z ∈ Icc z₀ z₁, ∃ c, ∃ t ∈ Icc (e c) 1, δ z = P.leg x c (outLeg x out) t := by
  intro z₀ z₁
  set L := fun c => P.leg x c (outLeg x out) with hL
  have piece : ∀ c,
      ShowsPath E.figure T (out == c) (fun u => L c (e c + (1 - e c) * u)) (Icc 0 1) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, e c + (1 - e c) * u ∈ Icc (e c) 1 ∧
        deriv (fun u => L c (e c + (1 - e c) * u)) u =
          (1 - e c) • deriv (L c) (e c + (1 - e c) * u) := fun c => by
    have h := (P.leg_shows x c (outLeg x out)).restrict (he c).2 fun t ht =>
      ⟨⟨(he c).1.le.trans ht.1, ht.2⟩, P.window_of_sheet (hwin c t ht).1 (hwin c t ht).2⟩
    rwa [(outLeg_corner T sl x c out).1] at h
  have hfalls : ∀ c, ∀ u ∈ Icc (0 : ℝ) 1,
      outward c * (deriv (fun u => L c (e c + (1 - e c) * u)) u).2.2 < 0 := fun c u hu => by
    obtain ⟨hu', hd⟩ := (piece c).2 u hu
    rw [hd, Prod.smul_snd, Prod.smul_snd, smul_eq_mul, mul_left_comm]
    exact mul_neg_of_pos_of_neg (sub_pos.2 (he c).2) (hfall c _ hu')
  have h₁ := (piece false).1
  have h₂ := (piece true).1.reverse
  rw [show (out == false) = !out by cases out <;> rfl] at h₁
  rw [show (!(out == true)) = !out by cases out <;> rfl] at h₂
  have hm : L false (e false + (1 - e false) * 1) = L true (e true + (1 - e true) * (1 - 0)) := by
    simpa [hL] using (P.rim_meet x out hx).1
  have hfree : IsFree E (L false (e false + (1 - e false) * 1)) := by
    have h0 : IsFree E (L false 0) := P.leg_free x false _
    have hfull : ∀ t ∈ Icc (0 : ℝ) 1,
        (L false t).2.2 ∈ Icc (1 / 2 - P.fin) (1 / 2 + P.fin) := fun t ht => by
      cases out
      · obtain ⟨te', hte', -, hafter, hbefore, -⟩ := P.rim_left false hx
        rcases le_total t te' with hle | hle
        · exact P.window_of_sheet ((P.lev_pos.le.trans (P.cutTime_lt _).2.le).trans
            (hbefore t ⟨ht.1, hle⟩).1) ((hbefore t ⟨ht.1, hle⟩).2.1.trans (P.times _).2.2).le
        · have hb := (hafter t ⟨hle, ht.2⟩).2.1
          exact P.window_of_sheet hb.1 (hb.2.trans ((P.cutTime_lt _).1.trans (P.times _).2.2).le)
      · obtain ⟨tL, t₁, tR, hp₁, hp₂, hp₃, -, -, -, -, -, -, -, -, -, htime, htail⟩ :=
          P.rim_right false hx
        rcases le_total t tR with hle | hle
        · exact P.window_of_sheet ((P.lev_pos.le.trans (P.cutTime_lt _).2.le).trans
            (htime t ⟨ht.1, hle⟩).1.le) ((htime t ⟨ht.1, hle⟩).2.trans (P.times _).2.2).le
        · have hb := htail t ⟨hle, ht.2⟩
          exact P.window_of_sheet hb.1 (hb.2.trans
            ((htime tR ⟨(hp₁.trans (hp₂.trans hp₃)).le, le_rfl⟩).2.trans (P.times _).2.2).le)
    have hs : ShowsPath E.figure T (legCorner x false (outLeg x out)).1 (L false) (Icc 0 1) :=
      (P.leg_shows x false _).mono fun t ht => ⟨ht, hfull t ht⟩
    rw [mul_one, add_sub_cancel]
    exact hs.isFree zero_le_one (left_mem_Icc.2 zero_le_one) h0 (right_mem_Icc.2 zero_le_one)
  obtain ⟨γ, σ, φ₁, φ₂, hγ, hJ⟩ := exists_joined h₁ h₂ hm hfree
  have hrise : ∀ u ∈ Icc (0 : ℝ) 1, 0 < outward true * (deriv γ u).2.2 := fun u hu => by
    rcases hJ.cases hu with ⟨t, ht, hf⟩ | ⟨t, ht, hf⟩ <;> refine hf.height_pos ?_
    · have := hfalls false t ht
      simp only [outward, Bool.false_eq_true, if_false, if_true] at this ⊢
      linarith
    · have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have := hfalls true _ ht'
      rw [show deriv (fun u => L true (e true + (1 - e true) * (1 - u))) t =
        -deriv (fun u => L true (e true + (1 - e true) * u)) (1 - t) from
          deriv_comp_const_sub (fun u => L true (e true + (1 - e true) * u)) 1 t,
        Prod.snd_neg, Prod.snd_neg]
      simp only [outward, if_true] at this ⊢
      linarith
  have hends : γ 0 = L false (e false) ∧ γ 1 = L true (e true) :=
    ⟨by simpa using hJ.start.2, by simpa using hJ.stop.2⟩
  have hfree0 : IsFree E (γ 0) := by
    rw [hJ.start.2]
    exact h₁.isFree zero_le_one (right_mem_Icc.2 zero_le_one) hfree (left_mem_Icc.2 zero_le_one)
  obtain ⟨δ, hδ, heq, hcover⟩ := exists_thread_of_path hγ hfree0 hrise
  have hle : z₀ ≤ z₁ := by
    have hs := hwin false (e false) ⟨le_rfl, (he false).2.le⟩
    have hs' := hwin true (e true) ⟨le_rfl, (he true).2.le⟩
    have := hs.1; have := hs'.1
    simp only [sheetTime, outward, Bool.false_eq_true, if_false, if_true] at *
    simp only [z₀, z₁]
    linarith
  rw [hends.1, hends.2, show ((true : Bool) == !out) = !out by cases out <;> rfl,
    uIcc_of_le hle] at hδ
  rw [hends.1, hends.2, uIcc_of_le hle] at hcover
  refine ⟨δ, hδ, fun c t ht => ?_, fun z hz => ?_⟩
  · obtain ⟨u, hu, eu⟩ : ∃ u ∈ Icc (0 : ℝ) 1, γ u = L c t := by
      have hne : 1 - e c ≠ 0 := (sub_pos.2 (he c).2).ne'
      have hs : (t - e c) / (1 - e c) ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith [ht.1]) (sub_pos.2 (he c).2).le,
          (div_le_one (sub_pos.2 (he c).2)).2 (by linarith [ht.2])⟩
      have harg : e c + (1 - e c) * ((t - e c) / (1 - e c)) = t := by field_simp; ring
      cases c
      · obtain ⟨u, hu, eu⟩ := hJ.surj₁.superset hs
        exact ⟨u, ⟨hu.1, hu.2.trans hJ.mem.2.le⟩,
          by rw [(hJ.follows₁ u hu).eq, eu, harg]⟩
      · obtain ⟨u, hu, eu⟩ := hJ.surj₂.superset
          (show 1 - (t - e true) / (1 - e true) ∈ Icc (0 : ℝ) 1 from
            ⟨by linarith [hs.2], by linarith [hs.1]⟩)
        exact ⟨u, ⟨hJ.mem.1.le.trans hu.1, hu.2⟩,
          by rw [(hJ.follows₂ u hu).eq, eu, sub_sub_cancel, harg]⟩
    have := heq u hu
    rw [eu] at this
    have hmono : MonotoneOn (fun u => (γ u).2.2) (Icc 0 1) := by
      have := (strictMonoOn_of_sign (f := fun u => (γ u).2.2) (c := outward true)
        (fun u hu => (hasDerivAt_components ((hγ u hu).1.differentiableAt (by simp))).2
          |>.differentiableAt)
        (fun u hu => by
          rw [(hasDerivAt_components ((hγ u (Ioo_subset_Icc_self hu)).1.differentiableAt
            (by simp))).2.deriv]
          exact hrise u (Ioo_subset_Icc_self hu))).monotoneOn
      simpa [outward] using this
    have a₁ := hmono (left_mem_Icc.2 zero_le_one) hu hu.1
    have a₂ := hmono hu (right_mem_Icc.2 zero_le_one) hu.2
    simp only [eu, hends.1, hends.2] at a₁ a₂
    exact ⟨⟨a₁, a₂⟩, this⟩
  · obtain ⟨u, hu, rfl⟩ := hcover z hz
    rw [heq u hu]
    rcases hJ.cases hu with ⟨t, ht, hf⟩ | ⟨t, ht, hf⟩
    · exact ⟨false, _, ((piece false).2 t ht).1, hf.eq⟩
    · have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      exact ⟨true, _, ((piece true).2 _ ht').1, hf.eq⟩

/-- **The left side of a layer**, between the two starts of its runs, with what is beyond them. -/
theorem exists_leftSide (i : Fin 2) :
    ∃ δ, P.IsSide i false (P.levelPoint false i 0).2.2 (P.levelPoint true i 0).2.2 δ ∧
      (∀ c, δ (P.levelPoint c i 0).2.2 = P.levelPoint c i 0) ∧
      ∀ x c, layerOf x = i → IsRim x false → ∀ t ∈ Icc (0 : ℝ) 1,
        sheetTime c (P.leg x c (outLeg x false) t).2.2 ≤ P.cutTime i →
          (P.leg x c (outLeg x false) t).2.2 ∈
              Icc (P.levelPoint false i 0).2.2 (P.levelPoint true i 0).2.2 ∧
            δ (P.leg x c (outLeg x false) t).2.2 = P.leg x c (outLeg x false) t := by
  obtain ⟨x, hxi, hx, -⟩ := (P.levelPoint_zero false i).2.2
  choose te hte hcut hafter hbefore _hA using fun c => P.rim_left c hx
  have hend : ∀ c, P.levelPoint c i 0 = P.leg x c (outLeg x false) (te c) := fun c => by
    obtain ⟨-, hs, x', hxi', hx', t, ht, e⟩ := P.levelPoint_zero c i
    obtain rfl : x' = x := rim_unique hx' hx (hxi'.trans hxi.symm)
    rw [levelSheet, e, ← hxi] at hs
    rw [e]
    rcases lt_trichotomy t (te c) with h | h | h
    · exact absurd hs ((hbefore c t ⟨ht.1, h.le⟩).2.2 h).ne'
    · rw [h]
    · exact absurd hs ((hafter c t ⟨h.le, ht.2⟩).2.2 h).ne
  have hbig : ∀ {c t}, t ∈ Icc (te c) 1 →
      sheetTime c (P.leg x c (outLeg x false) t).2.2 ∈ Icc 0 P.fin := fun {c t} ht =>
    ⟨(hafter c t ht).2.1.1,
      (hafter c t ht).2.1.2.trans ((P.cutTime_lt _).1.trans (P.times _).2.2).le⟩
  obtain ⟨δ, hδ, heq, hback⟩ := P.exists_rimThread hx te hte (fun c t ht => hbig ht)
    fun c t ht => by
      obtain ⟨_, -, -, -, hfall⟩ := P.rim_shape x c false hx
      simp only [Bool.false_eq_true, if_false] at hfall
      exact hfall t ⟨(hte c).1.le.trans ht.1, ht.2⟩
  rw [← hend, ← hend] at hδ
  simp only [← hend] at heq hback
  refine ⟨δ, ⟨hδ, fun z hz => ?_, fun z hz => ?_, fun z hz hzc => ?_⟩,
    fun c => hend c ▸ (heq c (te c) ⟨le_rfl, (hte c).2.le⟩).2, fun x' c hxi' hx' t ht hle => ?_⟩
  · obtain ⟨c, t, ht, e⟩ := hback z hz
    rw [if_neg Bool.false_ne_true, e]
    exact (hafter c t ht).1
  · obtain ⟨c, t, ht, e⟩ := hback z hz
    rw [e, ← hxi]
    refine P.leg_depth_of_far ⟨(hte c).1.le.trans ht.1, ht.2⟩ (le_abs.2 (.inr ?_))
    linarith [(hafter c t ht).1, P.first_lt (.inl x), P.room_lt]
  · obtain ⟨c, t, ht, e⟩ := hback z hz
    have h := P.core_rim x c false hx t ⟨(hte c).1.le.trans ht.1, ht.2⟩
    rw [← e, hδ.2 z hz] at h
    exact h hzc
  · obtain rfl : x' = x := rim_unique hx' hx (hxi'.trans hxi.symm)
    rw [← hxi] at hle
    have htc : t ∈ Icc (te c) 1 :=
      ⟨not_lt.1 fun h => ((hbefore c t ⟨ht.1, h.le⟩).2.2 h).not_ge hle, ht.2⟩
    exact heq c t htc

/-- **What a turn is**: from the last level to the same height beyond, rising and falling once. -/
structure IsTurn (c : Bool) (i : Fin 2) (Γ : ℝ → ℝ × ℝ × ℝ) : Prop where
  shows : ShowsPath E.figure T c Γ (Icc 0 1)
  start : Γ 0 = P.levelPoint c i (regionOrder g).length
  level : (Γ 1).2.2 = (Γ 0).2.2
  across : ∀ t ∈ Icc (0 : ℝ) 1, 0 < (deriv Γ t).2.1 ∧ P.last ≤ (Γ t).2.1
  depth : ∀ t ∈ Icc (0 : ℝ) 1, layerSide i * (1 / 2 - (Γ t).1) ∈ Icc (1 / 32 : ℝ) (1 / 10)
  time : ∀ t ∈ Icc (0 : ℝ) 1, sheetTime c (Γ t).2.2 < P.high i
  shape : ∃ t₀ ∈ Ioo (0 : ℝ) 1, iteratedDeriv 2 (fun t => (Γ t).2.2) t₀ ≠ 0 ∧
    (∀ t ∈ Ico 0 t₀, 0 < outward c * (deriv Γ t).2.2) ∧
    ∀ t ∈ Ioc t₀ 1, outward c * (deriv Γ t).2.2 < 0

/-- **The right side of a layer with its two turns.** -/
theorem exists_rightSide (i : Fin 2) :
    let n := (regionOrder g).length
    ∃ (δ : ℝ → ℝ × ℝ × ℝ) (Γ : Bool → ℝ → ℝ × ℝ × ℝ),
      P.IsSide i true (P.levelPoint false i n).2.2 (P.levelPoint true i n).2.2 δ ∧
      (∀ c, P.IsTurn c i (Γ c) ∧ Γ c 1 = δ (P.levelPoint c i n).2.2) ∧
      ∀ x c, layerOf x = i → IsRim x true → ∀ t ∈ Icc (0 : ℝ) 1,
        P.last < (P.leg x c (outLeg x true) t).2.1 →
          ((∃ u ∈ Icc (0 : ℝ) 1, Γ c u = P.leg x c (outLeg x true) t) ∧
            P.cutTime i < sheetTime c (P.leg x c (outLeg x true) t).2.2) ∨
          (P.leg x c (outLeg x true) t).2.2 ∈
              Icc (P.levelPoint false i n).2.2 (P.levelPoint true i n).2.2 ∧
            δ (P.leg x c (outLeg x true) t).2.2 = P.leg x c (outLeg x true) t := by
  intro n
  have hstop : ∀ c, ∃ x, layerOf x = i ∧ IsRim x true ∧
      ∃ t ∈ Icc (0 : ℝ) 1, P.levelPoint c i n = P.leg x c (outLeg x true) t ∧
        (P.leg x c (outLeg x true) t).2.1 = P.last := fun c => by
    rw [levelPoint, P.crossTime_last c i]
    rcases (P.isSegment c i (m := n) le_rfl).stop with
      ⟨x, hx, hxi, -⟩ | ⟨-, he, x, hxi, hx, t, ht, e⟩
    · exact absurd (P.mem_leftOf_last hxi) hx
    · exact ⟨x, hxi, hx, t, ht, e, by rw [← e, he]⟩
  obtain ⟨x, hxi, hx, -⟩ := hstop false
  choose tL t₀ tR h₁ h₂ h₃ h₄ eL eR hup hdown hturn hA hbelow hbeyond htime htail using
    fun c => P.rim_right c hx
  have hend : ∀ c, P.levelPoint c i n = P.leg x c (outLeg x true) (tL c) := fun c => by
    obtain ⟨x', hxi', hx', t, ht, e, ea⟩ := hstop c
    obtain rfl : x' = x := rim_unique hx' hx (hxi'.trans hxi.symm)
    rw [e]
    rcases lt_trichotomy t (tL c) with h | h | h
    · exact absurd ea (hbelow c t ⟨ht.1, h⟩).ne
    · rw [h]
    · exact absurd ea (hbeyond c t ⟨h, ht.2⟩).ne'
  have htR : ∀ c, tR c ∈ Ioo (0 : ℝ) 1 := fun c => ⟨(h₁ c).trans ((h₂ c).trans (h₃ c)), h₄ c⟩
  have hwin : ∀ c, ∀ t ∈ Icc (0 : ℝ) 1,
      sheetTime c (P.leg x c (outLeg x true) t).2.2 ∈ Icc 0 P.fin := fun c t ht => by
    rcases le_total t (tR c) with h | h
    · exact ⟨((P.lev_pos.trans (P.cutTime_lt _).2).trans (htime c t ⟨ht.1, h⟩).1).le,
        ((htime c t ⟨ht.1, h⟩).2.trans (P.times _).2.2).le⟩
    · exact ⟨(htail c t ⟨h, ht.2⟩).1, (htail c t ⟨h, ht.2⟩).2.trans
        ((htime c _ ⟨(htR c).1.le, le_rfl⟩).2.trans (P.times _).2.2).le⟩
  obtain ⟨δ, hδ, heq, hback⟩ := P.exists_rimThread hx tR htR
    (fun c t ht => hwin c t ⟨(htR c).1.le.trans ht.1, ht.2⟩)
    fun c t ht => hdown c t ⟨(h₃ c).trans_le ht.1, ht.2⟩
  have hz : ∀ c, (P.levelPoint c i n).2.2 = (P.leg x c (outLeg x true) (tR c)).2.2 :=
    fun c => by rw [hend c, eR c]
  rw [← hz, ← hz] at hδ
  simp only [← hz] at heq hback
  have hout : ∀ c t, tR c ≤ t → t ≤ 1 → P.last < (P.leg x c (outLeg x true) t).2.1 :=
    fun c t h h' => hbeyond c t ⟨((h₂ c).trans (h₃ c)).trans_le h, h'⟩
  have hlin : ∀ c, tL c < tR c := fun c => (h₂ c).trans (h₃ c)
  have piece : ∀ c,
      ShowsPath E.figure T c (fun u => P.leg x c (outLeg x true) (tL c + (tR c - tL c) * u))
        (Icc 0 1) ∧ ∀ u ∈ Icc (0 : ℝ) 1, tL c + (tR c - tL c) * u ∈ Icc (tL c) (tR c) ∧
        deriv (fun u => P.leg x c (outLeg x true) (tL c + (tR c - tL c) * u)) u =
          (tR c - tL c) • deriv (P.leg x c (outLeg x true)) (tL c + (tR c - tL c) * u) :=
    fun c => by
    have h := (P.leg_shows x c (outLeg x true)).restrict (hlin c) fun t ht =>
      have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨(h₁ c).le.trans ht.1, ht.2.trans (h₄ c).le⟩
      ⟨ht', P.window_of_sheet (hwin c t ht').1 (hwin c t ht').2⟩
    rwa [(outLeg_corner T sl x c true).1, show (true == c) = c by cases c <;> rfl] at h
  refine ⟨δ, fun c u => P.leg x c (outLeg x true) (tL c + (tR c - tL c) * u),
    ⟨hδ, fun z hz' => ?_, fun z hz' => ?_, fun z hz' hzc => ?_⟩, fun c => ⟨⟨(piece c).1, ?_, ?_,
      fun u hu => ?_, fun u hu => ?_, fun u hu => ?_, ?_⟩, ?_⟩, fun x' c hxi' hx' t ht ha => ?_⟩
  · obtain ⟨c, t, ht, e⟩ := hback z hz'
    rw [if_pos rfl, e]
    exact hout c t ht.1 ht.2
  · obtain ⟨c, t, ht, e⟩ := hback z hz'
    rw [e, ← hxi]
    refine P.leg_depth_of_far ⟨(htR c).1.le.trans ht.1, ht.2⟩ (le_abs.2 (.inl ?_))
    linarith [hout c t ht.1 ht.2, P.lt_last (.inl x), P.room_lt]
  · obtain ⟨c, t, ht, e⟩ := hback z hz'
    have h := P.core_rim x c true hx t ⟨(htR c).1.le.trans ht.1, ht.2⟩
    rw [← e, hδ.2 z hz'] at h
    exact h hzc
  · simp only [mul_zero, add_zero]
    exact (hend c).symm
  · simp only [mul_one, mul_zero, add_zero, add_sub_cancel]
    exact eR c
  · obtain ⟨hu', hd⟩ := (piece c).2 u hu
    have hu'' : tL c + (tR c - tL c) * u ∈ Icc 0 (tR c) := ⟨(h₁ c).le.trans hu'.1, hu'.2⟩
    have hge : P.last ≤ (P.leg x c (outLeg x true) (tL c + (tR c - tL c) * u)).2.1 := by
      rcases hu'.1.eq_or_lt with e | e
      · rw [← e, eL c]
      · exact (hbeyond c _ ⟨e, hu'.2.trans (h₄ c).le⟩).le
    refine ⟨?_, hge⟩
    rw [hd, Prod.smul_snd, Prod.smul_fst, smul_eq_mul]
    refine mul_pos (sub_pos.2 (hlin c)) ?_
    rcases hA c _ hu'' with h | ⟨-, h⟩
    · linarith [(abs_lt.1 h).2, P.lt_last (.inl x), P.room_lt]
    · simpa [outward] using h
  · obtain ⟨hu', -⟩ := (piece c).2 u hu
    rw [← hxi]
    refine P.leg_depth_of_far ⟨(h₁ c).le.trans hu'.1, hu'.2.trans (h₄ c).le⟩ (le_abs.2 (.inl ?_))
    rcases hu'.1.eq_or_lt with e | e
    · rw [← e, eL c]; linarith [P.lt_last (.inl x), P.room_lt]
    · linarith [hbeyond c _ ⟨e, hu'.2.trans (h₄ c).le⟩, P.lt_last (.inl x), P.room_lt]
  · obtain ⟨hu', -⟩ := (piece c).2 u hu
    exact hxi ▸ (htime c _ ⟨(h₁ c).le.trans hu'.1, hu'.2⟩).2
  · have hpos : 0 < tR c - tL c := sub_pos.2 (hlin c)
    have hcancel : tL c + (tR c - tL c) * ((t₀ c - tL c) / (tR c - tL c)) = t₀ c := by
      field_simp; ring
    refine ⟨(t₀ c - tL c) / (tR c - tL c),
      ⟨div_pos (sub_pos.2 (h₂ c)) hpos, (div_lt_one hpos).2 (by linarith [h₃ c])⟩, ?_,
      fun u hu => ?_, fun u hu => ?_⟩
    · have := iteratedDeriv_two_affine (fun t => (P.leg x c (outLeg x true) t).2.2) (tL c)
        (tR c - tL c) ((t₀ c - tL c) / (tR c - tL c))
      rw [this, hcancel]
      exact mul_ne_zero (by positivity) (hturn c)
    · have hu1 : u ≤ 1 := hu.2.le.trans ((div_le_one hpos).2 (by linarith [h₃ c]))
      obtain ⟨hu', hd⟩ := (piece c).2 u ⟨hu.1, hu1⟩
      rw [hd, Prod.smul_snd, Prod.smul_snd, smul_eq_mul, mul_left_comm]
      refine mul_pos hpos (hup c _ ⟨(h₁ c).le.trans hu'.1, ?_⟩)
      rw [← hcancel]
      linarith [mul_lt_mul_of_pos_left hu.2 hpos]
    · have hu0 : 0 ≤ u := (div_nonneg (sub_pos.2 (h₂ c)).le hpos.le).trans hu.1.le
      obtain ⟨hu', hd⟩ := (piece c).2 u ⟨hu0, hu.2⟩
      rw [hd, Prod.smul_snd, Prod.smul_snd, smul_eq_mul, mul_left_comm]
      refine mul_neg_of_pos_of_neg hpos (hdown c _ ⟨?_, hu'.2.trans (h₄ c).le⟩)
      rw [← hcancel]
      linarith [mul_lt_mul_of_pos_left hu.1 hpos]
  · have := (heq c (tR c) ⟨le_rfl, (htR c).2.le⟩).2
    rw [← hz c] at this
    simp only [mul_one, add_sub_cancel]
    exact this.symm
  · obtain rfl : x' = x := rim_unique hx' hx (hxi'.trans hxi.symm)
    have htL : tL c < t := by
      refine not_le.1 fun h => ?_
      rcases h.eq_or_lt with e | e
      · rw [e, eL c] at ha; exact lt_irrefl _ ha
      · exact (hbelow c t ⟨ht.1, e⟩).not_gt ha
    rcases le_or_gt t (tR c) with h | h
    · have hpos : 0 < tR c - tL c := sub_pos.2 (hlin c)
      refine .inl ⟨⟨(t - tL c) / (tR c - tL c), ⟨div_nonneg (by linarith) hpos.le,
        (div_le_one hpos).2 (by linarith)⟩, ?_⟩, hxi ▸ (htime c t ⟨ht.1, h⟩).1⟩
      simp only
      rw [show tL c + (tR c - tL c) * ((t - tL c) / (tR c - tL c)) = t by field_simp; ring]
    · exact .inr (heq c t ⟨h.le, ht.2⟩)

end SquashedPicture

end FurtherProofs.Orbifold

end
