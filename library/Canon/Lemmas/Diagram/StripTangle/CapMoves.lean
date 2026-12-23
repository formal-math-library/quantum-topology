/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Diagram.StripTangle.TurnMoves
import Canon.Lemmas.Tangle.CapSlide
import Canon.Lemmas.Tangle.MarkMove

/-!
# A crossing passes a maximum as a motion

A strand that crosses one leg of an arc with a maximum moves, without a cusp, to a strand that
crosses the other leg.

## Main definitions

* `Diagram.StripTangle.passArc`: the strand at the beginning and at the end of the motion.

## Main results

* `Diagram.StripTangle.picturesMove_cap`: the move.
-/

open FurtherTheory.CylinderValues (slabPicture)
open FurtherNotions.UndirectedTangle
open Set TangleB
open TangleB.Curve hiding strand
open scoped ContDiff Topology

namespace Diagram.StripTangle

/-- A strand from `(3/2, 0, 0)` to `(3/2, 0, 3)`, parametrised by its height.  It moves sideways by
`2 s - 1` in the first storey, on the side of the sign of `-e`, and back in the last. -/
noncomputable def passArc (e s u : ℝ) : ℝ × ℝ × ℝ :=
  (3 / 2 + (2 * s - 1) * (smoothStep u - smoothStep (u - 2)),
    -e * (smoothStep u * (1 - smoothStep u)), u)

/-- Where the strand crosses the arc with a maximum. -/
theorem mem_of_slideCapArc_eq {s τ u : ℝ} (hx : (slideCapArc 0 s τ).1 = (passArc 0 s u).1)
    (hz : (slideCapArc 0 s τ).2.2 = u) :
    τ ∈ Icc (1 / 3 : ℝ) (8 / 3) ∧ u ∈ Icc (1 / 3 : ℝ) (3 / 2) := by
  have h1 := smoothHump_le_half (τ - 1)
  simp only [slideCapArc, passArc] at hx hz
  have h2 : 1 / 3 ≤ τ := by
    by_contra! h
    rw [smoothHump_of_le (by linarith)] at hz
    rw [smoothStep_of_le (by linarith), smoothStep_of_le (by linarith),
      smoothStep_of_le (by linarith), smoothStep_of_le (by linarith),
      smoothStep_of_le (by linarith)] at hx
    linarith
  have h3 : τ ≤ 8 / 3 := by
    by_contra! h
    rw [smoothHump_of_ge (by linarith)] at hz
    rw [smoothStep_of_ge (by linarith), smoothStep_of_ge (by linarith),
      smoothStep_of_ge (by linarith), smoothStep_of_le (t := u) (by linarith),
      smoothStep_of_le (by linarith)] at hx
    linarith
  have h4 : -(2 / 3) ≤ smoothHump (τ - 1) := by
    rcases le_total (τ - 1) (1 / 3) with h | h
    · rw [smoothHump_of_le h]
      linarith
    rcases le_total (2 / 3) (τ - 1) with h' | h'
    · rw [smoothHump_of_ge h']
      linarith
    · linarith [smoothHump_nonneg (t := τ - 1) (by linarith) (by linarith)]
  exact ⟨⟨h2, h3⟩, by linarith, by linarith⟩

/-- At the beginning and at the end, the arc and the strand cross in their own layers. -/
theorem slide_layers {e s τ u : ℝ} (he : e * e = 1) (hs : s = 0 ∨ s = 1)
    (hx : (slideCapArc 0 s τ).1 = (passArc 0 s u).1) (hz : (slideCapArc 0 s τ).2.2 = u) :
    0 < e * ((slideCapArc e s τ).2.1 - (passArc e s u).2.1) := by
  obtain ⟨h1, h2⟩ := mem_of_slideCapArc_eq hx hz
  have hs1 : s ∈ Icc (0 : ℝ) 1 := by rcases hs with rfl | rfl <;> simp
  have hss : s * (1 - s) = 0 := by rcases hs with rfl | rfl <;> simp
  have n1 := mul_nonneg (sub_nonneg.2 hs1.2) (smoothStep_mul_one_sub_nonneg τ)
  have n2 := mul_nonneg hs1.1 (smoothStep_mul_one_sub_nonneg (τ - 2))
  have n3 := smoothStep_mul_one_sub_nonneg u
  have key : e * ((slideCapArc e s τ).2.1 - (passArc e s u).2.1) =
      (1 - s) * (smoothStep τ * (1 - smoothStep τ)) +
        s * (smoothStep (τ - 2) * (1 - smoothStep (τ - 2))) +
          smoothStep u * (1 - smoothStep u) := by
    simp only [slideCapArc, passArc, hss]
    linear_combination ((1 - s) * (smoothStep τ * (1 - smoothStep τ)) +
      s * (smoothStep (τ - 2) * (1 - smoothStep (τ - 2))) +
        smoothStep u * (1 - smoothStep u)) * he
  refine lt_of_le_of_ne (by linarith) fun h0 => ?_
  refine slideCapArc_ne_slideThruArc (τ := τ) (u := u) he hs1
    ⟨by linarith [h1.1], by linarith [h1.2]⟩ ⟨by linarith [h2.1], by linarith [h2.2]⟩
    (Prod.ext ?_ (Prod.ext ?_ hz))
  · refine hx.trans ?_
    simp only [passArc, slideThruArc, smoothStep_of_le (t := u - 2) (by linarith [h2.2]), sub_zero]
  · have e0 : e ≠ 0 := fun h => by simp [h] at he
    have := (mul_eq_zero.1 h0.symm).resolve_left e0
    rw [sub_eq_zero.1 this]
    simp only [passArc, slideThruArc, hss, zero_mul, add_zero]

/-- The strand is smooth. -/
theorem passArc_contDiff (e s : ℝ) : ContDiff ℝ ∞ (passArc e s) := by
  have h := smoothStep_contDiff
  have h' : ContDiff ℝ ∞ fun u : ℝ => smoothStep (u - 2) := h.comp (by fun_prop)
  unfold passArc
  fun_prop

/-- The strand does not change the word of the arc with a maximum and the strand of the slide. -/
theorem isMorseWord_passArc {p : Bool} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s = 0 ∨ s = 1)
    {S : TangleB 2 0} (hw : S.width = 3) (hh : S.height = 3)
    (h0 : ∀ t, S.arc 0 t = slideCapArc (crossSign p) s (3 * t))
    (h1 : ∀ t, S.arc 1 t = passArc (crossSign p) s (3 * t))
    {W : List (Autonomous.WordCat.Slab RibbonCat.sig)} (hW : (capSlide p s hs).IsMorseWord W) :
    S.IsMorseWord W := by
  have h3 : (0 : ℝ) < 3 := by norm_num
  have e0 : S.arc 0 = fun t => slideCapArc (crossSign p) s (3 * t + 0) := by
    simpa using funext h0
  have e1 : S.arc 1 = fun t => passArc (crossSign p) s (3 * t + 0) := by
    simpa using funext h1
  have eS : S.orientedCarrier = curveRays (slideCapArc (crossSign p) s) (Icc 0 3) ∪
      curveRays (passArc (crossSign p) s) (Icc 0 3) := by
    rw [orientedCarrier_of_two_arcs, e0, e1, curveRays_comp_affine _ h3, curveRays_comp_affine _ h3,
      image_affine_Icc' h3]
    norm_num
  have hss : s * (1 - s) = 0 := by rcases hs' with rfl | rfl <;> simp
  have e2 : curveRays (passArc (crossSign p) s) (Icc 0 2) =
      curveRays (slideThruArc (crossSign p) s) (Icc 0 2) := by
    have e (u : ℝ) (hu : u ≤ 7 / 3) :
        passArc (crossSign p) s u = slideThruArc (crossSign p) s u := by
      simp only [passArc, slideThruArc, smoothStep_of_le (t := u - 2) (by linarith), sub_zero, hss,
        zero_mul, add_zero]
    exact curveRays_congr (fun u hu => e u (by linarith [hu.2])) fun u hu =>
      Filter.EventuallyEq.deriv_eq (by
        filter_upwards [Iio_mem_nhds (show u < 7 / 3 by linarith [hu.2])] with v hv
        exact e v hv.le)
  have k1 := IsWordIn.of_orientedCarrier (S := S) (d := 0) hW le_rfl le_rfl fun q v _ hq => by
    have hq : q.2.2 ≤ 2 := hq
    rw [show q + ((0 : ℝ), (0 : ℝ), (0 : ℝ)) = q from add_zero q, orientedCarrier_capSlide, eS,
      ← e2]
    refine or_congr_right ⟨?_, ?_⟩
    · rintro ⟨u, hu, h⟩
      exact ⟨u, ⟨hu.1, by linarith [hu.2]⟩, h⟩
    · rintro ⟨u, hu, k, hk, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨u, ⟨hu.1, hq⟩, k, hk, rfl⟩
  have key (j) (hj : j ∈ S.jets) (h2 : 2 ≤ j.1.2.2) : ∃ t,
      j = (passArc (crossSign p) s (3 * t), deriv (S.arc 1) t) := by
    obtain ⟨i, t, -, rfl⟩ | ⟨i, -⟩ := hj
    · revert h2
      revert i
      refine Fin.forall_fin_two.2 ⟨fun h2 => ?_, fun _ => ⟨t, Prod.ext (h1 t) rfl⟩⟩
      rw [h0] at h2
      have : 2 ≤ 1 + smoothHump (3 * t - 1) := h2
      linarith [smoothHump_le_half (3 * t - 1)]
    · exact i.elim0
  have k2 : S.IsWordIn 0 S.width 2 3 [] [] := isWordIn_nil fun z hz =>
    ⟨S.exists_isLevelWord_of_alone fun j hj hjz => by
      obtain ⟨t, rfl⟩ := key j hj (hz.1.trans_eq hjz.symm)
      refine ⟨?_, fun j' hj' hp => ?_⟩
      · have h : HasDerivAt (fun t => (S.arc 1 t).2.2) (deriv (S.arc 1) t).2.2 t :=
          ((S.arc_contDiff 1).differentiable (by simp) t).hasDerivAt.snd.snd
        have h' : HasDerivAt (fun t => (S.arc 1 t).2.2) (3 * 1) t := by
          simp only [h1]
          exact (hasDerivAt_id t).const_mul 3
        simp [h.unique h']
      · have hh := congrArg Prod.snd hp
        obtain ⟨t', rfl⟩ := key j' hj' (by
          refine (hz.1.trans_eq hjz.symm).trans_eq ?_
          exact hh.symm)
        exact congrArg (passArc _ s) hh, by simp⟩
  rw [add_zero, add_zero] at k1
  rw [← List.append_nil W, IsMorseWord, hh]
  exact IsWordIn.append zero_le_two (by norm_num) (hw ▸ k1) k2

/-- **A crossing passes a maximum**, from one leg to the other. -/
theorem picturesMove_cap (p : Bool) :
    PicturesMove 3 1 [(0, .inl p, 1), (1, .inr false, 0)]
      [(1, .inl (!p), 0), (0, .inr false, 1)] := by
  have he : crossSign p * crossSign p = 1 := crossSign_mul_self p
  have hs (b : Bool) : (if b then 1 else 0 : ℝ) ∈ Icc (0 : ℝ) 1 := by cases b <;> simp
  have hs' (b : Bool) : (if b then 1 else 0 : ℝ) = 0 ∨ (if b then 1 else 0 : ℝ) = 1 := by
    cases b <;> simp
  let q : ℝ → Fin 2 → ℝ → ℝ × ℝ := fun s =>
    ![fun t => ((slideCapArc 0 s (3 * t)).1, (slideCapArc 0 s (3 * t)).2.2),
      fun t => ((passArc 0 s (3 * t)).1, 3 * t)]
  let y : Bool → Fin 2 → ℝ → ℝ := fun b =>
    ![fun t => (slideCapArc (crossSign p) (if b then 1 else 0) (3 * t)).2.1,
      fun t => (passArc (crossSign p) (if b then 1 else 0) (3 * t)).2.1]
  have hC := slideCapArc_contDiff 0
  have hσ {t : ℝ} (ht : t ≤ 1 / 9) : smoothStep (3 * t) = 0 ∧ smoothStep (3 * t - 1) = 0 ∧
      smoothStep (3 * t - 2) = 0 :=
    ⟨smoothStep_of_le (by linarith), smoothStep_of_le (by linarith), smoothStep_of_le (by linarith)⟩
  have hσ' {t : ℝ} (ht : 1 - 1 / 9 ≤ t) : smoothStep (3 * t) = 1 ∧ smoothStep (3 * t - 1) = 1 ∧
      smoothStep (3 * t - 2) = 1 :=
    ⟨smoothStep_of_ge (by linarith), smoothStep_of_ge (by linarith), smoothStep_of_ge (by linarith)⟩
  have hp : ∀ i, ContDiff ℝ ∞ fun r : ℝ × ℝ => q r.1 i r.2 := by
    refine Fin.forall_fin_two.2 ⟨hC.fst.prodMk hC.snd.snd, ?_⟩
    have h1 : ContDiff ℝ ∞ fun r : ℝ × ℝ => smoothStep (3 * r.2) :=
      smoothStep_contDiff.comp (by fun_prop)
    have h2 : ContDiff ℝ ∞ fun r : ℝ × ℝ => smoothStep (3 * r.2 - 2) :=
      smoothStep_contDiff.comp (by fun_prop)
    show ContDiff ℝ ∞ fun r : ℝ × ℝ =>
      (3 / 2 + (2 * r.1 - 1) * (smoothStep (3 * r.2) - smoothStep (3 * r.2 - 2)), 3 * r.2)
    fun_prop
  have hd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, deriv (q s i) t ≠ 0 := by
    intro s hs
    have hq (i) (t) : HasDerivAt (q s i) (deriv (q s i) t) t :=
      (((hp i).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) t).hasDerivAt
    refine Fin.forall_fin_two.2 ⟨fun t _ h => ?_, fun t _ h => ?_⟩
    · have h1 := hq 0 t
      rw [h] at h1
      have a1 : HasDerivAt (fun t => (slideCapArc 0 s (3 * t)).1) 0 t := h1.fst
      have a2 : HasDerivAt (fun t => (slideCapArc 0 s (3 * t)).2.1) 0 t := by
        simpa [slideCapArc] using hasDerivAt_const t (0 : ℝ)
      have a3 : HasDerivAt (fun t => (slideCapArc 0 s (3 * t)).2.2) 0 t := h1.snd
      exact slideCapArc_deriv_ne_zero 0 hs t (a1.prodMk (a2.prodMk a3)).deriv
    · have h1 := hq 1 t
      rw [h] at h1
      have h2 : HasDerivAt (fun t : ℝ => 3 * t) 0 t := h1.snd
      have := h2.unique ((hasDerivAt_id t).const_mul 3)
      norm_num at this
  have hinj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, InjOn (q s i) (Icc 0 1) := by
    refine fun s hs => Fin.forall_fin_two.2 ⟨fun t _ t' _ h => ?_, fun t _ t' _ h => ?_⟩
    · have h1 : (slideCapArc 0 s (3 * t)).1 = (slideCapArc 0 s (3 * t')).1 := (Prod.ext_iff.1 h).1
      have h2 : (slideCapArc 0 s (3 * t)).2.2 = (slideCapArc 0 s (3 * t')).2.2 :=
        (Prod.ext_iff.1 h).2
      have := slideCapArc_injective 0 hs (Prod.ext h1 (Prod.ext (by simp [slideCapArc]) h2))
      linarith
    · have : 3 * t = 3 * t' := congrArg Prod.snd h
      linarith
  have hbox : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, q s i t ∈ Ioo 0 3 ×ˢ Ioo 0 3 := by
    refine fun s hs => Fin.forall_fin_two.2 ⟨fun t ht => ?_, fun t ht => ?_⟩
    · have := slideCapArc_mem_openBox (e := 1) (τ := 3 * t) (one_mul 1) hs
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
      exact ⟨⟨this.1, this.2.1⟩, this.2.2.2.2.1, this.2.2.2.2.2.trans (by norm_num)⟩
    · have h1 := sub_nonneg.2 (smoothStep_monotone (show 3 * t - 2 ≤ 3 * t by linarith))
      have h2 : smoothStep (3 * t) - smoothStep (3 * t - 2) ≤ 1 := by
        linarith [smoothStep_le_one (3 * t), smoothStep_nonneg (3 * t - 2)]
      have h3 := mul_nonneg hs.1 h1
      have h4 := mul_nonneg (sub_nonneg.2 hs.2) h1
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · show 0 < 3 / 2 + (2 * s - 1) * (smoothStep (3 * t) - smoothStep (3 * t - 2))
        linarith
      · show 3 / 2 + (2 * s - 1) * (smoothStep (3 * t) - smoothStep (3 * t - 2)) < 3
        linarith
      · show 0 < 3 * t
        linarith [ht.1]
      · show 3 * t < 3
        linarith [ht.2]
  have hy : ∀ b i, ContDiff ℝ ∞ (y b i) := fun b => Fin.forall_fin_two.2
    ⟨(slideCapArc_contDiff_right _ _).snd.fst,
      ((passArc_contDiff _ _).comp (contDiff_const.mul contDiff_id)).snd.fst⟩
  have hye (b i t) : ∃ u, |y b i t| = smoothStep u * (1 - smoothStep u) ∧
      (t ≤ 1 / 9 → u ≤ 1 / 3) ∧ (1 - 1 / 9 ≤ t → 2 / 3 ≤ u) := by
    have e1 : |crossSign p| = 1 := by cases p <;> simp [crossSign]
    have e2 (u : ℝ) : |smoothStep u * (1 - smoothStep u)| = smoothStep u * (1 - smoothStep u) :=
      abs_of_nonneg (smoothStep_mul_one_sub_nonneg u)
    revert i
    refine Fin.forall_fin_two.2 ⟨?_, 3 * t, ?_, fun h => by linarith, fun h => by linarith⟩
    · cases b
      · refine ⟨3 * t, ?_, fun h => by linarith, fun h => by linarith⟩
        simp only [y, slideCapArc]
        simp [abs_mul, e1, e2]
      · refine ⟨3 * t - 2, ?_, fun h => by linarith, fun h => by linarith⟩
        simp only [y, slideCapArc]
        simp [abs_mul, e1, e2]
    · simp only [y, passArc]
      simp [abs_mul, e1, e2]
  have hy1 : ∀ b i t, |y b i t| < 1 := fun b i t => by
    obtain ⟨u, hu, -⟩ := hye b i t
    nlinarith [sq_nonneg (smoothStep u - 1 / 2)]
  have hy0 : ∀ b i, ∀ t ∈ Icc (0 : ℝ) 1, t ∉ Ioo (1 / 9) (1 - 1 / 9) → y b i t = 0 := by
    intro b i t _ h
    obtain ⟨u, hu, h1, h2⟩ := hye b i t
    rw [← abs_eq_zero, hu]
    rcases le_or_gt t (1 / 9) with h3 | h3
    · rw [smoothStep_of_le (h1 h3), zero_mul]
    · rw [smoothStep_of_ge (h2 (not_lt.1 fun h4 => h ⟨h3, h4⟩)), sub_self, mul_zero]
  have hcross : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i j, i ≠ j → ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      q s i t = q s j t' → (![crossSign p / 2, -(crossSign p / 2)] : Fin 2 → ℝ) i ≠
        (![crossSign p / 2, -(crossSign p / 2)] : Fin 2 → ℝ) j ∧ t ∈ Icc (1 / 9) (1 - 1 / 9) := by
    have hne : crossSign p / 2 ≠ -(crossSign p / 2) := fun h => by
      have : crossSign p = 0 := by linarith
      simp [this] at he
    refine fun s _ => Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨fun h => absurd rfl h,
      fun _ t _ t' _ h => ⟨hne, ?_⟩⟩, Fin.forall_fin_two.2 ⟨fun _ t _ t' _ h => ⟨hne.symm, ?_⟩,
        fun h => absurd rfl h⟩⟩
    · have := (mem_of_slideCapArc_eq (Prod.ext_iff.1 h).1 (Prod.ext_iff.1 h).2).1
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
    · have := (mem_of_slideCapArc_eq (Prod.ext_iff.1 h).1.symm (Prod.ext_iff.1 h).2.symm).2
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
  obtain ⟨S, hS, hm⟩ := exists_movesIn_of_levels (k := 2) (w := 3) (h := 3) (δ := 1 / 9)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp hd hinj hbox
    (x := fun b => ![if b then 5 / 2 else 1 / 2, 3 / 2]) (z := fun b => ![0, if b then 3 else 0])
    (fun b => Fin.forall_fin_two.2 ⟨Or.inl rfl, by cases b <;> simp⟩)
    (fun s _ => Fin.forall_fin_two.2 ⟨fun t ht => by simp [q, slideCapArc, hσ ht.2],
      fun t ht => by simp [q, passArc, hσ ht.2]⟩)
    (fun s _ => Fin.forall_fin_two.2 ⟨fun t ht => by
      norm_num [q, slideCapArc, hσ' ht.1], fun t ht => by simp [q, passArc, hσ' ht.1]⟩)
    (fun s _ => Fin.forall_fin_two.2 ⟨by simp [q, slideCapArc_zero], by simp [q]⟩)
    (fun s _ => Fin.forall_fin_two.2 ⟨by simp [q, slideCapArc_three], by simp [q]⟩) hy hy1 hy0
    (e := ![crossSign p / 2, -(crossSign p / 2)])
    (Fin.forall_fin_two.2 (by cases p <;> norm_num [crossSign])) hcross
    (fun b => Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨fun h => absurd rfl h, fun _ _ _ _ _ h =>
      (slide_layers he (hs' b) (Prod.ext_iff.1 h).1 (Prod.ext_iff.1 h).2).trans_eq (by simp [y])⟩,
      Fin.forall_fin_two.2 ⟨fun _ _ _ _ _ h => (slide_layers he (hs' b) (Prod.ext_iff.1 h).1.symm
        (Prod.ext_iff.1 h).2.symm).trans_eq (by simp [y]; ring), fun h => absurd rfl h⟩⟩)
  have hA := isTensor_tensor (TangleB.strands [false]) (cap true) rfl
  have hB := isTensor_tensor (crossing p true true) (TangleB.strands [true]) rfl
  have hA' := isTensor_tensor (cap true) (TangleB.strands [false]) rfl
  have hB' := isTensor_tensor (TangleB.strands [false]) (crossing (!p) true false) rfl
  have sA := (shows_strands [false]).isTensor_right hA (shows_cap true)
  have sB := (shows_crossing p true true).isTensor_left hB (shows_strands [true])
  have sA' := (shows_cap true).isTensor_left hA' (shows_strands [false])
  have sB' := (shows_strands [false]).isTensor_right hB' (shows_crossing (!p) true false)
  obtain ⟨hl, W, hW, h1⟩ := sA.isProduct (isProduct_capSlide_zero p hA hB) sB
  obtain ⟨-, W', hW', h1'⟩ := sA'.isProduct (isProduct_capSlide_one p hA' hB') sB'
  have key (b : Bool) {W} (hW : (capSlide p (if b then 1 else 0) (hs b)).IsMorseWord W) :
      (S b).IsMorseWord W :=
    isMorseWord_passArc (hs b) (hs' b) (hS b).1 (hS b).2.1 (fun t => (hS b).2.2.2 0 t)
      (fun t => (hS b).2.2.2 1 t) hW
  have e := hW.isPath
  have e' := (key false hW).isPath
  have hb : (S false).botWord = (capSlide p 0 (hs false)).botWord := by
    match W, h1, e, e' with
    | _ :: _, _, e, e' => exact e'.1.trans e.1.symm
  have h0 : Shows 3 1 [(0, .inl p, 1), (1, .inr false, 0)] (S false) :=
    ⟨⟨(congrArg _ hb).trans hl.1, (length_eq_of_map_eq e' e (congrArg _ hb) rfl).trans hl.2⟩, W,
      key false hW, h1⟩
  have := PicturesMove.of_movesIn (hS false).2.2.1 ((hS true).1.trans (hS false).1.symm)
    ((hS true).2.1.trans (hS false).2.1.symm) (by rwa [(hS false).1, (hS false).2.1]) h0
    (key true hW')
  rwa [h1'] at this

end Diagram.StripTangle
