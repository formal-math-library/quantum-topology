/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Coordinates.Space
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Coordinates.Straight
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Book

/-!
# The path from the straight page

At given centres, a one-parameter family of maps of the straight page leads from the gauged
straight model, read in the book, to an upright copy of the straight coordinates.  Near each centre
it is an upright similarity.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.Coordinates.turning`: the centres, periodic in the time.
* `DefectTQFT.SurgeryHQFT.OpenBook.Coordinates.pathAt`: the path from the straight page.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.Coordinates.contDiffAt_pathAt`: the path is smooth.
* `DefectTQFT.SurgeryHQFT.OpenBook.Coordinates.turn_bookPos_bookPoint`: the start of the path
  is the book.
-/

open Set Filter Function Topology Manifold
open Complex (I)
open scoped ContDiff Real

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Coordinates

open Model (IsCentres centres straighten push mid)

variable {n : ℕ}

/-! ### The centres, periodic in the time -/

/-- The centres at the depths `σ` of the fractional part of the time. -/
def turning (W : List (Fin (n - 1) × Bool)) (σ : ℝ → ℝ) (t : ℝ) : Fin n → ℂ :=
  centres W (σ (Int.fract t))

theorem turning_add_int (W : List (Fin (n - 1) × Bool)) (σ : ℝ → ℝ) (t : ℝ) (j : ℤ) :
    turning W σ (t + j) = turning W σ t := by
  simp only [turning, Int.fract_add_intCast]

/-- The centres at the top and at the bottom are the slots. -/
theorem centres_ends (W : List (Fin (n - 1) × Bool)) :
    (centres W 0 = fun k : Fin n => (k.val : ℂ)) ∧
      centres W W.length = (fun k : Fin n => (k.val : ℂ)) ∘ Braid.strandPerm W :=
  ⟨funext fun k => Braid.strand_zero W k, funext fun k => Braid.strand_length W k⟩

variable {W : List (Fin (n - 1) × Bool)} {σ : ℝ → ℝ}

theorem isCentres_turning (t : ℝ) : IsCentres (turning W σ t) :=
  Model.isCentres_strand W _

theorem turning_perm (h₀ : σ 0 = 0) (h₁ : σ 1 = W.length) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ e : Equiv.Perm (Fin n), centres W (σ t) = turning W σ t ∘ e := by
  rcases ht.2.lt_or_eq with h | rfl
  · exact ⟨1, by rw [turning, Int.fract_eq_self.2 ⟨ht.1, h⟩]; rfl⟩
  · exact ⟨Braid.strandPerm W, by
      rw [turning, Int.fract_one, h₀, h₁, (centres_ends W).1, (centres_ends W).2]⟩

/-- Locally the periodic centres are smooth up to their numbering. -/
theorem exists_turning_lift (hσ : ContDiff ℝ ∞ σ) {ε : ℝ} (hε : 0 < ε)
    (h₀ : ∀ t ≤ ε, σ t = 0) (h₁ : ∀ t, 1 - ε ≤ t → σ t = W.length) (t₀ : ℝ) :
    ∃ C : ℝ → Fin n → ℂ, ContDiff ℝ ∞ C ∧
      ∀ᶠ t in 𝓝 t₀, ∃ e : Equiv.Perm (Fin n), turning W σ t = C t ∘ e := by
  rcases eq_or_ne (Int.fract t₀) 0 with hf | hf
  · refine ⟨fun _ k => (k.val : ℂ), contDiff_const, ?_⟩
    have hlo : (⌊t₀⌋ : ℝ) = t₀ := by
      have := Int.self_sub_floor t₀
      linarith
    set δ := min ε (1 / 2)
    have hδ : 0 < δ := lt_min hε (by norm_num)
    filter_upwards [Ioo_mem_nhds (show t₀ - δ < t₀ by linarith)
      (show t₀ < t₀ + δ by linarith)] with t ht
    have hd : δ ≤ ε := min_le_left _ _
    have hd' : δ ≤ 1 / 2 := min_le_right _ _
    rcases le_or_gt t₀ t with hge | hlt
    · refine ⟨1, ?_⟩
      have e : Int.fract t = t - t₀ :=
        Int.fract_eq_iff.2 ⟨by linarith, by linarith [ht.2], ⟨⌊t₀⌋, by rw [hlo]; ring⟩⟩
      rw [turning, e, h₀ _ (by linarith [ht.2]), (centres_ends W).1]
      rfl
    · refine ⟨Braid.strandPerm W, ?_⟩
      have e : Int.fract t = t - t₀ + 1 :=
        Int.fract_eq_iff.2 ⟨by linarith [ht.1], by linarith,
          ⟨⌊t₀⌋ - 1, by push_cast; rw [hlo]; ring⟩⟩
      rw [turning, e, h₁ _ (by linarith [ht.1]), (centres_ends W).2]
  · refine ⟨fun t => centres W (σ (t - ⌊t₀⌋)), contDiff_pi.2 fun k =>
      (Braid.contDiff_strand W k).comp (hσ.comp (contDiff_id.sub contDiff_const)), ?_⟩
    have hlt : (⌊t₀⌋ : ℝ) < t₀ := lt_of_le_of_ne (Int.floor_le t₀) fun e => hf (by
      rw [← Int.self_sub_floor]
      linarith)
    filter_upwards [Ioo_mem_nhds hlt (Int.lt_floor_add_one t₀)] with t ht
    refine ⟨1, ?_⟩
    have e : Int.fract t = t - ⌊t₀⌋ :=
      Int.fract_eq_iff.2 ⟨by linarith [ht.1], by linarith [ht.2], ⟨⌊t₀⌋, by ring⟩⟩
    rw [turning, e]
    rfl

/-! ### The path from the straight page -/

/-- Points of the straight page where the path is defined: inside the hexagon, and either off the
slits and farther than `η` from the centres or nearer than `η` to one. -/
def Admissible (η : ℝ) (c : Fin n → ℂ) (z : ℂ) : Prop :=
  z ∈ openHexagon n ∧ ((OffSlits c z ∧ ∀ k, η < ‖z - c k‖) ∨ ∃ k, ‖z - c k‖ < η)

theorem isOpen_admissible (η : ℝ) :
    IsOpen {x : (Fin n → ℂ) × ℂ | Admissible η x.1 x.2} := by
  refine ((isOpen_openHexagon n).preimage continuous_snd).inter (IsOpen.union
    (isOpen_offSlits.inter ?_) ?_)
  · show IsOpen {x : (Fin n → ℂ) × ℂ | ∀ k, η < ‖x.2 - x.1 k‖}
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun k => isOpen_lt continuous_const (by fun_prop)
  · show IsOpen {x : (Fin n → ℂ) × ℂ | ∃ k, ‖x.2 - x.1 k‖ < η}
    simp only [ofPred_exists]
    exact isOpen_iUnion fun k => isOpen_lt (by fun_prop) continuous_const

theorem offSlits_comp_perm {c : Fin n → ℂ} (e : Equiv.Perm (Fin n)) {z : ℂ} :
    OffSlits (c ∘ e) z ↔ OffSlits c z :=
  (e.surjective.forall (p := fun k => (Model.frame (c k) z).im = 0 →
    1 / 20 < |(Model.frame (c k) z).re|)).symm

theorem admissible_comp_perm {η : ℝ} {c : Fin n → ℂ} (e : Equiv.Perm (Fin n)) {z : ℂ} :
    Admissible η (c ∘ e) z ↔ Admissible η c z :=
  and_congr Iff.rfl (or_congr (and_congr (offSlits_comp_perm e)
    (e.surjective.forall (p := fun k => η < ‖z - c k‖)).symm)
    (e.surjective.exists (p := fun k => ‖z - c k‖ < η)).symm)

/-- Off the slits of the straight model. -/
theorem offSlits_of_mem_straightDomain {c : Fin n → ℂ} {z : ℂ}
    (hz : z ∈ Cell.straightDomain c) : OffSlits c z ∧ z ∈ openHexagon n := by
  refine ⟨fun k h₀ => ?_, hz.1⟩
  by_contra h
  obtain ⟨h₁, h₂⟩ := abs_le.1 (not_lt.1 h)
  set x := (Model.frame (c k) z).re
  refine hz.2 k ⟨1 / 2 - 10 * x, 1 / 2 + 10 * x, by linarith, by linarith, by ring, ?_⟩
  conv_rhs => rw [← Model.add_slitDir_mul_frame (c k) z,
    ← Complex.re_add_im (Model.frame (c k) z), h₀, Complex.ofReal_zero, zero_mul, add_zero]
  simp only [Model.position, Complex.real_smul]
  push_cast
  ring

/-- **The path from the straight page** at the centres `c`: the upright copy at `1`. -/
def pathAt (η m r : ℝ) (c : Fin n → ℂ) (z : ℂ) : ℂ :=
  open scoped Classical in
  if h : ∃ k, ‖z - c k‖ < η then
    placed n m r (c h.choose) + straightScale n • (z - c h.choose)
  else placed n m r (gauged c r z)

variable {η m : ℝ} {c : Fin n → ℂ} {z : ℂ}

theorem eq_of_near (hc : IsCentres c) (hη : η ≤ 1 / 10) {j k : Fin n} (hj : ‖z - c j‖ < η)
    (hk : ‖z - c k‖ < η) : j = k := by
  by_contra hne
  linarith [other_far hc (hk.le.trans hη) hne]

theorem pathAt_strand (hc : IsCentres c) (hη : η ≤ 1 / 10) (r : ℝ) {k : Fin n}
    (hk : ‖z - c k‖ < η) :
    pathAt η m r c z = placed n m r (c k) + straightScale n • (z - c k) := by
  rw [pathAt, dif_pos ⟨k, hk⟩,
    eq_of_near hc hη (Exists.choose_spec (p := fun k => ‖z - c k‖ < η) ⟨k, hk⟩) hk]

theorem pathAt_centre (hc : IsCentres c) (hη₀ : 0 < η) (hη : η ≤ 1 / 10) (r : ℝ) (k : Fin n) :
    pathAt η m r c (c k) = placed n m r (c k) := by
  rw [pathAt_strand hc hη r (k := k) (by simpa using hη₀), sub_self, smul_zero, add_zero]

theorem pathAt_of_far (r : ℝ) (hz : ∀ k, η < ‖z - c k‖) :
    pathAt η m r c z = placed n m r (gauged c r z) := by
  rw [pathAt, dif_neg]
  exact fun ⟨k, hk⟩ => (hz k).not_gt hk

theorem pathAt_comp_perm (hc : IsCentres c) (hη : η ≤ 1 / 10) (r : ℝ)
    (e : Equiv.Perm (Fin n)) : pathAt η m r (c ∘ e) z = pathAt η m r c z := by
  by_cases h : ∃ k, ‖z - c k‖ < η
  · obtain ⟨k, hk⟩ := h
    have hk' : ‖z - (c ∘ e) (e.symm k)‖ < η := by simpa using hk
    have hc' : IsCentres (c ∘ e) :=
      ⟨fun k => hc.re_mem _, fun k => hc.abs_im_le _, fun j k hjk =>
        hc.apart _ _ (e.injective.ne hjk)⟩
    rw [pathAt_strand hc' hη r hk', pathAt_strand hc hη r hk]
    simp
  · have h' : ¬∃ k, ‖z - (c ∘ e) k‖ < η := fun ⟨k, hk⟩ => h ⟨e k, hk⟩
    rw [pathAt, pathAt, dif_neg h', dif_neg h, gauged_comp_perm]

theorem pathAt_one (hz : z ∈ openHexagon n) : pathAt η m 1 c z = straightPos n z := by
  unfold pathAt
  split_ifs with h
  · rw [placed_one, ← straightPos_sub]
    ring
  · rw [gauged_one c hz, placed_one]

theorem contDiffAt_pathAt (hc : IsCentres c) (hη : η ≤ 1 / 10) (r : ℝ)
    (hz : Admissible η c z) {C : ℝ → Fin n → ℂ} (hC : ContDiff ℝ ∞ C) {t : ℝ} (hCt : C t = c)
    (hev : ∀ᶠ t' in 𝓝 t, IsCentres (C t')) :
    ContDiffAt ℝ ∞ (fun x : ℝ × ℝ × ℂ => pathAt η m x.1 (C x.2.1) x.2.2) (r, t, z) := by
  have hCx : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℂ => C x.2.1 :=
    hC.comp (contDiff_fst.comp contDiff_snd)
  have hd : ∀ k, Continuous fun x : ℝ × ℝ × ℂ => ‖x.2.2 - C x.2.1 k‖ := fun k =>
    ((contDiff_snd.comp contDiff_snd).sub ((contDiff_apply ℝ ℂ k).comp hCx)).continuous.norm
  obtain ⟨hzh, ⟨hoff, hfar⟩ | ⟨k, hk⟩⟩ := hz
  · have hG : ContDiffAt ℝ ∞
        (fun x : ℝ × ℝ × ℂ => gauged (C x.2.1) x.1 x.2.2) (r, t, z) :=
      ContDiffAt.comp (g := fun x : ℝ × (Fin n → ℂ) × ℂ => gauged x.2.1 x.1 x.2.2)
        (f := fun x : ℝ × ℝ × ℂ => (x.1, C x.2.1, x.2.2)) (r, t, z)
        (by rw [hCt]; exact contDiffAt_gauged hc hoff hzh)
        (contDiffAt_fst.prodMk (hCx.contDiffAt.prodMk contDiffAt_snd.snd))
    refine (((contDiff_placed n m).contDiffAt).comp
      (f := fun x : ℝ × ℝ × ℂ => (x.1, gauged (C x.2.1) x.1 x.2.2)) (r, t, z)
      (contDiffAt_fst.prodMk hG)).congr_of_eventuallyEq ?_
    filter_upwards [eventually_all.2 fun k => (hd k).continuousAt.eventually_const_lt
      (show η < ‖z - C t k‖ by rw [hCt]; exact hfar k)] with x hx
    exact pathAt_of_far x.1 hx
  · have hck : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℂ => C x.2.1 k := (contDiff_apply ℝ ℂ k).comp hCx
    refine ((((contDiff_placed n m).comp (contDiff_fst.prodMk hck)).add
      (((contDiff_snd.comp contDiff_snd).sub hck).const_smul
        (straightScale n))).contDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [(hd k).continuousAt.eventually_lt continuousAt_const
      (show ‖z - C t k‖ < η by rw [hCt]; exact hk),
      (((continuous_fst (X := ℝ) (Y := ℂ)).comp (continuous_snd (X := ℝ))).continuousAt
        (x := (r, t, z))).eventually hev] with x hx hx'
    exact pathAt_strand hx' hη x.1 hx

theorem bijective_fderiv_pathAt (hc : IsCentres c) (hη : η ≤ 1 / 10) (hm : 0 < m)
    (hm' : m ≤ straightScale n) (r : ℝ) (hz : Admissible η c z) :
    Bijective (fderiv ℝ (pathAt η m r c) z) := by
  obtain ⟨hzh, ⟨hoff, hfar⟩ | ⟨k, hk⟩⟩ := hz
  · have e : pathAt η m r c =ᶠ[𝓝 z] placed n m r ∘ gauged c r := by
      filter_upwards [eventually_all.2 fun k => (continuous_id.sub continuous_const).norm
        |>.continuousAt.eventually_const_lt (hfar k)] with v hv
      exact pathAt_of_far r hv
    have hdp : DifferentiableAt ℝ (placed n m r) (gauged c r z) :=
      ((contDiff_placed n m).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) _
    have hdg : DifferentiableAt ℝ (gauged c r) z :=
      ((contDiffAt_gauged hc hoff hzh).comp (f := fun v : ℂ => (r, c, v)) z
        (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))).differentiableAt
          (show (∞ : WithTop ℕ∞) ≠ 0 by simp)
    rw [e.fderiv_eq, fderiv_comp z hdp hdg]
    exact (bijective_fderiv_placed hm hm' r _).comp (bijective_fderiv_gauged hc r hoff hzh)
  · have e : pathAt η m r c =ᶠ[𝓝 z]
        fun v => placed n m r (c k) + straightScale n • (v - c k) := by
      filter_upwards [(continuous_id.sub continuous_const).norm.continuousAt.eventually_lt
        continuousAt_const hk] with v hv
      exact pathAt_strand hc hη r hv
    have h := (((hasFDerivAt_id (𝕜 := ℝ) z).sub_const (c k)).const_smul
      (straightScale n)).const_add (placed n m r (c k))
    rw [e.fderiv_eq, show fderiv ℝ (fun v =>
      placed n m r (c k) + straightScale n • (v - c k)) z = _ from h.fderiv]
    refine bijective_of_kernel fun v hv => ?_
    simpa [(straightScale_pos n).ne'] using hv

/-- The straight point of a point of the upright copy. -/
def straightInv (n : ℕ) (y : ℂ) : ℂ :=
  mid n + (straightScale n)⁻¹ • (y - mid n)

theorem straightInv_straightPos (z : ℂ) : straightInv n (straightPos n z) = z := by
  rw [straightInv, straightPos_eq, add_sub_cancel_left,
    inv_smul_smul₀ (straightScale_pos n).ne', add_sub_cancel]

theorem straightPos_straightInv (y : ℂ) : straightPos n (straightInv n y) = y := by
  rw [straightPos_eq, straightInv, add_sub_cancel_left,
    smul_inv_smul₀ (straightScale_pos n).ne', add_sub_cancel]

theorem contDiff_straightInv (n : ℕ) : ContDiff ℝ ∞ (straightInv n) :=
  contDiff_const.add ((contDiff_id.sub contDiff_const).const_smul _)

theorem contDiff_straightPos (n : ℕ) : ContDiff ℝ ∞ (straightPos n) :=
  contDiff_const.add (contDiff_const.mul contDiff_id)

/-! ### The book read in the straight coordinates -/

/-- The squeeze at the centres commutes with the straightening. -/
theorem squeezeAt_straighten (hc : IsCentres c) {p : ℂ} (hp : ∀ k, 1 / 20 < ‖p - c k‖) :
    squeezeAt c 1 (straighten n p) = straighten n (squeezeAt c 1 p) := by
  by_cases h : ∃ k, ‖p - c k‖ < 1 / 10
  · obtain ⟨k, hk⟩ := h
    have hle : ‖squeezeAt c 1 p - c k‖ ≤ 1 / 10 := by
      rw [norm_squeezeAt_sub hc (right_mem_Icc.2 zero_le_one) hk.le (hp k)]
      exact (mul_le_of_le_one_right (norm_nonneg _)
        (mixScale_le_one (right_mem_Icc.2 zero_le_one) (hp k))).trans hk.le
    rw [Model.straighten_of_near hc hk.le, Model.straighten_of_near hc hle]
  · push Not at h
    rw [squeezeAt_of_far 1 h, squeezeAt_of_far 1 fun k => ?_]
    rcases Model.norm_straighten_sub hc k p with e | e
    · rw [e]
      exact h k
    · exact e.1.le

/-- **A book point turned back to its depth is the outward image of the straight gauges.** -/
theorem turn_bookPos_bookPoint (W : List (Fin (n - 1) × Bool)) (s : ℝ) {z : ℂ}
    (hz : OffSlits (centres W s) z) (hzh : z ∈ openHexagon n) :
    (bookPos n (turnInv W s (Cell.bookPoint (centres W s) z))).re < n ∧
      turn W s (bookPos n (turnInv W s (Cell.bookPoint (centres W s) z))) =
        gauged (centres W s) 0 z := by
  have hc := Model.isCentres_strand W s
  set p := push (centres W s) (fun _ => true) z
  have hp : ∀ k, 1 / 20 < ‖p - centres W s k‖ := fun k => by
    have h := far_of_push hc hz k
    rwa [pushMix_one] at h
  have hq : ∀ k, 1 / 20 ≤ ‖straighten n p - centres W s k‖ := fun k => by
    rcases Model.norm_straighten_sub hc k p with e | e
    · rw [e]
      exact (hp k).le
    · linarith [e.1]
  have hmem : squeezeAt (centres W s) 1 p ∈ openHexagon n := by
    have := gauge_mem_openHexagon hc (right_mem_Icc.2 (zero_le_one (α := ℝ)))
      (right_mem_Icc.2 zero_le_one) (Or.inr rfl) hz hzh
    rwa [pushMix_one] at this
  set Q := straighten n (squeezeAt (centres W s) 1 p)
  have hQ : ‖Q + 9‖ < n + 9 := Model.norm_straighten_add_nine_lt n hmem
  have hQ' : ‖turnInv W s Q + 9‖ < n + 9 := by
    rw [← norm_turn_add_nine_lt_iff (w := W) s, turn_turnInv]
    exact hQ
  have e : bookPos n (turnInv W s (Cell.bookPoint (centres W s) z)) =
      stretch n (turnInv W s Q) := by
    rw [bookPos, Cell.bookPoint, squeeze_turnInv W s hq, squeezeAt_straighten hc hp]
  rw [e]
  refine ⟨re_stretch_lt hQ', ?_⟩
  rw [← stretch_turn hQ', turn_turnInv, gauged_zero]
  rfl

/-- A short step down from a point of the page is a step up in space. -/
theorem spot_sub_mul_I (z : ℂ) (u t : ℝ) :
    spot n (z - u * I) t = spot n z t + (0, 0, u) := by
  simp only [spot_eq, Complex.sub_re, Complex.sub_im, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero,
    Prod.mk_add_mk, add_zero, neg_sub, Prod.mk.injEq, true_and]
  ring

end DefectTQFT.SurgeryHQFT.OpenBook.Coordinates

end
