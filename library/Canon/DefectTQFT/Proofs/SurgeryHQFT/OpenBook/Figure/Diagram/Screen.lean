/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Closure.Straighten
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Coordinates.Picture
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.BookChart
import Canon.Lemmas.Analysis.PeriodicReparam

/-!
# The screen of the straight picture

The screen looks at straight space against the imaginary axis, a little from the side: across runs
the real part with a twentieth of the imaginary part, up runs the time backwards.  The slant of
the upright copy is done by an isotopy of the pages that is a translation next to the strands, and
a round closure then reads the screen as the box of a diagram.

## Main definitions

* `Coordinates.slant`: the slanted page.
* `Coordinates.screen`: the point of the box of a point of straight space.

## Main results

* `Coordinates.exists_slantFamily`: the isotopy.
* `Coordinates.exists_boxTime`, `Coordinates.isBox_screen`: the round closure.
* `Coordinates.boxMap_screen`, `Coordinates.screen_mem`: it reads the screen.
-/

open Set Filter Function Manifold
open Complex (I)
open scoped ContDiff Topology Real

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Coordinates

open Model (IsCentres centres mid)
open Cell (straightPoint)

variable {n : ℕ}

/-- The point of the page moved across by a twentieth of its height on the page. -/
def slant (y : ℂ) : ℂ :=
  y + ((y.im / 20 : ℝ) : ℂ)

open scoped Classical in
/-- The slant in a proportion, a translation within `η` of the centres. -/
def slantAt (n : ℕ) (η r : ℝ) (c : Fin n → ℂ) (y : ℂ) : ℂ :=
  y + ((r / 20 * (y.im - ∑ k, if ‖straightInv n y - c k‖ < η then
    y.im - (straightPos n (c k)).im else 0) : ℝ) : ℂ)

theorem slantAt_comp_perm {η r : ℝ} {c : Fin n → ℂ} (e : Equiv.Perm (Fin n)) (y : ℂ) :
    slantAt n η r (c ∘ e) y = slantAt n η r c y := by
  classical
  simp only [slantAt, comp_apply]
  rw [Equiv.sum_comp e fun k => if ‖straightInv n y - c k‖ < η then
    y.im - (straightPos n (c k)).im else 0]

theorem slantAt_of_far {η : ℝ} (r : ℝ) {c : Fin n → ℂ} {y : ℂ}
    (h : ∀ k, η ≤ ‖straightInv n y - c k‖) :
    slantAt n η r c y = y + ((r / 20 * y.im : ℝ) : ℂ) := by
  classical
  rw [slantAt, Finset.sum_eq_zero fun k _ => if_neg (h k).not_gt, sub_zero]

theorem slantAt_of_near {η : ℝ} (hη : η ≤ 1 / 10) (r : ℝ) {c : Fin n → ℂ} (hc : IsCentres c)
    {k : Fin n} {y : ℂ} (h : ‖straightInv n y - c k‖ < η) :
    slantAt n η r c y = y + ((r / 20 * (straightPos n (c k)).im : ℝ) : ℂ) := by
  classical
  rw [slantAt, Finset.sum_eq_single k (fun j _ hj => if_neg fun hj' => ?_)
    fun hk => absurd (Finset.mem_univ k) hk, if_pos h, sub_sub_cancel]
  linarith [hc.apart j k hj, norm_sub_le_norm_sub_add_norm_sub (c j) (straightInv n y) (c k),
    norm_sub_rev (c j) (straightInv n y)]

/-- The upright copy is within a quarter of the middle of the page. -/
theorem norm_straightPos_sub_mid_le {z : ℂ} (hz : z ∈ openHexagon n) :
    ‖straightPos n z - mid n‖ ≤ 1 / 4 := by
  rw [straightPos_eq, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg (straightScale_pos n).le]
  have hp := Model.one_lt_peak n
  calc straightScale n * ‖z - mid n‖ ≤ straightScale n * (2 * Model.peak n) :=
        mul_le_mul_of_nonneg_left (norm_sub_mid_le hz) (straightScale_pos n).le
    _ = 1 / 4 := by unfold straightScale; field_simp; norm_num

/-- A slanted point of the upright copy stays near the middle. -/
theorem abs_slanted_le {z : ℂ} (hz : z ∈ openHexagon n) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    |(straightPos n z).re + r / 20 * (straightPos n z).im - mid n| ≤ 21 / 80 ∧
      |(straightPos n z).im| ≤ 1 / 4 := by
  have h := norm_straightPos_sub_mid_le hz
  obtain ⟨a₀, a₁⟩ := abs_le.1 ((Complex.abs_re_le_norm _).trans h)
  have hb := (Complex.abs_im_le_norm _).trans h
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
    at a₀ a₁ hb
  obtain ⟨b₀, b₁⟩ := abs_le.1 hb
  refine ⟨abs_le.2 ⟨?_, ?_⟩, hb⟩ <;> nlinarith [hr.1, hr.2]

variable {W : List (Fin (n - 1) × Bool)} {σ : ℝ → ℝ} {K : Set (ℝ × ℂ)}

/-- **The slant is an isotopy of space**, short vertical segments at the strands staying vertical. -/
theorem exists_slantFamily (hσ : ContDiff ℝ ∞ σ) {ε : ℝ} (hε : 0 < ε)
    (h₀ : ∀ t ≤ ε, σ t = 0) (h₁ : ∀ t, 1 - ε ≤ t → σ t = W.length)
    (hK : IsCompact K) (hKI : ∀ y ∈ K, y.1 ∈ Icc (0 : ℝ) 1)
    (hKd : ∀ y ∈ K, y.2 ∈ Cell.straightDomain (centres W (σ y.1))) :
    ∃ Ψ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, IsSupportedFamily univ Ψ ∧
      (∃ δ > 0, ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) δ,
        Ψ 1 (spot n (straightPos n (centres W (σ t) k)) t + (0, 0, u)) =
          spot n (slant (straightPos n (centres W (σ t) k))) t + (0, 0, u)) ∧
      ∀ y ∈ K, ∀ᶠ x in 𝓝 y,
        Ψ 1 (spot n (straightPos n x.2) x.1) = spot n (slant (straightPos n x.2)) x.1 := by
  classical
  have hend : σ 0 = 0 ∧ σ 1 = W.length := ⟨h₀ 0 hε.le, h₁ 1 (by linarith)⟩
  obtain ⟨η, m, hη₀, hη, -, -, hroom⟩ := exists_hasRoom hσ.continuous hK hKd
  set S := pictureSet W σ K
  set Ω : Set (ℝ × ℂ) :=
    {y | (∀ k, ‖straightInv n y.2 - turning W σ y.1 k‖ ≠ η / 2) ∧ y.2.re < n}
  set P : ℝ → ℝ → ℂ → ℂ := fun r t y => slantAt n (η / 2) r (turning W σ t) y with hP
  set K' : Set (ℝ × ℂ) := {y | (y.1, straightInv n y.2) ∈ S}
  have hhex : ∀ y ∈ K', straightInv n y.2 ∈ openHexagon n := fun y hy =>
    (admissible_of_mem_pictureSet hend.1 hend.2 hη₀ hKI hroom hy).1
  have hval : ∀ r, ∀ y ∈ K', P r y.1 y.2 = y.2 + ((r / 20 * y.2.im : ℝ) : ℂ) ∧
      ∀ k, ‖straightInv n y.2 - turning W σ y.1 k‖ ≠ η / 2 := by
    intro r y hy
    have hc := isCentres_turning (W := W) (σ := σ) y.1
    rcases cases_of_mem_pictureSet hend.1 hend.2 hKI hroom hy with ⟨k, hk⟩ | h
    · refine ⟨?_, fun j => ?_⟩
      · rw [hP]
        dsimp only
        rw [slantAt_of_near (k := k) (by linarith) r hc
          (by rw [hk, sub_self, norm_zero]; linarith), ← hk, straightPos_straightInv]
      · rcases eq_or_ne j k with rfl | hj
        · rw [hk, sub_self, norm_zero]
          linarith
        · have := hc.apart k j hj.symm
          rw [hk]
          linarith
    · exact ⟨slantAt_of_far r fun k => by linarith [h.2.2.1 k],
        fun k => by linarith [h.2.2.1 k]⟩
  have hre : ∀ y ∈ K', ∀ r ∈ Icc (0 : ℝ) 1, (y.2 + ((r / 20 * y.2.im : ℝ) : ℂ)).re < n := by
    intro y hy r hr
    have h := (abs_le.1 (abs_slanted_le (hhex y hy) hr).1).2
    rw [straightPos_straightInv, mid] at h
    simp only [Complex.add_re, Complex.ofReal_re]
    linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  have hlift : ∀ t₀, ∃ C : ℝ → Fin n → ℂ, ContDiff ℝ ∞ C ∧
      ∀ᶠ t in 𝓝 t₀, ∃ e : Equiv.Perm (Fin n), turning W σ t = C t ∘ e :=
    exists_turning_lift hσ hε h₀ h₁
  have hΩ : IsOpen Ω := isOpen_iff_mem_nhds.2 fun y hy => by
    obtain ⟨C, hC, hev⟩ := hlift y.1
    obtain ⟨e, he⟩ := hev.self_of_nhds
    have hcont : ∀ k, Continuous fun x : ℝ × ℂ => ‖straightInv n x.2 - C x.1 k‖ := fun k =>
      (((contDiff_straightInv n).continuous.comp continuous_snd).sub
        (((continuous_apply k).comp hC.continuous).comp continuous_fst)).norm
    have hne : ∀ k, ‖straightInv n y.2 - C y.1 k‖ ≠ η / 2 := fun k => by
      simpa [he] using hy.1 (e.symm k)
    filter_upwards [(continuous_fst (X := ℝ) (Y := ℂ)).continuousAt.eventually hev,
      eventually_all.2 fun k => (hcont k).continuousAt.eventually_ne (hne k),
      (Complex.continuous_re.comp continuous_snd).continuousAt.eventually_lt continuousAt_const
        hy.2] with x ⟨e', he'⟩ hx hxre
    exact ⟨fun k => by rw [he']; exact hx (e' k), hxre⟩
  have hPsm : ContDiffOn ℝ ∞ (fun x : ℝ × ℝ × ℂ => P x.1 x.2.1 x.2.2) (univ ×ˢ Ω) := by
    rintro ⟨r, t, y⟩ ⟨-, hy⟩
    obtain ⟨C, hC, hev⟩ := hlift t
    obtain ⟨e, he⟩ := hev.self_of_nhds
    set near : Fin n → Prop := fun k => ‖straightInv n y - C t k‖ < η / 2
    have hiff : ∀ k, ∀ᶠ x : ℝ × ℝ × ℂ in 𝓝 (r, t, y),
        (‖straightInv n x.2.2 - C x.2.1 k‖ < η / 2 ↔ near k) := fun k => by
      have hc : ContinuousAt (fun x : ℝ × ℝ × ℂ => ‖straightInv n x.2.2 - C x.2.1 k‖) (r, t, y) :=
        (((contDiff_straightInv n).continuous.comp (continuous_snd.comp continuous_snd)).sub
          (((continuous_apply k).comp hC.continuous).comp
            (continuous_fst.comp continuous_snd))).norm.continuousAt
      have hne : ‖straightInv n y - C t k‖ ≠ η / 2 := by simpa [he] using hy.1 (e.symm k)
      rcases lt_or_gt_of_ne hne with h | h
      · filter_upwards [hc.eventually_lt continuousAt_const h] with x hx using iff_of_true hx h
      · filter_upwards [continuousAt_const.eventually_lt hc h] with x hx
        exact iff_of_false hx.le.not_gt h.le.not_gt
    have hsum : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℂ => ∑ k, if near k then
        x.2.2.im - (straightPos n (C x.2.1 k)).im else 0 := ContDiff.sum fun k _ => by
      split_ifs
      · exact (Complex.imCLM.contDiff.comp (contDiff_snd.comp contDiff_snd)).sub
          (Complex.imCLM.contDiff.comp ((contDiff_straightPos n).comp
            ((contDiff_pi.1 hC k).comp (contDiff_fst.comp contDiff_snd))))
      · exact contDiff_const
    refine ContDiffAt.contDiffWithinAt ((((contDiff_snd.comp contDiff_snd).add
      (Complex.ofRealCLM.contDiff.comp ((contDiff_fst.div_const 20).mul
        ((Complex.imCLM.contDiff.comp (contDiff_snd.comp contDiff_snd)).sub
          hsum))))).contDiffAt.congr_of_eventuallyEq ?_)
    filter_upwards [(continuous_fst.comp continuous_snd).continuousAt.eventually hev,
      eventually_all.2 hiff] with x ⟨e', he'⟩ hx
    simp only [comp_apply] at he'
    simp only [hP, he', slantAt_comp_perm]
    simp [slantAt, hx]
  have hcpt : IsCompact (K' ∩ Icc (0 : ℝ) 1 ×ˢ univ) := by
    have e : K' ∩ Icc (0 : ℝ) 1 ×ˢ univ =
        (fun y : ℝ × ℂ => (y.1, straightPos n y.2)) '' (S ∩ Icc (0 : ℝ) 1 ×ˢ univ) := by
      ext ⟨t, y⟩
      exact ⟨fun ⟨h, ht⟩ => ⟨(t, straightInv n y), ⟨h, ht⟩, by simp [straightPos_straightInv]⟩,
        fun ⟨⟨t', z⟩, ⟨h, ht, _⟩, e⟩ => by
          obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ e
          exact ⟨by simpa [K', straightInv_straightPos] using h, ht, mem_univ _⟩⟩
    rw [e]
    exact (isCompact_pictureSet_inter hσ.continuous hend.1 hend.2 hK hKI).image
      (continuous_fst.prodMk ((contDiff_straightPos n).continuous.comp continuous_snd))
  obtain ⟨Ψ, hΨ, hgerm⟩ := exists_pageFamily (n := n) (f := P) (Ω := Ω) (K := K') hΩ
    (fun y hy => hy.2)
    (fun t z j h => ⟨fun k => by rw [turning_add_int]; exact h.1 k, h.2⟩)
    (fun y hy => ⟨(hval 0 y hy).2, by simpa using hre y hy 0 ⟨le_rfl, zero_le_one⟩⟩)
    (fun t z j h => add_int_mem_pictureSet _ _ j h) hcpt hPsm
    (fun r t y j => by simp only [hP, turning_add_int])
    (fun y _ => by simp [hP, slantAt])
    (fun r hr y hy => (hval r y hy).1 ▸ hre y hy r hr)
    (fun r _ t y y' hy hy' e => by
      rw [(hval r (t, y) hy).1, (hval r (t, y') hy').1] at e
      have him : y.im = y'.im := by simpa using congrArg Complex.im e
      refine Complex.ext ?_ him
      simpa [him] using congrArg Complex.re e)
    (fun r _ y hy => by
      set c := turning W σ y.1
      set near : Fin n → Prop := fun k => ‖straightInv n y.2 - c k‖ < η / 2
      set N : ℝ := ((Finset.univ.filter near).card : ℝ)
      set L : ℂ →L[ℝ] ℂ := ContinuousLinearMap.id ℝ ℂ +
        (r / 20 * (1 - N)) • Complex.ofRealCLM.comp Complex.imCLM
      have hloc : P r y.1 =ᶠ[𝓝 y.2] fun z => ((r / 20 * ∑ k ∈ Finset.univ.filter near,
          (straightPos n (c k)).im : ℝ) : ℂ) + L z := by
        have hiff : ∀ k, ∀ᶠ z in 𝓝 y.2, (‖straightInv n z - c k‖ < η / 2 ↔ near k) := fun k => by
          have hc' : ContinuousAt (fun z => ‖straightInv n z - c k‖) y.2 :=
            ((contDiff_straightInv n).continuous.sub continuous_const).norm.continuousAt
          rcases lt_or_gt_of_ne ((hval r y hy).2 k) with h | h
          · filter_upwards [hc'.eventually_lt continuousAt_const h] with z hz
            exact iff_of_true hz h
          · filter_upwards [continuousAt_const.eventually_lt hc' h] with z hz
            exact iff_of_false hz.le.not_gt h.le.not_gt
        filter_upwards [eventually_all.2 hiff] with z hz
        simp only [hP, slantAt, c, hz, Finset.sum_ite, Finset.sum_const_zero, add_zero,
          Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, L, N,
          add_apply, ContinuousLinearMap.id_apply,
          smul_apply, ContinuousLinearMap.comp_apply,
          Complex.ofRealCLM_apply, Complex.imCLM_apply, Complex.real_smul]
        push_cast
        ring
      rw [(L.hasFDerivAt.const_add _ |>.congr_of_eventuallyEq hloc).fderiv]
      refine ⟨?_, LinearMap.surjective_of_injective (f := (L : ℂ →ₗ[ℝ] ℂ)) ?_⟩ <;>
      · refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
        have him : v.im = 0 := by simpa [L] using congrArg Complex.im hv
        exact Complex.ext (by simpa [L, him] using congrArg Complex.re hv) him)
  refine ⟨Ψ, hΨ, ?_, fun y hy => ?_⟩
  · have key : ∀ k, ∀ᶠ u : ℝ in 𝓝 (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1,
        Ψ 1 (spot n (straightPos n (centres W (σ t) k)) t + (0, 0, u)) =
          spot n (slant (straightPos n (centres W (σ t) k))) t + (0, 0, u) := fun k => by
      suffices h : ∀ᶠ u : ℝ in 𝓝 (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, t ∈ Icc (0 : ℝ) 1 →
          Ψ 1 (spot n (straightPos n (centres W (σ t) k)) t + (0, 0, u)) =
            spot n (slant (straightPos n (centres W (σ t) k))) t + (0, 0, u) from
        h.mono fun u h t ht => h t ht ht
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
      have hcy : Continuous fun x : ℝ × ℝ =>
          (x.2, straightPos n (centres W (σ x.2) k) - x.1 * I) :=
        continuous_snd.prodMk ((((contDiff_straightPos n).continuous.comp
          (((continuous_apply k).comp ((Model.continuous_centres W).comp hσ.continuous)).comp
            continuous_snd))).sub
            ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const))
      have hmem : (t, straightPos n (centres W (σ t) k)) ∈ K' := by
        simpa [K', straightInv_straightPos] using centre_mem_pictureSet hend.1 hend.2 ht k
      have h1 := (hcy.continuousAt (x := (0, t))).tendsto.eventually
        (show ∀ᶠ x in 𝓝 ((t, straightPos n (centres W (σ t) k) - ((0 : ℝ) : ℂ) * I)),
          Ψ 1 (spot n x.2 x.1) = spot n (P 1 x.1 x.2) x.1 by simpa using hgerm _ hmem)
      have h2 : ∀ᶠ x : ℝ × ℝ in 𝓝 (0, t), |x.1| < η / 2 * straightScale n :=
        (continuous_fst.abs.continuousAt).eventually_lt continuousAt_const
          (by simpa using mul_pos (half_pos hη₀) (straightScale_pos n))
      filter_upwards [h1, h2] with ⟨u, t'⟩ hx hu ht'
      dsimp only at hx hu ht' ⊢
      obtain ⟨e, he⟩ := turning_perm (W := W) hend.1 hend.2 ht'
      have hnear : ‖straightInv n (straightPos n (centres W (σ t') k) - u * I) -
          turning W σ t' (e k)‖ < η / 2 := by
        rw [show turning W σ t' (e k) = centres W (σ t') k from (congrFun he k).symm]
        conv_lhs => arg 1; arg 2; rw [← straightInv_straightPos (n := n) (centres W (σ t') k)]
        rw [straightInv, straightInv, add_sub_add_left_eq_sub, ← smul_sub,
          show straightPos n (centres W (σ t') k) - u * I - mid n -
            (straightPos n (centres W (σ t') k) - mid n) = -(u * I) by ring, norm_smul, norm_neg,
          norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_inv, abs_of_pos (straightScale_pos n), inv_mul_lt_iff₀
            (straightScale_pos n), mul_comm]
        exact hu
      rw [← spot_sub_mul_I, ← spot_sub_mul_I, hx, hP]
      dsimp only
      rw [slantAt_of_near (by linarith) 1 (isCentres_turning t') hnear,
        show turning W σ t' (e k) = centres W (σ t') k from (congrFun he k).symm, slant]
      congr 1
      push_cast
      ring
    obtain ⟨δ₁, hδ₁, hδ⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 key)
    refine ⟨δ₁ / 2, half_pos hδ₁, fun k t ht u hu => hδ ?_ k t ht⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
    linarith [hu.2]
  · obtain ⟨e, he⟩ := turning_perm (W := W) hend.1 hend.2 (hKI y hy)
    obtain ⟨C, hC, hev⟩ := hlift y.1
    obtain ⟨e₀, he₀⟩ := hev.self_of_nhds
    have hfar : ∀ k, η / 2 < ‖y.2 - C y.1 k‖ := fun k => by
      have h := (hroom y hy).2.2.1 (e.symm (e₀.symm k))
      simp only [congrFun he, congrFun he₀, comp_apply, Equiv.apply_symm_apply] at h
      linarith
    have hmem : (y.1, straightPos n y.2) ∈ K' := by
      show (y.1, straightInv n (straightPos n y.2)) ∈ S
      rw [straightInv_straightPos]
      exact Or.inl ⟨0, by simpa using hy⟩
    have hmap : Continuous fun x : ℝ × ℂ => (x.1, straightPos n x.2) :=
      continuous_fst.prodMk ((contDiff_straightPos n).continuous.comp continuous_snd)
    filter_upwards [hmap.continuousAt.eventually (hgerm _ hmem),
      (continuous_fst (X := ℝ) (Y := ℂ)).continuousAt.eventually hev,
      eventually_all.2 fun k => continuousAt_const.eventually_lt
        (((continuous_snd.sub (((continuous_apply k).comp hC.continuous).comp continuous_fst)
          ).norm).continuousAt (x := y)) (hfar k)] with x hx ⟨e', he'⟩ hxfar
    rw [hx]
    simp only [hP]
    rw [slantAt_of_far 1 fun k => by
      rw [straightInv_straightPos, he']; exact (hxfar (e' k)).le, slant]
    congr 1
    push_cast
    ring

/-! ### The box -/

/-- **The time of a round closure** that runs affinely backwards from `1 - ε` to `ε` over the box. -/
theorem exists_boxTime {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2) :
    ∃ τ : ℝ → ℝ, ContDiff ℝ ∞ τ ∧ (∀ z, deriv τ z < 0) ∧ (∀ z, τ (z + 4) = τ z - 1) ∧
      ∃ w > 0, ∀ h ∈ Ioo (-w) (1 + w), τ h = 1 - ε - (1 - 2 * ε) * h := by
  set A := 1 - 2 * ε with hA
  set φ : ℝ → ℝ := fun x => -1 / 4 + ε + 4 * A * x with hφ
  have hd : ∀ x, HasDerivAt φ (4 * A) x := fun x => by
    simpa [hφ] using (((hasDerivAt_id x).const_mul (4 * A)).const_add (-1 / 4 + ε))
  obtain ⟨σ', hσ', hpos, heq, c', d', hc', hd', hl, hr⟩ :=
    SmoothReparam.exists_contDiff_eq_on_Icc (φ := φ) (a := -(ε / 16)) (b := 1 / 4 + ε / 16)
      (c := -1 / 4) (d := 3 / 4) (by fun_prop) (fun x _ => by rw [(hd x).deriv]; linarith)
      (by linarith) (by linarith) (by linarith) (by simp only [hφ]; nlinarith)
      (by simp only [hφ]; nlinarith)
  obtain ⟨ρ, hρ, hρpos, hρper, hρeq⟩ :=
    SmoothReparam.exists_periodic_of_eq_id hσ' hpos hc' (by linarith) hl hr
  refine ⟨fun h => 3 / 4 - ρ (h / 4), contDiff_const.sub (hρ.comp (contDiff_id.div_const 4)),
    fun z => ?_, fun z => ?_, ε / 4, by linarith, fun h hh => ?_⟩
  · have hh := ((hρ.differentiable (by simp) (z / 4)).hasDerivAt.comp z
      ((hasDerivAt_id z).div_const 4)).const_sub (3 / 4)
    rw [show deriv (fun h => 3 / 4 - ρ (h / 4)) z = _ from hh.deriv]
    linarith [hρpos (z / 4)]
  · show 3 / 4 - ρ ((z + 4) / 4) = 3 / 4 - ρ (z / 4) - 1
    rw [show (z + 4) / 4 = z / 4 + 1 by ring, hρper]
    ring
  · have h0 : h / 4 ∈ Icc (-(ε / 16)) (1 / 4 + ε / 16) := ⟨by linarith [hh.1], by linarith [hh.2]⟩
    show 3 / 4 - ρ (h / 4) = 1 - ε - A * h
    rw [hρeq _ ⟨by linarith [h0.1], by linarith [h0.2]⟩, heq _ h0, hφ]
    ring

theorem isBox_screen {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ) (hd : ∀ z, deriv τ z < 0)
    (h4 : ∀ z, τ (z + 4) = τ z - 1) : IsBox ((n : ℝ) / 2 + 7 / 8) (3 / 4) 1 τ where
  pos := by norm_num
  lt := by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  scale_pos := one_pos
  contDiff := hτ
  deriv_neg := hd
  add_four := h4

/-- **The screen**: depth towards the viewer, across and height in the box of a diagram. -/
def screen (n : ℕ) (ε : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let u := slant (straightPos n (straightPoint p))
  (1 / 2 - u.im, 4 / 3 * (u.re - mid n) + 1 / 2, (1 - ε - p.2.2) / (1 - 2 * ε))

theorem contDiff_screen (n : ℕ) (ε : ℝ) : ContDiff ℝ ∞ (screen n ε) := by
  have hp : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => straightPos n (straightPoint p) :=
    (contDiff_straightPos n).comp (Complex.equivRealProdCLM.symm.contDiff.comp
      (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)))
  have hu : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => slant (straightPos n (straightPoint p)) :=
    hp.add (Complex.ofRealCLM.contDiff.comp ((Complex.imCLM.contDiff.comp hp).div_const 20))
  exact (contDiff_const.sub (Complex.imCLM.contDiff.comp hu)).prodMk
    (((contDiff_const.mul ((Complex.reCLM.contDiff.comp hu).sub contDiff_const)).add
      contDiff_const).prodMk (by fun_prop))

/-- **The round closure reads the screen.** -/
theorem boxMap_screen {ε : ℝ} {τ : ℝ → ℝ} {p : ℝ × ℝ × ℝ}
    (hτ : τ (screen n ε p).2.2 = p.2.2) :
    boxMap ((n : ℝ) / 2 + 7 / 8) (3 / 4) 1 τ (screen n ε p) =
      spot n (slant (straightPos n (straightPoint p))) p.2.2 := by
  rw [boxMap, spot_eq, hτ]
  have e : (n : ℝ) / 2 + 7 / 8 - 3 / 4 * (screen n ε p).2.1 =
      n - (slant (straightPos n (straightPoint p))).re := by
    simp only [screen, mid]
    ring
  rw [e]
  simp [screen]

/-- **The hexagon is inside the box.** -/
theorem screen_mem {ε : ℝ} {p : ℝ × ℝ × ℝ} (hp : straightPoint p ∈ openHexagon n) :
    (screen n ε p).1 ∈ Icc (1 / 4 : ℝ) (3 / 4) ∧
      (screen n ε p).2.1 ∈ Icc (1 / 10 : ℝ) (9 / 10) := by
  obtain ⟨h₁, h₂⟩ := abs_slanted_le hp (r := 1) ⟨zero_le_one, le_rfl⟩
  obtain ⟨a₀, a₁⟩ := abs_le.1 h₁
  obtain ⟨b₀, b₁⟩ := abs_le.1 h₂
  simp only [screen, slant, mem_Icc, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, add_zero]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

end DefectTQFT.SurgeryHQFT.OpenBook.Coordinates

end
