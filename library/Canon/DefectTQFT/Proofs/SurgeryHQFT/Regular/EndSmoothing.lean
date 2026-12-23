/-
Tracks on an end that smooth germs at the marked points.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Regular.Segment
import Canon.Lemmas.Manifold.InteriorInverse
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Tracks that are only once differentiable

A smoothing of an end is the last map of a track which is once continuously differentiable with
inverses near the marked points and has the identity as derivative there.  Such tracks compose
and invert, and one whose last map is smooth near the marked points has the same last map as a
smooth track.  So two smoothings of the same germs differ by the last map of a track.

## Main definitions

* `DefectTQFT.IsSmoothingTrack`: the tracks.

## Main results

* `DefectTQFT.IsSmoothingTrack.comp`, `DefectTQFT.IsSmoothingTrack.symm`.
* `DefectTQFT.IsSmoothingTrack.exists_isEndTrack`: straightening.
-/

open Set Filter Function Topology Metric
open scoped Manifold ContDiff
open BordismB DGGPR Manifold

noncomputable section

universe u

namespace DefectTQFT

variable {C : Type u}

/-- A family of bijections of a surface which is the identity up to time `1 / 3`, constant from
time `2 / 3`, fixes the marked points with derivative the identity, and is once continuously
differentiable with such inverses near them, jointly in the time. -/
structure IsSmoothingTrack (S : DecoratedSurface C)
    (q : ℝ → S.surface.carrier → S.surface.carrier) : Prop where
  continuous : Continuous fun z : ℝ × S.surface.carrier => q z.1 z.2
  bijective : ∀ t, Bijective (q t)
  eq_id : ∀ t, t ≤ 1 / 3 → ∀ y, q t y = y
  eq_one : ∀ t, 2 / 3 ≤ t → q t = q 1
  apply_pt : ∀ p ∈ S.marks, ∀ t, q t p.pt = p.pt
  mfderiv_eq : ∀ p ∈ S.marks, ∀ t, ∀ v : EuclideanSpace ℝ (Fin 2),
    (mfderiv (𝓡 2) (𝓡 2) (q t) p.pt v : EuclideanSpace ℝ (Fin 2)) = v
  regular : ∀ p ∈ S.marks, ∀ t, IsLocalDiffeomorphAt (𝓘(ℝ).prod (𝓡 2)) (𝓘(ℝ).prod (𝓡 2)) 1
    (fun z : ℝ × S.surface.carrier => (z.1, q z.1 z.2)) (t, p.pt)

variable {S : DecoratedSurface C} {q r : ℝ → S.surface.carrier → S.surface.carrier}

/-- The identity is a smoothing track. -/
theorem IsSmoothingTrack.refl (S : DecoratedSurface C) : IsSmoothingTrack S fun _ y => y where
  continuous := continuous_snd
  bijective _ := bijective_id
  eq_id _ _ _ := rfl
  eq_one _ _ := rfl
  apply_pt _ _ _ := rfl
  mfderiv_eq p _ _ v := by
    rw [show (fun y : S.surface.carrier => y) = id from rfl, mfderiv_id]
    rfl
  regular p _ t :=
    (Diffeomorph.refl (𝓘(ℝ).prod (𝓡 2)) (ℝ × S.surface.carrier) 1).isLocalDiffeomorph (t, p.pt)

theorem IsSmoothingTrack.mdifferentiableAt (hq : IsSmoothingTrack S q)
    {p : MarkedPoint C S.surface} (hp : p ∈ S.marks) (t : ℝ) :
    MDifferentiableAt (𝓡 2) (𝓡 2) (q t) p.pt :=
  (mdifferentiableAt_snd.comp p.pt (((hq.regular p hp t).mdifferentiableAt (by simp)).comp p.pt
    (mdifferentiableAt_const.prodMk mdifferentiableAt_id)) :)

/-- Smoothing tracks compose, time by time. -/
theorem IsSmoothingTrack.comp (hr : IsSmoothingTrack S r) (hq : IsSmoothingTrack S q) :
    IsSmoothingTrack S fun t => r t ∘ q t where
  continuous := hr.continuous.comp (continuous_fst.prodMk hq.continuous)
  bijective t := (hr.bijective t).comp (hq.bijective t)
  eq_id t ht y := by rw [Function.comp_apply, hq.eq_id t ht, hr.eq_id t ht]
  eq_one t ht := by
    show r t ∘ q t = r 1 ∘ q 1
    rw [hr.eq_one t ht, hq.eq_one t ht]
  apply_pt p hp t := by rw [Function.comp_apply, hq.apply_pt p hp, hr.apply_pt p hp]
  mfderiv_eq p hp t v := by
    have hd : MDifferentiableAt (𝓡 2) (𝓡 2) (r t) (q t p.pt) := by
      rw [hq.apply_pt p hp t]
      exact hr.mdifferentiableAt hp t
    have h := mfderiv_comp_apply p.pt hd (hq.mdifferentiableAt hp t) v
    refine h.trans ?_
    rw [hq.apply_pt p hp t]
    exact (congrArg (mfderiv (𝓡 2) (𝓡 2) (r t) p.pt) (hq.mfderiv_eq p hp t v)).trans
      (hr.mfderiv_eq p hp t v)
  regular p hp t := by
    refine IsLocalDiffeomorphAt.comp (K := 𝓘(ℝ).prod (𝓡 2)) (P := ℝ × S.surface.carrier)
      (hq.regular p hp t) (g := fun z : ℝ × S.surface.carrier => (z.1, r z.1 z.2)) ?_
    show IsLocalDiffeomorphAt (𝓘(ℝ).prod (𝓡 2)) (𝓘(ℝ).prod (𝓡 2)) 1
      (fun z : ℝ × S.surface.carrier => (z.1, r z.1 z.2)) (t, q t p.pt)
    rw [hq.apply_pt p hp t]
    exact hr.regular p hp t

/-- The inverses of a smoothing track form one. -/
theorem IsSmoothingTrack.symm (hq : IsSmoothingTrack S q) :
    IsSmoothingTrack S fun t => (Equiv.ofBijective (q t) (hq.bijective t)).symm := by
  set e := fun t => Equiv.ofBijective (q t) (hq.bijective t)
  have he : ∀ t y, (e t).symm (q t y) = y := fun t y => (e t).symm_apply_apply y
  have he' : ∀ t y, q t ((e t).symm y) = y := fun t y => (e t).apply_symm_apply y
  -- the shear is a homeomorphism, being one on every compact piece of time
  have hcont : Continuous fun z : ℝ × S.surface.carrier => (e z.1).symm z.2 := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    set J : Set (ℝ × S.surface.carrier) := Icc (z.1 - 1) (z.1 + 1) ×ˢ univ
    have hJ : IsCompact J := isCompact_Icc.prod isCompact_univ
    have : CompactSpace J := isCompact_iff_compactSpace.1 hJ
    let F : J ≃ J :=
      { toFun := fun w => ⟨(w.1.1, q w.1.1 w.1.2), w.2.1, mem_univ _⟩
        invFun := fun w => ⟨(w.1.1, (e w.1.1).symm w.1.2), w.2.1, mem_univ _⟩
        left_inv := fun w => Subtype.ext (Prod.ext rfl (he _ _))
        right_inv := fun w => Subtype.ext (Prod.ext rfl (he' _ _)) }
    have hF : Continuous F := Continuous.subtype_mk
      (((continuous_fst.comp continuous_subtype_val)).prodMk
        (hq.continuous.comp continuous_subtype_val)) _
    have hon : ContinuousOn (fun w : ℝ × S.surface.carrier => (e w.1).symm w.2) J := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact continuous_snd.comp (continuous_subtype_val.comp
        (hF.homeoOfEquivCompactToT2 (f := F)).symm.continuous)
    exact hon.continuousAt (prod_mem_nhds (Icc_mem_nhds (by linarith) (by linarith)) univ_mem)
  have hreg : ∀ p ∈ S.marks, ∀ t, IsLocalDiffeomorphAt (𝓘(ℝ).prod (𝓡 2)) (𝓘(ℝ).prod (𝓡 2)) 1
      (fun z : ℝ × S.surface.carrier => (z.1, (e z.1).symm z.2)) (t, p.pt) := by
    intro p hp t
    have h := (hq.regular p hp t).of_comp_right (P := ℝ × S.surface.carrier)
      (K := 𝓘(ℝ).prod (𝓡 2))
      (h := fun z : ℝ × S.surface.carrier => (z.1, (e z.1).symm z.2)) ?_
    · rwa [hq.apply_pt p hp t] at h
    · refine ((Diffeomorph.refl (𝓘(ℝ).prod (𝓡 2)) (ℝ × S.surface.carrier) 1).isLocalDiffeomorph
        (t, p.pt)).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
      exact Prod.ext rfl (he _ _)
  refine ⟨hcont, fun t => (e t).symm.bijective, fun t ht y => ?_, fun t ht => ?_,
    fun p hp t => ?_, fun p hp t v => ?_, hreg⟩
  · conv_lhs => rw [← hq.eq_id t ht y]
    exact he t y
  · funext y
    refine (hq.bijective t).1 ?_
    rw [he', hq.eq_one t ht, he']
  · conv_lhs => rw [← hq.apply_pt p hp t]
    exact he t _
  · have hd : MDifferentiableAt (𝓡 2) (𝓡 2) (e t).symm p.pt :=
      (mdifferentiableAt_snd.comp p.pt (((hreg p hp t).mdifferentiableAt (by simp)).comp p.pt
        (mdifferentiableAt_const.prodMk mdifferentiableAt_id)) :)
    have h := mfderiv_comp_apply p.pt (g := (e t).symm) (f := q t)
      (by rw [hq.apply_pt p hp t]; exact hd) (hq.mdifferentiableAt hp t) v
    have hid : ⇑(e t).symm ∘ q t = id := funext (he t)
    rw [hid, mfderiv_id, hq.apply_pt p hp t] at h
    have h' := (hq.mfderiv_eq p hp t v)
    exact ((h.trans (congrArg (mfderiv (𝓡 2) (𝓡 2) (e t).symm p.pt) h')).symm :)

/-- A contraction added to the identity is bijective. -/
theorem bijective_add_of_lipschitz {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {D : E → E} (hD : ∀ y z, ‖D y - D z‖ ≤ 1 / 2 * ‖y - z‖) : Bijective fun y => y + D y := by
  refine ⟨fun y z h => ?_, fun w => ?_⟩
  · have h₁ : y - z = D z - D y := by
      rw [sub_eq_sub_iff_add_eq_add, (show y + D y = z + D z from h), add_comm]
    have h₂ := hD z y
    rw [← h₁, norm_sub_rev z y] at h₂
    exact sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith [norm_nonneg (y - z)]))
  · have hc : ContractingWith (1 / 2) fun y => w - D y := by
      refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun y z => ?_⟩
      rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_left, norm_sub_rev y z]
      push_cast
      exact hD z y
    exact ⟨ContractingWith.fixedPoint _ hc,
      eq_sub_iff_add_eq.1 hc.fixedPoint_isFixedPt.eq.symm⟩

/-- A family of maps of a plane that is once continuously differentiable near a point, fixes it
with derivative the identity and is smooth at its last time becomes, by a change in a small ball
which keeps that time, a smooth family near the point, with the same properties. -/
theorem exists_straight_family {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E]
    {R : ℝ → E → E} {W : Set (ℝ × E)} {O : Set E} {y₀ : E}
    (hW : IsOpen W) (hW₀ : ∀ t ∈ Icc (0 : ℝ) 1, (t, y₀) ∈ W)
    (hR : ContDiffOn ℝ 1 (fun z : ℝ × E => R z.1 z.2) W)
    (hfix : ∀ t, R t y₀ = y₀) (hd : ∀ t, HasFDerivAt (R t) (ContinuousLinearMap.id ℝ E) y₀)
    (hO : O ∈ 𝓝 y₀) :
    ∃ (ρ : ℝ) (κ : E → ℝ), 0 < ρ ∧ closedBall y₀ (2 * ρ) ⊆ O ∧ Continuous κ ∧
      (∀ y, κ y ∈ Icc (0 : ℝ) 1) ∧ (∀ y, ‖y - y₀‖ ≤ ρ / 2 → κ y = 1) ∧
      (∀ y, ρ ≤ ‖y - y₀‖ → κ y = 0) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ lam ∈ Icc (0 : ℝ) 1, ∃ Φ Φ' : E → E, Bijective Φ ∧ Bijective Φ' ∧
        (∀ y, ‖y - y₀‖ ≤ ρ → Φ y = R t y) ∧
        (∀ y, ‖y - y₀‖ ≤ ρ →
          Φ' y = R t y + κ y • ((1 - lam) • y + lam • R 1 y - R t y)) ∧
        ∀ y, ρ ≤ ‖y - y₀‖ → Φ' y = Φ y := by
  set A : ℝ × E → E →L[ℝ] E := fun z =>
    (fderiv ℝ (fun z : ℝ × E => R z.1 z.2) z).comp (ContinuousLinearMap.inr ℝ ℝ E) -
      ContinuousLinearMap.id ℝ E with hA
  have hAc : ContinuousOn A W := by
    refine ContinuousOn.sub ?_ continuousOn_const
    exact
      (ContinuousLinearMap.precomp E (ContinuousLinearMap.inr ℝ ℝ E)).continuous.comp_continuousOn
      (hR.continuousOn_fderiv_of_isOpen hW le_rfl)
  have hslice : ∀ z ∈ W, HasFDerivAt (fun y => R z.1 y - y) (A z) z.2 := fun z hz => by
    have h := ((hR.differentiableOn one_ne_zero).differentiableAt (hW.mem_nhds hz)).hasFDerivAt
    exact ((show HasFDerivAt (fun z : ℝ × E => R z.1 z.2)
      (fderiv ℝ (fun z : ℝ × E => R z.1 z.2) z) (z.1, z.2) from h).comp z.2
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2)).sub (hasFDerivAt_id z.2)
  have hA0 : ∀ t ∈ Icc (0 : ℝ) 1, A (t, y₀) = 0 := fun t ht => by
    have h : HasFDerivAt (fun y => R t y - y) (0 : E →L[ℝ] E) y₀ := by
      rw [← sub_self (ContinuousLinearMap.id ℝ E)]
      exact (hd t).sub (hasFDerivAt_id y₀)
    exact (hslice (t, y₀) (hW₀ t ht)).unique h
  have hopen : IsOpen {z ∈ W | ‖A z‖ < 1 / 64} :=
    hAc.norm.isOpen_inter_preimage hW isOpen_Iio
  obtain ⟨I, V, -, hV, hI, hyV, hsub⟩ := generalized_tube_lemma (isCompact_Icc (a := (0 : ℝ))
    (b := 1)) (isCompact_singleton (x := y₀)) hopen fun z hz => by
      obtain ⟨ht, hy⟩ := hz
      rw [show z = (z.1, y₀) from Prod.ext rfl hy]
      exact ⟨hW₀ _ ht, by rw [hA0 _ ht, norm_zero]; norm_num⟩
  obtain ⟨ρ, hρ, hball⟩ := nhds_basis_closedBall.mem_iff.1
    (inter_mem hO (hV.mem_nhds (hyV rfl)))
  set κ : E → ℝ := fun y => max 0 (min 1 (2 - 4 * ‖y - y₀‖ / ρ)) with hκ
  set χ : E → ℝ := fun y => max 0 (min 1 (2 - 2 * ‖y - y₀‖ / ρ)) with hχ
  have hρ4 : 0 < ρ / 4 := by positivity
  refine ⟨ρ / 2, κ, by positivity, ?_, by fun_prop, fun y => ⟨le_max_left _ _,
    max_le zero_le_one (min_le_left _ _)⟩, fun y hy => ?_, fun y hy => ?_, fun t ht lam hlam => ?_⟩
  · rw [show 2 * (ρ / 2) = ρ by ring]
    exact fun y hy => (hball hy).1
  · have : 4 * ‖y - y₀‖ / ρ ≤ 1 := (div_le_one hρ).2 (by linarith)
    simp only [hκ]
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  · have : 2 ≤ 4 * ‖y - y₀‖ / ρ := (le_div_iff₀ hρ).2 (by linarith)
    simp only [hκ]
    exact max_eq_left ((min_le_right _ _).trans (by linarith))
  -- a small displacement, cut off
  have cut : ∀ (g : E → ℝ) (L : ℝ) (D : E → E) (ε : ℝ), 0 ≤ L → 0 ≤ ε →
      (∀ y, g y ∈ Icc (0 : ℝ) 1) → (∀ y z, |g y - g z| ≤ L / ρ * ‖y - z‖) →
      (∀ y, ρ ≤ ‖y - y₀‖ → g y = 0) →
      (∀ y z, ‖y - y₀‖ ≤ ρ → ‖z - y₀‖ ≤ ρ → ‖D y - D z‖ ≤ ε * ‖y - z‖) → D y₀ = 0 →
      ∀ y z, ‖g y • D y - g z • D z‖ ≤ (L + 1) * ε * ‖y - z‖ := by
    intro g L D ε hL hε hg hgl hg0 hD hD0
    have key : ∀ y z, ‖y - y₀‖ ≤ ρ →
        ‖g y • D y - g z • D z‖ ≤ (L + 1) * ε * ‖y - z‖ := by
      intro y z hy
      have hb : ‖D y‖ ≤ ε * ρ := by
        have h := hD y y₀ hy (by simp [hρ.le])
        rw [hD0, sub_zero] at h
        exact h.trans (mul_le_mul_of_nonneg_left hy hε)
      have h₁ : ‖(g y - g z) • D y‖ ≤ L * ε * ‖y - z‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        refine (mul_le_mul (hgl y z) hb (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
        field_simp
      have h₂ : ‖g z • (D y - D z)‖ ≤ ε * ‖y - z‖ := by
        rcases le_or_gt ‖z - y₀‖ ρ with hz | hz
        · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hg z).1]
          exact (mul_le_of_le_one_left (norm_nonneg _) (hg z).2).trans (hD y z hy hz)
        · rw [hg0 z hz.le, zero_smul, norm_zero]
          positivity
      calc ‖g y • D y - g z • D z‖ = ‖(g y - g z) • D y + g z • (D y - D z)‖ := by
            congr 1; module
        _ ≤ _ := norm_add_le _ _
        _ ≤ _ := by linarith
    intro y z
    rcases le_or_gt ‖y - y₀‖ ρ with hy | hy
    · exact key y z hy
    rcases le_or_gt ‖z - y₀‖ ρ with hz | hz
    · rw [norm_sub_rev, norm_sub_rev y]
      exact key z y hz
    · rw [hg0 y hy.le, hg0 z hz.le, zero_smul, zero_smul, sub_zero, norm_zero]
      positivity
  have hlip : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y z, ‖y - y₀‖ ≤ ρ → ‖z - y₀‖ ≤ ρ →
      ‖(R t y - y) - (R t z - z)‖ ≤ 1 / 64 * ‖y - z‖ := fun t ht y z hy hz => by
    refine (convex_closedBall y₀ ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun y => R t y - y) (f' := fun y => A (t, y)) (fun w hw => ?_) (fun w hw => ?_)
      (mem_closedBall_iff_norm.2 hz) (mem_closedBall_iff_norm.2 hy)
    · exact (hslice (t, w) (hsub ⟨hI ht, (hball hw).2⟩).1).hasFDerivWithinAt
    · exact (hsub ⟨hI ht, (hball hw).2⟩).2.le
  have hκl : ∀ y z, |κ y - κ z| ≤ 4 / ρ * ‖y - z‖ := fun y z => by
    refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero]
    refine max_le (by positivity) ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
    rw [sub_self, abs_zero]
    refine max_le (by positivity) ?_
    rw [sub_sub_sub_cancel_left, ← sub_div, abs_div, abs_of_pos hρ, ← mul_sub, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 4), div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hρ.le
    rw [abs_sub_comm, show y - z = (y - y₀) - (z - y₀) by abel]
    exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) (by norm_num)
  have hχl : ∀ y z, |χ y - χ z| ≤ 2 / ρ * ‖y - z‖ := fun y z => by
    refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero]
    refine max_le (by positivity) ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
    rw [sub_self, abs_zero]
    refine max_le (by positivity) ?_
    rw [sub_sub_sub_cancel_left, ← sub_div, abs_div, abs_of_pos hρ, ← mul_sub, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hρ.le
    rw [abs_sub_comm, show y - z = (y - y₀) - (z - y₀) by abel]
    exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) (by norm_num)
  have hκ0 : ∀ y, ρ / 2 ≤ ‖y - y₀‖ → κ y = 0 := fun y hy => by
    have : 2 ≤ 4 * ‖y - y₀‖ / ρ := (le_div_iff₀ hρ).2 (by linarith)
    simp only [hκ]
    exact max_eq_left ((min_le_right _ _).trans (by linarith))
  have hχ0 : ∀ y, ρ ≤ ‖y - y₀‖ → χ y = 0 := fun y hy => by
    have : 2 ≤ 2 * ‖y - y₀‖ / ρ := (le_div_iff₀ hρ).2 (by linarith)
    simp only [hχ]
    exact max_eq_left ((min_le_right _ _).trans (by linarith))
  have hχ1 : ∀ y, ‖y - y₀‖ ≤ ρ / 2 → χ y = 1 := fun y hy => by
    have : 2 * ‖y - y₀‖ / ρ ≤ 1 := (div_le_one hρ).2 (by linarith)
    simp only [hχ]
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  have hunit : ∀ g : E → ℝ, (g = κ ∨ g = χ) → ∀ y, g y ∈ Icc (0 : ℝ) 1 := by
    rintro g (rfl | rfl) y <;> exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  set D₁ : E → E := fun y => R t y - y
  set D₂ : E → E := fun y => lam • (R 1 y - y) - (R t y - y) with hD₂
  have hl₂ : ∀ y z, ‖y - y₀‖ ≤ ρ → ‖z - y₀‖ ≤ ρ → ‖D₂ y - D₂ z‖ ≤ 1 / 32 * ‖y - z‖ :=
    fun y z hy hz => by
      have h₁ := hlip t ht y z hy hz
      have h₂ := hlip 1 h1 y z hy hz
      calc ‖D₂ y - D₂ z‖
          = ‖lam • ((R 1 y - y) - (R 1 z - z)) - ((R t y - y) - (R t z - z))‖ := by
            simp only [D₂]; congr 1; module
        _ ≤ lam * ‖(R 1 y - y) - (R 1 z - z)‖ + ‖(R t y - y) - (R t z - z)‖ := by
            refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hlam.1]
        _ ≤ _ := by nlinarith [norm_nonneg ((R 1 y - y) - (R 1 z - z)), hlam.2]
  have c₁ := cut χ 2 D₁ (1 / 64) two_pos.le (by norm_num) (hunit χ (Or.inr rfl)) hχl hχ0
    (hlip t ht) (by simp [D₁, hfix])
  have c₂ := cut κ 4 D₂ (1 / 32) (by norm_num) (by norm_num) (hunit κ (Or.inl rfl)) hκl
    (fun y hy => hκ0 y (by linarith)) hl₂ (by simp [D₂, hfix])
  refine ⟨fun y => y + χ y • D₁ y, fun y => y + (χ y • D₁ y + κ y • D₂ y),
    bijective_add_of_lipschitz fun y z => (c₁ y z).trans (by nlinarith [norm_nonneg (y - z)]),
    bijective_add_of_lipschitz fun y z => ?_, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩
  · calc ‖χ y • D₁ y + κ y • D₂ y - (χ z • D₁ z + κ z • D₂ z)‖
        = ‖(χ y • D₁ y - χ z • D₁ z) + (κ y • D₂ y - κ z • D₂ z)‖ := by congr 1; module
      _ ≤ _ := norm_add_le _ _
      _ ≤ _ := by linarith [c₁ y z, c₂ y z, norm_nonneg (y - z)]
  · simp [hχ1 y hy, D₁]
  · simp only [hχ1 y hy, one_smul, D₁, D₂]
    module
  · simp [hκ0 y hy]

/-- One marked point made smooth: the change is made in a chart around it. -/
theorem IsSmoothingTrack.exists_smooth_at (hr : IsSmoothingTrack S r)
    (h1 : ∀ p ∈ S.marks, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (r 1) p.pt)
    {p : MarkedPoint C S.surface} (hp : p ∈ S.marks) :
    ∃ r', IsSmoothingTrack S r' ∧ r' 1 = r 1 ∧
      (∀ t, IsLocalDiffeomorphAt (𝓘(ℝ).prod (𝓡 2)) (𝓘(ℝ).prod (𝓡 2)) ∞
        (fun z : ℝ × S.surface.carrier => (z.1, r' z.1 z.2)) (t, p.pt)) ∧
      ∀ p' ∈ S.marks, p' ≠ p → ∀ᶠ y in 𝓝 p'.pt, ∀ t, r' t y = r t y := by
  classical
  set χ := extChartAt (𝓡 2) p.pt with hχ
  set y₀ := χ p.pt with hy₀
  set lam : ℝ → ℝ := fun t => Real.smoothTransition (3 * t - 1) with hlam
  have hlam0 : ∀ t, t ≤ 1 / 3 → lam t = 0 := fun t ht =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hlam1 : ∀ t, 2 / 3 ≤ t → lam t = 1 := fun t ht =>
    Real.smoothTransition.one_of_one_le (by linarith)
  have hlamI : ∀ t, lam t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hχp : p.pt ∈ χ.source := mem_extChartAt_source p.pt
  have hsrc : IsOpen χ.source := isOpen_extChartAt_source p.pt
  have htgt : IsOpen χ.target := isOpen_extChartAt_target p.pt
  set R : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun t y => χ (r t (χ.symm y)) with hR
  have hx : χ.symm y₀ = p.pt := χ.left_inv hχp
  have hsymm : ∀ y ∈ χ.target, ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) ∞ χ.symm y :=
    fun y hy => (contMDiffOn_extChartAt_symm p.pt).contMDiffAt (htgt.mem_nhds hy)
  have hchart : ∀ x ∈ χ.source, ContMDiffAt (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ χ x :=
    fun x hx => (contMDiffOn_extChartAt (x := p.pt)).contMDiffAt
      ((chartAt _ p.pt).open_source.mem_nhds (by rwa [← extChartAt_source (𝓡 2)]))
  -- the family in the chart
  set W := interior {z : ℝ × EuclideanSpace ℝ (Fin 2) | z.2 ∈ χ.target ∧
    r z.1 (χ.symm z.2) ∈ χ.source ∧
    ContDiffAt ℝ 1 (fun z : ℝ × EuclideanSpace ℝ (Fin 2) => R z.1 z.2) z} with hWdef
  have hWat : ∀ t, (t, y₀) ∈ W := by
    intro t
    rw [hWdef, mem_interior_iff_mem_nhds]
    have hcs : Tendsto (fun z : ℝ × EuclideanSpace ℝ (Fin 2) => (z.1, χ.symm z.2)) (𝓝 (t, y₀))
        (𝓝 (t, p.pt)) := by
      rw [← hx]
      exact continuousAt_fst.prodMk
        (((continuousOn_extChartAt_symm p.pt).continuousAt (htgt.mem_nhds
          (χ.map_source hχp))).comp_of_eq continuousAt_snd rfl)
    have h₁ : ∀ᶠ z : ℝ × EuclideanSpace ℝ (Fin 2) in 𝓝 (t, y₀), z.2 ∈ χ.target :=
      continuous_snd.continuousAt.preimage_mem_nhds (htgt.mem_nhds (χ.map_source hχp))
    have h₂ : ∀ᶠ z : ℝ × EuclideanSpace ℝ (Fin 2) in 𝓝 (t, y₀),
        r z.1 (χ.symm z.2) ∈ χ.source := by
      refine ((hr.continuous.tendsto (t, p.pt)).comp hcs).eventually
        (p := fun x => x ∈ χ.source) (hsrc.mem_nhds ?_)
      show r t p.pt ∈ χ.source
      rwa [hr.apply_pt p hp t]
    obtain ⟨Φ, hmem, heq⟩ := hr.regular p hp t
    have h₃ : ∀ᶠ z : ℝ × EuclideanSpace ℝ (Fin 2) in 𝓝 (t, y₀),
        (z.1, χ.symm z.2) ∈ Φ.source := hcs.eventually (Φ.open_source.mem_nhds hmem)
    filter_upwards [h₁, h₂, h₃] with z hz₁ hz₂ hz₃
    refine ⟨hz₁, hz₂, ?_⟩
    have hr' : ContMDiffAt (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) 1 (fun w : ℝ × S.surface.carrier => r w.1 w.2)
        (z.1, χ.symm z.2) :=
      contMDiffAt_snd.comp _ ((Φ.contMDiffOn.congr heq).contMDiffAt
        (Φ.open_source.mem_nhds hz₃))
    have h := ((hchart _ hz₂).of_le (by simp)).comp z (hr'.comp z
      (contMDiffAt_fst.prodMk ((hsymm _ hz₁).of_le (by simp) |>.comp z contMDiffAt_snd)))
    rw [← contMDiffAt_iff_contDiffAt, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact h
  have hfix : ∀ t, R t y₀ = y₀ := fun t => by
    show χ (r t (χ.symm y₀)) = y₀
    rw [hx, hr.apply_pt p hp t]
  have hd : ∀ t, HasFDerivAt (R t) (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) y₀ := by
    intro t
    have hm := (hr.mdifferentiableAt hp t).hasMFDerivAt
    have h := hm.2.hasFDerivAt (by simp)
    have e : writtenInExtChartAt (𝓡 2) (𝓡 2) p.pt (r t) = R t := by
      simp only [writtenInExtChartAt, hR, hr.apply_pt p hp t]
      rfl
    rw [e] at h
    refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    exact hr.mfderiv_eq p hp t v
  have hO : χ.target ∩ χ.symm ⁻¹' {x | ∀ p' ∈ S.marks, p' ≠ p → x ≠ p'.pt} ∩
      {y | ∀ t ∈ Icc (0 : ℝ) 1, (t, y) ∈ W} ∈ 𝓝 y₀ := by
    refine inter_mem (inter_mem (htgt.mem_nhds (χ.map_source hχp)) ?_) ?_
    · have hfin := S.finite_marks
      have : {x : S.surface.carrier | ∀ p' ∈ S.marks, p' ≠ p → x ≠ p'.pt} ∈ 𝓝 p.pt := by
        refine mem_of_superset ((((hfin.sdiff (t := {p})).image MarkedPoint.pt).isClosed
          ).isOpen_compl.mem_nhds ?_) fun x hx p' hp' hne e => hx ⟨p', ⟨hp', hne⟩, e.symm⟩
        rintro ⟨p', ⟨hp', hne⟩, e⟩
        exact hne (S.injOn_pt hp' hp e)
      exact ((continuousOn_extChartAt_symm p.pt).continuousAt (htgt.mem_nhds
        (χ.map_source hχp))).preimage_mem_nhds (by rwa [hx])
    · obtain ⟨I, V, -, hV, hI, hyV, hsub⟩ := generalized_tube_lemma (isCompact_Icc (a := (0 : ℝ))
        (b := 1)) (isCompact_singleton (x := y₀)) isOpen_interior
        (fun z hz => (show (z.1, y₀) = z from Prod.ext rfl hz.2.symm) ▸ hWat z.1)
      exact mem_of_superset (hV.mem_nhds (hyV rfl)) fun y hy t ht => hsub ⟨hI ht, hy⟩
  obtain ⟨ρ, κ, hρ, hρO, hκc, hκI, hκ1, hκ0, hfam⟩ := exists_straight_family (R := R)
    isOpen_interior (fun t _ => hWat t) (fun z hz => (interior_subset hz).2.2.contDiffWithinAt)
    hfix hd hO
  -- the change, inside the ball
  set B : Set (EuclideanSpace ℝ (Fin 2)) := {y | ‖y - y₀‖ < 2 * ρ} with hB
  have hBt : B ⊆ χ.target := fun y hy => (hρO (mem_closedBall_iff_norm.2 hy.le)).1.1
  have hBW : ∀ y ∈ B, ∀ t ∈ Icc (0 : ℝ) 1, (t, y) ∈ W :=
    fun y hy t ht => (hρO (mem_closedBall_iff_norm.2 hy.le)).2 t ht
  set cl : ℝ → ℝ := fun t => max 0 (min t 1) with hcl
  have hclI : ∀ t, cl t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have hrcl : ∀ t, r (cl t) = r t := fun t => by
    rcases le_total t 0 with h | h
    · funext y
      rw [hr.eq_id t (by linarith), hr.eq_id (cl t) (by simp [hcl, h])]
    rcases le_total 1 t with h' | h'
    · rw [hr.eq_one t (by linarith), hr.eq_one (cl t) (by simp [hcl, h']; norm_num)]
    · simp [hcl, h, h']
  have hlcl : ∀ t, lam (cl t) = lam t := fun t => by
    rcases le_total t 0 with h | h
    · rw [hlam0 t (by linarith), hlam0 (cl t) (by simp [hcl, h])]
    rcases le_total 1 t with h' | h'
    · rw [hlam1 t (by linarith), hlam1 (cl t) (by simp [hcl, h']; norm_num)]
    · simp [hcl, h, h']
  have hRcl : ∀ t, R (cl t) = R t := fun t => by funext y; simp only [hR, hrcl]
  set H : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun t y => (1 - lam t) • y + lam t • R 1 y with hH
  set Ψ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun t y => R t y + κ y • (H t y - R t y) with hΨ
  set r' : ℝ → S.surface.carrier → S.surface.carrier := fun t x =>
    if x ∈ χ.source ∧ χ x ∈ B then χ.symm (Ψ t (χ x)) else r t x with hr'
  -- it is the old family after a bijection supported in the ball
  have hfac : ∀ t, ∃ Ω : S.surface.carrier → S.surface.carrier, Bijective Ω ∧
      (∀ x, x ∈ χ.source ∧ χ x ∈ B →
        Ω x ∈ χ.source ∧ R t (χ (Ω x)) = Ψ t (χ x) ∧ χ (Ω x) ∈ B) ∧
      ∀ x, ¬ (x ∈ χ.source ∧ χ x ∈ B) → Ω x = x := by
    intro t
    obtain ⟨Φ, Φ', hΦ, hΦ', hΦR, hΦ'Ψ, hΦΦ⟩ := hfam (cl t) (hclI t) (lam (cl t)) (hlamI _)
    set om : EuclideanSpace ℝ (Fin 2) ≃ EuclideanSpace ℝ (Fin 2) :=
      (Equiv.ofBijective Φ' hΦ').trans (Equiv.ofBijective Φ hΦ).symm with hom
    have homv : ∀ y, Φ (om y) = Φ' y := fun y => Equiv.apply_symm_apply (Equiv.ofBijective Φ hΦ) _
    have homo : ∀ y, ρ ≤ ‖y - y₀‖ → om y = y := fun y hy => hΦ.1 ((homv y).trans (hΦΦ y hy))
    have homi : ∀ y, ‖y - y₀‖ < ρ → ‖om y - y₀‖ < ρ := fun y hy => by
      by_contra hn
      have h := homo _ (not_lt.1 hn)
      rw [om.injective h] at hn
      exact hn hy
    have homi' : ∀ y, ‖y - y₀‖ < ρ → ‖om.symm y - y₀‖ < ρ := fun y hy => by
      by_contra hn
      have h := homo _ (not_lt.1 hn)
      rw [om.apply_symm_apply] at h
      rw [← h] at hn
      exact hn hy
    have homB : ∀ y, y ∈ B → om y ∈ B ∧ R t (om y) = Ψ t y := by
      intro y hy
      rcases lt_or_ge ‖y - y₀‖ ρ with hlt | hge
      · refine ⟨(homi y hlt).trans (by linarith), ?_⟩
        have h := homv y
        rw [hΦR _ (homi y hlt).le, hΦ'Ψ y hlt.le, hRcl, hlcl] at h
        exact h
      · rw [homo y hge]
        exact ⟨hy, by simp [hΨ, hκ0 y hge]⟩
    have homB' : ∀ y, y ∈ B → om.symm y ∈ B := fun y hy => by
      rcases lt_or_ge ‖y - y₀‖ ρ with hlt | hge
      · exact (homi' y hlt).trans (by linarith)
      · rwa [om.symm_apply_eq.2 (homo y hge).symm]
    refine ⟨fun x => if x ∈ χ.source ∧ χ x ∈ B then χ.symm (om (χ x)) else x, ?_,
      fun x hx => ?_, fun x hx => if_neg hx⟩
    · refine bijective_iff_has_inverse.2
        ⟨fun x => if x ∈ χ.source ∧ χ x ∈ B then χ.symm (om.symm (χ x)) else x,
          fun x => ?_, fun x => ?_⟩
      · by_cases hx : x ∈ χ.source ∧ χ x ∈ B
        · have hm := (homB _ hx.2).1
          simp only [if_pos hx]
          rw [if_pos ⟨χ.map_target (hBt hm), by rwa [χ.right_inv (hBt hm)]⟩,
            χ.right_inv (hBt hm), om.symm_apply_apply, χ.left_inv hx.1]
        · simp only [if_neg hx]
      · by_cases hx : x ∈ χ.source ∧ χ x ∈ B
        · have hm := homB' _ hx.2
          simp only [if_pos hx]
          rw [if_pos ⟨χ.map_target (hBt hm), by rwa [χ.right_inv (hBt hm)]⟩,
            χ.right_inv (hBt hm), om.apply_symm_apply, χ.left_inv hx.1]
        · simp only [if_neg hx]
    · obtain ⟨hm, hval⟩ := homB _ hx.2
      simp only [if_pos hx]
      rw [χ.right_inv (hBt hm)]
      exact ⟨χ.map_target (hBt hm), hval, hm⟩
  have hbij : ∀ t, Bijective (r' t) := fun t => by
    obtain ⟨Ω, hΩ, hin, hout⟩ := hfac t
    have e : r' t = r t ∘ Ω := by
      funext x
      simp only [hr', comp_apply]
      split_ifs with hx
      · obtain ⟨hm, hval, hmB⟩ := hin x hx
        have hsrc' := (interior_subset (hBW _ hmB (cl t) (hclI t))).2.1
        rw [hrcl, χ.left_inv hm] at hsrc'
        rw [← hval]
        show χ.symm (χ (r t (χ.symm (χ (Ω x))))) = _
        rw [χ.left_inv hm]
        exact χ.left_inv hsrc'
      · rw [hout x hx]
    rw [e]
    exact (hr.bijective t).comp hΩ
  have hΨt : ∀ t x, x ∈ χ.source → χ x ∈ B → Ψ t (χ x) ∈ χ.target := fun t x hx hB' => by
    obtain ⟨Ω, -, hin, -⟩ := hfac t
    obtain ⟨hm, hval, hmB⟩ := hin x ⟨hx, hB'⟩
    have hsrc' := (interior_subset (hBW _ hmB (cl t) (hclI t))).2.1
    rw [hrcl, χ.left_inv hm] at hsrc'
    rw [← hval]
    show χ (r t (χ.symm (χ (Ω x)))) ∈ χ.target
    rw [χ.left_inv hm]
    exact χ.map_source hsrc'
  have houter : ∀ t x, x ∈ χ.source → χ x ∈ B → ρ ≤ ‖χ x - y₀‖ → r' t x = r t x := by
    intro t x hx hB' hge
    have hsrc' := (interior_subset (hBW _ hB' (cl t) (hclI t))).2.1
    rw [hrcl, χ.left_inv hx] at hsrc'
    simp only [hr', if_pos (And.intro hx hB'), hΨ, hκ0 _ hge, zero_smul, add_zero, hR,
      χ.left_inv hx]
    exact χ.left_inv hsrc'
  have hBo : IsOpen B :=
    isOpen_lt ((continuous_id.sub continuous_const).norm) continuous_const
  have hopenB : IsOpen {x : S.surface.carrier | x ∈ χ.source ∧ χ x ∈ B} :=
    (continuousOn_extChartAt p.pt).isOpen_inter_preimage hsrc hBo
  have hcont : Continuous fun z : ℝ × S.surface.carrier => r' z.1 z.2 := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    by_cases hz : z.2 ∈ χ.source ∧ χ z.2 ∈ B
    · refine ContinuousAt.congr (f := fun w : ℝ × S.surface.carrier => χ.symm (Ψ w.1 (χ w.2))) ?_ ?_
      · have hc : ContinuousAt (fun w : ℝ × S.surface.carrier => χ w.2) z :=
          ((continuousOn_extChartAt p.pt).continuousAt (hsrc.mem_nhds hz.1)).comp continuousAt_snd
        have hRc : ∀ t y, y ∈ B →
            ContinuousAt (fun w : ℝ × EuclideanSpace ℝ (Fin 2) => R w.1 w.2) (t, y) := by
          intro t y hy
          have h1 : ContinuousAt (fun w : ℝ × EuclideanSpace ℝ (Fin 2) => R w.1 w.2) (cl t, y) :=
            (interior_subset (hBW y hy (cl t) (hclI t))).2.2.continuousAt
          have h2 : ContinuousAt (fun w : ℝ × EuclideanSpace ℝ (Fin 2) => (cl w.1, w.2)) (t, y) :=
            ((by fun_prop : Continuous cl).continuousAt.comp continuousAt_fst).prodMk
              continuousAt_snd
          exact ((h1.comp_of_eq h2 rfl).congr
            (Eventually.of_forall fun w : ℝ × EuclideanSpace ℝ (Fin 2) =>
              congrFun (hRcl w.1) w.2) :)
        have hΨc : ContinuousAt (fun w : ℝ × S.surface.carrier => Ψ w.1 (χ w.2)) z := by
          have hg : ContinuousAt (fun w : ℝ × S.surface.carrier => ((w.1, χ w.2), (1 : ℝ))) z :=
            (continuousAt_fst.prodMk hc).prodMk continuousAt_const
          have hR1 : ContinuousAt (fun w : ℝ × S.surface.carrier => R 1 (χ w.2)) z :=
            ((hRc 1 _ hz.2).comp_of_eq (continuousAt_const.prodMk hc) rfl :)
          have hRt : ContinuousAt (fun w : ℝ × S.surface.carrier => R w.1 (χ w.2)) z :=
            ((hRc z.1 _ hz.2).comp_of_eq (continuousAt_fst.prodMk hc) rfl :)
          have hl : ContinuousAt (fun w : ℝ × S.surface.carrier => lam w.1) z :=
            ((Real.smoothTransition.continuous.comp
              (by fun_prop : Continuous fun s : ℝ => 3 * s - 1)).continuousAt).comp
              continuousAt_fst
          exact hRt.add ((hκc.continuousAt.comp hc).smul
            ((((continuousAt_const.sub hl).smul hc).add (hl.smul hR1)).sub hRt))
        exact ((continuousOn_extChartAt_symm p.pt).continuousAt
          (htgt.mem_nhds (hΨt z.1 _ hz.1 hz.2))).comp_of_eq hΨc rfl
      · filter_upwards [(hopenB.preimage continuous_snd).mem_nhds hz] with w hw
        exact (if_pos hw).symm
    · -- away from the closed ball the family is the old one
      set K : Set S.surface.carrier := χ.symm '' closedBall y₀ ρ
      have hKc : IsCompact K := (isCompact_closedBall y₀ ρ).image_of_continuousOn
        ((continuousOn_extChartAt_symm p.pt).mono fun y hy =>
          (hρO (closedBall_subset_closedBall (by linarith) hy)).1.1)
      have hzK : z.2 ∉ K := by
        rintro ⟨y, hy, he⟩
        have hyt := (hρO (closedBall_subset_closedBall (by linarith) hy)).1.1
        refine hz ⟨he ▸ χ.map_target hyt, ?_⟩
        rw [← he, χ.right_inv hyt]
        exact lt_of_le_of_lt (mem_closedBall_iff_norm.1 hy) (by linarith)
      refine (hr.continuous.continuousAt).congr ?_
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
        (hKc.isClosed.isOpen_compl.mem_nhds hzK)] with w hw
      by_cases hwB : w.2 ∈ χ.source ∧ χ w.2 ∈ B
      · refine (houter _ _ hwB.1 hwB.2 (le_of_lt (not_le.1 fun h => hw ?_))).symm
        exact ⟨χ w.2, mem_closedBall_iff_norm.2 h, χ.left_inv hwB.1⟩
      · simp only [hr', if_neg hwB]
  have hyB : y₀ ∈ B := by simp [hB, hρ]
  have hnear : ∀ᶠ x in 𝓝 p.pt, ∀ t, r' t x = χ.symm (H t (χ x)) := by
    filter_upwards [hopenB.mem_nhds ⟨hχp, hyB⟩, ((continuousOn_extChartAt p.pt).continuousAt
      (hsrc.mem_nhds hχp)).preimage_mem_nhds (closedBall_mem_nhds y₀ (half_pos hρ))] with x hx hxρ
    intro t
    have hκx : κ (χ x) = 1 := hκ1 _ (mem_closedBall_iff_norm.1 hxρ)
    simp only [hr', if_pos hx, hΨ, hκx, one_smul, add_sub_cancel]
  have hother : ∀ p' ∈ S.marks, p' ≠ p → ∀ᶠ y in 𝓝 p'.pt, ∀ t, r' t y = r t y := by
    intro p' hp' hne
    have hK : IsCompact (χ.symm '' closedBall y₀ (2 * ρ)) :=
      (isCompact_closedBall _ _).image_of_continuousOn
        ((continuousOn_extChartAt_symm p.pt).mono fun y hy => (hρO hy).1.1)
    have hpK : p'.pt ∉ χ.symm '' closedBall y₀ (2 * ρ) := by
      rintro ⟨y, hy, he⟩
      exact (hρO hy).1.2 p' hp' hne he
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hpK] with x hx t
    exact if_neg fun h => hx ⟨χ x, mem_closedBall_iff_norm.2 h.2.le, χ.left_inv h.1⟩
  have hR1 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      (R 1) y₀ := by
    have h₂ : ContMDiffAt (𝓡 2) (𝓡 2) ∞ (r 1) (χ.symm y₀) := by
      rw [hx]
      exact (h1 p hp).contMDiffAt
    have h₃ : ContMDiffAt (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ χ (r 1 (χ.symm y₀)) := by
      rw [hx, hr.apply_pt p hp 1]
      exact hchart _ hχp
    exact h₃.comp y₀ (h₂.comp y₀ (hsymm _ (χ.map_source hχp)))
  have hHat : ∀ t, H t y₀ = y₀ := fun t => by
    simp only [hH, hfix]
    module
  have hr'd : ∀ t, HasMFDerivAt (𝓡 2) (𝓡 2) (r' t) p.pt
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) := by
    intro t
    refine ⟨((hcont.comp (continuous_const.prodMk continuous_id)).continuousAt :), ?_⟩
    have hHd : HasFDerivAt (H t) (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) y₀ := by
      refine (((hasFDerivAt_id y₀).const_smul (1 - lam t)).add
        ((hd 1).const_smul (lam t))).congr_fderiv ?_
      rw [← add_smul, sub_add_cancel, one_smul]
    refine (hHd.congr_of_eventuallyEq ?_).hasFDerivWithinAt
    have hev : ∀ᶠ y in 𝓝 y₀, ∀ t, r' t (χ.symm y) = χ.symm (H t (χ (χ.symm y))) :=
      ((continuousOn_extChartAt_symm p.pt).continuousAt (htgt.mem_nhds
        (χ.map_source hχp))).tendsto.eventually (by rwa [hx])
    have hin : ∀ᶠ y in 𝓝 y₀, H t y ∈ χ.target :=
      hHd.continuousAt.preimage_mem_nhds (by rw [hHat]; exact htgt.mem_nhds (χ.map_source hχp))
    have hp' : r' t p.pt = p.pt := by rw [hnear.self_of_nhds t, hy₀.symm, hHat, hx]
    filter_upwards [hev, htgt.mem_nhds (χ.map_source hχp), hin] with y hy hyt hyH
    show extChartAt (𝓡 2) (r' t p.pt) (r' t (χ.symm y)) = H t y
    rw [hp', hy t, χ.right_inv hyt]
    exact χ.right_inv hyH
  have hreg : ∀ t, IsLocalDiffeomorphAt (𝓘(ℝ).prod (𝓡 2)) (𝓘(ℝ).prod (𝓡 2)) ∞
      (fun z : ℝ × S.surface.carrier => (z.1, r' z.1 z.2)) (t, p.pt) := by
    intro t
    have hsm : ∀ᶠ z : ℝ × S.surface.carrier in 𝓝 (t, p.pt),
        ContMDiffAt (𝓘(ℝ).prod (𝓡 2)) (𝓘(ℝ).prod (𝓡 2)) ∞
        (fun z : ℝ × S.surface.carrier => (z.1, r' z.1 z.2)) z := by
      have hR1' : ∀ᶠ y in 𝓝 y₀,
          ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (R 1) y := by
        have := (h1 p hp)
        obtain ⟨Φ, hmem, heq⟩ := this
        have hpre : ∀ᶠ y in 𝓝 y₀, χ.symm y ∈ Φ.source ∧ r 1 (χ.symm y) ∈ χ.source := by
          have hc := (continuousOn_extChartAt_symm p.pt).continuousAt
            (htgt.mem_nhds (χ.map_source hχp))
          have hA : ∀ᶠ y in 𝓝 y₀, χ.symm y ∈ Φ.source :=
            hc.preimage_mem_nhds (by rw [hx]; exact Φ.open_source.mem_nhds hmem)
          have hBm : ∀ᶠ y in 𝓝 y₀, r 1 (χ.symm y) ∈ χ.source := by
            refine ((hr.continuous.comp (continuous_const.prodMk continuous_id)).continuousAt.comp
              hc).preimage_mem_nhds (t := χ.source) ?_
            show χ.source ∈ 𝓝 (r 1 (χ.symm y₀))
            rw [hx, hr.apply_pt p hp 1]
            exact hsrc.mem_nhds hχp
          exact hA.and hBm
        filter_upwards [hpre, htgt.mem_nhds (χ.map_source hχp)] with y hy hyt
        exact (hchart _ hy.2).comp y (((Φ.contMDiffOn.congr heq).contMDiffAt
          (Φ.open_source.mem_nhds hy.1)).comp y (hsymm _ hyt))
      have hHc : ContinuousAt (fun z : ℝ × S.surface.carrier => H z.1 (χ z.2)) (t, p.pt) := by
        have hc : ContinuousAt (fun w : ℝ × S.surface.carrier => χ w.2) (t, p.pt) :=
          ((continuousOn_extChartAt p.pt).continuousAt (hsrc.mem_nhds hχp)).comp_of_eq
            continuousAt_snd rfl
        have hl : ContinuousAt (fun w : ℝ × S.surface.carrier => lam w.1) (t, p.pt) :=
          ((Real.smoothTransition.continuous.comp
            (by fun_prop : Continuous fun s : ℝ => 3 * s - 1)).continuousAt).comp continuousAt_fst
        exact ((continuousAt_const.sub hl).smul hc).add
          (hl.smul (hR1.continuousAt.comp_of_eq hc rfl))
      have e1 : ∀ᶠ z : ℝ × S.surface.carrier in 𝓝 (t, p.pt), H z.1 (χ z.2) ∈ χ.target :=
        hHc.preimage_mem_nhds (by
          show χ.target ∈ 𝓝 (H t (χ p.pt))
          rw [← hy₀, hHat]
          exact htgt.mem_nhds (χ.map_source hχp))
      have e2 : ∀ᶠ z : ℝ × S.surface.carrier in 𝓝 (t, p.pt), z.2 ∈ χ.source :=
        continuous_snd.continuousAt.preimage_mem_nhds (hsrc.mem_nhds hχp)
      have e3 : ∀ᶠ z : ℝ × S.surface.carrier in 𝓝 (t, p.pt),
          ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (R 1) (χ z.2) :=
        (((continuousOn_extChartAt p.pt).continuousAt (hsrc.mem_nhds hχp)).comp_of_eq
          (continuousAt_snd (p := (t, p.pt))) rfl).eventually hR1'
      have e4 : ∀ᶠ z : ℝ × S.surface.carrier in 𝓝 (t, p.pt), ∀ᶠ w in 𝓝 z,
          r' w.1 w.2 = χ.symm (H w.1 (χ w.2)) :=
        Eventually.eventually_nhds
          ((continuous_snd.continuousAt.eventually hnear).mono fun z hz => hz z.1)
      filter_upwards [e1, e2, e3, e4] with z h₁ h₂ h₃ h₄
      have hl : ContMDiffAt (𝓘(ℝ).prod (𝓡 2)) 𝓘(ℝ) ∞ (fun w : ℝ × S.surface.carrier => lam w.1) z :=
        ((Real.smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ ∞ fun s : ℝ =>
          3 * s - 1)).contMDiff.contMDiffAt).comp z contMDiffAt_fst
      have hc : ContMDiffAt (𝓘(ℝ).prod (𝓡 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
          (fun w : ℝ × S.surface.carrier => χ w.2) z := (hchart _ h₂).comp z contMDiffAt_snd
      have hH' : ContMDiffAt (𝓘(ℝ).prod (𝓡 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
          (fun w : ℝ × S.surface.carrier => H w.1 (χ w.2)) z :=
        ((contMDiffAt_const.sub hl).smul hc).add (hl.smul
          (ContMDiffAt.comp (g := R 1) (f := fun w : ℝ × S.surface.carrier => χ w.2) z h₃ hc))
      exact contMDiffAt_fst.prodMk (((hsymm _ h₁).comp z hH').congr_of_eventuallyEq h₄)
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint hsm ?_
    have hd' := hsm.self_of_nhds.mdifferentiableAt (by simp)
    have hs : MDifferentiableAt (𝓘(ℝ).prod (𝓡 2)) (𝓡 2)
        (fun z : ℝ × S.surface.carrier => r' z.1 z.2) (t, p.pt) :=
      (mdifferentiableAt_snd.comp _ hd' :)
    set L : ℝ × EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 2) :=
      mfderiv (𝓘(ℝ).prod (𝓡 2)) (𝓘(ℝ).prod (𝓡 2))
        (fun z : ℝ × S.surface.carrier => (z.1, r' z.1 z.2)) (t, p.pt) with hL
    have hinj : Injective L := by
      intro a b hab
      rw [hL, (mdifferentiableAt_fst.mfderiv_prod hs :)] at hab
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hab
      rw [mfderiv_fst] at h₁
      have h₁' : a.1 = b.1 := h₁
      have hsplit : ∀ c : ℝ × EuclideanSpace ℝ (Fin 2),
          (mfderiv (𝓘(ℝ).prod (𝓡 2)) (𝓡 2)
            (fun z : ℝ × S.surface.carrier => r' z.1 z.2) (t, p.pt) c :
            EuclideanSpace ℝ (Fin 2)) = c.2 := by
        intro c
        have hfix' : (fun s => r' s p.pt) = fun _ => p.pt := funext fun s => by
          rw [hnear.self_of_nhds s, ← hy₀, hHat, hx]
        refine (mfderiv_prod_eq_add_apply hs).trans ?_
        rw [hfix', mfderiv_const, (hr'd t).mfderiv]
        exact zero_add c.2
      exact Prod.ext h₁' ((hsplit a).symm.trans (h₂.trans (hsplit b)))
    exact ⟨hinj, (LinearMap.injective_iff_surjective
      (f := (L : ℝ × EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ × EuclideanSpace ℝ (Fin 2)))).1 hinj⟩
  have hfix' : ∀ s, r' s p.pt = p.pt := fun s => by
    rw [hnear.self_of_nhds s, ← hy₀, hHat, hx]
  have hat : ∀ p' ∈ S.marks, p' ≠ p → ∀ t, (fun y => r' t y) =ᶠ[𝓝 p'.pt] r t :=
    fun p' hp' hne t => (hother p' hp' hne).mono fun y hy => hy t
  have h1eq : ∀ t, 2 / 3 ≤ t → r' t = r 1 := by
    intro t ht
    funext x
    simp only [hr']
    split_ifs with hxB
    · have hH1 : H t (χ x) = R 1 (χ x) := by simp [hH, hlam1 t ht]
      have hRt : R t (χ x) = R 1 (χ x) := by simp only [hR, hr.eq_one t ht]
      have hsrc' := (interior_subset (hBW _ hxB.2 1 ⟨zero_le_one, le_rfl⟩)).2.1
      rw [χ.left_inv hxB.1] at hsrc'
      show χ.symm (R t (χ x) + κ (χ x) • (H t (χ x) - R t (χ x))) = r 1 x
      rw [hH1, hRt, sub_self, smul_zero, add_zero]
      show χ.symm (χ (r 1 (χ.symm (χ x)))) = _
      rw [χ.left_inv hxB.1]
      exact χ.left_inv hsrc'
    · rw [hr.eq_one t ht]
  refine ⟨r', ⟨hcont, hbij, fun t ht x => ?_, fun t ht => ?_, fun p' hp' t => ?_,
    fun p' hp' t v => ?_, fun p' hp' t => ?_⟩, h1eq 1 (by norm_num), hreg, hother⟩
  · simp only [hr']
    split_ifs with hxB
    · have hRt : R t (χ x) = χ x := by simp only [hR, χ.left_inv hxB.1, hr.eq_id t ht]
      simp [hΨ, hH, hlam0 t ht, hRt, χ.left_inv hxB.1]
    · exact hr.eq_id t ht x
  · rw [h1eq t ht, h1eq 1 (by norm_num)]
  · rcases eq_or_ne p' p with rfl | hne
    · exact hfix' t
    · rw [(hother p' hp' hne).self_of_nhds t, hr.apply_pt p' hp' t]
  · rcases eq_or_ne p' p with rfl | hne
    · rw [(hr'd t).mfderiv]
      rfl
    · exact (congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => L v)
        (hat p' hp' hne t).mfderiv_eq).trans (hr.mfderiv_eq p' hp' t v)
  · rcases eq_or_ne p' p with rfl | hne
    · obtain ⟨Φ, hmem, heq⟩ := hreg t
      exact ⟨{ Φ with
        contMDiffOn_toFun := Φ.contMDiffOn_toFun.of_le (by simp)
        contMDiffOn_invFun := Φ.contMDiffOn_invFun.of_le (by simp) }, hmem, heq⟩
    · refine (hr.regular p' hp' t).congr_of_eventuallyEq ?_
      filter_upwards [continuous_snd.continuousAt.eventually (hother p' hp' hne)] with z hz
      simp [hz z.1]

/-- **Straightening.**  A smoothing track whose last map is smooth near the marked points has
that last map in common with a track. -/
theorem IsSmoothingTrack.exists_isEndTrack (hr : IsSmoothingTrack S r)
    (h1 : ∀ p ∈ S.marks, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (r 1) p.pt) :
    ∃ r', IsEndTrack S r' ∧ r' 1 = r 1 := by
  suffices h : ∀ A : Set (MarkedPoint C S.surface), A.Finite → A ⊆ S.marks →
      ∃ r', IsSmoothingTrack S r' ∧ r' 1 = r 1 ∧ ∀ p ∈ A, ∀ t,
        IsLocalDiffeomorphAt (𝓘(ℝ).prod (𝓡 2)) (𝓘(ℝ).prod (𝓡 2)) ∞
          (fun z : ℝ × S.surface.carrier => (z.1, r' z.1 z.2)) (t, p.pt) by
    obtain ⟨r', hr', he, hreg⟩ := h _ S.finite_marks subset_rfl
    exact ⟨r', ⟨hr'.continuous, hr'.bijective, hr'.eq_id, hr'.eq_one, hr'.apply_pt,
      fun p hp t => hr'.mfderiv_eq p hp t p.vec, hreg⟩, he⟩
  intro A hA
  refine hA.induction_on _ (fun _ => ⟨r, hr, rfl, fun p hp => absurd hp (notMem_empty p)⟩) ?_
  intro a B haB _ ih hsub
  obtain ⟨r₁, hr₁, he₁, hreg₁⟩ := ih ((subset_insert a B).trans hsub)
  obtain ⟨r₂, hr₂, he₂, hreg₂, hsame⟩ := hr₁.exists_smooth_at (he₁.symm ▸ h1)
    (hsub (mem_insert a B))
  refine ⟨r₂, hr₂, he₂.trans he₁, fun p hp t => ?_⟩
  rcases hp with rfl | hp
  · exact hreg₂ t
  · refine (hreg₁ p hp t).congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.eventually
      (hsame p (hsub (mem_insert_of_mem a hp)) fun e => haB (e ▸ hp))] with z hz
    simp [hz z.1]

end DefectTQFT

end
