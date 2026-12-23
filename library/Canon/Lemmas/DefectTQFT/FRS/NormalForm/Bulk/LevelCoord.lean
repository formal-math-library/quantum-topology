/-
Heights measured against a level function.
-/
import Canon.Lemmas.Clasper.RootedSlab.FamilyIsotopy
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.SlabLift
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Level coordinates

For a non-negative function `h` on a compact manifold and a compact set `K` on which it is
positive, the heights are moved fibre by fibre so that over `K` the levels `t² = h` become the
heights `±1`; near height `0` all heights are scaled by one factor.

## Main definitions and results

* `DefectTQFT.FRS.IsLevelCoord h K m Φ`: such a coordinate.
* `DefectTQFT.FRS.exists_levelCoord`: it exists.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace DefectTQFT.FRS

/-- A profile which is `0` up to `|τ| = 1 / 4` and `±1` at `±1`, not decreasing. -/
def levelProfile (τ : ℝ) : ℝ :=
  Real.smoothTransition ((4 * τ - 1) / 3) - Real.smoothTransition ((-4 * τ - 1) / 3)

/-- The profile is smooth. -/
theorem contDiff_levelProfile : ContDiff ℝ ∞ levelProfile :=
  (Real.smoothTransition.contDiff.comp (by fun_prop)).sub
    (Real.smoothTransition.contDiff.comp (by fun_prop))

/-- The values of the profile. -/
theorem levelProfile_spec : (∀ τ, |τ| ≤ 1 / 4 → levelProfile τ = 0) ∧ levelProfile 1 = 1 ∧
    levelProfile (-1) = -1 ∧ (∀ τ, |levelProfile τ| ≤ 1) ∧ Monotone levelProfile := by
  refine ⟨fun τ h => ?_, ?_, ?_, fun τ => ?_, fun x y h => ?_⟩
  · obtain ⟨h1, h2⟩ := abs_le.1 h
    simp only [levelProfile]
    rw [Real.smoothTransition.zero_of_nonpos (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]
  · norm_num [levelProfile, Real.smoothTransition.one_of_one_le,
      Real.smoothTransition.zero_of_nonpos]
  · norm_num [levelProfile, Real.smoothTransition.one_of_one_le,
      Real.smoothTransition.zero_of_nonpos]
  · rw [abs_le]
    simp only [levelProfile]
    constructor <;> linarith [Real.smoothTransition.nonneg ((4 * τ - 1) / 3),
      Real.smoothTransition.le_one ((4 * τ - 1) / 3),
      Real.smoothTransition.nonneg ((-4 * τ - 1) / 3),
      Real.smoothTransition.le_one ((-4 * τ - 1) / 3)]
  · exact sub_le_sub (Real.smoothTransition.monotone (by linarith))
      (Real.smoothTransition.monotone (by linarith))

/-- Isotopies of the line which keep the order and, for times in `[1, S]`, spread `±1` to
`±(1 + t)`, keeping `[-1/4, 1/4]`. -/
theorem exists_spreadLine {S : ℝ} (hS : 1 ≤ S) :
    ∃ ψ : Clasper.SupportedIsotopy 𝓘(ℝ, ℝ) ℝ,
      (∀ t, StrictMono (ψ.toFun t)) ∧ (∀ t τ, |τ| ≤ 1 / 4 → ψ.toFun t τ = τ) ∧
      (∀ t τ, 0 < deriv (ψ.toFun t) τ) ∧
      ∀ t ∈ Icc 1 S, ψ.toFun t 1 = 1 + t ∧ ψ.toFun t (-1) = -(1 + t) := by
  obtain ⟨hzero, hone, hneg, habs, hmono⟩ := levelProfile_spec
  set c := heightCutoff 1 2 with hc
  have hcs : ContDiff ℝ ∞ c := contDiff_heightCutoff 1 2
  have hout : ∀ x, 2 ≤ |x| → c x = 0 := fun x hx =>
    heightCutoff_of_le_abs zero_le_one one_lt_two hx
  have hcomp : HasCompactSupport (deriv c) := (HasCompactSupport.intro (isCompact_Icc (a := -2)
    (b := 2)) fun x hx => hout x (le_of_not_gt fun h => hx ⟨(abs_lt.1 h).1.le, (abs_lt.1 h).2.le⟩)
    ).deriv
  obtain ⟨Cb, hCb⟩ := hcomp.exists_bound_of_continuous (hcs.continuous_deriv (by simp))
  set T := S + 2
  set L := 2 * T * (|Cb| + 1) + 1 with hL
  have hT : 0 < T := by linarith
  have hL1 : 1 ≤ L := by rw [hL]; linarith [mul_pos hT (by positivity : 0 < |Cb| + 1)]
  -- the displacement
  set s : ℝ → ℝ := fun t => t * Real.smoothTransition t * heightCutoff (S + 1) (S + 2) t
  have hs : ContDiff ℝ ∞ s :=
    (contDiff_id.mul Real.smoothTransition.contDiff).mul (contDiff_heightCutoff _ _)
  have hsrange : ∀ t, s t ∈ Icc 0 T := fun t => by
    rcases le_or_gt t 0 with h | h
    · simp [s, Real.smoothTransition.zero_of_nonpos h, hT.le]
    rcases le_or_gt (S + 2) t with h' | h'
    · simp only [s, heightCutoff_of_le_abs (a := S + 1) (b := S + 2) (by linarith) (by linarith)
        (h'.trans (le_abs_self t)), mul_zero]
      exact ⟨le_rfl, hT.le⟩
    have k₀ := Real.smoothTransition.nonneg t
    have k₁ := Real.smoothTransition.le_one t
    have k₂ : 0 ≤ heightCutoff (S + 1) (S + 2) t := Real.smoothTransition.nonneg _
    have k₃ : heightCutoff (S + 1) (S + 2) t ≤ 1 := Real.smoothTransition.le_one _
    refine ⟨by positivity, ?_⟩
    calc s t ≤ t * 1 * 1 := by simp only [s]; gcongr
      _ ≤ T := by linarith
  set w : ℝ → ℝ := fun τ => levelProfile τ * c (τ / L) with hw
  have hws : ContDiff ℝ ∞ w := contDiff_levelProfile.mul (hcs.comp (contDiff_id.div_const L))
  have hwd : ∀ τ, -(|Cb| / L) ≤ deriv w τ := fun τ => by
    have h1 := ((contDiff_levelProfile.differentiable (by simp)) τ).hasDerivAt.mul
      (((hcs.differentiable (by simp)) (τ / L)).hasDerivAt.comp τ ((hasDerivAt_id τ).div_const L))
    rw [show deriv w τ = _ from h1.deriv]
    simp only [Function.comp_apply, id]
    have h2 : 0 ≤ deriv levelProfile τ * c (τ / L) :=
      mul_nonneg hmono.deriv_nonneg (Real.smoothTransition.nonneg _)
    have h3 : |levelProfile τ * (deriv c (τ / L) * (1 / L))| ≤ |Cb| / L := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / L)]
      calc |levelProfile τ| * (|deriv c (τ / L)| * (1 / L)) ≤ 1 * (|Cb| * (1 / L)) := by
            refine mul_le_mul (habs τ) ?_ (by positivity) zero_le_one
            exact mul_le_mul_of_nonneg_right ((hCb _).trans (le_abs_self Cb)) (by positivity)
        _ = |Cb| / L := by ring
    linarith [neg_abs_le (levelProfile τ * (deriv c (τ / L) * (1 / L)))]
  have hsmall : T * (|Cb| / L) < 1 := by
    rw [← mul_div_assoc, div_lt_one (by linarith), hL]
    nlinarith [abs_nonneg Cb, mul_pos hT (by positivity : 0 < |Cb| + 1)]
  set κ : ℝ → ℝ → ℝ := fun t τ => τ + s t * w τ with hκ
  have hd : ∀ t τ, HasDerivAt (κ t) (1 + s t * deriv w τ) τ := fun t τ =>
    (hasDerivAt_id τ).add (((hws.differentiable (by simp)) τ).hasDerivAt.const_mul _)
  have hpos : ∀ t τ, 0 < 1 + s t * deriv w τ := fun t τ => by
    have h1 := mul_le_mul_of_nonneg_left (hwd τ) (hsrange t).1
    have h2 : s t * (|Cb| / L) ≤ T * (|Cb| / L) := by gcongr; exact (hsrange t).2
    linarith
  have hsm : ∀ t, StrictMono (κ t) := fun t =>
    strictMono_of_deriv_pos fun τ => by rw [(hd t τ).deriv]; exact hpos t τ
  obtain ⟨ψ, -, hψ⟩ := Clasper.SupportedIsotopy.exists_ofFamily (κ := κ)
    (contDiff_snd.add ((hs.comp contDiff_fst).mul (hws.comp contDiff_snd)))
    (S := Icc (-(2 * L)) (2 * L)) isCompact_Icc
    (fun τ => by simp [κ, s]) (fun t τ hτ => by
      have : c (τ / L) = 0 := hout _ (by
        rw [abs_div, abs_of_pos (by linarith : 0 < L), le_div_iff₀ (by linarith : (0 : ℝ) < L)]
        exact le_of_not_gt fun h => hτ ⟨(abs_lt.1 h).1.le, (abs_lt.1 h).2.le⟩)
      simp [κ, w, this])
    (fun t => (hsm t).injective) fun t τ => by
      rw [((hd t τ).hasFDerivAt).fderiv]
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      simpa [(hpos t τ).ne'] using hv
  have hfun : ∀ t, ψ.toFun t = κ t := fun t => funext (hψ t)
  refine ⟨ψ, fun t => hfun t ▸ hsm t, fun t τ hτ => ?_,
    fun t τ => by rw [hfun, (hd t τ).deriv]; exact hpos t τ, fun t ht => ?_⟩
  · simp [hψ, κ, w, hzero τ hτ]
  · have h1 : s t = t := by
      show t * Real.smoothTransition t * heightCutoff (S + 1) (S + 2) t = t
      rw [Real.smoothTransition.one_of_one_le ht.1,
        heightCutoff_of_abs_le (by linarith : (0 : ℝ) ≤ S + 1) (by linarith : S + 1 < S + 2)
          (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩), mul_one, mul_one]
    have hcut : ∀ τ, |τ| ≤ 1 → c (τ / L) = 1 := fun τ hτ =>
      heightCutoff_of_abs_le zero_le_one one_lt_two (by
        rw [abs_div, abs_of_pos (by linarith : 0 < L), div_le_one (by linarith)]; linarith)
    constructor
    · rw [hψ]
      show 1 + s t * (levelProfile 1 * c (1 / L)) = _
      rw [h1, hone, hcut 1 (by simp)]
      ring
    · rw [hψ]
      show -1 + s t * (levelProfile (-1) * c (-1 / L)) = _
      rw [h1, hneg, hcut (-1) (by simp)]
      ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {K : Set M}

/-- A change of the heights over each point: near height `0` the factor `m`, and over `K` the
heights `±1` become the level `t² = h`. -/
structure IsLevelCoord (h : M → ℝ) (K : Set M) (m : ℝ)
    (Φ : (M × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), I.prod 𝓘(ℝ, ℝ)⟯ (M × ℝ)) : Prop where
  pos : 0 < m
  fst : ∀ p, (Φ p).1 = p.1
  slice : ∀ p, |p.2| ≤ 1 / 4 → Φ p = (p.1, m * p.2)
  mono : ∀ x, StrictMono fun τ => (Φ (x, τ)).2
  deriv_pos : ∀ x τ, 0 < deriv (fun τ => (Φ (x, τ)).2) τ
  one : ∀ x ∈ K, (Φ (x, 1)).2 = Real.sqrt (h x)
  neg_one : ∀ x ∈ K, (Φ (x, -1)).2 = -Real.sqrt (h x)

/-- **Level coordinates exist.** -/
theorem exists_levelCoord [CompactSpace M] {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h)
    (hK : IsCompact K) (hKpos : ∀ x ∈ K, 0 < h x) :
    ∃ (m : ℝ) (Φ : (M × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), I.prod 𝓘(ℝ, ℝ)⟯ (M × ℝ)),
      IsLevelCoord h K m Φ := by
  obtain ⟨ε, hε, hεK⟩ : ∃ ε > (0 : ℝ), ∀ x ∈ K, ε ≤ h x := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, by simp⟩
    · obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn hne hh.continuous.continuousOn
      exact ⟨h x, hKpos x hx, fun y hy => hmin hy⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ x, h x ≤ B := by
    obtain ⟨B, hB⟩ := (isCompact_range hh.continuous).bddAbove
    exact ⟨B, fun x => hB (mem_range_self x)⟩
  set m := Real.sqrt ε / 2 with hm
  have hm0 : 0 < m := by positivity
  obtain ⟨ψ, hmono, hslice, hder, hspread⟩ := exists_spreadLine (S := max 1 (Real.sqrt B / m))
    (le_max_left _ _)
  set ρ : ℝ → ℝ := fun v => Real.smoothTransition (2 * v / ε - 1) * (Real.sqrt v / m - 1)
  have hρ : ContDiff ℝ ∞ ρ := contDiff_iff_contDiffAt.2 fun v => by
    rcases lt_or_ge 0 v with hv | hv
    · exact (Real.smoothTransition.contDiff.comp (by fun_prop)).contDiffAt.mul
        (((Real.contDiffAt_sqrt hv.ne').div_const _).sub contDiffAt_const)
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [gt_mem_nhds (hv.trans_lt (half_pos hε))] with u hu
      simp only [ρ, mul_eq_zero]
      refine .inl (Real.smoothTransition.zero_of_nonpos ?_)
      rw [sub_nonpos, div_le_one hε]
      linarith
  have hρK : ∀ x ∈ K, ρ (h x) = Real.sqrt (h x) / m - 1 := fun x hx => by
    show Real.smoothTransition (2 * h x / ε - 1) * _ = _
    rw [Real.smoothTransition.one_of_one_le, one_mul]
    rw [le_sub_iff_add_le, le_div_iff₀ hε]
    linarith [hεK x hx]
  have hu : ∀ x ∈ K, ρ (h x) ∈ Icc 1 (max 1 (Real.sqrt B / m)) := fun x hx => by
    rw [hρK x hx]
    refine ⟨?_, le_max_of_le_right ((sub_le_self _ zero_le_one).trans ?_)⟩
    · rw [le_sub_iff_add_le, le_div_iff₀ hm0, hm]
      linarith [Real.sqrt_le_sqrt (hεK x hx)]
    · exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (hB x)) hm0.le
  have hcoord : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
      fun p : M × ℝ => (ρ (h p.1), p.2) :=
    ((hρ.contMDiff.comp hh).comp contMDiff_fst).prodMk contMDiff_snd
  let Φ : (M × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), I.prod 𝓘(ℝ, ℝ)⟯ (M × ℝ) :=
    { toFun := fun p => (p.1, m * ψ.toFun (ρ (h p.1)) p.2)
      invFun := fun p => (p.1, ψ.invFun (ρ (h p.1)) (p.2 / m))
      left_inv := fun p => Prod.ext rfl (by
        show ψ.invFun _ (m * _ / m) = _
        rw [mul_div_cancel_left₀ _ hm0.ne', ψ.left_inv])
      right_inv := fun p => Prod.ext rfl (by
        show m * ψ.toFun _ (ψ.invFun _ _) = _
        rw [ψ.right_inv, mul_div_cancel₀ _ hm0.ne'])
      contMDiff_toFun := contMDiff_fst.prodMk
        ((contDiff_const.mul contDiff_id).contMDiff.comp (ψ.contMDiff_toFun.comp hcoord))
      contMDiff_invFun := contMDiff_fst.prodMk (ψ.contMDiff_invFun.comp
        (((hρ.contMDiff.comp hh).comp contMDiff_fst).prodMk
          ((contDiff_id.div_const m).contMDiff.comp contMDiff_snd))) }
  refine ⟨m, Φ, hm0, fun p => rfl, fun p hp => Prod.ext rfl (congrArg (m * ·) (hslice _ _ hp)),
    fun x => show StrictMono fun τ => m * ψ.toFun (ρ (h x)) τ from (hmono _).const_mul hm0,
    fun x τ => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · show 0 < deriv (fun τ => m * ψ.toFun (ρ (h x)) τ) τ
    rw [deriv_const_mul_field]
    exact mul_pos hm0 (hder _ _)
  · show m * ψ.toFun (ρ (h x)) 1 = _
    rw [(hspread _ (hu x hx)).1, hρK x hx, add_sub_cancel, mul_div_cancel₀ _ hm0.ne']
  · show m * ψ.toFun (ρ (h x)) (-1) = _
    rw [(hspread _ (hu x hx)).2, hρK x hx, add_sub_cancel, mul_neg, mul_div_cancel₀ _ hm0.ne']

end DefectTQFT.FRS

end
