/-
The height of a diagram made equal to a model coordinate near a point of the surface.
-/
import Canon.Lemmas.Manifold.InteriorFlatChart
import Canon.Lemmas.Sutured.DiagramOfField.SuturedFlow
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.BirthFlatCoord
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Flattening the height at a point of the surface

When in an interior chart the negative side of a gradient-like height is that of the model
without critical points, the height is changed on a small ball about a point of level zero to a
positive multiple of the model, keeping the field gradient-like and the three signs.

## Main results

* `Sutured.Moves.sign_reading`: the chart reads all three signs of the height;
* `Sutured.Moves.exists_flattened`: the changed height.
-/

open Set Filter Function Metric Real Canon Canon.BirthModel Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace Sutured.Moves

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- The rate along a field of a function read in a chart. -/
theorem mfderiv_apply_reading (Φ : PartialDiffeomorph (𝓡∂ 3) (𝓡 3) M Space ∞)
    {w : ∀ q : M, TangentSpace (𝓡∂ 3) q} {f : M → ℝ} {F : Space → ℝ} {q : M} (hq : q ∈ Φ.source)
    (hF : DifferentiableAt ℝ F (Φ q)) (hfF : f =ᶠ[𝓝 q] F ∘ Φ) :
    (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f q (w q)) =
      fderiv ℝ F (Φ q) (flatRead Φ w (Φ q)) := by
  rw [hfF.mfderiv_eq, mfderiv_comp q hF.hasFDerivAt.hasMFDerivAt.mdifferentiableAt
    (Φ.mdifferentiableAt (by simp) hq), flatRead_apply w hq]
  show mfderiv 𝓘(ℝ, Space) 𝓘(ℝ, ℝ) F (Φ q) (mfderiv (𝓡∂ 3) (𝓡 3) Φ q (w q)) = _
  rw [mfderiv_eq_fderiv]
  rfl

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- A smooth function reads smoothly in a chart. -/
theorem contDiffAt_reading (Φ : PartialDiffeomorph (𝓡∂ 3) (𝓡 3) M Space ∞) {f : M → ℝ}
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f) {z : Space} (hz : z ∈ Φ.target) :
    ContDiffAt ℝ ∞ (fun x => f (Φ.symm x)) z :=
  contMDiffAt_iff_contDiffAt.1 ((hf _).comp z
    (Φ.symm.contMDiffOn.contMDiffAt (Φ.open_target.mem_nhds hz)))

variable [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M} {γ : SuturedManifold o}
  {d : ℕ} {w : ∀ q : M, TangentSpace (𝓡∂ 3) q} {f : M → ℝ} {a b : Fin d → M}
  {Φ : PartialDiffeomorph (𝓡∂ 3) (𝓡 3) M Space ∞}

/-- At a point of level zero of the chart the height read there increases along the field. -/
theorem fderiv_reading_pos (hgl : IsGradientLike γ w f a b) {z : Space} (hz : z ∈ Φ.target)
    (h0 : f (Φ.symm z) = 0) :
    0 < fderiv ℝ (fun x => f (Φ.symm x)) z (flatRead Φ w z) := by
  have hq : Φ.symm z ∈ Φ.source := Φ.map_target' hz
  have e : Φ (Φ.symm z) = z := Φ.right_inv' hz
  have hw : w (Φ.symm z) ≠ 0 := fun h => by
    rcases (hgl.2.2.2.1 _).1 h with ⟨i, hi⟩ | ⟨j, hj⟩
    · have := (hgl.2.2.2.2.1 i).2
      rw [hi, h0] at this; exact lt_irrefl _ this
    · have := (hgl.2.2.2.2.2.1 j).2
      rw [hj, h0] at this; exact lt_irrefl _ this
  have h := mfderiv_apply_reading Φ (w := w) (f := f) hq
    (e.symm ▸ (contDiffAt_reading Φ hgl.2.1 hz).differentiableAt (by simp)) (by
      filter_upwards [Φ.open_source.mem_nhds hq] with x hx
      exact (congrArg f (Φ.left_inv' hx)).symm)
  rw [e] at h
  exact h ▸ hgl.mfderiv_pos hw (by rw [h0]; norm_num)

/-- A chart that reads the negative side of a gradient-like height as that of the model reads all
three signs. -/
theorem sign_reading (hgl : IsGradientLike γ w f a b)
    (hsign : ∀ z ∈ Φ.target, f (Φ.symm z) < 0 ↔ flat 1 (-1) z < 0) {z : Space}
    (hz : z ∈ Φ.target) : f (Φ.symm z) = 0 ↔ flat 1 (-1) z = 0 := by
  set G := fun x => f (Φ.symm x)
  have hGc : ContinuousAt G z := (contDiffAt_reading Φ hgl.2.1 hz).continuousAt
  constructor
  · intro h0
    rcases lt_trichotomy (flat 1 (-1) z) 0 with h | h | h
    · exact absurd ((hsign z hz).2 h) fun hneg => hneg.ne h0
    · exact h
    exfalso
    have hd : HasDerivAt (fun t : ℝ => G (z + t • flatRead Φ w z))
        (fderiv ℝ G z (flatRead Φ w z)) 0 := by
      refine ((contDiffAt_reading Φ hgl.2.1 hz).differentiableAt
        (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 ?_ (by simp)
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (flatRead Φ w z)).const_add z
    have hev : ∀ᶠ t : ℝ in 𝓝 0, 0 ≤ G (z + t • flatRead Φ w z) := by
      have hc : ContinuousAt (fun t : ℝ => z + t • flatRead Φ w z) 0 := by fun_prop
      have hmem : ∀ᶠ x in 𝓝 z, x ∈ Φ.target ∧ 0 < flat 1 (-1) x :=
        (Φ.open_target.eventually_mem hz).and
          ((contDiff_flat 1 (-1)).continuous.continuousAt.eventually (eventually_gt_nhds h))
      filter_upwards [(show Tendsto _ _ (𝓝 z) by simpa using hc.tendsto).eventually hmem] with t ht
      exact le_of_not_gt fun hn => ht.2.not_gt ((hsign _ ht.1).1 hn)
    have hmin : IsLocalMin (fun t : ℝ => G (z + t • flatRead Φ w z)) 0 := by
      filter_upwards [hev] with t ht
      show G (z + (0 : ℝ) • flatRead Φ w z) ≤ _
      rw [zero_smul, add_zero]
      exact h0.le.trans ht
    exact (fderiv_reading_pos hgl hz h0).ne' (hmin.hasDerivAt_eq_zero hd)
  · intro h0
    refine le_antisymm (le_of_not_gt fun hpos => ?_)
      (le_of_not_gt fun hn => (h0 ▸ (hsign z hz).1 hn).ne rfl)
    have hc : Continuous fun t : ℝ =>
        (flatCoord 1 (-1)).symm (flatCoord 1 (-1) z + t • EuclideanSpace.single 0 (1 : ℝ)) :=
      (flatCoord 1 (-1)).symm.continuous.comp (by fun_prop)
    have hev : ∀ᶠ x in 𝓝 z, x ∈ Φ.target ∧ 0 < G x :=
      (Φ.open_target.eventually_mem hz).and (hGc.eventually (eventually_gt_nhds hpos))
    obtain ⟨t, ⟨htt, htG⟩, ht⟩ := (((show Tendsto _ (𝓝 (0 : ℝ)) (𝓝 z) by
      simpa using hc.tendsto 0).eventually hev).filter_mono nhdsWithin_le_nhds |>.and
        (self_mem_nhdsWithin (s := Iio (0 : ℝ)))).exists
    have hflat : flat 1 (-1) ((flatCoord 1 (-1)).symm
        (flatCoord 1 (-1) z + t • EuclideanSpace.single 0 (1 : ℝ))) = t := by
      rw [← flatCoord_apply_zero, Homeomorph.apply_symm_apply, PiLp.add_apply,
        flatCoord_apply_zero, h0]
      simp
    exact htG.not_gt ((hsign _ htt).2 (by rw [hflat]; exact ht))

/-- At a point of level zero the differential of the height read in the chart is a positive
multiple of that of the model. -/
theorem exists_fderiv_reading_eq (hgl : IsGradientLike γ w f a b)
    (hsign : ∀ z ∈ Φ.target, f (Φ.symm z) < 0 ↔ flat 1 (-1) z < 0) {z₀ : Space}
    (hz₀ : z₀ ∈ Φ.target) (h0 : flat 1 (-1) z₀ = 0) :
    ∃ k : ℝ, 0 < k ∧
      fderiv ℝ (fun x => f (Φ.symm x)) z₀ = k • fderiv ℝ (flat 1 (-1)) z₀ := by
  classical
  set G := fun x => f (Φ.symm x)
  set L : Space → ℝ := flat 1 (-1)
  set T := flatCoord 1 (-1)
  have hL : ContDiff ℝ ∞ L := contDiff_flat 1 (-1)
  have hG : ∀ z ∈ Φ.target, ContDiffAt ℝ ∞ G z := fun z hz => contDiffAt_reading Φ hgl.2.1 hz
  have hG0 : G z₀ = 0 := (sign_reading hgl hsign hz₀).2 h0
  set W := flatRead Φ w
  have hWG : 0 < fderiv ℝ G z₀ (W z₀) := fderiv_reading_pos hgl hz₀ hG0
  -- the two differentials at the point are proportional
  have hker : ∀ v : Space, fderiv ℝ L z₀ v = 0 → fderiv ℝ G z₀ v = 0 := by
    intro v hv
    set e := fderiv ℝ T z₀ v
    have hTd := ((contDiff_flatCoord 1 (-1)).differentiable (by simp) z₀).hasFDerivAt
    have hT'd := ((contDiff_flatCoord_symm 1 (-1)).differentiable (by simp) (T z₀)).hasFDerivAt
    have hid : fderiv ℝ T.symm (T z₀) e = v := by
      have h := (hT'd.comp z₀ hTd).fderiv
      rw [show (T.symm : Space → Space) ∘ T = id from funext T.symm_apply_apply, fderiv_id] at h
      exact (DFunLike.congr_fun h v).symm
    have he0 : e 0 = 0 := by
      have h := ((EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ).hasFDerivAt.comp z₀ hTd).fderiv
      rw [show ((EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ) : Space → ℝ) ∘ T = L from
        funext fun x => flatCoord_apply_zero x] at h
      rw [h] at hv
      exact hv
    have hcurve : HasDerivAt (fun t : ℝ => T.symm (T z₀ + t • e)) v 0 := by
      rw [← hid]
      exact hT'd.comp_hasDerivAt_of_eq 0
        (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add (T z₀)) (by simp)
    have hd : HasDerivAt (fun t : ℝ => G (T.symm (T z₀ + t • e))) (fderiv ℝ G z₀ v) 0 :=
      ((hG z₀ hz₀).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hcurve
        (by simp)
    refine hd.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
    filter_upwards [hcurve.continuousAt.eventually
      (Φ.open_target.eventually_mem (by simpa using hz₀))] with t ht
    refine (sign_reading hgl hsign ht).2 ?_
    have h2 : L (T.symm (T z₀ + t • e)) = (T z₀ + t • e) 0 := by
      conv_rhs => rw [← T.apply_symm_apply (T z₀ + t • e)]
      exact (flatCoord_apply_zero _).symm
    show L _ = 0
    rw [h2, PiLp.add_apply, PiLp.smul_apply, he0, smul_zero, add_zero]
    exact (flatCoord_apply_zero z₀).trans h0
  have hWL : fderiv ℝ L z₀ (W z₀) ≠ 0 := fun h => hWG.ne' (hker _ h)
  set k := fderiv ℝ G z₀ (W z₀) / fderiv ℝ L z₀ (W z₀) with hk
  have hGL : fderiv ℝ G z₀ = k • fderiv ℝ L z₀ := by
    refine ContinuousLinearMap.ext fun v => ?_
    have h := hker (v - (fderiv ℝ L z₀ v / fderiv ℝ L z₀ (W z₀)) • W z₀) (by
      rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hWL, sub_self])
    rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h
    rw [h, smul_apply, smul_eq_mul, hk]
    ring
  have hkpos : 0 < k := by
    by_contra! hk0
    set e : Space := EuclideanSpace.single 0 (1 : ℝ)
    have hcurve : HasDerivAt (fun t : ℝ => T.symm (T z₀ + t • e))
        (fderiv ℝ T.symm (T z₀) e) 0 :=
      ((contDiff_flatCoord_symm 1 (-1)).differentiable (by simp)
        (T z₀)).hasFDerivAt.comp_hasDerivAt_of_eq 0
        (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add (T z₀)) (by simp)
    have hLt : ∀ t : ℝ, L (T.symm (T z₀ + t • e)) = t := fun t => by
      rw [show L _ = (T (T.symm (T z₀ + t • e))) 0 from (flatCoord_apply_zero _).symm,
        T.apply_symm_apply]
      rw [PiLp.add_apply, show T z₀ 0 = 0 from (flatCoord_apply_zero z₀).trans h0]
      simp [e]
    have hL1 : fderiv ℝ L z₀ (fderiv ℝ T.symm (T z₀) e) = 1 :=
      (((hL.differentiable (by simp) z₀).hasFDerivAt.comp_hasDerivAt_of_eq 0 hcurve
        (by simp)).congr_of_eventuallyEq (Eventually.of_forall fun t => (hLt t).symm)).unique
          (hasDerivAt_id 0)
    have hd : HasDerivAt (fun t : ℝ => G (T.symm (T z₀ + t • e))) k 0 := by
      refine (((hG z₀ hz₀).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hcurve
        (by simp)).congr_deriv ?_
      rw [hGL, smul_apply, hL1, smul_eq_mul, mul_one]
    rcases hk0.lt_or_eq with hk0 | hk0
    · have hne := (hd.tendsto_slope).eventually (eventually_lt_nhds hk0)
      obtain ⟨t, ⟨ht1, ht2⟩, ht⟩ := (((hne.filter_mono (nhdsWithin_mono (0 : ℝ) (s := Iio 0) (t := {(0 : ℝ)}ᶜ) fun t (ht : t < 0) => ne_of_lt ht)).and
        ((hcurve.continuousAt.eventually (Φ.open_target.eventually_mem
          (by simpa using hz₀))).filter_mono nhdsWithin_le_nhds)).and
            (self_mem_nhdsWithin (s := Iio (0 : ℝ)))).exists
      have hneg : G (T.symm (T z₀ + t • e)) < 0 := (hsign _ ht2).2 (by rw [hLt]; exact ht)
      rw [slope_def_field] at ht1
      simp only [zero_smul, add_zero, T.symm_apply_apply, hG0, sub_zero] at ht1
      exact (div_pos_of_neg_of_neg hneg ht).not_gt ht1
    · rw [hk0, zero_smul] at hGL
      rw [hGL] at hWG
      simp at hWG
  exact ⟨k, hkpos, hGL⟩

/-- Two functions with the same signs and proportional differentials at a common zero are
blended on a small ball, keeping the signs and the increase along a field. -/
theorem exists_blend {O : Set Space} (hO : IsOpen O) {G L : Space → ℝ} {W : Space → Space}
    {z₀ : Space} {k : ℝ} (hz₀ : z₀ ∈ O) (hG : ∀ z ∈ O, ContDiffAt ℝ ∞ G z)
    (hL : ContDiff ℝ ∞ L) (hG0 : G z₀ = 0) (h0 : L z₀ = 0) (hkpos : 0 < k)
    (hGL : fderiv ℝ G z₀ = k • fderiv ℝ L z₀) (hcont : ContinuousAt W z₀)
    (hWG : 0 < fderiv ℝ G z₀ (W z₀)) (hsign : ∀ z ∈ O, G z < 0 ↔ L z < 0)
    (hzero : ∀ z ∈ O, G z = 0 ↔ L z = 0) (hGb' : ∀ z ∈ O, G z ∈ Icc (-1 : ℝ) 1) :
    ∃ (F : Space → ℝ) (R : ℝ), 0 < R ∧ closedBall z₀ R ⊆ O ∧
      (∀ z ∈ O, ContDiffAt ℝ ∞ F z) ∧ (∀ z ∉ closedBall z₀ R, F z = G z) ∧
      (∀ z ∈ ball z₀ (R / 2), F z = k * L z) ∧
      ∀ z ∈ closedBall z₀ R, (F z < 0 ↔ G z < 0) ∧ (F z = 0 ↔ G z = 0) ∧ |F z| ≤ 1 ∧
        0 < fderiv ℝ F z (W z) := by
  set E := fun x => k * L x - G x
  have hE : ∀ z ∈ O, ContDiffAt ℝ ∞ E z := fun z hz =>
    (contDiffAt_const.mul hL.contDiffAt).sub (hG z hz)
  have hE1 : fderiv ℝ E z₀ = 0 := by
    rw [show E = fun x => (k • L) x - G x from rfl, fderiv_fun_sub
      ((hL.differentiable (by simp) z₀).const_smul k) ((hG z₀ hz₀).differentiableAt (by simp)),
      fderiv_const_smul (hL.differentiable (by simp) z₀), hGL, sub_self]
  obtain ⟨C, hC0, hC⟩ : ∃ C : ℝ, 0 < C ∧ ∀ᶠ z in 𝓝 z₀, ‖W z‖ < C :=
    ⟨‖W z₀‖ + 1, by positivity, hcont.norm.eventually (eventually_lt_nhds (lt_add_one _))⟩
  have hWc : ∀ᶠ z in 𝓝 z₀, fderiv ℝ G z₀ (W z₀) / 2 < fderiv ℝ G z (W z) :=
    (((hG z₀ hz₀).continuousAt_fderiv (by simp)).clm_apply hcont).eventually
      (eventually_gt_nhds (half_lt_self hWG))
  set χ₀ : ContDiffBump (0 : Space) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨B, hB0, hB⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖fderiv ℝ (χ₀ : Space → ℝ) x‖ ≤ B := by
    obtain ⟨B, hB⟩ := ((χ₀.contDiff (n := 1)).continuous_fderiv
      one_ne_zero).bounded_above_of_compact_support (χ₀.hasCompactSupport.fderiv ℝ)
    exact ⟨max B 0, le_max_right _ _, fun x => (hB x).trans (le_max_left _ _)⟩
  set m := fderiv ℝ G z₀ (W z₀) / 2
  have hm : 0 < m := half_pos hWG
  set ε := m / (2 * (B + 1) * C + 1) with hεdef
  have hε : 0 < ε := by positivity
  have hεb : (2 * B + 1) * C * ε < m := by
    have h : (2 * B + 1) * C < 2 * (B + 1) * C + 1 := by nlinarith
    calc (2 * B + 1) * C * ε < (2 * (B + 1) * C + 1) * ε := mul_lt_mul_of_pos_right h hε
      _ = m := by rw [hεdef]; field_simp
  have hEsmall : ∀ᶠ z in 𝓝 z₀, z ∈ O ∧ ‖E z‖ ≤ ε * ‖z - z₀‖ ∧ ‖fderiv ℝ E z‖ ≤ ε ∧
      ‖W z‖ < C ∧ m < fderiv ℝ G z (W z) ∧ |k * L z| < 1 := by
    refine (hO.eventually_mem hz₀).and (Filter.Eventually.and ?_ (Filter.Eventually.and
      ?_ (hC.and (hWc.and ?_))))
    · have h := ((hE z₀ hz₀).differentiableAt (by simp)).hasFDerivAt.isLittleO.def hε
      filter_upwards [h] with z hz
      simpa [hE1, E, hG0, show L z₀ = 0 from h0] using hz
    · exact (((hE z₀ hz₀).continuousAt_fderiv (by simp)).norm.eventually
        (eventually_lt_nhds (show ‖fderiv ℝ E z₀‖ < ε by rw [hE1, norm_zero]; exact hε))).mono fun z hz => hz.le
    · exact (continuous_const.mul hL.continuous).abs.continuousAt.eventually
        (eventually_lt_nhds (by simp [h0]))
  obtain ⟨R, hR, hball⟩ := nhds_basis_closedBall.mem_iff.1 hEsmall
  set r := R / 2
  have hr : 0 < r := half_pos hR
  set χ : Space → ℝ := fun z => χ₀ (r⁻¹ • (z - z₀))
  have hχ : ContDiff ℝ ∞ χ :=
    χ₀.contDiff.comp ((contDiff_id.sub contDiff_const).const_smul r⁻¹)
  have hKt : closedBall z₀ R ⊆ O := fun z hz => (hball hz).1
  set F : Space → ℝ := fun z => G z + χ z * E z
  -- in the ball the new height is between the old one and the multiple of the model
  have hbetween : ∀ z ∈ closedBall z₀ R, (F z < 0 ↔ G z < 0) ∧ (F z = 0 ↔ G z = 0) ∧
      |F z| ≤ 1 := fun z hz => by
    have h1 : G z < 0 ↔ L z < 0 := (hsign z (hKt hz))
    have h2 : G z = 0 ↔ L z = 0 := hzero z (hKt hz)
    obtain ⟨hχ1, hχ2⟩ : 0 ≤ χ z ∧ χ z ≤ 1 := ⟨χ₀.nonneg, χ₀.le_one⟩
    have hkL : |k * L z| < 1 := (hball hz).2.2.2.2.2
    have hGb := hGb' z (hKt hz)
    have e : F z = (1 - χ z) * G z + χ z * (k * L z) := by simp only [F, E]; ring
    obtain ⟨hk1, hk2⟩ := abs_lt.1 hkL
    refine ⟨?_, ?_, abs_le.2 ⟨?_, ?_⟩⟩
    · rcases lt_trichotomy (L z) 0 with hl | hl | hl
      · have hg1 := h1.2 hl
        have : k * L z < 0 := mul_neg_of_pos_of_neg hkpos hl
        simp only [hg1, iff_true, e]
        rcases hχ1.lt_or_eq with h' | h'
        · nlinarith
        · rw [← h']; simpa using hg1
      · rw [e, h2.2 hl, hl]; simp
      · have hg1 : 0 < G z := lt_of_le_of_ne (le_of_not_gt fun h => (h1.1 h).not_gt hl)
          fun h => hl.ne' (h2.1 h.symm)
        have : 0 < k * L z := mul_pos hkpos hl
        simp only [hg1.not_gt, iff_false, not_lt, e]
        nlinarith
    · rcases lt_trichotomy (L z) 0 with hl | hl | hl
      · have hg1 := h1.2 hl
        have : k * L z < 0 := mul_neg_of_pos_of_neg hkpos hl
        simp only [hg1.ne, iff_false, e]
        refine ne_of_lt ?_
        rcases hχ1.lt_or_eq with h' | h'
        · nlinarith
        · rw [← h']; simpa using hg1
      · rw [e, h2.2 hl, hl]; simp
      · have hg1 : 0 < G z := lt_of_le_of_ne (le_of_not_gt fun h => (h1.1 h).not_gt hl)
          fun h => hl.ne' (h2.1 h.symm)
        have : 0 < k * L z := mul_pos hkpos hl
        simp only [hg1.ne', iff_false, e]
        refine ne_of_gt ?_
        rcases hχ1.lt_or_eq with h' | h'
        · nlinarith
        · rw [← h']; simpa using hg1
    · rw [e]; nlinarith [hGb.1]
    · rw [e]; nlinarith [hGb.2]
  refine ⟨F, R, hR, hKt, fun z hz => (hG z hz).add (hχ.contDiffAt.mul (hE z hz)),
    fun z hz => ?_, fun z hz => ?_, fun z hmem => ⟨(hbetween z hmem).1, (hbetween z hmem).2.1,
      (hbetween z hmem).2.2, ?_⟩⟩
  · have hχ0 : χ z = 0 := by
      refine χ₀.zero_of_le_dist ?_
      rw [mem_closedBall, not_le, dist_eq_norm] at hz
      rw [dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_eq_div,
        le_div_iff₀ hr]
      show 2 * r ≤ ‖z - z₀‖
      simp only [r]; linarith
    simp only [F, hχ0, zero_mul, add_zero]
  · have hχz : χ z = 1 := χ₀.one_of_mem_closedBall (by
      rw [mem_closedBall, dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg hr.le,
        inv_mul_eq_div, div_le_iff₀ hr]
      rw [mem_ball, dist_eq_norm] at hz
      show ‖z - z₀‖ ≤ 1 * r
      simp only [r]; linarith)
    simp only [F, E, hχz]; ring
  · obtain ⟨hzt, hE0, hE1', hW, hGm, -⟩ := hball hmem
    have hder : fderiv ℝ F z (W z) = fderiv ℝ G z (W z) + χ z * fderiv ℝ E z (W z) +
        E z * fderiv ℝ χ z (W z) := by
      rw [show F = fun x => G x + χ x * E x from rfl, fderiv_fun_add
        ((hG z hzt).differentiableAt (by simp))
        ((hχ.differentiable (by simp) z).fun_mul ((hE z hzt).differentiableAt (by simp))),
        fderiv_fun_mul (hχ.differentiable (by simp) z) ((hE z hzt).differentiableAt (by simp))]
      simp
      ring
    rw [hder]
    have h1 : |χ z * fderiv ℝ E z (W z)| ≤ ε * C := by
      rw [abs_mul, abs_of_nonneg χ₀.nonneg]
      refine (mul_le_of_le_one_left (abs_nonneg _) χ₀.le_one).trans ?_
      exact ((fderiv ℝ E z).le_opNorm (W z)).trans (mul_le_mul hE1' hW.le (norm_nonneg _) hε.le)
    have h2 : |E z * fderiv ℝ χ z (W z)| ≤ 2 * B * (ε * C) := by
      have hχd : ‖fderiv ℝ χ z‖ ≤ B * r⁻¹ := by
        have h := ((χ₀.contDiff (n := 1)).differentiable (by simp)
          (r⁻¹ • (z - z₀))).hasFDerivAt.comp z
            (((hasFDerivAt_id (𝕜 := ℝ) z).sub_const z₀).const_smul r⁻¹)
        rw [show fderiv ℝ χ z = _ from h.fderiv]
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul (hB _) ?_ (norm_nonneg _) hB0)
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le]
        exact mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le
      rw [mem_closedBall, dist_eq_norm] at hmem
      rw [abs_mul]
      calc |E z| * |fderiv ℝ χ z (W z)| ≤ (ε * R) * (B * r⁻¹ * C) :=
            mul_le_mul (hE0.trans (mul_le_mul_of_nonneg_left hmem hε.le))
              (((fderiv ℝ χ z).le_opNorm _).trans (mul_le_mul hχd hW.le (norm_nonneg _)
                (by positivity))) (abs_nonneg _) (by positivity)
        _ = 2 * B * (ε * C) := by simp only [r]; field_simp
    nlinarith [abs_le.1 h1, abs_le.1 h2]

/-- **The height is flattened at a point of level zero.** -/
theorem exists_flattened (hgl : IsGradientLike γ w f a b)
    (hsign : ∀ z ∈ Φ.target, f (Φ.symm z) < 0 ↔ flat 1 (-1) z < 0) {z₀ : Space}
    (hz₀ : z₀ ∈ Φ.target) (h0 : flat 1 (-1) z₀ = 0) :
    ∃ (g : M → ℝ) (k : ℝ) (N : Set Space), IsGradientLike γ w g a b ∧ 0 < k ∧ IsOpen N ∧
      z₀ ∈ N ∧ N ⊆ Φ.target ∧ (∀ z ∈ N, g (Φ.symm z) = k * flat 1 (-1) z) ∧
      (∀ q, g q < 0 ↔ f q < 0) ∧ (∀ q, g q = 0 ↔ f q = 0) ∧
      g =ᶠ[𝓝ˢ ((𝓡∂ 3).boundary M)] f := by
  classical
  obtain ⟨k, hkpos, hGL⟩ := exists_fderiv_reading_eq hgl hsign hz₀ h0
  have hG0 : f (Φ.symm z₀) = 0 := (sign_reading hgl hsign hz₀).2 h0
  have hcont : ContinuousAt (flatRead Φ w) z₀ :=
    (continuousOn_flatRead (Φ := Φ) (s := Φ.source) subset_rfl
      (hgl.1.continuous.continuousOn)).continuousAt
      (inter_mem (Φ.open_target.mem_nhds hz₀)
        ((Φ.symm.contMDiffOn.continuousOn.continuousAt
          (Φ.open_target.mem_nhds hz₀)).preimage_mem_nhds
            (Φ.open_source.mem_nhds (Φ.map_target' hz₀))))
  obtain ⟨F, R, hR, hKt, hF, hFout, hFin, hbetween⟩ := exists_blend Φ.open_target hz₀
    (fun z hz => contDiffAt_reading Φ hgl.2.1 hz) (contDiff_flat 1 (-1)) hG0 h0 hkpos hGL hcont
    (fderiv_reading_pos hgl hz₀ hG0) hsign (fun z hz => sign_reading hgl hsign hz)
    fun z _ => hgl.2.2.2.2.2.2.1.1 (Φ.symm z)
  set K := Φ.symm '' closedBall z₀ R
  have hKc : IsCompact K :=
    (isCompact_closedBall z₀ R).image_of_continuousOn (Φ.symm.contMDiffOn.continuousOn.mono hKt)
  have hKs : K ⊆ Φ.source := fun q ⟨z, hz, hzq⟩ => hzq ▸ Φ.map_target' (hKt hz)
  set g : M → ℝ := fun q => if q ∈ Φ.source then F (Φ q) else f q
  have hgout : ∀ q ∉ K, g q = f q := fun q hq => by
    simp only [g]
    split_ifs with hqs
    · rw [hFout _ fun h => hq ⟨Φ q, h, Φ.left_inv' hqs⟩]
      exact congrArg f (Φ.left_inv' hqs)
    · rfl
  have hgF : ∀ q ∈ Φ.source, g =ᶠ[𝓝 q] F ∘ Φ := fun q hq => by
    filter_upwards [Φ.open_source.mem_nhds hq] with x hx
    simp only [g, if_pos hx, comp_apply]
  have hgs : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ g := fun q => by
    by_cases hq : q ∈ Φ.source
    · exact (((hF _ (Φ.map_source' hq)).contMDiffAt).comp q
        (Φ.contMDiffOn.contMDiffAt (Φ.open_source.mem_nhds hq))).congr_of_eventuallyEq (hgF q hq)
    · exact (hgl.2.1 q).congr_of_eventuallyEq (eventually_of_mem
        (hKc.isClosed.isOpen_compl.mem_nhds fun h => hq (hKs h)) hgout)
  have hgK : ∀ q ∈ K, g q = F (Φ q) ∧ f q = f (Φ.symm (Φ q)) ∧ Φ q ∈ closedBall z₀ R := by
    rintro _ ⟨z, hz, rfl⟩
    have e : Φ (Φ.symm z) = z := Φ.right_inv' (hKt hz)
    exact ⟨(hgF _ (Φ.map_target' (hKt hz))).self_of_nhds, by rw [e], e.symm ▸ hz⟩
  have hint : K ⊆ (𝓡∂ 3).interior M := fun q hq => isInteriorPoint_of_mem_flat_source (hKs hq)
  have hbd : ∀ q ∈ (𝓡∂ 3).boundary M, q ∉ K := fun q hq h =>
    ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint q).1 (hint h) hq
  have hsg : ∀ q, (g q < 0 ↔ f q < 0) ∧ (g q = 0 ↔ f q = 0) := fun q => by
    by_cases hq : q ∈ K
    · obtain ⟨e1, e2, hmem⟩ := hgK q hq
      rw [e1, e2]
      exact ⟨(hbetween _ hmem).1, (hbetween _ hmem).2.1⟩
    · rw [hgout q hq]; exact ⟨Iff.rfl, Iff.rfl⟩
  obtain ⟨hw, -, hinj, hzero, hlz, huz, ⟨hrange, hminus, hplus, hsut⟩, hinc, hbv⟩ := id hgl
  refine ⟨g, k, ball z₀ (R / 2), ⟨hw, hgs, hinj, hzero, fun i => ⟨(hlz i).1, (hsg _).1.2 (hlz i).2⟩,
    fun j => ⟨(huz j).1, ?_⟩, ⟨fun q => ?_, fun q hq => ?_, fun q hq => ?_, fun i z => ?_⟩,
    fun q hq hwq => ?_, hbv⟩, hkpos, isOpen_ball, mem_ball_self (half_pos hR),
    fun z hz => hKt (ball_subset_closedBall (ball_subset_ball (half_le_self hR.le) hz)),
    fun z hz => ?_, fun q => (hsg q).1, fun q => (hsg q).2, ?_⟩
  · exact lt_of_le_of_ne (le_of_not_gt fun h => ((hsg _).1.1 h).not_gt (huz j).2)
      fun h => (huz j).2.ne' ((hsg _).2.1 h.symm)
  · by_cases hq : q ∈ K
    · obtain ⟨e1, -, hmem⟩ := hgK q hq
      rw [e1]; exact abs_le.1 (hbetween _ hmem).2.2.1
    · rw [hgout q hq]; exact hrange q
  · rw [hgout q (hbd q (by rw [γ.boundary_eq]; exact Or.inl (Or.inl (Or.inr hq))))]
    exact hminus q hq
  · rw [hgout q (hbd q (by rw [γ.boundary_eq]; exact Or.inl (Or.inl (Or.inl hq))))]
    exact hplus q hq
  · show g (γ.collar i (z, 0)) = 0
    rw [hgout _ (hbd _ (γ.collar_subset i ⟨(z, 0), rfl⟩))]
    exact hsut i z
  · by_cases hqK : q ∈ K
    · obtain ⟨-, -, hmem⟩ := hgK q hqK
      have hqs := hKs hqK
      rw [mfderiv_apply_reading Φ hqs ((hF _ (Φ.map_source' hqs)).differentiableAt (by simp))
        (hgF q hqs)]
      exact (hbetween _ hmem).2.2.2
    · have hev : g =ᶠ[𝓝 q] f :=
        eventually_of_mem (hKc.isClosed.isOpen_compl.mem_nhds hqK) hgout
      rw [hev.mfderiv_eq]
      exact hinc q hq hwq
  · have hzR : z ∈ closedBall z₀ R :=
      ball_subset_closedBall (ball_subset_ball (half_le_self hR.le) hz)
    have e : Φ (Φ.symm z) = z := Φ.right_inv' (hKt hzR)
    rw [(hgF (Φ.symm z) (Φ.map_target' (hKt hzR))).self_of_nhds, comp_apply, e]
    exact hFin z hz
  · refine eventually_nhdsSet_iff_forall.2 fun q hq => ?_
    exact eventually_of_mem (hKc.isClosed.isOpen_compl.mem_nhds (hbd q hq)) hgout

end Sutured.Moves

end
