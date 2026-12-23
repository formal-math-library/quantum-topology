/-
Intersections of small discs across a holomorphic disc with curves near this one.
-/
import Canon.Lemmas.EmbeddedContact.Index.CylinderPoint
import Canon.Lemmas.EmbeddedContact.ManyValued.FibredCoordinates
import Canon.Lemmas.EmbeddedContact.WeightedCurve.BoxCoordinates
import Canon.Lemmas.EmbeddedContact.WeightedCurve.LimitPoints
import Canon.Lemmas.Manifold.EquationFactor
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.EmbeddedContact.WeightedCurve.AcrossDiscs.Basic

/-!
# Discs across a surface

If a sequence of sets in a symplectisation tends near a point to a subset of an immersed holomorphic
disc, then all small discs across this one have, up to the sign, the same numbers of intersections
with the sets.

## Main results

* `EmbeddedContact.IsBox.intersectionSign_eq`: signs of intersections in coordinates.
* `EmbeddedContact.IsHolomorphicMap.exists_count`: the numbers of intersections.
-/

open Complex Filter Metric Set Topology FarFloer.Taubes
open scoped ContDiff ComplexConjugate Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X : M → ℝ × Space →L[ℝ] ℝ × Space} {Z : ℕ → Set (ℝ × M)}
  {c : ℕ → (ℂ → ℝ × M) → ℤ} {φ D : ℂ → ℝ × M} {w z : ℂ} {W : Set (ℂ × ℂ)} {Φ : ℂ × ℂ → ℝ × M}
  {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {q : ℂ × ℂ}

/-- The sign of an intersection with a horizontal complex line, in coordinates. -/
theorem IsBox.intersectionSign_eq (hX : IsTamedStructure α X) (hΦ : IsBox X W Φ J) (hq : q ∈ W)
    (hw : φ w = Φ q) {r : ℂ} (hr : r ≠ 0)
    (hφ : ∀ v, pairDeriv φ w v = boxDeriv Φ q (r * v, 0) ∧
      pairDeriv φ w (I * v) = X (φ w).2 (pairDeriv φ w v))
    {A : ℂ →L[ℝ] ℂ × ℂ} (hD : ∀ v, pairDeriv D z v = boxDeriv Φ q (A v))
    (hJ : 0 < (J q (0, 1)).2.im) : intersectionSign α φ D w z =
      SignType.sign ((A 1).2.re * (A I).2.im - (A 1).2.im * (A I).2.re) := by
  let B := boxDeriv Φ q
  let f : (ℂ × ℂ) [⋀^Fin 4]→ₗ[ℝ] ℝ :=
    (volumeForm α (Φ q).2).toAlternatingMap.compLinearMap (B : ℂ × ℂ →ₗ[ℝ] ℝ × Space)
  have hf (a b c d : ℂ × ℂ) : f ![a, b, c, d] = volume α (Φ q).2 ![B a, B b, B c, B d] := by
    rw [← volumeForm_apply]
    refine congrArg (volumeForm α (Φ q).2) (funext fun i => ?_)
    fin_cases i <;> rfl
  have hB : Function.Injective B := hΦ.injective_boxDeriv q hq
  have h1 : J q (1, 0) = (I, 0) := hB (by
    have h2 := (hφ r⁻¹).2
    rw [(hφ _).1, (hφ _).1, mul_inv_cancel₀ hr, mul_left_comm, mul_inv_cancel₀ hr, mul_one,
      hw] at h2
    exact (hΦ.boxDeriv_apply q hq (1, 0)).trans h2.symm)
  have h2 : 0 < f ![(1, 0), (I, 0), (0, 1), (0, I)] := by
    have h3 : 0 < volume α (Φ q).2 ![B (1, 0), X (Φ q).2 (B (1, 0)), B (0, 1),
        X (Φ q).2 (B (0, 1))] := by
      refine hX.volume_pos _ (fun h => ?_) fun a b h => ?_
      · simpa using congrArg Prod.fst (hB (h.trans (map_zero _).symm))
      · rw [← hΦ.boxDeriv_apply q hq, h1, ← map_smul, ← map_smul, ← map_add] at h
        simpa using congrArg Prod.snd (hB h)
    rw [← hΦ.boxDeriv_apply q hq, ← hΦ.boxDeriv_apply q hq, h1, ← hf] at h3
    have h4 := alternating_complex f 1 0 1 (J q (0, 1)).1 (J q (0, 1)).2
    rw [one_mul, map_one, one_re, one_im, one_mul, one_mul, zero_mul, sub_zero] at h4
    rw [h4] at h3
    exact pos_of_mul_pos_right h3 hJ.le
  have h3 := alternating_complex f r (A 1).1 (A 1).2 (A I).1 (A I).2
  rw [intersectionSign, (hφ 1).1, (hφ I).1, hD, hD, mul_one, hw]
  rw [← hf, h3, sign_mul, sign_mul, sign_pos h2, sign_pos (normSq_pos.2 hr), one_mul, mul_one]

/-- **Intersections with small discs across an immersed holomorphic disc** which contains all limits
near its centre: the numbers are equal up to the signs of the intersections. -/
theorem IsHolomorphicMap.exists_count (hX : IsTamedStructure α X)
    (hc : ∀ n, IsDiscCount (Z n) (c n)) (hφ : IsHolomorphicMap X (ball 0 1) φ)
    (hd : curveDeriv (planeMap ∅ φ) (0 : ℂ) ≠ 0)
    (hS : ∀ U ∈ 𝓝 (0 : ℂ), ∀ᶠ q in 𝓝 (φ 0), q ∈ limitSet Z → ∃ z ∈ U, φ z = q) :
    ∃ C : ℕ → ℤ, ∀ᶠ w in 𝓝 (0 : ℂ), ∀ D : ℂ → ℝ × M,
      ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ D → D 0 = φ w → intersectionSign α φ D w 0 ≠ 0 →
        ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ n in atTop,
          c n (fun z => D (s * z)) = intersectionSign α φ D w 0 * C n := by
  obtain ⟨r, Φ, J, hr0, hr1, hΦ, -, hΦφ, -, hJ⟩ := hX.toIsInvariantStructure.exists_isBox hφ.1 hd
    (hφ.2 0 (mem_ball_self one_pos)) univ_mem
  obtain ⟨Ψ, hΨ, hΨΦ⟩ := hΦ.exists_inverse isOpen_ball
  have hr : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr0.ne'
  have hb : ball (0 : ℂ × ℂ) 3 ∈ 𝓝 (0 : ℂ × ℂ) := ball_mem_nhds _ (by norm_num)
  have hΦ0 : Φ 0 = φ 0 := (hΦφ 0 (by simp)).trans (by simp)
  -- limits near the centre are in the horizontal plane
  obtain ⟨δ, hδ, hδ1, hδS⟩ : ∃ δ > 0, δ ≤ 1 ∧
      ∀ p : ℂ × ℂ, ‖p‖ ≤ δ → Φ p ∈ limitSet Z → p.2 = 0 := by
    have h1 := hS _ (ball_mem_nhds (0 : ℂ) (mul_pos three_pos hr0))
    rw [← hΦ0] at h1
    obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff_ball.1
      (((hΦ.contMDiffOn.contMDiffAt hb).continuousAt.eventually h1).and hb)
    refine ⟨min (δ / 2) 1, by positivity, min_le_right _ _, fun p hp hpZ => ?_⟩
    obtain ⟨h3, h4⟩ := h2 p (mem_ball_zero_iff.2 (by linarith [min_le_left (δ / 2) 1]))
    obtain ⟨z, hz, h5⟩ := h3 hpZ
    have h6 : ‖(r : ℂ)⁻¹ * z‖ < 3 := by
      rw [norm_mul, norm_inv, norm_real, Real.norm_of_nonneg hr0.le, inv_mul_lt_iff₀ hr0, mul_comm]
      exact mem_ball_zero_iff.1 hz
    have h7 := hΦφ _ h6
    rw [mul_inv_cancel_left₀ hr, h5] at h7
    exact (congrArg Prod.snd (hΦ.injOn (by simpa using h6) h4 h7)).symm
  -- the coordinates as a map of the whole space
  let χ : ContDiffBump (0 : ℂ × ℂ) := ⟨1, 2, one_pos, one_lt_two⟩
  let P (p : ℂ × ℂ) : ℂ × ℂ := χ p • p
  have hP : ContDiff ℝ ∞ P := χ.contDiff.smul contDiff_id
  have hP3 (p : ℂ × ℂ) : P p ∈ ball (0 : ℂ × ℂ) 3 := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg χ.nonneg]
    by_cases hp : ‖p‖ < 2
    · exact (mul_le_of_le_one_left (norm_nonneg p) χ.le_one).trans_lt (by linarith)
    · rw [χ.zero_of_le_dist (by simpa using hp)]
      simp
  have hP1 (p : ℂ × ℂ) (hp : ‖p‖ ≤ 1) : P p = p := by
    simp [P, χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hp)]
  have hΦP : ContMDiff 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (Φ ∘ P) :=
    contMDiffOn_univ.1 (hΦ.contMDiffOn.comp hP.contMDiff.contMDiffOn fun p _ => hP3 p)
  have hout {Y : Type} [TopologicalSpace Y] {A : Set Y} (hA : IsCompact A) {f : Y → ℂ × ℂ}
      (hf : Continuous f) (h : ∀ y ∈ A, ‖f y‖ ≤ δ ∧ (f y).2 ≠ 0) :
      ∀ᶠ n in atTop, ∀ y ∈ A, (Φ ∘ P) (f y) ∉ Z n := by
    refine eventually_forall_notMem_of_isCompact (f := fun y => (Φ ∘ P) (f y)) hA
      (fun y _ => (hΦP.continuous.comp hf).continuousAt) fun y hy => ?_
    have h1 : (Φ ∘ P) (f y) ∉ limitSet Z := fun h1 => by
      rw [Function.comp_apply, hP1 _ ((h y hy).1.trans hδ1)] at h1
      exact (h y hy).2 (hδS _ (h y hy).1 h1)
    simp only [limitSet, mem_ofPred_eq, not_forall, not_frequently] at h1
    obtain ⟨U, hU, h1⟩ := h1
    exact ⟨U, hU, h1⟩
  refine ⟨fun n => c n fun z => (Φ ∘ P) (0, δ * z), ?_⟩
  filter_upwards [ball_mem_nhds (0 : ℂ) (mul_pos hr0 hδ)] with w hw D hD hDw hs
  rw [mem_ball_zero_iff] at hw
  have hw1 : w ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (by nlinarith)
  have hwδ : ‖(r : ℂ)⁻¹ * w‖ < δ := by
    rwa [norm_mul, norm_inv, norm_real, Real.norm_of_nonneg hr0.le, inv_mul_lt_iff₀ hr0]
  set q : ℂ × ℂ := ((r : ℂ)⁻¹ * w, 0) with hq
  have hqδ : ‖q‖ < δ := by rwa [hq, Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)]
  have hq3 : q ∈ ball (0 : ℂ × ℂ) 3 := mem_ball_zero_iff.2 (by linarith)
  have hΦq : Φ q = φ w := by rw [hΦφ _ (by linarith), mul_inv_cancel_left₀ hr]
  have hΦn {ρ : ℝ} (hρ : ‖q‖ < ρ) (hρ3 : ρ ≤ 3) : Φ '' ball 0 ρ ∈ 𝓝 (D 0) := by
    rw [hDw, ← hΦq, ← hΦ.map_nhds isOpen_ball hq3]
    exact image_mem_map (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hρ))
  -- the disc in the coordinates
  have hG : ContDiffAt ℝ ∞ (fun z => Ψ (D z)) 0 :=
    ((hΨ.contMDiffAt (hΦn (mem_ball_zero_iff.1 hq3) le_rfl)).comp 0 (hD 0)).contDiffAt
  have hG0 : Ψ (D 0) = q := by rw [hDw, ← hΦq, hΨΦ hq3]
  have hA := (hG.differentiableAt (by simp)).hasFDerivAt
  set A := fderiv ℝ (fun z => Ψ (D z)) 0
  have hDG : D =ᶠ[𝓝 0] fun z => Φ (Ψ (D z)) := by
    filter_upwards [hD.continuous.continuousAt (hΦn (mem_ball_zero_iff.1 hq3) le_rfl)]
    rintro z ⟨p, hp, hpz⟩
    rw [← hpz, hΨΦ hp]
  have hsign := hΦ.intersectionSign_eq hX hq3 hΦq.symm (inv_ne_zero hr)
    (fun v => ⟨?_, hφ.2 w hw1 v⟩) (D := D) (z := 0) (A := A) (fun v => ?_) ?_
  · have hA0 : (A 1).2.re * (A I).2.im - (A 1).2.im * (A I).2.re ≠ 0 := fun h =>
      hs (by rw [hsign, h]; simp)
    have h1 := eventually_eq_sign_mul (c := fun n G => c n fun z => (Φ ∘ P) (G z)) hδ
      (fun H hH h2 => ?_) (fun G hG h2 => ?_) hA (by rw [hG0]) (by rwa [hG0]) hA0
    · obtain ⟨η, hη, hη1⟩ := Metric.eventually_nhds_iff_ball.1
        (hD.continuous.continuousAt (hΦn (hqδ.trans_le hδ1) (by norm_num)))
      obtain ⟨g, hg, hg2, hg1⟩ := exists_contDiff_eventuallyEq_id
        (isOpen_ball (x := (0 : ℂ)) (ε := 2)) (closedBall_subset_ball one_lt_two)
      have hg1' (z : ℂ) (hz : ‖z‖ ≤ 1) : g z = z := (hg1 z hz).self_of_nhds
      filter_upwards [h1, Ioo_mem_nhdsGT (half_pos hη)] with s h2 hs2
      have h3 (z : ℂ) : D (s * g z) ∈ Φ '' ball 0 1 := hη1 _ (mem_ball_zero_iff.2 (by
        rw [norm_mul, norm_real, Real.norm_of_nonneg hs2.1.le]
        nlinarith [mem_ball_zero_iff.1 (hg2 z), hs2.1, hs2.2, norm_nonneg (g z)]))
      have h4 := h2 (fun z => Ψ (D (s * g z))) ?_ fun z hz => by rw [hg1' z hz.le]
      · filter_upwards [h4] with n h4
        rw [hsign, ← h4]
        refine (hc n).eq_of_eqOn _ _ fun z hz => ?_
        obtain ⟨p, hp, hpz⟩ := h3 z
        have hp1 := mem_ball_zero_iff.1 hp
        simp only [Function.comp_apply]
        rw [← hpz, hΨΦ (ball_subset_ball (by norm_num) hp), hP1 p hp1.le, hpz,
          hg1' z (mem_closedBall_zero_iff.1 hz)]
      · exact contMDiff_iff_contDiff.1 (contMDiffOn_univ.1 (hΨ.comp (hD.comp
          (contDiff_const.mul hg).contMDiff).contMDiffOn fun z _ =>
            image_mono (ball_subset_ball (by norm_num)) (h3 z)))
    · have h3 := hout (isCompact_Icc.prod (isCompact_sphere (0 : ℂ) 1)) hH.continuous
        fun y hy => h2 y.1 hy.1 y.2 (mem_sphere_zero_iff_norm.1 hy.2)
      filter_upwards [h3] with n h3
      exact (hc n).eq_of_homotopy (fun y => (Φ ∘ P) (H y)) (hΦP.comp hH.contMDiff)
        fun t ht z hz => h3 (t, z) ⟨ht, mem_sphere_zero_iff_norm.2 hz⟩
    · have h3 := hout (isCompact_sphere (0 : ℂ) 1) hG.continuous
        fun y hy => h2 y (mem_sphere_zero_iff_norm.1 hy)
      filter_upwards [h3] with n h3
      exact (hc n).eq_neg (fun y => (Φ ∘ P) (G y)) (hΦP.comp hG.contMDiff)
        fun z hz => h3 z (mem_sphere_zero_iff_norm.2 hz)
  · have h1 := hΦ.pairDeriv_eq (g := fun z => ((r : ℂ)⁻¹ * z, 0)) (D := φ) (z := w)
      (isOpen_ball.mem_nhds hq3) (((hasFDerivAt_id w).const_mul (r : ℂ)⁻¹).prodMk
        (hasFDerivAt_const 0 w)) (by
        have h2 : ∀ᶠ z in 𝓝 w, ‖(r : ℂ)⁻¹ * z‖ < 3 :=
          ((continuous_const.mul continuous_id).norm.tendsto w).eventually_lt_const (by
            simpa using hwδ.trans_le (by linarith))
        filter_upwards [h2] with z hz
        rw [hΦφ _ hz, mul_inv_cancel_left₀ hr]) v
    simpa using h1
  · have h1 := hΦ.pairDeriv_eq (g := fun z => Ψ (D z))
      (by simpa [hG0] using isOpen_ball.mem_nhds hq3) hA hDG v
    simpa [hG0] using h1
  · have h1 := (norm_snd_le _).trans (hJ q hq3 (0, 1))
    have h2 := (abs_im_le_norm _).trans h1
    have h3 := abs_le.1 h2
    simp at h3
    linarith

end EmbeddedContact
