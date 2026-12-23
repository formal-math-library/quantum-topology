/-
Tangent directions of curves near their limit.
-/
import Canon.Lemmas.Analysis.HolomorphicDisc.Direction
import Canon.Lemmas.EmbeddedContact.Nearby.AcrossLimit
import Canon.Lemmas.EmbeddedContact.Nearby.TangentCount
import Canon.Lemmas.EmbeddedContact.WeightedCurve.BoxStructures

/-!
# Tangent directions near a limit of curves

A sequence of curves in a symplectisation tends near a point to an immersed holomorphic disc with
multiplicity one.  Then the curves are near this point nearly tangent to the disc: a small
holomorphic disc in another direction meets them once, but a tangent disc meets them at least twice.

## Main results

* `EmbeddedContact.IsBox.exists_forall_eventually_norm_snd_lt`: the directions in coordinates in
  which the limit is a plane.
-/

open Complex Filter Manifold3 Metric Set Topology FarFloer.Taubes
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

set_option maxSynthPendingDepth 3 in
/-- **Small holomorphic discs** with a given point and direction. -/
theorem exists_forall_exists_smallDisc {η : ℝ} (hη : 0 < η) : ∃ ε > 0,
    ∀ (J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ) (l : ℝ), 0 < l → ContDiffOn ℝ ∞ J (ball 0 (2 * l)) →
      (∀ p ∈ ball (0 : ℂ × ℂ) (2 * l), (∀ w, J p (J p w) = -w ∧ ‖J p w - I • w‖ ≤ ε * ‖w‖) ∧
        l * ‖fderiv ℝ J p‖ ≤ ε) → ∀ q ∈ ball (0 : ℂ × ℂ) l, ∀ e : ℂ × ℂ, ‖e‖ = 1 →
          ∃ G : ℂ → ℂ × ℂ, ContDiff ℝ ∞ G ∧ G 0 = q ∧ fderiv ℝ G 0 1 = (l / 4) • e ∧
            ∀ z, ‖z‖ < 2 → fderiv ℝ G z I = J (G z) (fderiv ℝ G z 1) ∧
              ∀ h, ‖fderiv ℝ G z h - (l / 4) • h • e‖ ≤ l / 4 * η * ‖h‖ := by
  obtain ⟨ε, hε, h1⟩ := exists_forall_exists_disc hη
  refine ⟨ε, hε, fun J l hl hJ hJε q hq e he => ?_⟩
  have hb (p : ℂ × ℂ) (hp : p ∈ ball (0 : ℂ × ℂ) 2) : l • p ∈ ball (0 : ℂ × ℂ) (2 * l) := by
    rw [mem_ball_zero_iff] at hp ⊢
    rw [norm_smul, Real.norm_of_nonneg hl.le]
    nlinarith
  have hJ1 (p : ℂ × ℂ) (hp : p ∈ ball (0 : ℂ × ℂ) 2) : ‖fderiv ℝ (fun p => J (l • p)) p‖ ≤ ε := by
    have h2 := ((hJ.contDiffAt (isOpen_ball.mem_nhds (hb p hp))).differentiableAt
      (by simp)).hasFDerivAt.comp p ((hasFDerivAt_id (𝕜 := ℝ) p).const_smul l)
    rw [show fderiv ℝ (fun p => J (l • p)) p = l • fderiv ℝ J (l • p) from
      (h2.congr_fderiv (ContinuousLinearMap.ext fun v => by simp)).fderiv, norm_smul,
      Real.norm_of_nonneg hl.le]
    exact (hJε _ (hb p hp)).2
  obtain ⟨D, hD, hD0, hDe, h2⟩ := h1 (fun p => J (l • p))
    (hJ.comp (contDiff_const_smul l).contDiffOn hb) (fun p hp => ⟨(hJε _ (hb p hp)).1, hJ1 p hp⟩)
    (l⁻¹ • q) (by
      rw [mem_ball_zero_iff] at hq ⊢
      rwa [norm_smul, norm_inv, Real.norm_of_nonneg hl.le, inv_mul_lt_iff₀ hl, mul_one]) e he
  have h3 (z : ℂ) : HasFDerivAt (fun z : ℂ => l • D ((1 / 4 : ℝ) • z))
      ((l / 4) • fderiv ℝ D ((1 / 4 : ℝ) • z)) z := by
    have h4 := (hD.differentiable (by simp) ((1 / 4 : ℝ) • z)).hasFDerivAt.comp z
      ((hasFDerivAt_id (𝕜 := ℝ) z).const_smul (1 / 4 : ℝ))
    refine (h4.const_smul l).congr_fderiv (ContinuousLinearMap.ext fun h => ?_)
    simp [smul_smul, div_eq_mul_inv]
  refine ⟨fun z => l • D ((1 / 4 : ℝ) • z), (hD.comp (contDiff_const_smul _)).const_smul l,
    by simp [hD0, smul_smul, hl.ne'], by rw [(h3 0).fderiv]; simp [hDe], fun z hz => ?_⟩
  obtain ⟨h4, h5⟩ := h2 ((1 / 4 : ℝ) • z) (by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith)
  rw [(h3 z).fderiv]
  refine ⟨?_, fun h => ?_⟩
  · simp only [smul_apply, map_smul]
    rw [h4]
  · rw [smul_apply, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity),
      mul_assoc]
    exact mul_le_mul_of_nonneg_left (h5 h) (by positivity)

/-- **A complex line** in a plane whose direction is none of those with a large second coordinate is
the graph of a function with a small slope. -/
theorem exists_forall_norm_snd_lt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : (ℂ × ℂ) ≃L[ℝ] V) {T : ℂ →L[ℝ] V} {S : V →L[ℝ] V} {J : ℂ × ℂ →L[ℝ] ℂ × ℂ}
    (hJ : ∀ x, L (J x) = S (L x)) (hT : ∀ h, T (I * h) = S (T h)) {κ s : ℝ} (hκ : κ ≤ 1)
    (hs : s ≠ 0) (h : ∀ e : ℂ × ℂ, ‖e‖ = 1 → κ ≤ ‖e.2‖ → ∃ A : ℂ →L[ℝ] ℂ × ℂ, A 1 = s • e ∧
      A I = J (A 1) ∧ ¬ range T ⊆ range ((L : ℂ × ℂ →L[ℝ] V) ∘L A)) :
    ∃ B : ℂ →L[ℝ] ℂ × ℂ, (∀ h, T h = L (B h)) ∧ ∀ h, h ≠ 0 → ‖(B h).2‖ < κ * ‖(B h).1‖ := by
  refine ⟨(L.symm : V →L[ℝ] ℂ × ℂ) ∘L T, fun h => (L.apply_symm_apply _).symm, fun a ha => ?_⟩
  set x := ((L.symm : V →L[ℝ] ℂ × ℂ) ∘L T) a with hx
  have hLx : L x = T a := L.apply_symm_apply _
  have h1 (f : ℂ →L[ℝ] V) (w : ℂ) : f w = w.re • f 1 + w.im • f I := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    simp
  have h2 (w : ℂ) : T w = (w / a).re • T a + (w / a).im • S (T a) := by
    rw [← hT, ← map_smul, ← map_smul, ← map_add]
    congr 1
    simp only [real_smul, ← mul_assoc, ← add_mul, re_add_im]
    field_simp
  by_contra! h3
  by_cases h0 : x = 0
  · obtain ⟨A, -, -, hA⟩ := h (0, 1) (by simp) (by simpa using hκ)
    refine hA ?_
    rintro _ ⟨w, rfl⟩
    refine ⟨0, ?_⟩
    rw [h2, ← hLx, h0]
    simp
  · have hb : 0 < ‖x‖ := norm_pos_iff.2 h0
    obtain ⟨A, hA1, hAI, hA⟩ := h (‖x‖⁻¹ • x) (norm_smul_inv_norm h0) (by
      rw [Prod.smul_snd, norm_smul, norm_inv, norm_norm, le_inv_mul_iff₀ hb, mul_comm]
      rcases max_cases ‖x.1‖ ‖x.2‖ with h4 | h4
      · rwa [Prod.norm_def, h4.1]
      · rw [Prod.norm_def, h4.1]
        exact mul_le_of_le_one_left (norm_nonneg _) hκ)
    refine hA ?_
    rintro _ ⟨w, rfl⟩
    refine ⟨(‖x‖ / s) • (w / a), ?_⟩
    have h4 : L (A 1) = (s / ‖x‖) • T a := by
      rw [hA1, map_smul, map_smul, hLx, smul_smul, div_eq_mul_inv]
    rw [map_smul, h1, h2 w]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hAI, hJ, h4, map_smul]
    have h5 (c : ℝ) (y : V) : (‖x‖ / s) • c • (s / ‖x‖) • y = c • y := by
      rw [smul_smul, smul_smul]
      congr 1
      field_simp
    rw [smul_add, h5, h5]

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {α' : ℕ → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X : M → ℝ × Space →L[ℝ] ℝ × Space} {X' : ℕ → M → ℝ × Space →L[ℝ] ℝ × Space}
  {u : Parametrisation M} {v : ℕ → Parametrisation M} {Φ Φ' : ℂ × ℂ → ℝ × M}
  {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {m : ℝ × M → ℕ}
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}

/-- **A disc that meets a curve once** is not tangent to it. -/
theorem IsBox.not_range_subset (hα : IsContactForm o α)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (hX : IsTamedStructure α X)
    (hu : u.IsTamedCurve α X) {c : (ℂ → ℝ × M) → ℤ} (hc : IsIntersectionCount α u c)
    (hΦ : IsBox X (ball 0 3) Φ J) (hΦ' : ContMDiff 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Φ')
    (hΦΦ : ∀ p, ‖p‖ ≤ 1 → Φ' p = Φ p) {G : ℂ → ℂ × ℂ} (hG : ContDiff ℝ ∞ G)
    (hG1 : ∀ z, ‖z‖ < 2 → ‖G z‖ ≤ 1 ∧ fderiv ℝ G z 1 ≠ 0 ∧
      fderiv ℝ G z I = J (G z) (fderiv ℝ G z 1))
    (hGu : ∀ z, ‖z‖ = 1 → Φ' (G z) ∉ u.image) (h1 : c (fun z => Φ' (G z)) = 1) {ζ : u.Domain}
    (hζ : ζ ∈ u.interior) (h0 : u.map ζ = Φ (G 0)) :
    ¬ range (curveDeriv u ζ) ⊆ range (boxDeriv Φ (G 0) ∘L fderiv ℝ G 0) := by
  intro h
  have hG3 (z : ℂ) (hz : z ∈ ball (0 : ℂ) 2) : G z ∈ ball (0 : ℂ × ℂ) 3 :=
    mem_ball_zero_iff.2 ((hG1 z (mem_ball_zero_iff.1 hz)).1.trans_lt (by norm_num))
  have h2 : IsHolomorphicMap X (ball 0 2) (Φ ∘ G) := hΦ.isHolomorphicMap isOpen_ball (fun p hp w =>
    hΦ.injective_boxDeriv p hp (by
      rw [hΦ.boxDeriv_apply p hp, hΦ.boxDeriv_apply p hp, hX.apply_apply, map_neg])) isOpen_ball
    hG.contDiffOn hG3 fun z hz => (hG1 z (mem_ball_zero_iff.1 hz)).2.2
  have h3 (z : ℂ) (hz : z ∈ ball (0 : ℂ) 2) :
      curveDeriv (planeMap ∅ fun z => Φ' (G z)) z = boxDeriv Φ (G z) ∘L fderiv ℝ G z := by
    have h4 : (fun z => Φ' (G z)) =ᶠ[𝓝 z] Φ ∘ G := by
      filter_upwards [isOpen_ball.mem_nhds hz] with y hy
      exact hΦΦ _ (hG1 y (mem_ball_zero_iff.1 hy)).1
    rw [← curveDeriv_planeMap_comp isOpen_ball hΦ.contMDiffOn (hG3 z hz)
      (hG.differentiable (by simp) z)]
    exact DFunLike.coe_injective (pairDeriv_congr h4)
  have h4 : IsHolomorphicMap X (ball 0 2) fun z => Φ' (G z) := by
    refine ⟨(hΦ'.comp hG.contMDiff).contMDiffOn, fun z hz w => ?_⟩
    have h5 := h2.2 z hz w
    rw [curveDeriv_planeMap_comp isOpen_ball hΦ.contMDiffOn (hG3 z hz)
      (hG.differentiable (by simp) z)] at h5
    rw [h3 z hz]
    beta_reduce
    rwa [hΦΦ _ (hG1 z (mem_ball_zero_iff.1 hz)).1]
  have h5 := hc.two_le (D := fun z => Φ' (G z)) hα he hX hu (hΦ'.comp hG.contMDiff) one_lt_two h4
    hGu (fun z hz h5 => ?_) hζ (h0.trans (hΦΦ _ (hG1 0 (by simp)).1).symm) (by rwa [h3 0 (by simp)])
  · exact absurd (h5.trans_eq h1) (by norm_num)
  · have hz2 : ‖z‖ < 2 := hz.trans_lt one_lt_two
    have h6 := (h3 z (mem_ball_zero_iff.2 hz2)).symm.trans h5
    refine (hG1 z hz2).2.1 (hΦ.injective_boxDeriv _ (hG3 z (mem_ball_zero_iff.2 hz2)) ?_)
    rw [map_zero]
    exact DFunLike.congr_fun h6 1

/-- **Near a point of the limit** the curves are nearly tangent to it, in coordinates in which the
limit is a plane. -/
theorem IsBox.exists_forall_eventually_norm_snd_lt
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (hX : IsTamedStructure α X)
    (hΦ : IsBox X (ball 0 3) Φ J) (hJ0 : ∀ w, J 0 w = I • w)
    (hJ : ∀ q ∈ ball (0 : ℂ × ℂ) 3, ∀ w, ‖J q w - I • w‖ ≤ ‖w‖ / 9)
    (hφ : IsHolomorphicMap X (ball 0 1) fun z => Φ (z, 0)) (hlim : TendstoStructure α X α' X')
    (hα' : ∀ n, IsContactForm o (α' n)) (hX' : ∀ n, IsTamedStructure (α' n) (X' n))
    (hv : ∀ n, (v n).IsTamedCurve (α' n) (X' n)) {c : ℕ → (ℂ → ℝ × M) → ℤ}
    (hc : ∀ n, IsIntersectionCount (α' n) (v n) (c n)) (hd : ∀ n, IsDiscCount (v n).image (c n))
    (hZ : TendstoCurve α X univ (fun n => (v n).image) c (fun _ => 0) m) {δ : ℝ} (hδ : 0 < δ)
    (hm : ∀ q : ℂ × ℂ, ‖q‖ ≤ δ → m (Φ q) = if q.2 = 0 then 1 else 0) {κ : ℝ} (hκ : 0 < κ)
    (hκ1 : κ ≤ 1) : ∃ r > 0, ∀ᶠ n in atTop, ∀ q, ‖q‖ < r → ∀ ζ ∈ (v n).interior,
      (v n).map ζ = Φ q → ∃ B : ℂ →L[ℝ] ℂ × ℂ, (∀ h, curveDeriv (v n) ζ h = boxDeriv Φ q (B h)) ∧
        ∀ h, h ≠ 0 → ‖(B h).2‖ < κ * ‖(B h).1‖ := by
  obtain ⟨ε, hε, h1⟩ := exists_forall_exists_smallDisc (η := κ / 4) (by positivity)
  obtain ⟨h2, K, h3⟩ := hΦ.exists_isNearlyStandard hX.toIsInvariantStructure
    (fun n => (hX' n).toIsInvariantStructure) hlim hJ
  obtain ⟨Φ', hΦ', hΦΦ⟩ := hΦ.exists_contMDiff
  have h0 : ball (0 : ℂ × ℂ) 3 ∈ 𝓝 (0 : ℂ × ℂ) := ball_mem_nhds _ (by norm_num)
  obtain ⟨ρ, hρ, h4⟩ := Metric.eventually_nhds_iff_ball.1
    ((hΦ.contDiffOn.contDiffAt h0).continuousAt (ball_mem_nhds (J 0) (half_pos hε)))
  obtain ⟨l, ⟨hlK, hlρ, hlδ, hl1⟩, hl⟩ :
      ∃ l : ℝ, (l * |K| < ε ∧ 2 * l < ρ ∧ 2 * l < δ ∧ 2 * l < 1) ∧ 0 < l := by
    have h5 (a b : ℝ) (hb : 0 < b) : ∀ᶠ l : ℝ in 𝓝 0, a * l < b := by
      have : Tendsto (fun l : ℝ => a * l) (𝓝 0) (𝓝 (a * 0)) :=
        (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at this
      exact this.eventually_lt_const hb
    have h6 := (h5 |K| ε hε).and ((h5 2 ρ hρ).and ((h5 2 δ hδ).and (h5 2 1 one_pos)))
    obtain ⟨l, h7, h8⟩ := ((h6.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    exact ⟨l, by rwa [mul_comm l |K|], h8⟩
  have h5 := hΦ.eventually_count_eq_one (s := l / 4) (κ := κ) (δ := 2 * l) hX (by simp [hJ0]) hφ hΦ'
    hΦΦ hd hZ hl1.le (fun q hq => hm q (hq.trans hlδ.le)) (by positivity) (by linarith) hκ
  refine ⟨l * κ / 16, by positivity, ?_⟩
  filter_upwards [h3, h5, Metric.tendstoUniformlyOn_iff.1 h2 _ (half_pos hε)]
    with n h3 h5 h2 q hq ζ hζ h6
  have hΦn := hΦ.isBox_boxStructure isOpen_ball (hX' n).toIsInvariantStructure
  set Jn := boxStructure (X' n) Φ
  have hl2 : ball (0 : ℂ × ℂ) (2 * l) ⊆ ball 0 2 := ball_subset_ball (by linarith)
  have hq3 : q ∈ ball (0 : ℂ × ℂ) 3 := mem_ball_zero_iff.2 (by nlinarith)
  obtain ⟨L, hL⟩ := hΦ.exists_equiv hq3
  have hL' (x : ℂ × ℂ) : L x = boxDeriv Φ q x := by rw [← hL]; rfl
  have h7 := exists_forall_norm_snd_lt L (T := curveDeriv (v n) ζ) (S := X' n (Φ q).2) (J := Jn q)
    (fun x => by rw [hL', hL', hΦn.boxDeriv_apply q hq3]) (fun h => ?_) hκ1
    (s := l / 4) (by positivity) fun b hb hκb => ?_
  · simpa only [hL'] using h7
  · rw [← h6]
    exact (hv n).2.2.2.2.2.1 ζ hζ h
  · have h8 (p : ℂ × ℂ) (hp : p ∈ ball (0 : ℂ × ℂ) (2 * l)) (w : ℂ × ℂ) :
        ‖Jn p w - I • w‖ ≤ ε * ‖w‖ := by
      have h9 : dist (Jn p) (J 0) ≤ ε := by
        have h10 := h2 p (hl2 hp)
        have h11 := mem_ball.1 (h4 p (ball_subset_ball hlρ.le hp))
        rw [dist_comm] at h10
        linarith [dist_triangle (Jn p) (J p) (J 0)]
      rw [← hJ0, ← sub_apply]
      exact (Jn p - J 0).le_of_opNorm_le (by rwa [← dist_eq_norm]) w
    have h9 (p : ℂ × ℂ) (hp : p ∈ ball (0 : ℂ × ℂ) (2 * l)) : l * ‖fderiv ℝ Jn p‖ ≤ ε := by
      refine (mul_le_mul_of_nonneg_left (norm_fderiv_le_of_lip' ℝ (abs_nonneg K) ?_) hl.le).trans
        hlK.le
      filter_upwards [isOpen_ball.mem_nhds (hl2 hp)] with y hy
      exact (h3.norm_sub_le y p hy (hl2 hp)).trans
        (mul_le_mul_of_nonneg_right (le_abs_self K) (norm_nonneg _))
    obtain ⟨G, hG, hG0, hGb, h10⟩ := h1 Jn l hl
      (hΦn.contDiffOn.mono (ball_subset_ball (by linarith)))
      (fun p hp => ⟨fun w => ⟨h3.apply_apply p (hl2 hp) w, h8 p hp w⟩, h9 p hp⟩) q
      (mem_ball_zero_iff.2 (by nlinarith)) b hb
    have h11 (z : ℂ) (hz : ‖z‖ < 2) : ‖G z - q - (l / 4) • z • b‖ ≤ l / 4 * (κ / 4) * ‖z‖ := by
      have h12 := (convex_ball (0 : ℂ) 2).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (f := fun z => G z - (l / 4) • z • b) (C := l / 4 * (κ / 4)) (x := 0) (y := z)
        (fun y hy => ((hG.differentiable (by simp) y).hasFDerivAt.sub
          (((ContinuousLinearMap.id ℝ ℂ).smulRight b).hasFDerivAt.const_smul
            (l / 4))).hasFDerivWithinAt) (fun y hy => ?_) (by simp) (mem_ball_zero_iff.2 hz)
      · simpa [hG0, sub_right_comm] using h12
      · exact ContinuousLinearMap.opNorm_le_bound _ (by positivity)
          fun h => (h10 y (mem_ball_zero_iff.1 hy)).2 h
    have h12 (z : ℂ) : ‖(l / 4) • z • b‖ = l / 4 * ‖z‖ := by
      rw [norm_smul, norm_smul, hb, mul_one, Real.norm_of_nonneg (by positivity)]
    have h13 (z : ℂ) (hz : ‖z‖ < 2) : ‖G z‖ ≤ 2 * l := by
      have h14 := norm_add₃_le (a := G z - q - (l / 4) • z • b) (b := (l / 4) • z • b) (c := q)
      rw [sub_add_cancel, sub_add_cancel, h12] at h14
      have h15 : l / 4 * (κ / 4) * ‖z‖ ≤ l / 4 * (1 / 4) * 2 := by gcongr
      linarith [h11 z hz, mul_le_mul_of_nonneg_left hz.le (show 0 ≤ l / 4 by positivity),
        mul_le_of_le_one_right hl.le hκ1]
    have h14 (z : ℂ) (hz : ‖z‖ = 1) :
        ‖G z‖ ≤ 2 * l ∧ ‖(G z).2 - (l / 4 : ℝ) * b.2 * z‖ ≤ l / 4 * κ / 2 := by
      refine ⟨h13 z (hz.trans_lt one_lt_two), ?_⟩
      have h14 := (norm_snd_le _).trans (norm_add_le (G z - q - (l / 4) • z • b) q)
      have h15 : (G z - q - (l / 4) • z • b + q).2 = (G z).2 - (l / 4 : ℝ) * b.2 * z := by
        simp
        ring
      rw [h15] at h14
      have h16 := h11 z (hz.trans_lt one_lt_two)
      rw [hz] at h16
      linarith
    obtain ⟨h15, h16⟩ := h5 G b.2 hG hκb ((norm_snd_le b).trans hb.le) h14
    refine ⟨fderiv ℝ G 0, hGb, by rw [(h10 0 (by simp)).1, hG0], ?_⟩
    have h17 := hΦn.not_range_subset (hα' n) he (hX' n) (hv n) (hc n) hΦ' hΦΦ hG
      (fun z hz => ⟨(h13 z hz).trans hl1.le, fun h => ?_, (h10 z hz).1⟩) h15 h16 hζ
      (by rw [hG0, h6])
    · rwa [hG0, ← hL] at h17
    · have h18 := (h10 z hz).2 1
      rw [h, zero_sub, norm_neg, h12, norm_one] at h18
      nlinarith

end EmbeddedContact
