/-
Integrals over sequences of holomorphic currents near regular points of their limits.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.AcrossDiscs
import Canon.Lemmas.EmbeddedContact.WeightedCurve.BoxTaming
import Canon.Lemmas.EmbeddedContact.WeightedCurve.CurrentsInBoxes
import Canon.Lemmas.EmbeddedContact.WeightedCurve.CylinderWeight
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Densities
import Canon.Lemmas.EmbeddedContact.WeightedCurve.PlaneLimit

/-!
# Integrals over the limit of a sequence of currents

A sequence of holomorphic currents with bounded action converges to a curve with multiplicities.
Near a regular point the limit is a holomorphic disc. In coordinates in which this disc is a plane
the currents come close to the plane, so the integrals of two-forms over them converge to those over
the disc, with its multiplicity.

## Main results

* `EmbeddedContact.IsInvariantStructure.exists_isBox_of_eventually`: coordinates in which the limit
  is a plane.
* `EmbeddedContact.TendstoCurve.eventually_eq_apply`: intersections with a disc across the limit.
* `EmbeddedContact.exists_tendsto_pieceIntegral`: the integrals converge.
-/

open scoped Manifold ContDiff Topology
open Complex Filter Metric MeasureTheory Set FarFloer.Taubes

noncomputable section

namespace EmbeddedContact

private theorem raise_apply_univ {M : Type*} (a : ℝ) (p : ℝ × M) :
    raise a p = (p.1 + a, p.2) := by
  first
  | rfl
  | exact Prod.ext (add_comm a p.1) rfl

private theorem raise_neg_raise_univ {M : Type*} (a : ℝ) (p : ℝ × M) :
    raise (-a) (raise a p) = p := by
  simp [raise_apply_univ]

private theorem raise_raise_neg_univ {M : Type*} (a : ℝ) (p : ℝ × M) :
    raise a (raise (-a) p) = p := by
  simp [raise_apply_univ]

private theorem contMDiff_raise_univ {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] (a : ℝ) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (raise a : ℝ × M → ℝ × M) := by
  have h : (raise a : ℝ × M → ℝ × M) = fun p => (p.1 + a, p.2) :=
    funext fun p => raise_apply_univ a p
  have h1 : ContDiff ℝ ∞ fun t : ℝ => t + a := by fun_prop
  have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (Prod.fst : ℝ × M → ℝ) := contMDiff_fst
  have h3 := h1.contMDiff.comp h2
  rw [h]
  exact h3.prodMk contMDiff_snd

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {X : M → ℝ × Space →L[ℝ] ℝ × Space} {Φ : ℂ × ℂ → ℝ × M}
  {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {w : ℝ × M → ℕ} {ψ : ℂ → ℝ × M}

omit [IsManifold (𝓡 3) ∞ M] in
/-- Smaller coordinates. -/
theorem IsBox.comp_smul (h : IsBox X (ball 0 3) Φ J) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    IsBox X (ball 0 3) (fun q => Φ (s • q)) fun q => J (s • q) := by
  have h1 (q : ℂ × ℂ) : fderiv ℝ (fun q : ℂ × ℂ => s • q) q = s • .id ℝ (ℂ × ℂ) :=
    ((hasFDerivAt_id q).const_smul s).fderiv
  have h2 : MapsTo (fun q : ℂ × ℂ => s • q) (ball 0 3) (ball 0 3) := fun q hq => by
    rw [mem_ball_zero_iff] at hq ⊢
    rw [norm_smul, Real.norm_of_nonneg hs.le]
    exact (mul_le_of_le_one_left (norm_nonneg q) hs1).trans_lt hq
  refine h.comp (Ψ := fun q => s • q) isOpen_ball isOpen_ball (contDiff_id.const_smul s).contDiffOn
    (fun p _ q _ h => smul_right_injective _ hs.ne' h) h2 (fun q _ => ?_)
    (h.contDiffOn.comp (contDiff_id.const_smul s).contDiffOn h2) fun q _ u => ?_
  · rw [h1]
    exact smul_right_injective _ hs.ne'
  · rw [h1]
    exact ((J (s • q)).map_smul s u).symm

/-- Coordinates along a holomorphic disc in which a curve is a plane. -/
theorem IsInvariantStructure.exists_isBox_of_eventually (hX : IsInvariantStructure X)
    (hψ : IsHolomorphicMap X (ball 0 1) ψ) (h0 : curveDeriv (planeMap ∅ ψ) (0 : ℂ) ≠ 0)
    (hr : ∀ U ∈ 𝓝 (0 : ℂ), ∀ᶠ q in 𝓝 (ψ 0), w q ≠ 0 → w q = w (ψ 0) ∧ ∃ z ∈ U, ψ z = q) :
    ∃ (r : ℝ) (Φ : ℂ × ℂ → ℝ × M) (J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ), 0 < r ∧ r < 1 / 3 ∧
      IsBox X (ball 0 3) Φ J ∧ (∀ z, ‖z‖ < 3 → Φ (z, 0) = ψ (r * z)) ∧ (∀ v, J 0 v = I • v) ∧
      (∀ q ∈ ball (0 : ℂ × ℂ) 3, ∀ v, ‖J q v - I • v‖ ≤ ‖v‖ / 9) ∧
      ∀ q ∈ ball (0 : ℂ × ℂ) 3, w (Φ q) ≠ 0 → w (Φ q) = w (ψ 0) ∧ q.2 = 0 := by
  obtain ⟨r, Φ, J, hr0, hr1, hΦ, -, hΦψ, hJ0, hJ⟩ := hX.exists_isBox hψ.1 h0
    (hψ.2 0 (mem_ball_self one_pos)) univ_mem
  have hb : ball (0 : ℂ × ℂ) 3 ∈ 𝓝 (0 : ℂ × ℂ) := ball_mem_nhds _ three_pos
  have hΦ0 : Φ 0 = ψ 0 := (hΦψ 0 (by simp)).trans (by simp)
  have h1 := (hΦ.contMDiffOn.contMDiffAt hb).continuousAt.eventually
    (hΦ0 ▸ hr _ (ball_mem_nhds 0 (mul_pos three_pos hr0)))
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
  obtain ⟨s, hs, hs1, hsδ⟩ : ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ 3 * s ≤ δ :=
    ⟨min 1 (δ / 3), by positivity, min_le_left _ _, by linarith [min_le_right 1 (δ / 3)]⟩
  have hsb {q : ℂ × ℂ} (hq : q ∈ ball (0 : ℂ × ℂ) 3) : s • q ∈ ball (0 : ℂ × ℂ) (3 * s) := by
    rw [mem_ball_zero_iff] at hq ⊢
    rw [norm_smul, Real.norm_of_nonneg hs.le, mul_comm]
    gcongr
  have hs3 : ball (0 : ℂ × ℂ) (3 * s) ⊆ ball 0 3 := ball_subset_ball (by linarith)
  refine ⟨r * s, _, _, by positivity, by nlinarith, hΦ.comp_smul hs hs1, fun z hz => ?_,
    fun v => ?_, fun q hq => hJ _ (hs3 (hsb hq)), fun q hq hwq => ?_⟩
  · have h3 : s • (z, (0 : ℂ)) = (s * z, 0) := by simp
    have h4 : ‖(s * z : ℂ)‖ < 3 := by
      rw [norm_mul, norm_real, Real.norm_of_nonneg hs.le]
      exact (mul_le_of_le_one_left (norm_nonneg z) hs1).trans_lt hz
    rw [h3, hΦψ _ h4, ofReal_mul, mul_assoc]
  · rw [smul_zero, hJ0]
  · obtain ⟨h3, z, hz, h4⟩ := h2 _ (ball_subset_ball hsδ (hsb hq)) hwq
    refine ⟨hΦ0 ▸ h3, ?_⟩
    have h5 : ‖(r : ℂ)⁻¹ * z‖ < 3 := by
      rw [norm_mul, norm_inv, norm_real, Real.norm_of_nonneg hr0.le, inv_mul_lt_iff₀ hr0, mul_comm]
      exact mem_ball_zero_iff.1 hz
    have h6 := hΦψ _ h5
    rw [mul_inv_cancel_left₀ (ofReal_ne_zero.2 hr0.ne'), h4] at h6
    have h7 := hΦ.injOn (by simpa using h5) (hs3 (hsb hq)) h6
    simpa [hs.ne'] using (congrArg Prod.snd h7).symm

variable {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {Z : ℕ → Set (ℝ × M)}
  {c : ℕ → (ℂ → ℝ × M) → ℤ} {a : ℕ → ℝ}

/-- The numbers of intersections with a disc across the limit. -/
theorem TendstoCurve.eventually_eq_apply (hw : TendstoCurve α X univ Z c a w)
    (hX : IsTamedStructure α X) (hc : ∀ n, IsDiscCount (Z n) (c n))
    (hψ : IsHolomorphicMap X (ball 0 1) ψ)
    (hr : ∀ U ∈ 𝓝 (0 : ℂ), ∀ᶠ q in 𝓝 (ψ 0), w q ≠ 0 → w q = w (ψ 0) ∧ ∃ z ∈ U, ψ z = q) {r : ℝ}
    (hr0 : 0 < r) (hΦ : IsBox X (ball 0 3) Φ J) (hΦψ : ∀ z, ‖z‖ < 3 → Φ (z, 0) = ψ (r * z))
    (hJ : ∀ v, J 0 v = I • v)
    (hwΦ : ∀ q ∈ ball (0 : ℂ × ℂ) 3, w (Φ q) ≠ 0 → w (Φ q) = w (ψ 0) ∧ q.2 = 0) :
    ∀ᶠ n in atTop, c n (raise (a n) ∘ Φ ∘ fun z => (0, z)) = w (ψ 0) := by
  have hr' : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr0.ne'
  have hΦ0 : Φ 0 = ψ 0 := (hΦψ 0 (by simp)).trans (by simp)
  have hb : ball (0 : ℂ × ℂ) 3 ∈ 𝓝 (0 : ℂ × ℂ) := ball_mem_nhds _ three_pos
  obtain ⟨G, hG, hG3, hG1⟩ := exists_contDiff_eventuallyEq_id (W := ball 0 3) isOpen_ball
    (closedBall_subset_ball (by norm_num))
  have hG3' (z : ℂ) : ((0 : ℂ), G z) ∈ ball (0 : ℂ × ℂ) 3 := by simpa using hG3 z
  have hG1' (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1) : G z = z :=
    (hG1 z (mem_closedBall_zero_iff.1 hz)).self_of_nhds
  have hD : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun z => Φ (0, G z) :=
    contMDiffOn_univ.1 (hΦ.contMDiffOn.comp (contDiff_const.prodMk hG).contMDiff.contMDiffOn
      fun z _ => hG3' z)
  have hcD (n : ℕ) : c n (raise (a n) ∘ Φ ∘ fun z => (0, z)) =
      c n fun z => raise (a n) (Φ (0, G z)) :=
    (hc n).eq_of_eqOn _ _ fun z hz => by simp [hG1' z hz]
  simp only [hcD]
  by_cases h0 : w (ψ 0) = 0
  · have h1 := hw.eventually_notMem ((fun z => Φ (0, G z)) '' closedBall 0 1)
      ((isCompact_closedBall _ _).image hD.continuous) (subset_univ _) ?_
    · filter_upwards [h1] with n h1
      rw [h0, Nat.cast_zero]
      exact (hc n).eq_zero ((contMDiff_raise_univ (a n)).comp hD)
        fun z hz => h1 _ (mem_image_of_mem _ hz)
    · rintro _ ⟨z, -, rfl⟩
      by_contra h
      exact h ((hwΦ _ (hG3' z) h).1.trans h0)
  · have h1 (v : ℂ) : pairDeriv (fun z => Φ (0, G z)) 0 v =
        boxDeriv Φ 0 (ContinuousLinearMap.inr ℝ ℂ ℂ v) :=
      hΦ.pairDeriv_eq (g := fun z => (0, z)) (D := fun z => Φ (0, G z)) (z := 0) hb
        ((hasFDerivAt_const 0 0).prodMk (hasFDerivAt_id (0 : ℂ))) (by
          filter_upwards [hG1 0 (by simp)] with z hz
          rw [hz, id]) v
    have h2 (v : ℂ) : pairDeriv ψ 0 v = boxDeriv Φ 0 ((r : ℂ)⁻¹ * v, 0) := by
      have h2 : ∀ᶠ z : ℂ in 𝓝 0, ‖(r : ℂ)⁻¹ * z‖ < 3 := by
        have : Continuous fun z : ℂ => ‖(r : ℂ)⁻¹ * z‖ := by fun_prop
        exact this.continuousAt.eventually_lt continuousAt_const (by simp)
      have h3 := hΦ.pairDeriv_eq (g := fun z => ((r : ℂ)⁻¹ * z, 0)) (D := ψ) (z := 0)
        (by rwa [mul_zero]) (((hasFDerivAt_id (0 : ℂ)).const_mul (r : ℂ)⁻¹).prodMk
          (hasFDerivAt_const 0 0)) (by
            filter_upwards [h2] with z hz
            rw [hΦψ _ hz, mul_inv_cancel_left₀ hr']) v
      rwa [mul_zero] at h3
    have hs : intersectionSign α ψ (fun z => Φ (0, G z)) 0 0 = 1 := by
      rw [hΦ.intersectionSign_eq hX (mem_ball_self three_pos) hΦ0.symm (inv_ne_zero hr')
        (fun v => ⟨h2 v, hψ.2 0 (mem_ball_self one_pos) v⟩) h1 (by simp [hJ])]
      simp
    have h1 := hw.eventually_eq ψ (fun z => Φ (0, G z)) hψ hD (mapsTo_univ _ _)
      (by rw [hG1' 0 (by simp)]; exact hΦ0) hr (fun z hz => ⟨fun h => ?_, ?_⟩) (by simp [hs])
    · simpa [hs] using h1
    · exact (hG1' z hz).symm.trans (hwΦ _ (hG3' z) h).2
    · rintro rfl
      rw [hG1' 0 (by simp)]
      exact hΦ0 ▸ h0

/-- The integral over a plane in the coordinates. -/
theorem IsBox.setIntegral_boxTaming (hΦ : IsBox X (ball 0 3) Φ J)
    (hψ : IsHolomorphicMap X (ball 0 1) ψ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hΦψ : ∀ z, ‖z‖ < 3 → Φ (z, 0) = ψ (r * z)) (g h : ℝ × M → ℝ) :
    ∫ x in ball (0 : ℂ) 1, boxTaming α g h Φ (x, 0) ![(1, 0), (I, 0)] =
      ∫ z in ball 0 r, tamingDensity α g h ψ z := by
  have h1 (x : ℂ) (hx : x ∈ ball (0 : ℂ) 1) : boxTaming α g h Φ (x, 0) ![(1, 0), (I, 0)] =
      r ^ 2 * tamingDensity α g h ψ (r • x) := by
    have hx3 : (x, (0 : ℂ)) ∈ ball (0 : ℂ × ℂ) 3 := by
      simpa using (mem_ball_zero_iff.1 hx).trans (by norm_num)
    have hx1 : (0 : ℂ) + r * x ∈ ball (0 : ℂ) 1 := by
      rw [zero_add, mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hr0.le]
      nlinarith [mem_ball_zero_iff.1 hx, norm_nonneg x]
    have h2 (v : ℂ) : r • curveDeriv (planeMap ∅ ψ) (r • x) v = boxDeriv Φ (x, 0) (v, 0) := by
      have h3 := hΦ.pairDeriv_eq (g := fun z => (z, 0)) (D := fun z : ℂ => ψ (0 + r * z)) (z := x)
        (isOpen_ball.mem_nhds hx3) ((hasFDerivAt_id x).prodMk (hasFDerivAt_const 0 x)) (by
          filter_upwards [isOpen_ball.mem_nhds hx] with z hz
          rw [zero_add, hΦψ z ((mem_ball_zero_iff.1 hz).trans (by norm_num))]) v
      rw [pairDeriv_add_mul (hψ.mdifferentiableAt isOpen_ball hx1), zero_add, ← real_smul,
        ← real_smul] at h3
      exact ((curveDeriv (planeMap ∅ ψ) (r • x)).map_smul r v).symm.trans h3
    have h3 := tamingForm_smul_add_smul (α := α) (g (ψ (r • x))) (h (ψ (r • x))) (ψ (r • x)).2
      (curveDeriv (planeMap ∅ ψ) (r • x) 1) (curveDeriv (planeMap ∅ ψ) (r • x) I) r 0 0 r
    rw [zero_smul, zero_smul, add_zero, zero_add, h2, h2] at h3
    rw [boxTaming_apply, hΦψ x ((mem_ball_zero_iff.1 hx).trans (by norm_num)), ← real_smul, h3,
      tamingDensity]
    ring
  rw [setIntegral_congr_fun measurableSet_ball h1, integral_const_mul,
    Measure.setIntegral_comp_smul_of_pos _ _ _ hr0, smul_unitBall_of_pos hr0, finrank_real_complex,
    smul_eq_mul, mul_inv_cancel_left₀ (by positivity)]

/-- Coordinates, moved in the direction of the line. -/
theorem boxTaming_raise (g f : ℝ × M → ℝ) (a : ℝ) (q : ℂ × ℂ) :
    boxTaming α (g ∘ raise (-a)) (f ∘ raise (-a)) (raise a ∘ Φ) q = boxTaming α g f Φ q := by
  simp only [boxTaming, Function.comp_apply, raise_neg_raise_univ, boxDeriv_raise]
  rfl

/-- Two-forms with support in a smaller box as continuous forms on the whole space. -/
theorem IsBox.exists_continuous_eq (hΦ : IsBox X (ball 0 3) Φ J)
    (hα : Manifold.IsSmoothForm (𝓡 3) α) {g h : ℝ × M → ℝ} (hg : Continuous g)
    (hh : Continuous h) (hgW : tsupport g ⊆ Φ '' ball 0 1)
    (hhW : tsupport h ⊆ Φ '' ball 0 1) : ∃ β : ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ, Continuous β ∧
      tsupport β ⊆ ball 0 1 ∧ (∀ q ∈ ball 0 3, β q = boxTaming α g h Φ q) ∧
      ∀ q ∉ ball 0 1, β q = 0 := by
  have h13 : closedBall (0 : ℂ × ℂ) 1 ⊆ ball 0 3 := closedBall_subset_ball (by norm_num)
  have h1 {f : ℝ × M → ℝ} (hf : tsupport f ⊆ Φ '' ball 0 1) {q : ℂ × ℂ} (hq : q ∈ ball 0 3)
      (hq1 : q ∉ ball 0 1) : f (Φ q) = 0 := by
    by_contra h2
    obtain ⟨q', hq', h3⟩ := hf (subset_tsupport f h2)
    exact hq1 (hΦ.injOn (h13 (ball_subset_closedBall hq')) hq h3 ▸ hq')
  have h2 {q : ℂ × ℂ} (hq : q ∈ ball 0 3) (hq1 : q ∉ ball 0 1) : boxTaming α g h Φ q = 0 := by
    simp [boxTaming, lineForm, h1 hgW hq hq1, h1 hhW hq hq1]
  refine ⟨(ball 0 1).indicator (boxTaming α g h Φ), continuous_indicator (fun q hq => ?_) ?_, ?_,
    fun q hq => ?_, fun q hq => indicator_of_notMem hq _⟩
  · rw [frontier_ball _ one_ne_zero, mem_sphere_zero_iff_norm] at hq
    exact h2 (by simp [hq]) (by simp [hq])
  · rw [closure_ball _ one_ne_zero]
    exact (hΦ.continuousOn_boxTaming isOpen_ball hα hg hh).mono h13
  · have h3 : IsClosed (closedBall 0 1 ∩ Φ ⁻¹' (tsupport g ∪ tsupport h)) :=
      (hΦ.contMDiffOn.continuousOn.mono h13).preimage_isClosed_of_isClosed isClosed_closedBall
        ((isClosed_tsupport g).union (isClosed_tsupport h))
    refine (closure_minimal (fun q hq => ?_) h3).trans fun q hq => ?_
    · refine ⟨ball_subset_closedBall (mem_of_indicator_ne_zero hq), by_contra fun h4 => hq ?_⟩
      rw [mem_preimage, mem_union, not_or] at h4
      simp [boxTaming, lineForm, image_eq_zero_of_notMem_tsupport h4.1,
        image_eq_zero_of_notMem_tsupport h4.2]
    · obtain ⟨q', hq', h4⟩ := union_subset hgW hhW hq.2
      exact hΦ.injOn (h13 (ball_subset_closedBall hq')) (h13 hq.1) h4 ▸ hq'
  · by_cases hq1 : q ∈ ball 0 1
    · exact indicator_of_mem hq1 _
    · exact (indicator_of_notMem hq1 _).trans (h2 hq hq1).symm

omit [IsManifold (𝓡 3) ∞ M] in
/-- Moved functions with compact support. -/
theorem hasCompactSupport_comp_raise {f : ℝ × M → ℝ} (hf : HasCompactSupport f) (a : ℝ) :
    HasCompactSupport (f ∘ raise a) :=
  hf.comp_homeomorph
    { toFun := raise a
      invFun := raise (-a)
      left_inv := raise_neg_raise_univ a
      right_inv := raise_raise_neg_univ a
      continuous_toFun := (contMDiff_raise_univ a).continuous
      continuous_invFun := (contMDiff_raise_univ (-a)).continuous }

/-- Integrals over the pieces of a current and integrals of a form near the taming form. -/
theorem IsTiledCurrent.dist_integral_le {m₁ m₂ : Set M →₀ ℕ} {S : Set (ℝ × M)}
    {c : (ℂ → ℝ × M) → ℤ} {N : ℕ} {d : Fin N → ℕ} {A : Fin N → Set ℂ} {φ : Fin N → ℂ → ℝ × M}
    {K : ℝ} {W : Set (ℂ × ℂ)} {g f : ℝ × M → ℝ} (ht : IsTiledCurrent d A φ α X m₁ m₂ S c)
    (h : IsBox X W Φ J) (hW : IsOpen W) (hJ : IsNearlyStandard J K W)
    (hc : IsHolomorphicCycle J W (boxMeasure d A φ Φ W) (inBox φ Φ W) (boxVector φ Φ W))
    (hg : Continuous g) (hf : Continuous f) (hgs : HasCompactSupport g)
    (hgW : ∀ x ∉ Φ '' W, g x = 0) (hfW : ∀ x ∉ Φ '' W, f x = 0)
    {β : ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ} (hβ : Continuous β) {η C : ℝ}
    (hη : ∀ q ∈ W, ‖β q - boxTaming α g f Φ q‖ ≤ η) (hC : ∀ q ∈ W, ‖β q‖ ≤ C) :
    dist (∫ t, β (inBox φ Φ W t) ![boxVector φ Φ W t, J (inBox φ Φ W t) (boxVector φ Φ W t)]
      ∂boxMeasure d A φ Φ W) (pieceIntegral d A φ (tamingDensity α g f)) ≤
        η * (9 / 8) * ∫ t, ‖boxVector φ Φ W t‖ ^ 2 ∂boxMeasure d A φ Φ W := by
  have h1 (q : ℂ × ℂ) (hq : q ∈ W) (T : (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ) (v : ℂ × ℂ) :
      ‖T ![v, J q v]‖ ≤ ‖T‖ * (9 / 8) * ‖v‖ ^ 2 := by
    refine (T.le_opNorm _).trans ?_
    rw [Fin.prod_univ_two]
    have := hJ.norm_apply_le hq v
    calc _ ≤ ‖T‖ * (‖v‖ * (9 / 8 * ‖v‖)) := by gcongr; exacts [le_rfl, this]
      _ = _ := by ring
  obtain ⟨h2, h3⟩ := ht.pieceIntegral_tamingDensity_eq h hW hJ hc hg hf hgs hgW hfW (C := η + C)
    fun q hq => by
      have := norm_sub_norm_le (boxTaming α g f Φ q) (β q)
      rw [norm_sub_rev] at this
      linarith [hη q hq, hC q hq]
  have h4 := hc.integrable_of_norm_le hW hJ.continuousOn (F := fun x v w => β x ![v, w])
    (by fun_prop) (C := C * (9 / 8)) fun q hq v => (h1 q hq _ v).trans (by gcongr; exact hC q hq)
  rw [h3, dist_eq_norm, ← integral_sub h4 h2, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hc.integrable.const_mul _) ?_
  filter_upwards [hc.ae_mem] with t ht
  refine (h1 _ ht (β (inBox φ Φ W t) - boxTaming α g f Φ (inBox φ Φ W t)) _).trans ?_
  gcongr
  exact hη _ ht

/-- Curves near a plane, from some point of the sequence on. -/
theorem tendsto_integral_of_eventually_isBoxCurve {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
    {J : ℕ → ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {K : ℝ} {S : ℕ → Set (ℂ × ℂ)} {ν : ∀ n, Measure (Ω n)}
    {y v : ∀ n, Ω n → ℂ × ℂ} {c : ℕ → (ℂ → ℂ × ℂ) → ℤ} {k : ℤ}
    (h : ∀ᶠ n in atTop, IsNearlyStandard (J n) K (ball 0 2) ∧
      IsBoxCurve (J n) K (ball 0 2) (S n) (ν n) (y n) (v n) (c n))
    (hS : ∀ δ > 0, ∀ᶠ n in atTop, ∀ p ∈ closedBall (0 : ℂ × ℂ) (3 / 2), p ∈ S n → ‖p.2‖ < δ)
    (hc : ∀ᶠ n in atTop, c n (fun z => (0, z)) = k) {β : ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ}
    (hβ : Continuous β) (hβ' : tsupport β ⊆ ball 0 1) :
    Tendsto (fun n => ∫ t, β (y n t) ![v n t, J n (y n t) (v n t)] ∂ν n) atTop
      (𝓝 (k * ∫ x, β (x, 0) ![(1, 0), (I, 0)])) := by
  obtain ⟨n₀, hn⟩ := eventually_atTop.1 h
  have h1 := tendsto_add_atTop_nat n₀
  have h2 (n : ℕ) := hn (n + n₀) (Nat.le_add_left _ _)
  exact (tendsto_add_atTop_iff_nat n₀).1 (tendsto_integral_of_isBoxCurve (fun n => (h2 n).1)
    (fun n => (h2 n).2) (fun δ hδ => h1.eventually (hS δ hδ)) (h1.eventually hc) hβ hβ')

variable [T2Space M] [CompactSpace M] {α' : ℕ → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X' : ℕ → M → ℝ × Space →L[ℝ] ℝ × Space} {p m : Set M →₀ ℕ} {N : ℕ → ℕ}
  {d : ∀ n, Fin (N n) → ℕ} {A : ∀ n, Fin (N n) → Set ℂ} {φ : ∀ n, Fin (N n) → ℂ → ℝ × M} {L : ℝ}

/-- **Integrals over the limit**: near a regular point of the limit the integrals over the currents
tend to those over the limit, with its multiplicity. -/
theorem exists_tendsto_pieceIntegral (hα : Manifold.IsSmoothForm (𝓡 3) α)
    (hX : IsTamedStructure α X) (hX' : ∀ n, IsTamedStructure (α' n) (X' n))
    (hlim : TendstoStructure α X α' X')
    (ht : ∀ n, IsTiledCurrent (d n) (A n) (φ n) (α' n) (X' n) p m (Z n) (c n))
    (hL : ∀ n, action (α' n) p ≤ L) (hw : TendstoCurve α X univ Z c a w)
    (hψ : IsHolomorphicMap X (ball 0 1) ψ) (h0 : curveDeriv (planeMap ∅ ψ) (0 : ℂ) ≠ 0)
    (hr : ∀ U ∈ 𝓝 (0 : ℂ), ∀ᶠ q in 𝓝 (ψ 0), w q ≠ 0 → w q = w (ψ 0) ∧ ∃ z ∈ U, ψ z = q) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∃ W ∈ 𝓝 (ψ 0), ∀ g h : ℝ × M → ℝ, Continuous g → Continuous h →
      tsupport g ⊆ W → tsupport h ⊆ W →
        Tendsto (fun n => pieceIntegral (d n) (A n) (φ n)
            (tamingDensity (α' n) (g ∘ raise (-a n)) (h ∘ raise (-a n)))) atTop
          (𝓝 (w (ψ 0) * ∫ z in ball 0 r, tamingDensity α g h ψ z)) := by
  obtain ⟨r, Φ, J, hr0, hr1, hΦ, hΦψ, hJ0, hJ, hwΦ⟩ :=
    hX.toIsInvariantStructure.exists_isBox_of_eventually hψ h0 hr
  obtain ⟨K, J', -, h1⟩ := exists_isBoxCurve hα hX hX' hlim ht hL hΦ hJ
  have h13 : closedBall (0 : ℂ × ℂ) 1 ⊆ ball 0 3 := closedBall_subset_ball (by norm_num)
  have h23 : closedBall (0 : ℂ × ℂ) 2 ⊆ ball 0 3 := closedBall_subset_ball (by norm_num)
  have hΦ0 : Φ 0 = ψ 0 := (hΦψ 0 (by simp)).trans (by simp)
  refine ⟨r, hr0, by linarith, Φ '' ball 0 1, ?_, fun g h hg hh hgW hhW => ?_⟩
  · rw [← hΦ0, ← hΦ.map_nhds isOpen_ball (mem_ball_self three_pos)]
    exact image_mem_map (ball_mem_nhds _ one_pos)
  have hcomp {f : ℝ × M → ℝ} (hf : tsupport f ⊆ Φ '' ball 0 1) : HasCompactSupport f :=
    ((isCompact_closedBall (0 : ℂ × ℂ) 1).image_of_continuousOn
      (hΦ.contMDiffOn.continuousOn.mono h13)).of_isClosed_subset (isClosed_tsupport f)
        (hf.trans (image_mono ball_subset_closedBall))
  have himage {f : ℝ × M → ℝ} (hf : tsupport f ⊆ Φ '' ball 0 1) (a : ℝ) (x : ℝ × M)
      (hx : x ∉ (raise a ∘ Φ) '' ball 0 2) : (f ∘ raise (-a)) x = 0 := by
    by_contra h2
    obtain ⟨q, hq, h3⟩ := hf (subset_tsupport f h2)
    refine hx ⟨q, ball_subset_ball one_le_two hq, ?_⟩
    rw [Function.comp_apply, h3, raise_raise_neg_univ]
  obtain ⟨β, hβ, hβ', hβ3, hβ1⟩ := hΦ.exists_continuous_eq hα hg hh hgW hhW
  have h2 := tendsto_integral_of_eventually_isBoxCurve (k := w (ψ 0))
    (h1.mono fun n hn => ⟨hn.1, hn.2.2 (a n)⟩) (fun δ hδ => ?_)
    (hw.eventually_eq_apply hX (fun n => (ht n).isDiscCount) hψ hr hr0 hΦ hΦψ hJ0 hwΦ) hβ hβ'
  · have h3 : ∫ x, β (x, 0) ![(1, 0), (I, 0)] = ∫ z in ball 0 r, tamingDensity α g h ψ z := by
      rw [← hΦ.setIntegral_boxTaming hψ hr0 (by linarith) hΦψ, ← integral_indicator
        measurableSet_ball]
      refine congrArg (integral _) (funext fun x => ?_)
      by_cases hx : x ∈ ball (0 : ℂ) 1
      · rw [indicator_of_mem hx, hβ3 (x, 0) (h13 (by simpa using (mem_ball_zero_iff.1 hx).le))]
      · rw [indicator_of_notMem hx, hβ1 (x, 0) (by simpa using hx)]
        rfl
    rw [h3, Int.cast_natCast] at h2
    have hu := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
      (isCompact_closedBall (0 : ℂ × ℂ) 2)).1
        ((hΦ.tendstoLocallyUniformlyOn_boxTaming isOpen_ball hα hg hh hlim).mono h23)
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ × ℂ) 2).exists_bound_of_continuousOn
      ((hΦ.continuousOn_boxTaming isOpen_ball hα hg hh).mono h23)
    obtain ⟨n₀, hn₀⟩ := h1.exists
    have hK : 0 ≤ K := (integral_nonneg fun _ => by positivity).trans (hn₀.2.2 0).integral_le
    refine h2.congr_dist (Metric.tendsto_nhds.2 fun ε hε => ?_)
    have hη : 0 < ε / (9 / 8 * K + 1) := by positivity
    filter_upwards [h1, Metric.tendstoUniformlyOn_iff.1 hu _ hη] with n ⟨h4, h5, h6⟩ h7
    have h8 := (ht n).dist_integral_le (h5.raise (a n)) isOpen_ball h4
      (h6 (a n)).toIsHolomorphicCycle (hg.comp (contMDiff_raise_univ (-a n)).continuous)
      (hh.comp (contMDiff_raise_univ (-a n)).continuous)
      (hasCompactSupport_comp_raise (hcomp hgW) _)
      (himage hgW _) (himage hhW _) hβ (η := ε / (9 / 8 * K + 1)) (fun q hq => ?_) (C := C)
      (fun q hq => ?_)
    · rw [Real.dist_0_eq_abs, abs_of_nonneg dist_nonneg]
      refine h8.trans_lt ((mul_le_mul_of_nonneg_left (h6 (a n)).integral_le
        (by positivity)).trans_lt ?_)
      rw [mul_assoc, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      linarith
    · rw [boxTaming_raise, hβ3 q (h23 (ball_subset_closedBall hq)), ← dist_eq_norm]
      exact (h7 q (ball_subset_closedBall hq)).le
    · rw [hβ3 q (h23 (ball_subset_closedBall hq))]
      exact hC q (ball_subset_closedBall hq)
  · have h3 : closedBall (0 : ℂ × ℂ) (3 / 2) ⊆ ball 0 3 := closedBall_subset_ball (by norm_num)
    have h4 := hw.eventually_notMem (Φ '' (closedBall 0 (3 / 2) ∩ {q | δ ≤ ‖q.2‖}))
      (((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const
        continuous_snd.norm)).image_of_continuousOn (hΦ.contMDiffOn.continuousOn.mono
          (inter_subset_left.trans h3))) (subset_univ _) ?_
    · filter_upwards [h4] with n hn q hq hqZ
      exact not_le.1 fun h => hn _ (mem_image_of_mem _ ⟨hq, h⟩) hqZ
    · rintro _ ⟨q, hq, rfl⟩
      by_contra h
      have h5 : δ ≤ ‖q.2‖ := hq.2
      rw [(hwΦ q (h3 hq.1) h).2, norm_zero] at h5
      exact hδ.not_ge h5

end EmbeddedContact
