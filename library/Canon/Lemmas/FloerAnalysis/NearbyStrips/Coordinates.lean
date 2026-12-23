/-
Holomorphic coordinates of a complex manifold along a holomorphic disc.
-/
import Canon.Lemmas.FloerAnalysis.CR.EquicontinuousReps
import Canon.Lemmas.FloerAnalysis.NICE.RegularLinearised
import Canon.Lemmas.FloerAnalysis.TR.IndexBridge.EndAngles
import Canon.Lemmas.FloerAnalysis.TR.NearbySections

/-!
# Holomorphic coordinates along a disc

A chart family along a disc in a complex manifold is smooth but not holomorphic. Near each point of
the disc we find holomorphic coordinates in which it is nearly linear, with constants that do not
depend on the point.

## Main result

* `FloerAnalysis.NearbyStrips.exists_coordinates`: the coordinates.
-/

open Complex ContinuousLinearMap Filter FloerAnalysis.TR HeegaardFloer Metric Set Topology
open FloerAnalysis.IndexBridge (toComplex)
open scoped ContDiff ENNReal Manifold

noncomputable section

namespace FloerAnalysis.NearbyStrips

variable {d : ℕ}

/-- The complex linear map depends continuously on the real one. -/
private lemma continuous_toComplex :
    Continuous (toComplex : ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) := by
  have h : Continuous fun L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) =>
      Matrix.of fun i k => L (Pi.single k 1) i :=
    continuous_matrix fun i k => by fun_prop
  exact (LinearMap.continuous_of_finiteDimensional
    ((LinearMap.toContinuousLinearMap (𝕜 := ℂ) (E := Fin d → ℂ) (F' := Fin d → ℂ)).toLinearMap ∘ₗ
      (Matrix.toLin' (R := ℂ) (m := Fin d) (n := Fin d)).toLinearMap)).comp h

/-- The complex linear map agrees with the real one on the real vectors. -/
private lemma toComplex_of_mem (L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) {v : Fin d → ℂ}
    (hv : v ∈ realVectors d) : toComplex L v = L v := by
  have h : v = ∑ k, (v k).re • (Pi.single k 1 : Fin d → ℂ) := by
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_ite, smul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, real_smul, mul_one]
    exact Complex.ext rfl (hv i)
  conv_rhs => rw [h, map_sum]
  ext i
  simp only [toComplex, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Matrix.mulVec,
    dotProduct, Matrix.of_apply, map_smul, Finset.sum_apply, Pi.smul_apply, real_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm]
  congr 1
  exact Complex.ext rfl (hv k)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- Holomorphic coordinates near a point of a chart family, in which it is nearly linear. -/
private def HasCoordinates (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (K ε δ : ℝ)
    (b : (ℝ × ℝ) × (Fin d → ℂ)) : Prop :=
  ∃ (N : Set X) (F : X → Fin d → ℂ) (L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)), IsOpen N ∧
    ContMDiffOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ω F N ∧
    (∀ v, ‖v‖ ≤ K * ‖L v‖ ∧ ‖L v‖ ≤ K * ‖v‖) ∧
    (b.1.1 = 0 ∨ b.1.1 = 1 → ∀ v ∈ realVectors d, L v = v) ∧
    ∀ q v w, dist q b.1 ≤ δ → dist v b.2 ≤ δ → dist w b.2 ≤ δ → Φ (q, v) ∈ N ∧ Φ (q, w) ∈ N ∧
      ‖F (Φ (q, w)) - F (Φ (q, v)) - L (w - v)‖ ≤ ε * ‖w - v‖

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ : Set X}
  {x y : X} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}

/-- Near a point the coordinates exist. -/
private lemma exists_hasCoordinates (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hΦ : IsStripCoeff (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ (R + 1)
      (chartLead Φ fun _ => complexStructurePath _) (chartZero Φ fun _ => complexStructurePath _))
    {b₀ : (ℝ × ℝ) × (Fin d → ℂ)} (hb₀ : b₀ ∈ strip ×ˢ ball 0 ρ) :
    ∃ s ∈ 𝓝 b₀, ∃ K, ∀ ε > 0, ∃ δ > 0, ∀ b ∈ s,
      (b.1.1 = 0 ∨ b.1.1 = 1 → b.2 ∈ realVectors d) → HasCoordinates Φ K ε δ b := by
  set ϕ := chartAt (Fin d → ℂ) (Φ b₀)
  set g : (ℝ × ℝ) × (Fin d → ℂ) → Fin d → ℂ := ϕ ∘ Φ
  set U := V ∩ Φ ⁻¹' ϕ.source
  have hU : IsOpen U :=
    h.contMDiffOn.continuousOn.isOpen_inter_preimage h.isOpen_source ϕ.open_source
  have hbU : b₀ ∈ U := ⟨h.subset_source hb₀, mem_chart_source _ _⟩
  have hg : ContDiffOn ℝ ∞ g U := contMDiffOn_iff_contDiffOn.1
    ((contMDiffOn_chart (I := 𝓘(ℝ, Fin d → ℂ))).comp (h.contMDiffOn.mono inter_subset_left)
      fun q hq => hq.2)
  set A : (ℝ × ℝ) × (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun b =>
    (fderiv ℝ g b).comp (inr ℝ (ℝ × ℝ) (Fin d → ℂ)) with hA
  have hAc : ContinuousOn A U :=
    (hg.continuousOn_fderiv_of_isOpen hU (by simp)).clm_comp continuousOn_const
  have hmd : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ b₀ :=
    (h.contMDiffOn.contMDiffAt (h.isOpen_source.mem_nhds hbU.1)).mdifferentiableAt (by simp)
  have hA0 : (A b₀).IsInvertible := (GLUB.chart_coefficients_eq
    (J := complexStructurePath X) hmd hbU.2 (h.isInvertible _ hbU.1)).1
  -- the complex linear maps
  obtain ⟨B, hBc, hB0, hB⟩ : ∃ B : (ℝ × ℝ) × (Fin d → ℂ) → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ),
      ContinuousAt B b₀ ∧ (B b₀).IsInvertible ∧ ∀ᶠ b in 𝓝 b₀, b.1.1 = 0 ∨ b.1.1 = 1 →
        b.2 ∈ realVectors d → ∀ v ∈ realVectors d, B b v = A b v := by
    by_cases hb : (b₀.1.1 = 0 ∨ b₀.1.1 = 1) ∧ b₀.2 ∈ realVectors d
    · refine ⟨fun b => toComplex (A b), continuous_toComplex.continuousAt.comp
        (hAc.continuousAt (hU.mem_nhds hbU)), ?_, .of_forall fun b _ _ v hv =>
          toComplex_of_mem _ hv⟩
      have hinj : Function.Injective (toComplex (A b₀)) := by
        refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
        obtain ⟨r, hr, s, hs, rfl⟩ : ∃ r ∈ realVectors d, ∃ s ∈ realVectors d, v = r + I • s :=
          ⟨fun k => (v k).re, fun k => ofReal_im _, fun k => (v k).im, fun k => ofReal_im _,
            funext fun k => by simp [mul_comm I, re_add_im]⟩
        rw [map_add, map_smul, toComplex_of_mem _ hr, toComplex_of_mem _ hs] at hv
        have h1 : A b₀ (GLUB.chartA Φ (complexStructurePath X) b₀ s) = I • A b₀ s :=
          (fibreDeriv_chartA_smulI (e := ϕ) hmd
            (mdifferentiableAt_atlas (chart_mem_atlas _ _) hbU.2) (h.isInvertible _ hbU.1)).1 s
        rw [← h1, ← map_add] at hv
        have h2 := hA0.bijective.1 (hv.trans (map_zero _).symm)
        have h3 : s = 0 := by
          refine hΦ.totallyReal b₀.1 hb₀.1 hb.1 (0, b₀.2) ⟨mem_univ _, hb₀.2⟩ hb.2 s hs ?_
          change GLUB.chartA Φ (complexStructurePath X) b₀ s ∈ _
          rw [← neg_eq_of_add_eq_zero_right h2]
          exact fun k => by simp [hr k]
        rw [h3, map_zero, add_zero] at h2
        rw [h2, h3, smul_zero, add_zero]
      exact ⟨(LinearEquiv.ofInjectiveEndo (toComplex (A b₀)).toLinearMap
        hinj).toContinuousLinearEquiv, rfl⟩
    · refine ⟨fun _ => .id ℂ _, continuousAt_const, ⟨.refl ℂ _, rfl⟩, ?_⟩
      have hcl : IsClosed {b : (ℝ × ℝ) × (Fin d → ℂ) | (b.1.1 = 0 ∨ b.1.1 = 1) ∧
          b.2 ∈ realVectors d} := by
        exact .inter (.union (isClosed_eq (by fun_prop) continuous_const)
          (isClosed_eq (by fun_prop) continuous_const))
            ((CR.realSubspace d).closed_of_finiteDimensional.preimage continuous_snd)
      filter_upwards [hcl.isOpen_compl.mem_nhds hb] with b hb' h1 h2
      exact absurd ⟨h1, h2⟩ hb'
  -- bounds near the point
  have hAb := hAc.continuousAt (hU.mem_nhds hbU)
  have hAi : ContinuousAt (fun b => (A b).inverse) b₀ :=
    (hA0.contDiffAt_map_inverse (n := 0)).continuousAt.comp hAb
  have hBi : ContinuousAt (fun b => (B b).inverse) b₀ :=
    (hB0.contDiffAt_map_inverse (n := 0)).continuousAt.comp hBc
  set M := ‖A b₀‖ + ‖(A b₀).inverse‖ + ‖B b₀‖ + ‖(B b₀).inverse‖ + 1
  have hM : 0 < M := by positivity
  have hev : ∀ᶠ b in 𝓝 b₀, b ∈ U ∧ (A b).IsInvertible ∧ (B b).IsInvertible ∧ ‖A b‖ < M ∧
      ‖(A b).inverse‖ < M ∧ ‖B b‖ < M ∧ ‖(B b).inverse‖ < M ∧ (b.1.1 = 0 ∨ b.1.1 = 1 →
        b.2 ∈ realVectors d → ∀ v ∈ realVectors d, B b v = A b v) := by
    have h1 := norm_nonneg (A b₀)
    have h2 := norm_nonneg (A b₀).inverse
    have h3 := norm_nonneg (B b₀)
    have h4 := norm_nonneg (B b₀).inverse
    filter_upwards [hU.mem_nhds hbU, hAb.eventually (ContinuousLinearEquiv.isOpen.mem_nhds hA0),
      hBc.eventually (ContinuousLinearEquiv.isOpen.mem_nhds hB0),
      hAb.norm.eventually_lt_const (show ‖A b₀‖ < M by linarith),
      hAi.norm.eventually_lt_const (show ‖(A b₀).inverse‖ < M by linarith),
      hBc.norm.eventually_lt_const (show ‖B b₀‖ < M by linarith),
      hBi.norm.eventually_lt_const (show ‖(B b₀).inverse‖ < M by linarith), hB]
      with b g1 g2 g3 g4 g5 g6 g7 g8 using ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩
  obtain ⟨η, hη, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 hev
  have huc := (isCompact_closedBall b₀ η).uniformContinuousOn_of_continuous
    (hAc.mono fun b hb => (hball hb).1)
  refine ⟨ball b₀ (η / 2), ball_mem_nhds _ (half_pos hη), M ^ 2, fun ε hε => ?_⟩
  obtain ⟨δ, hδ, hlt⟩ := Metric.uniformContinuousOn_iff.1 huc (ε / M) (div_pos hε hM)
  refine ⟨min (η / 2) (δ / 2), by positivity, fun b hb hreal => ?_⟩
  obtain ⟨hbU', hAb', hBb', hA1, hA2, hB1, hB2, hAB⟩ := hball (ball_subset_closedBall
    (ball_subset_ball (half_le_self hη.le) hb))
  refine ⟨ϕ.source, fun z => (B b).inverse (ϕ z), ((B b).inverse.restrictScalars ℝ).comp (A b),
    ϕ.open_source, ?_, fun v => ⟨?_, ?_⟩, fun hb1 v hv => ?_, fun q v w hq hv hw => ?_⟩
  · exact (B b).inverse.contMDiff.comp_contMDiffOn contMDiffOn_chart
  · calc ‖v‖ = ‖(A b).inverse (B b ((B b).inverse (A b v)))‖ := by
          rw [hBb'.self_apply_inverse, hAb'.inverse_apply_self]
      _ ≤ M * (M * ‖(B b).inverse (A b v)‖) :=
          ((A b).inverse.le_of_opNorm_le hA2.le _).trans
            (mul_le_mul_of_nonneg_left ((B b).le_of_opNorm_le hB1.le _) hM.le)
      _ = _ := by
          rw [sq, mul_assoc]
          rfl
  · rw [sq, mul_assoc]
    exact ((B b).inverse.le_of_opNorm_le hB2.le _).trans
      (mul_le_mul_of_nonneg_left ((A b).le_of_opNorm_le hA1.le _) hM.le)
  · change (B b).inverse (A b v) = v
    rw [← hAB hb1 (hreal hb1) v hv, hBb'.inverse_apply_self]
  · have hclose (v : Fin d → ℂ) (hv : dist v b.2 ≤ min (η / 2) (δ / 2)) :
        (q, v) ∈ closedBall b₀ η ∧ dist (q, v) b < δ := by
      have h1 := dist_triangle (q, v) b b₀
      have h2 : dist (q, v) b ≤ min (η / 2) (δ / 2) := max_le hq hv
      rw [mem_ball] at hb
      exact ⟨mem_closedBall.2 (by linarith [h2.trans (min_le_left _ _)]),
        by linarith [h2.trans (min_le_right _ _)]⟩
    have hbb : b ∈ closedBall b₀ η := ball_subset_closedBall (ball_subset_ball
      (half_le_self hη.le) hb)
    have key := (convex_closedBall b.2 (min (η / 2) (δ / 2))
      ).norm_image_sub_le_of_norm_hasFDerivWithin_le' (f := fun v => g (q, v))
        (f' := fun v => A (q, v)) (C := ε / M) (φ := A b) (fun v hv =>
        (((hg.differentiableOn (by simp)).differentiableAt (hU.mem_nhds (hball (hclose v hv).1).1)
          ).hasFDerivAt.comp v (hasFDerivAt_prodMk_right q v)).hasFDerivWithinAt) (fun v hv =>
        (dist_eq_norm (A (q, v)) (A b)).symm.trans_le
          (hlt _ (hclose v hv).1 _ hbb (hclose v hv).2).le) hv hw
    refine ⟨(hball (hclose v hv).1).1.2, (hball (hclose w hw).1).1.2, ?_⟩
    calc _ = ‖(B b).inverse (g (q, w) - g (q, v) - A b (w - v))‖ := by
          rw [map_sub (B b).inverse, map_sub (B b).inverse]
          rfl
      _ ≤ M * (ε / M * ‖w - v‖) :=
          ((B b).inverse.le_of_opNorm_le hB2.le _).trans (mul_le_mul_of_nonneg_left key hM.le)
      _ = ε * ‖w - v‖ := by field_simp

/-- On compact sets the constants do not depend on the point. -/
private lemma exists_forall_hasCoordinates (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hΦ : IsStripCoeff (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ (R + 1)
      (chartLead Φ fun _ => complexStructurePath _) (chartZero Φ fun _ => complexStructurePath _))
    {C : Set ((ℝ × ℝ) × (Fin d → ℂ))} (hC : IsCompact C) (hCs : C ⊆ strip ×ˢ ball 0 ρ) :
    ∃ K, ∀ ε > 0, ∃ δ > 0, ∀ b ∈ C,
      (b.1.1 = 0 ∨ b.1.1 = 1 → b.2 ∈ realVectors d) → HasCoordinates Φ K ε δ b := by
  refine hC.induction_on (p := fun C => ∃ K, ∀ ε > 0, ∃ δ > 0, ∀ b ∈ C, (b.1.1 = 0 ∨ b.1.1 = 1 →
    b.2 ∈ realVectors d) → HasCoordinates Φ K ε δ b) ⟨0, fun ε _ => ⟨1, one_pos, by simp⟩⟩ ?_ ?_ ?_
  · rintro s t hst ⟨K, hK⟩
    refine ⟨K, fun ε hε => ?_⟩
    obtain ⟨δ, hδ, hδt⟩ := hK ε hε
    exact ⟨δ, hδ, fun b hb => hδt b (hst hb)⟩
  · rintro s t ⟨K, hK⟩ ⟨K', hK'⟩
    refine ⟨max K K', fun ε hε => ?_⟩
    obtain ⟨δ, hδ, hδs⟩ := hK ε hε
    obtain ⟨δ', hδ', hδt⟩ := hK' ε hε
    have hmono {K₁ δ₁ : ℝ} {b : (ℝ × ℝ) × (Fin d → ℂ)} (hK₁ : K₁ ≤ max K K')
        (hδ₁ : min δ δ' ≤ δ₁) :
        HasCoordinates Φ K₁ ε δ₁ b → HasCoordinates Φ (max K K') ε (min δ δ') b := by
      rintro ⟨N, F, L, h1, h2, h3, h4, h5⟩
      exact ⟨N, F, L, h1, h2, fun v => ⟨(h3 v).1.trans (by gcongr), (h3 v).2.trans (by gcongr)⟩, h4,
        fun q v w hq hv hw => h5 q v w (hq.trans hδ₁) (hv.trans hδ₁) (hw.trans hδ₁)⟩
    refine ⟨min δ δ', lt_min hδ hδ', fun b hb hr => hb.elim (fun hb => ?_) fun hb => ?_⟩
    · exact hmono (le_max_left _ _) (min_le_left _ _) (hδs b hb hr)
    · exact hmono (le_max_right _ _) (min_le_right _ _) (hδt b hb hr)
  · intro b hb
    obtain ⟨s, hs, hK⟩ := exists_hasCoordinates h hΦ (hCs hb)
    exact ⟨s, mem_nhdsWithin_of_mem_nhds hs, hK⟩

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- Points near a point of the chart family have coordinates near those of the point. -/
private lemma exists_forall_norm_lt [CompactSpace X] [T2Space X]
    (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) {C : Set ((ℝ × ℝ) × (Fin d → ℂ))} (hC : IsCompact C)
    (hCV : C ⊆ V) {δ : ℝ} (hδ : 0 < δ) :
    ∃ O ∈ 𝓝ˢ (diagonal X), ∀ b ∈ C, ∀ z, (Φ b, z) ∈ O →
      (b.1, z) ∈ W ∧ ‖Ψ (b.1, z) - b.2‖ < δ := by
  set m : ((ℝ × ℝ) × (Fin d → ℂ)) × X → (ℝ × ℝ) × X := fun a => (a.1.1, a.2)
  have hm : Continuous m := by fun_prop
  set D := m ⁻¹' W ∩ (fun a => ‖Ψ (m a) - a.1.2‖) ⁻¹' Iio δ
  have hD : IsOpen D := (ContinuousOn.norm (.sub (h.contMDiffOn_inverse.continuousOn.comp
    hm.continuousOn fun a ha => ha) (by fun_prop))).isOpen_inter_preimage
      (h.isOpen_target.preimage hm) isOpen_Iio
  have hc : IsCompact ((fun a : ((ℝ × ℝ) × (Fin d → ℂ)) × X => (Φ a.1, a.2)) ''
      ((C ×ˢ univ) \ D)) := by
    refine ((hC.prod isCompact_univ).diff hD).image_of_continuousOn (.prodMk ?_ (by fun_prop))
    exact h.contMDiffOn.continuousOn.comp (by fun_prop) fun a ha => hCV ha.1.1
  refine ⟨_, hc.isClosed.isOpen_compl.mem_nhdsSet.2 ?_, fun b hb z hz => ?_⟩
  · rintro _ hp ⟨a, ⟨ha, haD⟩, rfl⟩
    refine haD ?_
    have h1 := h.left_inv a.1 (hCV ha.1)
    rw [show Φ a.1 = a.2 from hp] at h1
    exact ⟨h1.1, by simp [m, h1.2, hδ]⟩
  · by_contra hbz
    exact hz ⟨(b, z), ⟨⟨hb, mem_univ _⟩, hbz⟩, rfl⟩

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- A point of the strip can be moved to a bounded time, and the chart family near it with it. -/
private lemma exists_shift (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) (t : ℝ) :
    ∃ s : ℝ, |t + s| ≤ R + 2 ∧ ∀ q : ℝ × ℝ, |q.2 - t| ≤ 1 →
      (∀ v, (q, v) ∈ V → Φ (q, v) = Φ ((q.1, q.2 + s), v)) ∧
      ∀ z, ((q.1, q.2 + s), z) ∈ W → (q, z) ∈ W ∧ Ψ (q, z) = Ψ ((q.1, q.2 + s), z) := by
  have hR := h.time_nonneg
  rcases le_or_gt |t| (R + 2) with ht | ht
  · exact ⟨0, by simpa, fun q _ => by simp⟩
  rcases lt_abs.1 ht with ht | ht
  · refine ⟨R + 2 - t, by simp [abs_of_nonneg (by linarith : 0 ≤ R + 2)], fun q hq => ?_⟩
    have h1 := abs_le.1 hq
    exact ⟨fun v hv => (h.static_pos (q, v) _ hv (by linarith) (by linarith)).2, fun z hz =>
      h.inverse_static_pos hz (by linarith) (by linarith)⟩
  · refine ⟨-(R + 2) - t, by rw [add_sub_cancel, abs_neg, abs_of_nonneg (by linarith)],
      fun q hq => ?_⟩
    have h1 := abs_le.1 hq
    exact ⟨fun v hv => (h.static_neg (q, v) _ hv (by linarith) (by linarith)).2, fun z hz =>
      h.inverse_static_neg hz (by linarith) (by linarith)⟩

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {u : C(closedBall (0 : ℂ) 1, X)} {ξ : StripSections d p}

/-- **Holomorphic coordinates along a disc.** In them the difference of a nearby point from the disc
is nearly a linear function of the difference in the chart family, with constants that do not depend
on the time. At the edges this function is one on the real vectors. -/
theorem exists_coordinates [CompactSpace X] [T2Space X] (hp : 2 < p) (hp' : p ≠ ⊤)
    (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hΦ : IsStripCoeff (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ (R + 1)
      (chartLead Φ fun _ => complexStructurePath _) (chartZero Φ fun _ => complexStructurePath _))
    (hξ : IsSectionOf Φ ρ ξ u) :
    ∃ K : ℝ, ∀ ε > 0, ∃ δ > 0, ∃ O ∈ 𝓝ˢ (diagonal X), ∀ c ∈ strip,
      ∃ (N : Set X) (F : X → Fin d → ℂ) (L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)), IsOpen N ∧
        ContMDiffOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ω F N ∧
        (∀ v, ‖v‖ ≤ K * ‖L v‖ ∧ ‖L v‖ ≤ K * ‖v‖) ∧
        (c.1 = 0 ∨ c.1 = 1 → ∀ v ∈ realVectors d, L v = v) ∧
        ∀ q ∈ strip, dist q c ≤ δ → ∀ z, (stripForm u q, z) ∈ O → stripForm u q ∈ N ∧ z ∈ N ∧
          (q, z) ∈ W ∧ ‖F z - F (stripForm u q) - L (Ψ (q, z) - CR.rep ξ q)‖ ≤
            ε * ‖Ψ (q, z) - CR.rep ξ q‖ := by
  obtain ⟨r, hr, hle⟩ := hξ.1
  set C : Set ((ℝ × ℝ) × (Fin d → ℂ)) :=
    (Icc 0 1 ×ˢ Icc (-(R + 3)) (R + 3)) ×ˢ closedBall 0 r
  have hC : IsCompact C := (isCompact_Icc.prod isCompact_Icc).prod (isCompact_closedBall _ _)
  have hCs : C ⊆ strip ×ˢ ball 0 ρ :=
    prod_mono (prod_mono le_rfl (subset_univ _)) (closedBall_subset_ball hr)
  obtain ⟨K, hK⟩ := exists_forall_hasCoordinates h hΦ hC hCs
  refine ⟨K, fun ε hε => ?_⟩
  obtain ⟨δ, hδ, hδC⟩ := hK ε hε
  obtain ⟨O, hO, hOC⟩ := exists_forall_norm_lt h hC (hCs.trans h.subset_source) (half_pos hδ)
  obtain ⟨δ', hδ', hξu⟩ := (CR.hasEquicontinuousReps hp hp' (fun _ => CR.realSubspace d)
    fun _ => CR.realSubspace d).2 (δ / 2 / (‖ξ‖ + 1)) (by positivity)
  refine ⟨min 1 (min δ (δ' / 2)), by positivity, O, hO, fun c hc => ?_⟩
  obtain ⟨s, hs, hsq⟩ := exists_shift h c.2
  have hsC (q : ℝ × ℝ) (hq : q ∈ strip) (hqc : |q.2 - c.2| ≤ 1) :
      ((q.1, q.2 + s), CR.rep ξ q) ∈ C := by
    have h1 := abs_le.1 hqc
    have h2 := abs_le.1 hs
    exact ⟨⟨hq.1, by linarith, by linarith⟩, mem_closedBall_zero_iff.2 (hle q)⟩
  obtain ⟨N, F, L, hN, hF, hL, hLr, hest⟩ := hδC _ (hsC c hc (by simp)) fun hc' => by
    obtain ⟨c₁, c₂⟩ := c
    obtain rfl | rfl := hc'
    exacts [CR.rep_mem_left ξ c₂, CR.rep_mem_right ξ c₂]
  refine ⟨N, F, L, hN, hF, hL, hLr, fun q hq hqc z hz => ?_⟩
  have hqc₁ : |q.2 - c.2| ≤ 1 := (le_max_right _ _).trans (hqc.trans (min_le_left _ _))
  have hqc₂ : dist q c ≤ δ := hqc.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hqc₃ : ‖CR.rep ξ q - CR.rep ξ c‖ ≤ δ / 2 := by
    refine (hξu ξ q hq c hc ?_).trans ?_
    · linarith [hqc.trans ((min_le_right _ _).trans (min_le_right _ _))]
    · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      gcongr
      linarith
  have hu : Φ ((q.1, q.2 + s), CR.rep ξ q) = stripForm u q := by
    rw [hξ.2 q hq, (hsq q hqc₁).1 _ (h.subset_source ⟨hq, hξ.mem_ball q⟩)]
  obtain ⟨hW, hlt⟩ := hOC _ (hsC q hq hqc₁) z (by rwa [hu])
  obtain ⟨hW', hΨ⟩ := (hsq q hqc₁).2 z hW
  rw [hΨ]
  have key := hest (q.1, q.2 + s) (CR.rep ξ q) (Ψ ((q.1, q.2 + s), z))
    (by simpa [Prod.dist_eq] using hqc₂) (by rw [dist_eq_norm]; linarith) (by
      rw [dist_eq_norm]
      linarith [norm_sub_le_norm_sub_add_norm_sub (Ψ ((q.1, q.2 + s), z)) (CR.rep ξ q)
        (CR.rep ξ c)])
  rw [hu, (h.right_inv _ hW).2] at key
  exact ⟨key.1, key.2.1, hW', key.2.2⟩

end FloerAnalysis.NearbyStrips
