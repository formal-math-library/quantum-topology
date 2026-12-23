/-
Near a regular holomorphic curve of index one there is no other curve.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.BoundedZero
import Canon.Lemmas.EmbeddedContact.Nearby.GraphRemainder

/-!
# Curves of the same structure near a regular one

A regular holomorphic curve of index one is isolated, up to translation: near it there is no other
holomorphic curve for which a linear form vanishes.  The equation of the curves near it is nearly
linear at the punctures.

## Main result

* `EmbeddedContact.exists_forall_isOnlySolution_zero`
-/

universe u

open Complex EmbeddedContact.Ends FarFloer.Taubes Filter Manifold3 MeasureTheory Metric Set
open FurtherProofs.InstantonKnot
open Manifold (IsLocalAddition)
open scoped ContDiff Manifold Topology

noncomputable section

namespace EmbeddedContact

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {v : Parametrisation M} [CompactSpace v.Domain]
  [T2Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain] {σ : v.Domain → ℤˣ}
  {l : v.Domain → ℤ} {e : v.Domain → ℝ × Space} {Y : v.Domain → ℂ} {T : v.Domain → ℂ →L[ℝ] ℂ}
  {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ} {E : TangentBundle (𝓡 3) M → M}

/-- **Near a regular curve of index one** there is no other curve of the same structure. -/
theorem exists_forall_isOnlySolution_zero [CompactSpace M] [T2Space M] (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J) (hE : IsLocalAddition E)
    (hv : IsFramedCurve α J v σ l e Y T A) {θ : v.Domain → ℂ} (hθ : Continuous θ)
    (hθs : tsupport θ ⊆ v.interior) (hR : IsRegularTerm hv.isSurfaceField θ fun z =>
      -(T z).comp (ContinuousLinearMap.fst ℝ ℂ (ℂ × ℂ))) {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∃ r₀ > 0, ∀ r ∈ Ioo 0 r₀,
      IsOnlySolution hv.isSurfaceField θ r (graphTerm α J (complexStructure α J) E v e Y) 0 ∧
      ∀ S : v.Domain → ℝ → ℝ → ℂ →L[ℝ] ℂ, ∀ p ∈ v.punctures, S p 0 = A p → ∀ κ > 0,
        ∃ N ∈ 𝓝[≠] p, IsNearlyLinear v σ l (S p) p N r η ε κ
          (graphTerm α J (complexStructure α J) E v e Y) := by
  set R := graphTerm α J (complexStructure α J) E v e Y
  have hY := hv.isSurfaceField
  have hT := hv.isSurfacePotential
  obtain ⟨K, r₁, hr₁, hK⟩ := exists_norm_graphTerm_sub_add_le hα hn hJ hE hv
  have hR0 {z : v.Domain} (hz : z ∈ v.interior) : R z 0 = 0 ∧
      HasFDerivAt (R z) (-(T z).comp (ContinuousLinearMap.fst ℝ ℂ (ℂ × ℂ))) 0 :=
    hasFDerivAt_graphTerm hα hJ hE hv hz
  obtain ⟨K', hK'0, hK'⟩ : ∃ K' > 0, ∀ z ∈ v.interior, ∀ q : ℂ × ℂ × ℂ, ‖q‖ < r₁ →
      ‖R z q + T z q.1‖ ≤ K' * ‖q‖ * ‖q‖ := by
    refine ⟨max K 1, by positivity, fun z hz q hq => ?_⟩
    have h1 : ‖R z q - R z 0 + T z (q.1 - 0)‖ ≤ K * (‖q‖ + ‖(0 : ℂ × ℂ × ℂ)‖) * ‖q - 0‖ :=
      hK z hz q 0 hq (by simpa using hr₁)
    rw [(hR0 hz).1, sub_zero, sub_zero, sub_zero, norm_zero, add_zero] at h1
    exact h1.trans (by gcongr; exact le_max_left _ _)
  -- near the punctures the potential is near the loop
  let N (p : v.Domain) (δ : ℝ) : Set v.Domain := {z | z ∈ v.interior ∧
    ‖endTurn v p (σ p) (l p) z • T z - A p (endCoordinate v p (σ p) z).im‖ ≤ δ}
  have hN (p : v.Domain) (hp : p ∈ v.punctures) {δ : ℝ} (hδ : 0 < δ) : N p δ ∈ 𝓝[≠] p := by
    filter_upwards [(hT.tendsto p hp).norm.eventually_le_const (by simpa using hδ),
      eventually_mem_interior p] with z hz hz'
    exact ⟨hz', hz⟩
  have hN' {p z : v.Domain} {δ : ℝ} (hz : z ∈ N p δ) {q : ℂ × ℂ × ℂ} (hq : ‖q‖ < r₁) :
      ‖endTurn v p (σ p) (l p) z * R z q + A p (endCoordinate v p (σ p) z).im q.1‖ ≤
        K' * ‖q‖ * ‖q‖ + δ * ‖q.1‖ := by
    have h1 : endTurn v p (σ p) (l p) z * R z q + A p (endCoordinate v p (σ p) z).im q.1 =
        endTurn v p (σ p) (l p) z * (R z q + T z q.1) -
          (endTurn v p (σ p) (l p) z • T z - A p (endCoordinate v p (σ p) z).im) q.1 := by
      rw [sub_apply, smul_apply, smul_eq_mul]
      ring
    rw [h1]
    refine (norm_sub_le _ _).trans (add_le_add ?_ (ContinuousLinearMap.le_of_opNorm_le _ hz.2 _))
    rw [norm_mul, norm_endTurn, one_mul]
    exact hK' z hz.1 q hq
  obtain ⟨η₁, hη₁, h⟩ := exists_forall_eq_zero hY (S := fun p _ => A p) (θ := θ)
    (fun p hp => ⟨(hT.isSymmetricLoop p hp).contDiff.continuous.comp continuous_snd, fun _ _ =>
      ⟨hT.isSymmetricLoop p hp, hv.isNondegeneratePotential p hp⟩⟩) hθ hθs
  obtain ⟨C, hC⟩ := hT.exists_norm_le
  have hB : ContinuousOn (fun z => -(T z).comp (ContinuousLinearMap.fst ℝ ℂ (ℂ × ℂ))) v.interior :=
    (hT.contMDiffOn.continuousOn.clm_comp continuousOn_const).neg
  have hBC (z : v.Domain) : ‖-(T z).comp (ContinuousLinearMap.fst ℝ ℂ (ℂ × ℂ))‖ ≤ C := by
    rw [norm_neg]
    exact ((T z).opNorm_comp_le _).trans ((mul_le_of_le_one_right (norm_nonneg _)
      (ContinuousLinearMap.norm_fst_le ..)).trans (hC z))
  obtain ⟨μ, Q, hμ, -, -, h⟩ := h _ hB ⟨C, fun z _ => hBC z⟩ hR (fun _ => 0) (fun _ _ => by simp)
    (fun p => N p (η₁ / 2)) (fun p hp => hN p hp (half_pos hη₁)) 0
  obtain ⟨c, hc, hcμ, hcη₁, hcη, hcε⟩ : ∃ c > 0, c ≤ μ ∧ c ≤ η₁ / 2 ∧ c ≤ η / 2 ∧ c ≤ ε :=
    ⟨min (min μ (η₁ / 2)) (min (η / 2) ε), by positivity, by simp, by simp, by simp, by simp⟩
  refine ⟨min r₁ (c / K'), by positivity, fun r hr => ?_⟩
  have hr1 : r < r₁ := hr.2.trans_le (min_le_left _ _)
  have hrc : K' * r ≤ c := by
    have := (hr.2.trans_le (min_le_right _ _)).le
    rwa [le_div_iff₀' hK'0] at this
  refine ⟨?_, fun S p hp hSA κ hκ => ⟨N p (η / 2), hN p hp (half_pos hη), fun a ha =>
    ⟨0, by simp, fun z hz q hq hqa => ?_⟩⟩⟩
  · have h0 (z : v.Domain) : fieldJet Y 0 z = 0 := by
      have h1 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (0 : v.Domain → ℂ) z = 0 := mfderiv_const
      simp only [fieldJet, h1]
      rfl
    refine ⟨⟨contMDiffOn_const, fun z hz => ?_⟩, ⟨0, hr.1, fun z _ => ?_⟩, ⟨0, ?_⟩, ?_,
      fun f' hf' hf'r hf'θ => ?_, ?_⟩
    · rw [h0, (hR0 hz).1, surfaceOperator_eq_zero fun _ => .rfl]
    · rw [h0, norm_zero]
    · filter_upwards [weakJet_zero_ae (hY := hY)] with z hz
      rw [hz, h0]
    · simp
    · refine h f' ∅ hf'.contMDiffOn ⟨r, hf'r⟩ hf'θ (by simp) fun z hz => ?_
      have hq := hf'r z hz
      have h2 : K' * ‖fieldJet Y f' z‖ ≤ c := (mul_le_mul_of_nonneg_left hq hK'0.le).trans hrc
      rw [hf'.operator_eq z hz]
      refine ⟨fun _ => ?_, fun p _ hzp => (hN' hzp (hq.trans_lt hr1)).trans ?_⟩
      · rw [neg_apply, sub_neg_eq_add, indicator_empty, zero_mul, add_zero]
        refine (hK' z hz _ (hq.trans_lt hr1)).trans ?_
        gcongr
        exact h2.trans hcμ
      · have h3 := mul_le_mul_of_nonneg_right (h2.trans hcη₁) (norm_nonneg (fieldJet Y f' z))
        linarith [mul_le_mul_of_nonneg_left (norm_fst_le (fieldJet Y f' z)) (half_pos hη₁).le]
    · have h2 (z : surface v) : fderiv ℝ (R z) (fieldJet Y 0 z) =
          -(T z).comp (ContinuousLinearMap.fst ℝ ℂ (ℂ × ℂ)) := by
        rw [h0]
        exact (hR0 z.2).2.fderiv
      intro g c
      simpa only [h2] using hR g c
  · rw [hSA]
    refine (hN' hz (hq.trans hr1)).trans ?_
    have h1 : ‖q‖ ≤ ‖q.1‖ + ‖q.2‖ :=
      max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
    have h2 : K' * ‖q‖ ≤ c := (mul_le_mul_of_nonneg_left hq.le hK'0.le).trans hrc
    calc K' * ‖q‖ * ‖q‖ + η / 2 * ‖q.1‖ ≤ c * (‖q.1‖ + ‖q.2‖) + η / 2 * ‖q.1‖ := by gcongr
      _ ≤ η / 2 * ‖q.1‖ + ε * ‖q.2‖ + η / 2 * ‖q.1‖ := by rw [mul_add]; gcongr
      _ ≤ η * a + ε * ‖q.2‖ + κ := by linarith [mul_le_mul_of_nonneg_left hqa hη.le]

end EmbeddedContact
