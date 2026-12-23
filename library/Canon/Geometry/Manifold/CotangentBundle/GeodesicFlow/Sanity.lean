/-
Tests and examples for Riemannian metrics, normalized geodesic flows and boundaries at infinity.
-/
import Canon.Geometry.Manifold.CotangentBundle.GeodesicFlow
import Canon.Lemmas.ComplementaryLemmas.Cotangent.FlatGeodesic
import Canon.Lemmas.ComplementaryLemmas.Cotangent.HalfLine

namespace GeodesicFlowSanity

noncomputable section

open Manifold Set Filter Bundle ComplementaryLemmas ComplementaryLemmas.CotangentLine
open MicrolocalSheaf (ofPair toPair continuous_ofPair continuous_toPair)
open scoped Manifold ContDiff Topology

section Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {g : ∀ x : M, TangentSpace I x ≃ₗ[ℝ] (TangentSpace I x →L[ℝ] ℝ)}

/-- The scalar product of a metric is symmetric. -/
theorem isRiemannianMetric_symm (hg : IsRiemannianMetric g) (x : M) (v w : TangentSpace I x) :
    g x v w = g x w v := by
  obtain ⟨G, hG⟩ := hg
  rw [← hG, ← hG, G.symm]

/-- The scalar product of a metric is positive definite. -/
theorem isRiemannianMetric_pos (hg : IsRiemannianMetric g) (x : M) {v : TangentSpace I x}
    (hv : v ≠ 0) : 0 < g x v v := by
  obtain ⟨G, hG⟩ := hg
  exact (G.pos x v hv).trans_eq (hG x v v)

/-- The scalar product of smooth vector fields is a smooth function. -/
theorem isRiemannianMetric_contMDiff (hg : IsRiemannianMetric g) {v w : ∀ x : M, TangentSpace I x}
    (hv : ContMDiff I I.tangent ∞ fun x => (⟨x, v x⟩ : TangentBundle I M))
    (hw : ContMDiff I I.tangent ∞ fun x => (⟨x, w x⟩ : TangentBundle I M)) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ fun x => g x (v x) (w x) := by
  obtain ⟨G, hG⟩ := hg
  intro x
  have h : ContMDiffAt I (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun x => TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) x (G.inner x (v x) (w x))) x :=
    ContMDiffAt.clm_bundle_apply₂ (F₁ := E) (F₂ := E) G.contMDiff.contMDiffAt hv.contMDiffAt
      hw.contMDiffAt
  simp only [contMDiffAt_totalSpace] at h
  exact h.2.congr_of_eventuallyEq (.of_forall fun x => (hG x _ _).symm)

/-- The negative of the scalar product of a Euclidean space is not a metric. -/
theorem not_isRiemannianMetric_neg : ¬ IsRiemannianMetric fun x : ℝ =>
    (flatMetric x).trans (LinearEquiv.neg ℝ) := by
  intro h
  have h1 : 0 < -inner ℝ (1 : ℝ) 1 := isRiemannianMetric_pos h (0 : ℝ) (one_ne_zero (α := ℝ))
  norm_num at h1

end Metric

section Boundary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {hg : IsRiemannianMetric (flatMetric (E := E))} {L : Set (CotangentBundle 𝓘(ℝ, E) E)}

/-- The filter of covectors of `L` whose length tends to infinity. -/
def atInfinity (L : Set (CotangentBundle 𝓘(ℝ, E) E)) : Filter (CotangentBundle 𝓘(ℝ, E) E) :=
  comap (fun p => ‖(toPair p).2‖) atTop ⊓ 𝓟 L

/-- The covector of length `1` in the direction of a covector. -/
def direction (p : CotangentBundle 𝓘(ℝ, E) E) : CotangentBundle 𝓘(ℝ, E) E :=
  ofPair ((toPair p).1, ‖(toPair p).2‖⁻¹ • (toPair p).2)

theorem mem_boundaryAtInfinity_flatMetric_iff {q : CotangentBundle 𝓘(ℝ, E) E} :
    q ∈ boundaryAtInfinity hg L ↔ MapClusterPt q (atInfinity L) direction := by
  have h : (fun p : CotangentBundle 𝓘(ℝ, E) E =>
      CotangentSpace.covectorNorm (flatMetric p.proj) p.2) = fun p => ‖(toPair p).2‖ :=
    funext fun p => covectorNorm_flatMetric p.proj (toPair p).2
  have h1 : (fun p : CotangentBundle 𝓘(ℝ, E) E => (⟨p.proj,
      (CotangentSpace.covectorNorm (flatMetric p.proj) p.2)⁻¹ • p.2⟩ : CotangentBundle 𝓘(ℝ, E) E)) =
        direction :=
    funext fun p => congrArg (fun r : ℝ => ofPair (p.proj, r⁻¹ • (toPair p).2)) (congrFun h p)
  unfold boundaryAtInfinity atInfinity
  rw [h, h1]
  rfl

omit [CompleteSpace E] in
theorem eventually_norm_pos : ∀ᶠ p in atInfinity L, 0 < ‖(toPair p).2‖ :=
  (tendsto_comap.eventually_gt_atTop 0).filter_mono inf_le_left

/-- The boundary at infinity consists of covectors of length `1`. -/
theorem norm_eq_one_of_mem_boundaryAtInfinity {q : CotangentBundle 𝓘(ℝ, E) E}
    (hq : q ∈ boundaryAtInfinity hg L) : ‖(toPair q).2‖ = 1 := by
  have h1 := (mem_boundaryAtInfinity_flatMetric_iff.1 hq).tendsto_comp
    ((continuous_toPair.snd.norm).tendsto q)
  have h2 : Tendsto (fun p => ‖(toPair (direction p)).2‖) (atInfinity L) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_norm_pos] with p hp
    change 1 = ‖‖(toPair p).2‖⁻¹ • (toPair p).2‖
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hp.ne']
  exact eq_of_nhds_neBot (ClusterPt.mono h1 h2)

/-- A set of bounded covectors has no boundary at infinity. -/
theorem boundaryAtInfinity_of_bounded {C : ℝ} (hL : ∀ p ∈ L, ‖(toPair p).2‖ ≤ C) :
    boundaryAtInfinity hg L = ∅ := by
  refine eq_empty_of_forall_notMem fun q hq => ?_
  have h1 : ∀ᶠ p in atInfinity L, False := by
    filter_upwards [(tendsto_comap.eventually_gt_atTop C).filter_mono inf_le_left,
      mem_inf_of_right (mem_principal_self L)] with p hp hpL using (hL p hpL).not_gt hp
  have h2 : (atInfinity L).NeBot :=
    ((mem_boundaryAtInfinity_flatMetric_iff.1 hq).neBot.mono inf_le_right).of_map
  exact h1.exists.elim fun _ h => h

/-- The boundary at infinity of a closed conical set is the set of its covectors of length `1`. -/
theorem boundaryAtInfinity_conical (hL : IsClosed L)
    (h : ∀ (x : E) (ξ : E →L[ℝ] ℝ) (s : ℝ), 0 < s → ofPair (x, ξ) ∈ L → ofPair (x, s • ξ) ∈ L) :
    boundaryAtInfinity hg L = {q | q ∈ L ∧ ‖(toPair q).2‖ = 1} := by
  ext q
  constructor
  · intro hq
    refine ⟨?_, norm_eq_one_of_mem_boundaryAtInfinity hq⟩
    have h1 : Tendsto direction (atInfinity L) (𝓟 L) := by
      refine tendsto_principal.2 ?_
      filter_upwards [eventually_norm_pos, mem_inf_of_right (mem_principal_self L)] with p hp hpL
      exact h _ _ _ (inv_pos.2 hp) hpL
    exact hL.closure_subset (mem_closure_iff_clusterPt.2
      (ClusterPt.mono (mem_boundaryAtInfinity_flatMetric_iff.1 hq) h1))
  · rintro ⟨hqL, hq⟩
    refine mem_boundaryAtInfinity_flatMetric_iff.2 ?_
    have h1 : Tendsto (fun s : ℝ => ofPair ((toPair q).1, s • (toPair q).2)) atTop
        (atInfinity L) := by
      refine tendsto_inf.2 ⟨tendsto_comap_iff.2 ?_, tendsto_principal.2 ?_⟩
      · refine tendsto_abs_atTop_atTop.congr fun s => ?_
        change |s| = ‖s • (toPair q).2‖
        rw [norm_smul, hq, mul_one, Real.norm_eq_abs]
      · filter_upwards [eventually_gt_atTop 0] with s hs using h _ _ _ hs hqL
    refine MapClusterPt.of_comp h1 (Tendsto.mapClusterPt (tendsto_const_nhds.congr' ?_))
    filter_upwards [eventually_gt_atTop 0] with s hs
    refine congrArg (fun ξ => ofPair ((toPair q).1, ξ)) (?_ : (toPair q).2 =
      ‖s • (toPair q).2‖⁻¹ • s • (toPair q).2)
    rw [norm_smul, hq, mul_one, Real.norm_of_nonneg hs.le, inv_smul_smul₀ hs.ne']

end Boundary

/-- The normalized geodesics of a Euclidean space are the straight lines with unit speed. -/
theorem isNormalizedGeodesicFlow_flat {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {γ : ℝ → CotangentBundle 𝓘(ℝ, E) E → CotangentBundle 𝓘(ℝ, E) E} :
    IsNormalizedGeodesicFlow flatMetric γ ↔ ∀ t p, γ t p =
      ofPair ((toPair p).1 + t • ‖(toPair p).2‖⁻¹ •
        (InnerProductSpace.toDual ℝ E).symm (toPair p).2, (toPair p).2) :=
  isNormalizedGeodesicFlow_flatMetric_iff.trans
    ⟨fun h t p => by rw [h]; rfl, fun h => funext₂ h⟩

/-- The negative of the scalar product has no normalized geodesic flow. -/
theorem not_isNormalizedGeodesicFlow_neg (γ : ℝ → CotangentBundle 𝓘(ℝ, ℝ) ℝ →
    CotangentBundle 𝓘(ℝ, ℝ) ℝ) :
    ¬ IsNormalizedGeodesicFlow (fun x => (flatMetric x).trans (LinearEquiv.neg ℝ)) γ :=
  fun h => not_isRiemannianMetric_neg h.isRiemannianMetric

/-- The covectors `n/x dx` over the half-line `x > 0` have one limit at infinity, `dx` over `0`. -/
theorem boundaryAtInfinity_halfLine {n : ℝ} (hn : 0 < n) :
    boundaryAtInfinity isRiemannianMetric_flatMetric (halfLineGraph n) = {covector 0 1} :=
  boundaryAtInfinity_halfLineGraph hn

end

end GeodesicFlowSanity
