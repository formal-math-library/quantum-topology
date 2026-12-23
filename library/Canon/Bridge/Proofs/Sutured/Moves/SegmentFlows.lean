/-
The flows of a segment of complete fields depend smoothly on the parameter.
-/
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.SegmentFlow
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Segments of complete fields

If every field `(1 - u) • X + u • Y` has a flow, then the flows depend smoothly on `u`, whether
or not the manifold is compact: near one parameter and one bounded piece of an orbit they are the
flow of a field with compact support on the product with the line.

## Main results

* `Sutured.Moves.contMDiff_flow_segment`: smoothness in the parameter;
* `Sutured.Moves.exists_flow_segment_of_flows`: the family of flows.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Sutured.Moves

open Canon

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [LocallyCompactSpace M] [SigmaCompactSpace M]

/-- The flows of the fields of a segment are smooth in the parameter. -/
theorem contMDiff_flow_segment {X Y : M → EuclideanSpace ℝ (Fin n)}
    (hX : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M))
    (hY : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 n) M))
    {Φ : ℝ → ℝ → M → M} (hΦ : ∀ u, IsFlowOf (Φ u) fun x => (1 - u) • X x + u • Y x)
    (t : ℝ) (x : M) : ContMDiff 𝓘(ℝ) (𝓡 n) ∞ fun u => Φ u t x := by
  let VX : (q : ℝ × M) → TangentSpace (𝓘(ℝ).prod (𝓡 n)) q := fun q => ((0 : ℝ), X q.2)
  let VY : (q : ℝ × M) → TangentSpace (𝓘(ℝ).prod (𝓡 n)) q := fun q => ((0 : ℝ), Y q.2)
  let V : (q : ℝ × M) → TangentSpace (𝓘(ℝ).prod (𝓡 n)) q := fun q =>
    (1 - q.1) • VX q + q.1 • VY q
  have hV : ContMDiff (𝓘(ℝ).prod (𝓡 n)) (𝓘(ℝ).prod (𝓡 n)).tangent ∞
      fun q : ℝ × M => (⟨q, V q⟩ : TangentBundle (𝓘(ℝ).prod (𝓡 n)) (ℝ × M)) :=
    (((contDiff_const.sub contDiff_id).contMDiff.comp contMDiff_fst).smul_section
      (contMDiff_sliceField hX)).add_section
        ((contDiff_id.contMDiff.comp contMDiff_fst).smul_section (contMDiff_sliceField hY))
  have horbit : ∀ u : ℝ, IsMIntegralCurve (I := 𝓘(ℝ).prod (𝓡 n))
      (fun s => ((u, Φ u s x) : ℝ × M)) V := fun u s => by
    refine ((hasMFDerivAt_const u s).prodMk ((hΦ u).isIntegralCurve x s)).congr_mfderiv ?_
    refine ContinuousLinearMap.ext fun r : ℝ => ?_
    change ((0 : ℝ), r • ((1 - u) • X (Φ u s x) + u • Y (Φ u s x))) =
      r • ((1 - u) • ((0 : ℝ), X (Φ u s x)) + u • ((0 : ℝ), Y (Φ u s x)))
    simp
  intro u₀
  set R : ℝ := |t| + 1 with hR
  set γ : ℝ → ℝ × M := fun s => (u₀, Φ u₀ s x)
  have hS : IsCompact (γ '' Icc (-R) R) :=
    isCompact_Icc.image (horbit u₀).continuous
  obtain ⟨C, hC, hSC⟩ := exists_compact_superset hS
  obtain ⟨b, hb1, hb0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (𝓘(ℝ).prod (𝓡 n)) (n := (⊤ : ℕ∞)) hS.isClosed hSC
  obtain ⟨N, hNo, hSN, hN⟩ := mem_nhdsSet_iff_exists.1 hb1
  let W : (q : ℝ × M) → TangentSpace (𝓘(ℝ).prod (𝓡 n)) q := fun q => b q • V q
  have hW : ContMDiff (𝓘(ℝ).prod (𝓡 n)) (𝓘(ℝ).prod (𝓡 n)).tangent ∞
      fun q : ℝ × M => (⟨q, W q⟩ : TangentBundle (𝓘(ℝ).prod (𝓡 n)) (ℝ × M)) :=
    b.contMDiff.smul_section hV
  have hW0 : ∀ q ∉ C, W q = 0 := fun q hq => by simp [W, hb0 q hq]
  obtain ⟨Ψ, hΨ0, -, hΨ, -⟩ := exists_flow_of_eq_zero hW hC hW0
  have hΨs := contMDiff_flow_of_eq_zero hW hΨ0 hΨ hC hW0
  have hVW : ∀ q ∈ N, W q = V q := fun q hq => by
    show b q • V q = V q
    rw [show b q = 1 from hN hq, one_smul]
  have hW1 : ContMDiff (𝓘(ℝ).prod (𝓡 n)) (𝓘(ℝ).prod (𝓡 n)).tangent 1
      fun q : ℝ × M => (⟨q, W q⟩ : TangentBundle (𝓘(ℝ).prod (𝓡 n)) (ℝ × M)) :=
    hW.of_le (by simp)
  -- the given orbit stays where nothing is cut off
  have hγN : ∀ s ∈ Ioo (-R) R, γ s ∈ N := fun s hs =>
    hSN (mem_image_of_mem γ (Ioo_subset_Icc_self hs))
  have h₀ : EqOn (fun s => Ψ s (u₀, x)) γ (Ioo (-R) R) := by
    refine isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless (t₀ := 0)
      ⟨neg_lt_zero.2 (by positivity), by positivity⟩ hW1 ((hΨ (u₀, x)).isMIntegralCurveOn _)
      (fun s hs => ((horbit u₀ s).congr_mfderiv ?_).hasMFDerivWithinAt) ?_
    · rw [hVW _ (hγN s hs)]
    · simp [γ, hΨ0, (hΦ u₀).map_zero]
  set a : ℝ := |t| + 1 / 2 with hadef
  have hnear : ∀ᶠ u in 𝓝 u₀, ∀ s ∈ Icc (-a) a, Ψ s (u, x) ∈ N := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => ?_
    have hc : Continuous fun p : ℝ × ℝ => Ψ p.2 (p.1, x) :=
      hΨs.continuous.comp (continuous_snd.prodMk (continuous_fst.prodMk continuous_const))
    refine (hc.tendsto (u₀, s)).eventually (hNo.mem_nhds ?_)
    have hsR : s ∈ Ioo (-R) R := ⟨by linarith [hs.1, hR, hadef], by linarith [hs.2, hR, hadef]⟩
    show Ψ s (u₀, x) ∈ N
    rw [show Ψ s (u₀, x) = γ s from h₀ hsR]
    exact hSN (mem_image_of_mem γ (Ioo_subset_Icc_self hsR))
  refine ((contMDiff_snd.comp (hΨs.comp ((contMDiff_const (c := t)).prodMk
    (contMDiff_id.prodMk (contMDiff_const (c := x)))))) u₀).congr_of_eventuallyEq ?_
  filter_upwards [hnear] with u hu
  have ha : 0 < a := by positivity
  have hV1 : ContMDiff (𝓘(ℝ).prod (𝓡 n)) (𝓘(ℝ).prod (𝓡 n)).tangent 1
      fun q : ℝ × M => (⟨q, V q⟩ : TangentBundle (𝓘(ℝ).prod (𝓡 n)) (ℝ × M)) :=
    hV.of_le (by simp)
  have heq : EqOn (fun s => Ψ s (u, x)) (fun s => (u, Φ u s x)) (Ioo (-a) a) := by
    refine isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless (t₀ := 0) ⟨neg_lt_zero.2 ha, ha⟩
      hV1 (fun s hs => ((hΨ (u, x) s).congr_mfderiv ?_).hasMFDerivWithinAt)
      ((horbit u).isMIntegralCurveOn _) ?_
    · rw [hVW _ (hu s (Ioo_subset_Icc_self hs))]
    · simp [hΨ0, (hΦ u).map_zero]
  have := heq (show t ∈ Ioo (-a) a from
    ⟨by linarith [neg_abs_le t, hadef], by linarith [le_abs_self t, hadef]⟩)
  exact (congrArg Prod.snd this).symm

/-- Fields all of whose combinations have flows have flows depending smoothly on the parameter of
their segment. -/
theorem exists_flow_segment_of_flows {X Y : M → EuclideanSpace ℝ (Fin n)}
    (hX : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M))
    (hY : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 n) M))
    (hflow : ∀ u : ℝ, ∃ φ, IsFlowOf φ fun x => (1 - u) • X x + u • Y x) :
    ∃ Φ : ℝ → ℝ → M → M, (∀ t x, ContMDiff 𝓘(ℝ) (𝓡 n) ∞ fun u => Φ u t x) ∧
      ∀ u, IsFlowOf (Φ u) fun x => (1 - u) • X x + u • Y x := by
  choose Φ hΦ using hflow
  exact ⟨Φ, contMDiff_flow_segment hX hY hΦ, hΦ⟩

end Sutured.Moves
