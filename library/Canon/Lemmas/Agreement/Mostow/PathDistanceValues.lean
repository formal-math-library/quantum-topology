/-
Values of the distance of the paths on a hyperbolic circle and on an interval of the line.
-/
import Canon.Lemmas.Hyperbolic.GeodesicCircle
import Canon.Lemmas.Hyperbolic.LineInterval
import Mathlib.Analysis.Normed.Group.AddCircle

/-!
# Values of the distance of the paths

On the hyperbolic circle of length `L` two parameters at most `L / 2` apart give points at exactly
the distance of the parameters: a path that winds round the circle is never shorter, and the
shorter arc may cross the point of parameter `0`. On an interval of the hyperbolic line the
distance is that of the logarithms of the heights.

## Main results

* `RefAgreement.Mostow.PathDistanceValues.pathEDist_proj`: the distance on the circle.
* `RefAgreement.Mostow.PathDistanceValues.pathEDist_interval`: the distance on the interval.
-/

open Set Topology Filter
open scoped ENNReal

noncomputable section

namespace RefAgreement.Mostow.PathDistanceValues

open Hyperbolic Hyperbolic.GeodesicCircle

variable {L : ℝ}

/-- The distance of two points of the circle is at least that of their parameters modulo `L`. -/
theorem edist_coe_le_pathEDist_proj (hL : 0 < L) (u v : ℝ) :
    edist (u : AddCircle L) (v : AddCircle L) ≤
      (hypStructure hL).pathEDist (proj L u) (proj L v) := by
  let F : QuotientManifold (group L) → AddCircle L := fun x =>
    ((proj_surjective x).choose : AddCircle L)
  have hF : ∀ w, F (proj L w) = (w : AddCircle L) := fun w => by
    obtain ⟨k, hk⟩ := proj_eq_proj_iff.1 (proj_surjective (proj L w)).choose_spec
    refine sub_eq_zero.1 ((AddCircle.coe_sub L _ _).symm.trans ?_)
    rw [hk, add_sub_cancel_right]
    rw [AddCircle.coe_eq_zero_iff]
    exact ⟨k, zsmul_eq_mul _ _⟩
  rw [← hF u, ← hF v]
  refine ENNReal.le_iInf_sum_zipWith_of_triangle (e := fun x y => edist (F x) (F y))
    (fun _ _ _ => edist_triangle _ _ _) (fun x y => le_iInf fun ψ => le_iInf fun hψ =>
      le_iInf fun γ => le_iInf fun hγ => ?_) _ _
  have h1 := eVariationOn.edist_le (fun t => F (γ t)) (mem_univ (0 : unitInterval))
    (mem_univ (1 : unitInterval))
  simp only [γ.source, γ.target] at h1
  refine h1.trans (eVariationOn_univ_le_of_eventually_edist_le fun t => ?_)
  obtain ⟨w, hw⟩ := proj_surjective (γ t)
  obtain ⟨φ, hφ, hs, hev⟩ :=
    QuotientManifold.exists_chart_mk (free (L := L)) (finite_setOf hL) (linePoint w)
  change φ ∈ (hypStructure hL).atlas at hφ
  have hmap : ∀ᶠ z in 𝓝 (γ t), F z = (logHeight (φ z) : AddCircle L) := by
    have hev' : ∀ᶠ q in 𝓝 (linePoint w),
        F (QuotientManifold.mk _ q) = (logHeight (φ (QuotientManifold.mk _ q)) : AddCircle L) :=
      hev.mono fun q hq => by
        rw [hq, ← hF (logHeight q), proj, linePoint_logHeight]
    rw [← hw]
    exact Filter.mem_of_superset
      ((QuotientManifold.isQuotientCoveringMap_mk (free (L := L))
        (finite_setOf hL)).isCoveringMap.isLocalHomeomorph.isOpenMap.image_mem_nhds hev')
      (by rintro _ ⟨q, hq, rfl⟩; exact hq)
  have hts : γ t ∈ φ.source := hw ▸ hs
  obtain ⟨g, hg⟩ := (hypStructure hL).compatible φ hφ ψ hψ (γ t) ⟨hts, hγ ⟨t, rfl⟩⟩
  refine ⟨γ ⁻¹' ({z | F z = (logHeight (φ z) : AddCircle L)} ∩ {z | ψ z = g • φ z}),
    γ.continuous.continuousAt.preimage_mem_nhds (inter_mem hmap hg),
    fun s hs s' hs' => ?_⟩
  have e1 : ψ (γ s) = g (φ (γ s)) := hs.2
  have e2 : ψ (γ s') = g (φ (γ s')) := hs'.2
  rw [hs.1, hs'.1, e1, e2, g.isometry.edist_eq]
  refine le_trans ?_ (edist_eq (φ (γ s)) (φ (γ s'))).ge
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm]
  exact ENNReal.ofReal_le_ofReal ((congrArg norm (AddCircle.coe_sub L _ _).symm).trans_le
    QuotientAddGroup.norm_mk_le_norm)

/-- The distance of two points of the circle is at most that of any two of their parameters. -/
theorem pathEDist_proj_le (hL : 0 < L) (u v : ℝ) :
    (hypStructure hL).pathEDist (proj L u) (proj L v) ≤ edist u v := by
  obtain ⟨a, ha⟩ := HalfSpaceModel.exists_path_eVariationOn_eq (linePoint u) (linePoint v)
  have hcov := (QuotientManifold.isQuotientCoveringMap_mk (free (L := L))
    (finite_setOf hL)).isCoveringMap
  refine ((hypStructure hL).pathEDist_le_eVariationOn_of_eventually_eq
    (a.map hcov.continuous) (c := a) fun t => ?_).trans
      (ha.trans (isometry_linePoint.edist_eq u v)).le
  obtain ⟨φ, hφ, hs, hev⟩ :=
    QuotientManifold.exists_chart_mk (free (L := L)) (finite_setOf hL) (a t)
  exact ⟨φ, hφ, hs, id, isometry_id,
    (a.continuous.continuousAt.eventually hev).mono fun s hs => hs.symm⟩

/-- **The distance on the circle of length `L`**: parameters at most `L / 2` apart give points at
the distance of the parameters. -/
theorem pathEDist_proj (hL : 0 < L) {u v : ℝ} (h : |u - v| ≤ L / 2) :
    (hypStructure hL).pathEDist (proj L u) (proj L v) = ENNReal.ofReal |u - v| := by
  refine le_antisymm ((pathEDist_proj_le hL u v).trans_eq
    (by rw [edist_dist, Real.dist_eq])) ?_
  refine le_trans ?_ (edist_coe_le_pathEDist_proj hL u v)
  rw [edist_dist, dist_eq_norm, ← AddCircle.coe_sub,
    (AddCircle.norm_coe_eq_abs_iff L hL.ne').2 (by rwa [abs_of_pos hL])]

/-- The points of parameters `0` and `3 L / 4` are a quarter of the circle apart. -/
theorem pathEDist_proj_zero_three_quarters (hL : 0 < L) :
    (hypStructure hL).pathEDist (proj L 0) (proj L (3 * L / 4)) = ENNReal.ofReal (L / 4) := by
  rw [show proj L (3 * L / 4) = proj L (-(L / 4)) from proj_eq_proj_iff.2 ⟨1, by push_cast; ring⟩,
    pathEDist_proj hL (by rw [zero_sub, neg_neg, abs_of_pos (by linarith)]; linarith),
    zero_sub, neg_neg, abs_of_pos (by linarith)]

open Hyperbolic.LineInterval
open Hyperbolic.HalfSpaceModel (height min_height_le_segment segment_apply_coe
  pathEDist_openStructure_le eVariationOn_segment_le_edist_log)

/-- **The distance on the interval** of the hyperbolic line: that of the logarithms of the
heights. -/
theorem pathEDist_interval (x y : carrier) :
    LineInterval.hypStructure.pathEDist x y =
      edist (Real.log (x.1 : HalfSpaceModel 0).height)
        (Real.log (y.1 : HalfSpaceModel 0).height) := by
  refine le_antisymm ?_ ((HalfSpaceModel.edist_eq_edist_log
    (x.1 : HalfSpaceModel 0) y.1).symm.trans_le
      (edist_le_pathEDist_ofLocalHomeomorph (d := 1)
        isOpen_carrier.isOpenEmbedding_subtypeVal.isLocalHomeomorph x y))
  let x' : HalfSpaceModel 0 := x.1
  let y' : HalfSpaceModel 0 := y.1
  have hseg : ∀ t : unitInterval, HalfSpaceModel.segment x' y' t ∈
      (carrier : Set (HalfSpaceModel 0)) := fun t => by
    refine ⟨lt_of_lt_of_le (lt_min x.2.1 y.2.1) (min_height_le_segment x' y' t), ?_⟩
    change (HalfSpaceModel.segment x' y' t).1 (Fin.last 0) < 2
    rw [segment_apply_coe]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hm : max (x'.1 (Fin.last 0))
        (y'.1 (Fin.last 0)) < 2 := max_lt x.2.2 y.2.2
    have h1 := mul_le_mul_of_nonneg_left
      (le_max_left (x'.1 (Fin.last 0)) (y'.1 (Fin.last 0))) (sub_nonneg.2 t.2.2)
    have h2 := mul_le_mul_of_nonneg_left
      (le_max_right (x'.1 (Fin.last 0)) (y'.1 (Fin.last 0))) t.2.1
    linarith
  exact (pathEDist_openStructure_le (n := 0) isOpen_carrier hseg).trans
    (eVariationOn_segment_le_edist_log _ _)

end RefAgreement.Mostow.PathDistanceValues

end
