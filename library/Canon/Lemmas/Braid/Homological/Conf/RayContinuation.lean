import Canon.Lemmas.Braid.Homological.Conf.RayPieces
import Canon.Lemmas.Braid.Homological.Conf.RaySlots
import Canon.Lemmas.Braid.Homological.Conf.StandardEights
import Canon.Lemmas.SingularHomology.LoopSimplex
import Mathlib.Topology.Homotopy.Lifting

/-!
# Continuing the logarithms of the rays

Along a path of configurations that stay on or below the axis, with real parts in a fixed order,
the branches of the rays below the standard punctures continue the two logarithms.  A torus of
configurations that is joined to the torus of standard figure eights by straight segments missing
the punctures therefore has the class of the lift of that torus through the nodes with these
branches.

## Main results

* `Braid.Config.log_eq_rayLog_of_path`: the branches along a path.
* `Braid.Config.exists_standardEights_lift_homologyMap_eq`: moving a torus to the figure eights.
-/

open Set Metric Function CategoryTheory UnorderedConfigurationSpace AlgebraicTopology

namespace Braid.Config

open LKCover

variable {d n : ℕ}

/-- A point on or below the axis that is no puncture lies in the domain of the branch. -/
theorem mem_rayDomain_of_im_nonpos {z : ℂ} (hz : z ∉ punctures (standardPunctures d))
    (h : z.im ≤ 0) : z ∈ rayDomain d := by
  intro p hp hd
  obtain ⟨j, hj⟩ := mem_punctures_standardPunctures.1
    (⟨p, hp, rfl⟩ : (p : ℂ) ∈ punctures (standardPunctures d))
  rw [← hj, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im] at hd
  exact hz ⟨p, hp, hj.symm.trans (Complex.ext (by simp; linarith) (by simp; linarith))⟩

/-- **The branches of the rays along a path** of configurations on or below the axis, ordered by
their real parts: a lift that starts on the branches stays on them. -/
theorem log_eq_rayLog_of_path
    {γ : unitInterval → LogCover.Total (funs (P := standardPunctures d) (n := n))}
    (hγ : Continuous γ) {w : unitInterval → Tuples (standardPunctures d) n} (hw : Continuous w)
    (hp : ∀ s, LogCover.proj (γ s) = mk (w s)) (him : ∀ s i, (point (w s) i).im ≤ 0)
    (hre : ∀ s i j, i < j → (point (w s) i).re < (point (w s) j).re)
    (h0 : LogCover.log (γ 0) 0 = ∑ i, rayLog d (point (w 0) i))
    (h1 : LogCover.log (γ 0) 1 =
      ∑ i, ∑ j ∈ Finset.Ioi i, lowerSep (point (w 0) i) (point (w 0) j))
    (s : unitInterval) :
    LogCover.log (γ s) 0 = ∑ i, rayLog d (point (w s) i) ∧
      LogCover.log (γ s) 1 = ∑ i, ∑ j ∈ Finset.Ioi i, lowerSep (point (w s) i) (point (w s) j) := by
  have hdom : ∀ s i, point (w s) i ∈ rayDomain d := fun s i =>
    mem_rayDomain_of_im_nonpos ((w s).1 i).2 (him s i)
  have hpt : ∀ i, Continuous fun s => point (w s) i := fun i => (continuous_point i).comp hw
  have key : ∀ (k : Fin 2) (L : unitInterval → ℂ), Continuous L →
      (∀ s, Complex.exp (L s) = funs k (mk (w s))) → LogCover.log (γ 0) k = L 0 →
      LogCover.log (γ s) k = L s := by
    intro k L hL he h
    have := Complex.eq_of_continuous_of_forall_exists_int_mul
      (g := fun s => LogCover.log (γ s) k - L s) (((LogCover.continuous_log k).comp hγ).sub hL)
      (fun s => by
        rw [← Complex.exp_eq_one_iff, Complex.exp_sub, LogCover.exp_log, hp, he,
          div_self (funs_ne_zero k _)]) s 0
    rwa [h, sub_self, sub_eq_zero] at this
  refine ⟨key 0 (fun s => ∑ i, rayLog d (point (w s) i)) ?_ (fun s => ?_) h0,
    key 1 (fun s => ∑ i, ∑ j ∈ Finset.Ioi i, lowerSep (point (w s) i) (point (w s) j)) ?_
      (fun s => ?_) h1⟩
  · exact continuous_finsetSum _ fun i _ => continuousOn_rayLog.comp_continuous (hpt i)
      fun s => hdom s i
  · show _ = punctureProd (mk (w s))
    rw [Complex.exp_sum, punctureProd_mk]
    exact Finset.prod_congr rfl fun i _ => exp_rayLog (hdom s i)
  · refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j hj =>
      continuous_const.mul (continuous_lowerLog_comp ((hpt j).sub (hpt i)) fun s h => ?_)
    have := hre s i j (Finset.mem_Ioi.1 hj)
    have h' := h.1
    rw [Complex.sub_re] at h'
    linarith
  · show _ = sepSq (mk (w s))
    rw [Complex.exp_sum, sepSq_mk]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Complex.exp_sum]
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [lowerSep, two_mul, Complex.exp_add, exp_lowerLog]
    · ring
    intro e
    exact (hre s i j (Finset.mem_Ioi.1 hj)).ne' (congrArg Complex.re (sub_eq_zero.1 e))

/-- Times with one image in the torus give the same point of a figure eight. -/
theorem curve_lift_proj {P : Finset (ball (0 : ℂ) 1)} (E : EightData P n)
    (θ : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    E.curve i (Manifold.FlatTorus.lift (Manifold.FlatTorus.proj θ) i) = E.curve i (θ i) := by
  obtain ⟨k, hk⟩ := Manifold.FlatTorus.proj_eq_proj_iff.1
    (Manifold.FlatTorus.proj_lift (Manifold.FlatTorus.proj θ)) i
  have h := Lemniscate.curve_periodic (m := E.node i) (w := E.width i) (h := E.height i)
    |>.int_mul k (Manifold.FlatTorus.lift (Manifold.FlatTorus.proj θ) i)
  rw [mul_one, ← hk, add_sub_cancel] at h
  exact h.symm

/-- The point of a figure eight depends continuously on the point of the torus. -/
theorem continuous_curve_lift {P : Finset (ball (0 : ℂ) 1)} (E : EightData P n) (i : Fin n) :
    Continuous fun x : Manifold.FlatTorus n => E.curve i (Manifold.FlatTorus.lift x i) := by
  rw [EightData.isQuotientMap_proj.continuous_iff]
  show Continuous fun θ => E.curve i (Manifold.FlatTorus.lift (Manifold.FlatTorus.proj θ) i)
  simp only [curve_lift_proj]
  exact Lemniscate.continuous_curve.comp (EuclideanSpace.proj i).continuous

/-- **Moving a torus to the figure eights.**  If the straight segments from the points of a torus
of configurations, ordered by their real parts, to the standard figure eights miss the punctures,
and at the origin the points are real and carry the branches of the rays, then the lift of the
standard torus through the nodes with these branches has the same class in homology. -/
theorem exists_standardEights_lift_homologyMap_eq
    (T₀ : C(Manifold.FlatTorus n, LogCover.Total (funs (P := standardPunctures (2 * n)) (n := n))))
    (w : C(Manifold.FlatTorus n, Tuples (standardPunctures (2 * n)) n))
    (hp : ∀ x, LogCover.proj (T₀ x) = mk (w x))
    (hord : ∀ x i j, i < j → (point (w x) i).re < (point (w x) j).re)
    (hseg : ∀ x i (s : unitInterval), ((1 - (s : ℝ) : ℝ) : ℂ) * point (w x) i +
        ((s : ℝ) : ℂ) * (standardEights n).curve i (Manifold.FlatTorus.lift x i) ∉
      punctures (standardPunctures (2 * n)))
    (him : ∀ i, (point (w 0) i).im = 0)
    (h0 : LogCover.log (T₀ 0) 0 = ∑ i, rayLog (2 * n) (point (w 0) i))
    (h1 : LogCover.log (T₀ 0) 1 =
      ∑ i, ∑ j ∈ Finset.Ioi i, lowerSep (point (w 0) i) (point (w 0) j)) :
    ∃ T : C(Manifold.FlatTorus n, LogCover.Total (funs (P := standardPunctures (2 * n)) (n := n))),
      (∀ x, LogCover.proj (T x) = (standardEights n).torus x) ∧
      LogCover.log (T 0) 0 = (standardEights n).prodLogAt 0 ∧
      LogCover.log (T 0) 1 = (standardEights n).sepLogAt 0 ∧
      ∀ m : ℕ, HomologicalComplex.homologyMap (singularChainMap ℤ T₀) m =
        HomologicalComplex.homologyMap (singularChainMap ℤ T) m := by
  let E := standardEights n
  let v : unitInterval × Manifold.FlatTorus n → Fin n → ℂ := fun q i =>
    ((1 - (q.1 : ℝ) : ℝ) : ℂ) * point (w q.2) i +
      ((q.1 : ℝ) : ℂ) * E.curve i (Manifold.FlatTorus.lift q.2 i)
  have hnorm : ∀ q i, ‖v q i‖ ≤ 1 := fun q i => by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 q.1.2.2), abs_of_nonneg q.1.2.1]
    have ha : ‖point (w q.2) i‖ ≤ 1 := mem_closedBall_zero_iff.1 ((w q.2).1 i).1.2
    have hb : ‖E.curve i (Manifold.FlatTorus.lift q.2 i)‖ ≤ 1 := E.norm_le i _
    nlinarith [mul_le_mul_of_nonneg_left ha (sub_nonneg.2 q.1.2.2),
      mul_le_mul_of_nonneg_left hb q.1.2.1]
  have hvre : ∀ q i j, i < j → (v q i).re < (v q j).re := fun q i j h => by
    have h1 := hord q.2 i j h
    have h2 := E.re_curve_lt h (Manifold.FlatTorus.lift q.2 i) (Manifold.FlatTorus.lift q.2 j)
    simp only [v, Complex.add_re, Complex.re_ofReal_mul]
    rcases eq_or_lt_of_le q.1.2.1 with e | e
    · rw [← e]; simpa using h1
    · nlinarith [mul_lt_mul_of_pos_left h2 e,
        mul_le_mul_of_nonneg_left h1.le (sub_nonneg.2 q.1.2.2)]
  let tup : unitInterval × Manifold.FlatTorus n → Tuples (standardPunctures (2 * n)) n := fun q =>
    ⟨fun i => ⟨⟨v q i, mem_closedBall_zero_iff.2 (hnorm q i)⟩, hseg q.2 i q.1⟩, fun i j h => by
      have e : (v q i).re = (v q j).re :=
        congrArg (fun z : UnmarkedPoint (standardPunctures (2 * n)) => (z.1 : ℂ).re) h
      rcases lt_trichotomy i j with h' | h' | h'
      · exact absurd e (hvre q i j h').ne
      · exact h'
      · exact absurd e (hvre q j i h').ne'⟩
  have hcurve := continuous_curve_lift E
  have htup : Continuous tup := continuous_tuple fun i => Continuous.subtype_mk
    (Continuous.subtype_mk (((Complex.continuous_ofReal.comp (continuous_const.sub
      (continuous_subtype_val.comp continuous_fst))).mul
        ((continuous_point i).comp (w.continuous.comp continuous_snd))).add
      ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).mul
        ((hcurve i).comp continuous_snd))) _) _
  let H : C(unitInterval × Manifold.FlatTorus n, Space (standardPunctures (2 * n)) n) :=
    ⟨fun q => mk (tup q), continuous_mk.comp htup⟩
  have htup0 : ∀ x, tup (0, x) = w x := fun x =>
    Subtype.ext (funext fun i => Subtype.ext (Subtype.ext (by simp [tup, v]; rfl)))
  have htup1 : ∀ x, tup (1, x) = E.tupleAt fun i => Manifold.FlatTorus.lift x i := fun x =>
    Subtype.ext (funext fun i => Subtype.ext (Subtype.ext (by
      simp [tup, v, EightData.tupleAt, EightData.pointAt])))
  let cov := LogCover.isCoveringMap_proj (continuous_funs (P := standardPunctures (2 * n)) (n := n))
    funs_ne_zero
  have hH0 : ∀ x, H (0, x) = LogCover.proj (T₀ x) := fun x =>
    (congrArg mk (htup0 x)).trans (hp x).symm
  let G := cov.liftHomotopy H T₀ hH0
  have hG : ∀ q, LogCover.proj (G q) = mk (tup q) := congrFun (cov.liftHomotopy_lifts H T₀ hH0)
  have hG0 : ∀ x, G (0, x) = T₀ x := cov.liftHomotopy_zero H T₀ hH0
  let T : C(Manifold.FlatTorus n,
      LogCover.Total (funs (P := standardPunctures (2 * n)) (n := n))) :=
    G.comp ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id _))
  have hT : T₀.Homotopic T := ⟨{ toContinuousMap := G, map_zero_left := hG0
                                 map_one_left := fun _ => rfl }⟩
  -- the lift over the origin
  have hnode : ∀ i, E.curve i (Manifold.FlatTorus.lift 0 i) = (E.node i : ℂ) := fun i => by
    rw [← Manifold.FlatTorus.proj_zero, curve_lift_proj]
    exact Lemniscate.curve_zero
  have hlog := log_eq_rayLog_of_path (γ := fun s => G (s, 0))
    (G.continuous.comp (continuous_id.prodMk continuous_const))
    (w := fun s => tup (s, 0)) (htup.comp (continuous_id.prodMk continuous_const))
    (fun s => hG (s, 0))
    (fun s i => by
      show (v (s, 0) i).im ≤ 0
      simp [v, hnode, him])
    (fun s i j h => hvre (s, 0) i j h) (by rw [hG0, htup0]; exact h0)
    (by rw [hG0, htup0]; exact h1) 1
  have hend : ∀ i, point (tup (1, 0)) i = (E.node i : ℂ) := fun i => by
    rw [htup1, EightData.point_tupleAt, hnode]
  refine ⟨T, fun x => (hG (1, x)).trans (congrArg mk (htup1 x)), ?_, ?_,
    fun m => homologyMap_singularChainMap_eq_of_homotopic ℤ hT m⟩
  · refine hlog.1.trans ?_
    rw [E.prodLogAt_zero]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p hp => ?_
    rw [hend, Complex.ofReal_sub, ← E.coe_eq hp]
  · refine hlog.2.trans (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
    rw [hend, hend]
    simp [lowerSep, EightData.curve, Lemniscate.curve_zero, E]

end Braid.Config
