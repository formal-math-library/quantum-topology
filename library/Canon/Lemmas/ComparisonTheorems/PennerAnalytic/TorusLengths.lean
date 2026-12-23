/-
The horocycle and the meridian of the once-punctured torus in lambda lengths.
-/
import Canon.Lemmas.FurtherTheory.TorusTwist.Length
import Canon.Lemmas.Links2.Penner.TorusPoint
import Canon.Lemmas.Teichmuller.Penner.FanAngle
import Canon.Lemmas.Teichmuller.Penner.IsotopySurface
import Mathlib.Tactic

/-!
# Two lengths on the once-punctured torus

The horocycle at a puncture is the sum of its segments in the corners of an ideal triangulation
around the puncture, and the segment in a corner is the opposite lambda length over the product of
the adjacent ones.  The six corners of the triangulated once-punctured torus lie at one puncture, so
with the lambda lengths `a`, `b`, `c` its horocycle has the length `2 (a² + b² + c²) / (a b c)`.

## Main definitions and statements

* `ComparisonTheorems.PennerAnalytic.exists_horocycleLength_eq_sum`: the horocycle as a sum over corners.
* `ComparisonTheorems.PennerAnalytic.horocycleLength_torus`: the once-punctured torus.
* `ComparisonTheorems.PennerAnalytic.meridian`: a closed curve on it.
* `ComparisonTheorems.PennerAnalytic.isOpen_orthant`, `exists_pennerCoordinate_eq`,
  `analyticAt_coordinate`: the orthant of lambda lengths.
-/

open FareySet FareySet.IdealTriangulation Teichmuller Teichmuller.DecoratedSpace Published2.Penner

noncomputable section

namespace ComparisonTheorems.PennerAnalytic

/-- The horocycle at the puncture of the corner `p` is the sum of its segments in the corners
around this puncture. -/
theorem exists_horocycleLength_eq_sum {S Sbar K : Type*} [TopologicalSpace S]
    [TopologicalSpace Sbar] {j : S → Sbar} {g k m : ℕ} (hS : Surface.IsPuncturedSurface j g k)
    (T : Surface.IdealTriangulation S (Fin m) K) (p : Fin m × Fin 3) :
    ∃ q : Puncture j, ∀ x : DecoratedSpace j, (x.horocycleLength q : ℝ) =
      ∑ i ∈ Finset.range (Function.minimalPeriod (cornerSucc T) p),
        cornerLength T (fun e => pennerCoordinate x (T.edgeSet e)) ((cornerSucc T)^[i] p) := by
  have : ConnectedSpace S := hS.isOfType.connectedSpace
  have : T2Space S := hS.isOfType.t2Space
  have : Finite K := T.finite_edges
  have := Fintype.ofFinite K
  obtain ⟨G, C, X, _, _, _, _, _, _, pr, cusp, Tf, π, hπ, hL⟩ := exists_marking_of_connected T
  obtain ⟨v, a, b, hc, rfl⟩ := hπ.surj p
  obtain ⟨pt, hpt, hr, -⟩ := Tf.exists_punctureMap hS
  have hinn : ∀ i, Tf.IsInnerEdge i := fun i => Tf.isInnerEdge_of_isOfType hS.isOfType i
  have hin : ∀ a b, Tf.IsEdge s(a, b) → ∃ c, sbtw a c b := fun a b he => by
    obtain ⟨i, hi⟩ := Tf.isEdge_iff_exists.1 he
    exact hinn i a b hi
  obtain ⟨B⟩ := Developing.nonempty_baseFace (T := Tf)
  refine ⟨⟨pt v, fun h => (hr ▸ Set.mem_range_self v : pt v ∈ (Set.range j)ᶜ) h⟩, fun x => ?_⟩
  have hpos : ∀ e, 0 < pennerCoordinate x (T.edgeSet e) := fun e => Real.exp_pos _
  obtain ⟨Φ, hx⟩ := exists_isVectorModel_of_lambdaLength hS Tf hπ hL B
    (lam := fun e => ⟨_, hpos e⟩) (x := x) fun e => rfl
  exact horocycleLength_eq_sum_cornerLength hπ.label_eq hπ.rotate hπ.surj hπ.eq_iff hinn
    (fun a b i h => abs_vecDet_pennerVec Tf hpos B hin h)
    (fun a b c h => vecDet3_pennerVec_pos Tf hpos B (Tf.isEdge_comm.mp h.2.2.2) h.1) hS hx hc
    (hpt v)

open Surface.IdealTriangulation (puncturedTorus) in
/-- **The horocycle of the once-punctured torus** with the lambda lengths `a`, `b`, `c` has the
length `2 (a² + b² + c²) / (a b c)`. -/
theorem horocycleLength_torus (q : Puncture torusInclusion) (x : DecoratedSpace torusInclusion) :
    let y := fun e => pennerCoordinate x (puncturedTorus.edgeSet e)
    (x.horocycleLength q : ℝ) = 2 * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) / (y 0 * y 1 * y 2) := by
  intro y
  -- the six corners around the puncture
  let next : Fin 2 × Fin 3 → Fin 2 × Fin 3 := fun p => (1 - p.1, if p.1 = 0 then p.2 else p.2 + 1)
  have hglue : ∀ p r, Surface.CornerGlued puncturedTorus.side r p ↔ r = next p := by
    change ∀ p r, Surface.CornerGlued Surface.IdealTriangulation.torusSide r p ↔ r = next p
    unfold Surface.CornerGlued Surface.IdealTriangulation.torusSide
    decide
  have hnext : cornerSucc puncturedTorus = next := by
    funext p
    have h : ∃ r, Surface.CornerGlued puncturedTorus.side r p := ⟨next p, (hglue p _).2 rfl⟩
    rw [cornerSucc, dif_pos h]
    exact (hglue p _).1 h.choose_spec
  have hper : Function.minimalPeriod next (0, 0) = 6 := by
    have h6 : next^[6] (0, 0) = (0, 0) := by decide
    have hd := Function.IsPeriodicPt.minimalPeriod_dvd (f := next) h6
    have hm : next^[Function.minimalPeriod next (0, 0)] (0, 0) = (0, 0) :=
      Function.isPeriodicPt_minimalPeriod next (0, 0)
    generalize Function.minimalPeriod next (0, 0) = m at hd hm ⊢
    have h7 : m < 7 := Nat.lt_succ_of_le (Nat.le_of_dvd (by norm_num) hd)
    interval_cases m
    all_goals first | rfl | omega | exact absurd hm (by decide)
  obtain ⟨q', hq'⟩ := exists_horocycleLength_eq_sum isPuncturedSurface_torusInclusion
    puncturedTorus (0, 0)
  have hone : ∀ r : Puncture torusInclusion, r.1 = 1 := fun r => by
    by_contra h
    exact r.2 ⟨⟨r.1, h⟩, rfl⟩
  have hq : q = q' := Subtype.ext ((hone q).trans (hone q').symm)
  rw [hq, hq', hnext, hper]
  have hy : ∀ e, y e ≠ 0 := fun e => (Real.exp_pos _).ne'
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    show next^[0] (0, 0) = (0, 0) from rfl, show next^[1] (0, 0) = (1, 0) from rfl,
    show next^[2] (0, 0) = (0, 1) by decide, show next^[3] (0, 0) = (1, 1) by decide,
    show next^[4] (0, 0) = (0, 2) by decide, show next^[5] (0, 0) = (1, 2) by decide]
  change y 1 / (y 0 * y 2) + y 0 / (y 2 * y 1) + y 2 / (y 1 * y 0) + y 1 / (y 0 * y 2) +
    y 0 / (y 2 * y 1) + y 2 / (y 1 * y 0) = _
  field_simp [hy]
  ring

/-- The open orthant is open. -/
theorem isOpen_orthant {E : Type*} [Finite E] : IsOpen {v : E → ℝ | ∀ e, 0 < v e} := by
  simp only [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun e => isOpen_lt continuous_const (continuous_apply e)

/-- Every point of the orthant is given by the lambda lengths of a decorated metric. -/
theorem exists_pennerCoordinate_eq {S Sbar F E : Type*} [TopologicalSpace S] [TopologicalSpace Sbar]
    {ι : S → Sbar} {g n : ℕ} (hS : Surface.IsPuncturedSurface ι g n)
    (T : Surface.IdealTriangulation S F E) {v : E → ℝ} (hv : ∀ e, 0 < v e) :
    ∃ x : DecoratedSpace ι, (fun e => pennerCoordinate x (T.edgeSet e)) = v := by
  obtain ⟨-, -, -, Φ, hΦ⟩ := exists_homeomorph_lambdaLength (j := ι) hS T
  exact ⟨Φ.symm fun e => ⟨v e, hv e⟩, funext fun e =>
    (hΦ _ e).symm.trans (by rw [Φ.apply_symm_apply])⟩

/-- A coordinate of the space of lambda lengths is analytic. -/
theorem analyticAt_coordinate {E : Type*} [Fintype E] (e : E) (v : E → ℝ) :
    AnalyticAt ℝ (fun w : E → ℝ => w e) v :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : E => ℝ) e).analyticAt v

/-- The meridian of the once-punctured torus: the first circle, at the point `-1` of the second. -/
def meridian : C(Circle, Surface.puncturedTorus) :=
  ⟨fun z => ⟨(z, Circle.exp Real.pi), fun h => by
    have h' := congrArg (fun p : Circle × Circle => (p.2 : ℂ)) (Set.mem_singleton_iff.1 h)
    norm_num [Circle.coe_exp, Complex.exp_pi_mul_I] at h'⟩, by fun_prop⟩

end ComparisonTheorems.PennerAnalytic
