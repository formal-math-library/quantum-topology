/-
Pull-backs by the difference of two maps that agree on the boundary.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.GaugeChange.TwoPointRegion
import Canon.Lemmas.FieldTheory.BVBFV.Parametrix.BoundaryShift
import Canon.Lemmas.Manifold.AngularForm.Normalisation
import Canon.Lemmas.Manifold.BoundaryTangentFlow
import Canon.Lemmas.FieldTheoryResults.BVBFV.ReflectedMap

/-!
# The image charge

Let `f` and `g` be maps into a vector space which agree on the boundary and whose differentials
there, combined, send a pair of half space vectors into the normal space only if the two are equal
and tangent to the boundary.  Then near the pairs `(z, z)` with `z` on the boundary, these pairs
excepted, `(x, y) ↦ (y, f x - g y)` stays in the domain of the angular form, and the pull-back of
the angular form is smooth on the blown-up pairs there.

## Main definitions

* `FieldTheoryResults.BVBFV.IsReflectedPair`: the hypothesis on `f` and `g`.
* `FieldTheoryResults.BVBFV.mapDifference`: the map `(x, y) ↦ (y, f x - g y)`.

## Main results

* `FieldTheoryResults.BVBFV.exists_imageRegion`: the neighbourhood and the smoothness.
-/

open Set Filter
open scoped Manifold ContDiff Topology
open BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

variable {n : ℕ}

section Extension

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (n + 1)) W]
  [IsManifold (𝓡∂ (n + 1)) ∞ W] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [CompleteSpace V]

/-- A smooth map read in a chart near a point extends to a smooth map of the whole space, with the
differential of the map on the half space. -/
theorem exists_smoothExtension {f : W → V} (hf : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, V) ∞ f) (x₀ : W)
    {z : W} (hz : z ∈ (extChartAt (𝓡∂ (n + 1)) x₀).source) :
    ∃ (G : EuclideanSpace ℝ (Fin (n + 1)) → V), ContDiff ℝ ∞ G ∧ ∃ r > 0,
      ∀ a ∈ Metric.ball (extChartAt (𝓡∂ (n + 1)) x₀ z) r ∩ range (𝓡∂ (n + 1)),
        a ∈ (extChartAt (𝓡∂ (n + 1)) x₀).target ∧
        G a = f ((extChartAt (𝓡∂ (n + 1)) x₀).symm a) ∧
        ∀ v : EuclideanSpace ℝ (Fin (n + 1)), fderiv ℝ G a v =
          mvfderiv (𝓡∂ (n + 1)) f ((extChartAt (𝓡∂ (n + 1)) x₀).symm a)
            (tangentCoordChange (𝓡∂ (n + 1)) x₀ ((extChartAt (𝓡∂ (n + 1)) x₀).symm a)
              ((extChartAt (𝓡∂ (n + 1)) x₀).symm a) v) := by
  set I := 𝓡∂ (n + 1)
  set φ := extChartAt I x₀
  have hrange : range I = {y : EuclideanSpace ℝ (Fin (n + 1)) | 0 ≤ y 0} :=
    range_modelWithCornersEuclideanHalfSpace (n + 1)
  obtain ⟨U, hU, hzU, hUt⟩ := mem_nhdsWithin.1 (extChartAt_target_mem_nhdsWithin' (I := I) hz)
  have hg : ContDiffOn ℝ ∞ (f ∘ φ.symm) (U ∩ range I) :=
    (((hf.contMDiffOn (s := univ)).comp (contMDiffOn_extChartAt_symm (I := I) x₀)
      fun _ _ => mem_univ _).mono hUt).contDiffOn
  rw [hrange] at hg
  obtain ⟨g, O, hO, hzO, hgc, hgeq⟩ := SeeleyExtension.exists_contDiffOn_extension_halfSpace_nhds
    (EuclideanSpace.proj (0 : Fin (n + 1)) : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)
    (e := EuclideanSpace.single 0 1) (by simp) (a := 0) (f := f ∘ φ.symm) (x := φ z)
    hg (hU.mem_nhds hzU)
  obtain ⟨G, hG, hGg⟩ := Hadamard.exists_contDiff_eventuallyEq_of_contDiffAt
    (eventually_of_mem (hO.mem_nhds hzO) fun a ha => hgc.contDiffAt (hO.mem_nhds ha))
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1
    (inter_mem hGg (inter_mem (hO.mem_nhds hzO) (hU.mem_nhds hzU)))
  refine ⟨G, hG, r, hr, fun a ha => ?_⟩
  have hev : G =ᶠ[𝓝[range I] a] f ∘ φ.symm := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds ha.1)] with b hb hb'
    rw [hrange] at hb
    exact (hsub hb').1.trans (hgeq b (hsub hb').2.1 hb)
  have hat : a ∈ φ.target := hUt ⟨(hsub ha.1).2.2, ha.2⟩
  refine ⟨hat, hev.self_of_nhdsWithin ha.2, fun v => ?_⟩
  rw [← (hG.differentiable (by simp) a).fderivWithin (I.uniqueDiffOn a ha.2),
    hev.fderivWithin_eq_of_mem ha.2, (AngularForm.hasFDerivWithinAt_comp_symm (I := I) (f := f)
      x₀ hat (hf.mdifferentiableAt (by simp))).fderivWithin (I.uniqueDiffOn a ha.2)]
  rfl

end Extension

variable {P : PolarisedManifold n} {N : ℕ} (A₀ : AngularForm.Data (𝓡∂ (n + 1)) P.M N)

/-- The combined differential of `f` and `-g` at a pair `(z, z)` of the boundary sends two half
space vectors into the normal space only if they are equal and tangent to the boundary. -/
def IsReflectedPair (f g : P.M → EuclideanSpace ℝ (Fin N)) : Prop :=
  (∀ z, (𝓡∂ (n + 1)).IsBoundaryPoint z → f z = g z) ∧
  ∀ z, (𝓡∂ (n + 1)).IsBoundaryPoint z → ∀ v w : EuclideanSpace ℝ (Fin (n + 1)),
    0 ≤ v 0 → 0 ≤ w 0 →
    A₀.proj z (mvfderiv (𝓡∂ (n + 1)) f z v - mvfderiv (𝓡∂ (n + 1)) g z w) = 0 →
      v = w ∧ v 0 = 0

/-- The map `(x, y) ↦ (y, f x - g y)`. -/
def mapDifference (f g : P.M → EuclideanSpace ℝ (Fin N)) (q : P.M × P.M) :
    P.M × EuclideanSpace ℝ (Fin N) :=
  (q.2, f q.1 - g q.2)

/-- It is smooth. -/
theorem contMDiff_mapDifference {f g : P.M → EuclideanSpace ℝ (Fin N)}
    (hf : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ f)
    (hg : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ g) :
    ContMDiff ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin N)))
      ∞ (mapDifference f g) :=
  contMDiff_snd.prodMk ((hf.comp contMDiff_fst).sub (hg.comp contMDiff_snd))

/-- A pull-back of the angular form is smooth at the pairs sent into its domain. -/
theorem contDiffWithinAt_pullback_angular {f g : P.M → EuclideanSpace ℝ (Fin N)}
    (hf : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ f)
    (hg : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ g) {z : P.M × P.M}
    (hz : A₀.proj z.2 (f z.1 - g z.2) ≠ 0) :
    ContDiffWithinAt ℝ ∞ (Manifold.formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) z
      (Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        ((𝓡∂ (n + 1)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin N))) (mapDifference f g) A₀.angular))
      (range ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))))
      (extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) z z) :=
  Manifold.contDiffWithinAt_formInChart_pullback
    (Eventually.of_forall fun q => contMDiff_mapDifference hf hg q)
    (A₀.contDiffWithinAt_angular (q := mapDifference f g z) hz)

variable {f g : P.M → EuclideanSpace ℝ (Fin N)}
  (hf : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ f)
  (hg : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ g)
  (hfg : IsReflectedPair A₀ f g)

include hf hg hfg in
/-- The readings of `f`, `g` and the projection near a boundary point of a chart, with the
difference `f (h + t p) - g (h + t q)` divided by `t`, which for `t = 0` is nowhere normal. -/
theorem exists_imageData (x₀ : P.M) {z : P.M} (hz : z ∈ (extChartAt (𝓡∂ (n + 1)) x₀).source)
    (hzb : (𝓡∂ (n + 1)).IsBoundaryPoint z) :
    ∃ (Gf Gg : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin N))
      (Pr : EuclideanSpace ℝ (Fin (n + 1)) →
        EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
      (V : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × EuclideanSpace ℝ (Fin (n + 1)) ×
        EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin N)),
      ContDiff ℝ ∞ Gf ∧ ContDiff ℝ ∞ Gg ∧ ContDiff ℝ ∞ Pr ∧ ContDiff ℝ ∞ V ∧
      (∀ p q, 0 ≤ p 0 → 0 ≤ q 0 → ¬(p = q ∧ p 0 = 0) →
        Pr (extChartAt (𝓡∂ (n + 1)) x₀ z) (V (extChartAt (𝓡∂ (n + 1)) x₀ z, 0, p, q)) ≠ 0) ∧
      ∃ r > 0,
        (∀ a ∈ Metric.ball (extChartAt (𝓡∂ (n + 1)) x₀ z) r ∩ range (𝓡∂ (n + 1)),
          a ∈ (extChartAt (𝓡∂ (n + 1)) x₀).target ∧
          Gf a = f ((extChartAt (𝓡∂ (n + 1)) x₀).symm a) ∧
          Gg a = g ((extChartAt (𝓡∂ (n + 1)) x₀).symm a) ∧
          Pr a = A₀.proj ((extChartAt (𝓡∂ (n + 1)) x₀).symm a)) ∧
        ∀ h t p q, h 0 = 0 → h ∈ Metric.ball (extChartAt (𝓡∂ (n + 1)) x₀ z) r →
          h + t • p ∈ Metric.ball (extChartAt (𝓡∂ (n + 1)) x₀ z) r →
          h + t • q ∈ Metric.ball (extChartAt (𝓡∂ (n + 1)) x₀ z) r →
          t • V (h, t, p, q) = Gf (h + t • p) - Gg (h + t • q) := by
  set I := 𝓡∂ (n + 1)
  set φ := extChartAt I x₀
  set a₀ := φ z with ha₀
  obtain ⟨Gf, hGf, r₁, hr₁, hvf⟩ := exists_smoothExtension hf x₀ hz
  obtain ⟨Gg, hGg, r₂, hr₂, hvg⟩ := exists_smoothExtension hg x₀ hz
  obtain ⟨Pr, hPr, r₃, hr₃, hvp⟩ := exists_smoothExtension A₀.contMDiff_proj x₀ hz
  obtain ⟨Hf, Wf, hHf, hWfo, haWf, hHfq, hHf0⟩ := Hadamard.exists_twoPointQuotient
    (g := fun p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) => Gf p.2)
    (a := a₀) (Eventually.of_forall fun p => (hGf.comp contDiff_snd).contDiffAt)
  obtain ⟨Hg, Wg, hHg, hWgo, haWg, hHgq, hHg0⟩ := Hadamard.exists_twoPointQuotient
    (g := fun p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) => Gg p.2)
    (a := a₀) (Eventually.of_forall fun p => (hGg.comp contDiff_snd).contDiffAt)
  obtain ⟨r₄, hr₄, hball⟩ := Metric.mem_nhds_iff.1
    (inter_mem (hWfo.mem_nhds haWf) (hWgo.mem_nhds haWg))
  have hmem : ∀ a b, a ∈ Metric.ball a₀ r₄ → b ∈ Metric.ball a₀ r₄ →
      (a, b) ∈ Wf ∧ (a, b) ∈ Wg := fun a b ha hb => hball (by
    rw [← ball_prod_same]
    exact ⟨ha, hb⟩)
  set V : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × EuclideanSpace ℝ (Fin (n + 1)) ×
      EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin N) :=
    fun c => Hf (c.1, c.2.1, c.2.2.1) - Hg (c.1, c.2.1, c.2.2.2) with hV
  have hVs : ContDiff ℝ ∞ V :=
    (hHf.comp (contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
      (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))))).sub
      (hHg.comp (contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
        (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)))))
  have ha₀r : ∀ s > 0, a₀ ∈ Metric.ball a₀ s ∩ range I := fun s hs =>
    ⟨Metric.mem_ball_self hs, extChartAt_target_subset_range x₀ (φ.map_source hz)⟩
  refine ⟨Gf, Gg, Pr, V, hGf, hGg, hPr, hVs, fun p q hp hq hpq h0 => hpq ?_,
    min (min r₁ r₂) (min r₃ r₄), lt_min (lt_min hr₁ hr₂) (lt_min hr₃ hr₄),
    fun a ha => ?_, fun h t p q hh0 hh ha hb => ?_⟩
  · obtain ⟨-, -, hdf⟩ := hvf a₀ (ha₀r r₁ hr₁)
    obtain ⟨-, -, hdg⟩ := hvg a₀ (ha₀r r₂ hr₂)
    obtain ⟨-, hP, -⟩ := hvp a₀ (ha₀r r₃ hr₃)
    have hV0 : V (a₀, 0, p, q) = fderiv ℝ Gf a₀ p - fderiv ℝ Gg a₀ q := by
      simp only [hV, hHf0 a₀ p haWf, hHg0 a₀ q haWg]
    rw [hP, hV0, hdf, hdg, φ.left_inv hz] at h0
    set T := tangentCoordChange I x₀ z z
    set l := T (EuclideanSpace.single 0 1) 0
    have hl : 0 < l := tangentCoordChange_single_zero_pos hz hzb
    have hs : ∀ v, T v 0 = v 0 * l :=
      tangentCoordChange_apply_zero_eq_mul hz (mem_extChartAt_source z) hzb
    obtain ⟨he, he0⟩ := hfg.2 z hzb (T p) (T q) (by rw [hs]; positivity) (by rw [hs]; positivity)
      h0
    have hinv : ∀ v, tangentCoordChange I z x₀ z (T v) = v := fun v =>
      (tangentCoordChange_comp (I := I) ⟨⟨hz, mem_extChartAt_source z⟩, hz⟩).trans
        (tangentCoordChange_self hz)
    refine ⟨by rw [← hinv p, ← hinv q, he], ?_⟩
    rw [hs] at he0
    exact (mul_eq_zero.1 he0).resolve_right hl.ne'
  · have h1 : ∀ s, min (min r₁ r₂) (min r₃ r₄) ≤ s → a ∈ Metric.ball a₀ s ∩ range I :=
      fun s hs => ⟨Metric.ball_subset_ball hs ha.1, ha.2⟩
    obtain ⟨ht, hF, -⟩ := hvf a (h1 r₁ ((min_le_left _ _).trans (min_le_left _ _)))
    obtain ⟨-, hG, -⟩ := hvg a (h1 r₂ ((min_le_left _ _).trans (min_le_right _ _)))
    obtain ⟨-, hP, -⟩ := hvp a (h1 r₃ ((min_le_right _ _).trans (min_le_left _ _)))
    exact ⟨ht, hF, hG, hP⟩
  · have h4 : min (min r₁ r₂) (min r₃ r₄) ≤ r₄ := (min_le_right _ _).trans (min_le_right _ _)
    have hh4 := Metric.ball_subset_ball h4 hh
    have hhr : h ∈ range I := by
      rw [range_modelWithCornersEuclideanHalfSpace]
      exact hh0.ge
    obtain ⟨hht, hF, -⟩ := hvf h ⟨Metric.ball_subset_ball
      ((min_le_left _ _).trans (min_le_left _ _)) hh, hhr⟩
    obtain ⟨-, hG, -⟩ := hvg h ⟨Metric.ball_subset_ball
      ((min_le_left _ _).trans (min_le_right _ _)) hh, hhr⟩
    have hb' : I.IsBoundaryPoint (φ.symm h) := by
      rw [Manifold.isBoundaryPoint_iff_extChartAt_apply_zero (φ.map_target hht)]
      rw [φ.right_inv hht]
      exact hh0
    have heq : Gf h = Gg h := by rw [hF, hG, hfg.1 _ hb']
    show t • (Hf (h, t, p) - Hg (h, t, q)) = _
    rw [smul_sub, hHfq h t p (hmem h h hh4 hh4).1 (hmem h _ hh4 (Metric.ball_subset_ball h4 ha)).1,
      hHgq h t q (hmem h h hh4 hh4).2 (hmem h _ hh4 (Metric.ball_subset_ball h4 hb)).2, heq]
    abel

/-- The pairs `(z, z)` with `z` on the boundary. -/
def boundaryDiagonal (P : PolarisedManifold n) : Set (P.M × P.M) :=
  {q | q.1 = q.2 ∧ (𝓡∂ (n + 1)).IsBoundaryPoint q.1}

/-- They form a closed set. -/
theorem isClosed_boundaryDiagonal : IsClosed (boundaryDiagonal P) :=
  (isClosed_eq continuous_fst continuous_snd).inter
    ((ModelWithCorners.isClosed_boundary (I := 𝓡∂ (n + 1)) (M := P.M) (n := ∞) (by simp)).preimage
      continuous_fst)

/-- The pairs `(p, q)` of half space vectors with `p` vertical and `p 0 + ‖q - p‖ = 1` form a
compact set. -/
theorem isCompact_imageSlice :
    IsCompact {c : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) |
      c.1 = c.1 0 • EuclideanSpace.single 0 1 ∧ 0 ≤ c.1 0 ∧ 0 ≤ c.2 0 ∧
        c.1 0 + ‖c.2 - c.1‖ = 1} := by
  have hp : Continuous fun c : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) =>
      c.1 0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).continuous.comp continuous_fst
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact (isClosed_eq continuous_fst (hp.smul continuous_const)).inter
      ((isClosed_le continuous_const hp).inter ((isClosed_le continuous_const
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).continuous.comp continuous_snd)).inter
        (isClosed_eq (hp.add (continuous_snd.sub continuous_fst).norm) continuous_const)))
  · refine isBounded_iff_forall_norm_le.2 ⟨2, ?_⟩
    rintro ⟨p, q⟩ ⟨hp1, hp0, -, hsum⟩
    simp only at hp1 hp0 hsum
    have h1 : ‖p‖ ≤ 1 := by
      rw [hp1, norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_of_nonneg hp0]
      linarith [norm_nonneg (q - p)]
    have h2 : ‖q‖ ≤ 2 := by
      have := norm_le_norm_add_norm_sub' q p
      linarith
    exact (Prod.norm_def _).trans_le (max_le (h1.trans one_le_two) h2)

include hf hg hfg in
/-- Near a boundary point the difference of `f` and `g` at two points is not normal, unless both
points are one boundary point. -/
theorem exists_nhds_proj_ne_zero {z : P.M} (hzb : (𝓡∂ (n + 1)).IsBoundaryPoint z) :
    ∃ U ∈ 𝓝 z, ∀ x ∈ U, ∀ y ∈ U, (x, y) ∉ boundaryDiagonal P →
      A₀.proj y (f x - g y) ≠ 0 := by
  set I := 𝓡∂ (n + 1)
  set φ := extChartAt I z
  obtain ⟨Gf, Gg, Pr, V, -, -, hPr, hV, hnd, r, hr, hval, hquot⟩ :=
    exists_imageData A₀ hf hg hfg z (mem_extChartAt_source z) hzb
  set a₀ := φ z
  set e₀ : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single 0 1 with he₀
  have ha₀ : a₀ 0 = 0 :=
    (Manifold.isBoundaryPoint_iff_extChartAt_apply_zero (mem_extChartAt_source z)).1 hzb
  have hev : ∀ᶠ d in 𝓝 (a₀, (0 : ℝ)),
      ∀ c ∈ {c : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) |
        c.1 = c.1 0 • e₀ ∧ 0 ≤ c.1 0 ∧ 0 ≤ c.2 0 ∧ c.1 0 + ‖c.2 - c.1‖ = 1},
        Pr (d.1 + d.2 • c.2) (V (d.1, d.2, c.1, c.2)) ≠ 0 := by
    refine isCompact_imageSlice.eventually_forall_of_forall_eventually fun c hc => ?_
    have hcont : Continuous fun w : (EuclideanSpace ℝ (Fin (n + 1)) × ℝ) ×
        (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) =>
        Pr (w.1.1 + w.1.2 • w.2.2) (V (w.1.1, w.1.2, w.2.1, w.2.2)) :=
      (hPr.continuous.comp (by fun_prop)).clm_apply (hV.continuous.comp (by fun_prop))
    refine hcont.continuousAt.eventually_ne ?_
    simp only [zero_smul, add_zero]
    refine hnd _ _ hc.2.1 hc.2.2.1 fun h => ?_
    have := hc.2.2.2
    rw [h.2, h.1, sub_self, norm_zero, add_zero] at this
    exact zero_ne_one this
  set base : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) →
      EuclideanSpace ℝ (Fin (n + 1)) × ℝ :=
    fun ab => (ab.1 - ab.1 0 • e₀, ab.1 0 + ‖ab.2 - ab.1‖) with hbase
  have hbc : Continuous base := by
    have := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).continuous
    exact (continuous_fst.sub ((this.comp continuous_fst).smul continuous_const)).prodMk
      ((this.comp continuous_fst).add (continuous_snd.sub continuous_fst).norm)
  have hb0 : base (a₀, a₀) = (a₀, 0) := by simp [hbase, ha₀]
  have hgood : ∀ᶠ ab in 𝓝 (a₀, a₀), (∀ c ∈ _, _) ∧ (base ab).1 ∈ Metric.ball a₀ r ∧
      ab.1 ∈ Metric.ball a₀ r ∧ ab.2 ∈ Metric.ball a₀ r :=
    ((hbc.tendsto' _ _ hb0).eventually hev).and
      (((continuous_fst.comp hbc).tendsto' _ a₀ (by simp [hb0])).eventually
        (Metric.ball_mem_nhds a₀ hr) |>.and
        ((continuous_fst.tendsto (a₀, a₀)).eventually (Metric.ball_mem_nhds a₀ hr) |>.and
          ((continuous_snd.tendsto (a₀, a₀)).eventually (Metric.ball_mem_nhds a₀ hr))))
  rw [nhds_prod_eq] at hgood
  obtain ⟨A, hA, B, hB, hAB⟩ := eventually_prod_iff.1 hgood
  refine ⟨φ.source ∩ φ ⁻¹' {a | A a ∧ B a}, inter_mem ((isOpen_extChartAt_source z).mem_nhds
    (mem_extChartAt_source z)) ((continuousAt_extChartAt z).preimage_mem_nhds (hA.and hB)),
    fun x hx y hy hne => ?_⟩
  set a := φ x with ha
  set b := φ y with hb
  obtain ⟨hK, hh, har, hbr⟩ := hAB hx.2.1 hy.2.2
  have hax := hval a ⟨har, extChartAt_target_subset_range z (φ.map_source hx.1)⟩
  have hby := hval b ⟨hbr, extChartAt_target_subset_range z (φ.map_source hy.1)⟩
  rw [φ.left_inv hx.1] at hax
  rw [φ.left_inv hy.1] at hby
  have ha0 : 0 ≤ a 0 := Manifold.zero_le_extChartAt_apply_zero (m := n + 1) z x
  have hb0' : 0 ≤ b 0 := Manifold.zero_le_extChartAt_apply_zero (m := n + 1) z y
  set t := a 0 + ‖b - a‖ with ht
  have htpos : 0 < t := by
    rcases (add_nonneg ha0 (norm_nonneg (b - a))).lt_or_eq with h | h
    · exact h
    · obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg ha0 (norm_nonneg _)).1 h.symm
      refine absurd ⟨φ.injOn hx.1 hy.1 (sub_eq_zero.1 (norm_eq_zero.1 h2)).symm, ?_⟩ hne
      exact (Manifold.isBoundaryPoint_iff_extChartAt_apply_zero hx.1).2 h1
  set h := a - a 0 • e₀ with hdef
  set p := t⁻¹ • (a 0 • e₀) with hp
  set q := t⁻¹ • (b - h) with hq
  have hh0 : h 0 = 0 := by simp [hdef, he₀]
  have hpa : h + t • p = a := by rw [hp, smul_inv_smul₀ htpos.ne', sub_add_cancel]
  have hqb : h + t • q = b := by rw [hq, smul_inv_smul₀ htpos.ne', add_sub_cancel]
  have hp0 : p 0 = t⁻¹ * a 0 := by simp [hp, he₀]
  have hmem : (p, q) ∈ {c : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) |
      c.1 = c.1 0 • e₀ ∧ 0 ≤ c.1 0 ∧ 0 ≤ c.2 0 ∧ c.1 0 + ‖c.2 - c.1‖ = 1} := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · show p = p 0 • e₀
      rw [hp0, hp, smul_smul]
    · show 0 ≤ p 0
      rw [hp0]
      positivity
    · show 0 ≤ q 0
      simp only [hq, PiLp.smul_apply, PiLp.sub_apply, hh0, sub_zero, smul_eq_mul]
      positivity
    · show p 0 + ‖q - p‖ = 1
      rw [hp0, show q - p = t⁻¹ • (b - a) by rw [hq, hp, ← smul_sub, hdef]; congr 1; abel,
        norm_smul, norm_inv, Real.norm_of_nonneg htpos.le, ← mul_add, ← ht,
        inv_mul_cancel₀ htpos.ne']
  have hne0 : Pr (h + t • q) (V (h, t, p, q)) ≠ 0 := hK (p, q) hmem
  rw [← hax.2.1, ← hby.2.2.1, ← hpa, ← hqb,
    ← hquot h t p q hh0 hh (hpa.symm ▸ har) (hqb.symm ▸ hbr), map_smul]
  refine smul_ne_zero htpos.ne' ?_
  rwa [← hby.2.2.2, ← hqb]

include hf hg hfg in
/-- **The region of the image charge.**  On an open set around the pairs `(z, z)` with `z` on the
boundary the pull-back of the angular form is defined off these pairs and smooth on the blown-up
pairs. -/
theorem exists_imageRegion :
    ∃ W : Set (P.M × P.M), IsOpen W ∧ boundaryDiagonal P ⊆ W ∧
      (∀ q ∈ W, q ∉ boundaryDiagonal P → A₀.proj q.2 (f q.1 - g q.2) ≠ 0) ∧
      IsSmoothOnTwoPointsIn P W (Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        ((𝓡∂ (n + 1)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin N))) (mapDifference f g) A₀.angular) := by
  set I := 𝓡∂ (n + 1)
  set II := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))
  set IF := (𝓡∂ (n + 1)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin N))
  set d := mapDifference f g with hd
  set η : P.PairForm n := Manifold.pullback II IF d A₀.angular with hη
  choose U hU hUne using fun (z : {z : P.M // I.IsBoundaryPoint z}) =>
    exists_nhds_proj_ne_zero A₀ hf hg hfg z.2
  set W : Set (P.M × P.M) := ⋃ z, interior (U z) ×ˢ interior (U z) with hW
  have hWo : IsOpen W := isOpen_iUnion fun z => isOpen_interior.prod isOpen_interior
  have hWd : boundaryDiagonal P ⊆ W := by
    rintro ⟨x, y⟩ ⟨h, hb⟩
    obtain rfl : x = y := h
    exact mem_iUnion.2 ⟨⟨x, hb⟩, mem_interior_iff_mem_nhds.2 (hU ⟨x, hb⟩),
      mem_interior_iff_mem_nhds.2 (hU ⟨x, hb⟩)⟩
  have hWne : ∀ q ∈ W, q ∉ boundaryDiagonal P → A₀.proj q.2 (f q.1 - g q.2) ≠ 0 := by
    rintro ⟨x, y⟩ hq hne
    obtain ⟨z, hx, hy⟩ := mem_iUnion.1 hq
    exact hUne z x (interior_subset hx) y (interior_subset hy) hne
  refine ⟨W, hWo, hWd, hWne, fun q hq => contDiffWithinAt_pullback_angular A₀ hf hg
    (hWne q hq.1 fun h => hq.2 h.1), fun x₀ => exists_extension_of_local x₀ (fun c₀ hc₀ => ?_) hWo⟩
  set φ := extChartAt I x₀
  set D := regionDomain P W x₀
  by_cases hbd : nearbyPoints P x₀ c₀ ∈ boundaryDiagonal P
  swap
  · -- off these pairs the form is smooth
    set W' := W \ boundaryDiagonal P
    have hW'o : IsOpen W' := hWo.sdiff isClosed_boundaryDiagonal
    obtain ⟨L, hL, hLe⟩ := (isSmoothOnTwoPointsIn_of_isSmoothFormOn (η := η)
      (fun q hq => contDiffWithinAt_pullback_angular A₀ hf hg (hWne q hq.1 hq.2) :
        Manifold.IsSmoothFormOn II W' η)).2 x₀
    obtain ⟨Vo, hVo, hVeq⟩ := exists_isOpen_regionDomain_eq hW'o x₀
    have hcV : c₀ ∈ regionDomain P W' x₀ := ⟨hc₀.1, hc₀.2, hbd⟩
    rw [hVeq] at hcV
    have hsub : Vo ∩ D ⊆ regionDomain P W' x₀ := by
      rintro c ⟨hc, hc'⟩
      rw [hVeq]
      exact ⟨⟨hc'.1.1, hc'.1.2.1, hc'.1.2.2.1, hc'.1.2.2.2.1, hc'.1.2.2.2.2.1,
        hc'.1.2.2.2.2.2.1⟩, hc⟩
    exact ⟨Vo, hVo, hcV.2, L, hL.mono hsub, fun c hc => hLe c (hsub hc)⟩
  -- at such a pair the scale `t` vanishes
  obtain ⟨⟨ht, hr, hw, hp, hq, hor, hm₁, hm₂⟩, -⟩ := hc₀
  obtain ⟨heq, hzb⟩ := hbd
  set hpt : NearbyPair n → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun c => WithLp.toLp 2 (Fin.cons 0 fun i => c.1 i) with hhpt
  have hh0 : ∀ c, hpt c 0 = 0 := fun c => rfl
  have hn : ∀ c, nearbyPairMap c = (hpt c + c.2.1 • c.2.2.1,
      hpt c + c.2.1 • (c.2.2.1 + c.2.2.2.1 • c.2.2.2.2)) := fun c => rfl
  have heq' : (nearbyPairMap c₀).1 = (nearbyPairMap c₀).2 := φ.symm.injOn hm₁ hm₂ heq
  have h10 : (nearbyPairMap c₀).1 0 = 0 := by
    have := (Manifold.isBoundaryPoint_iff_extChartAt_apply_zero (φ.map_target hm₁)).1 hzb
    rwa [φ.right_inv hm₁] at this
  have ht0 : c₀.2.1 = 0 := by
    by_contra ht'
    rw [nearbyPairMap_sub, add_eq_left, smul_eq_zero, neg_eq_zero, mul_eq_zero] at heq'
    have hr0 : c₀.2.2.2.1 = 0 := (heq'.resolve_right hw).resolve_left ht'
    simp only [hn, PiLp.add_apply, PiLp.smul_apply, hh0, zero_add, smul_eq_mul,
      mul_eq_zero] at h10
    rcases hor with h | h
    · exact h.ne' (h10.resolve_left ht')
    · exact h.ne' hr0
  have h1 : (nearbyPairMap c₀).1 = hpt c₀ := by rw [hn, ht0, zero_smul, add_zero]
  have h2 : (nearbyPairMap c₀).2 = hpt c₀ := by rw [← heq', h1]
  set z := φ.symm (hpt c₀)
  have hat : hpt c₀ ∈ φ.target := h1 ▸ hm₁
  have hzb' : I.IsBoundaryPoint z := by
    simp only [z, ← h1]
    exact hzb
  obtain ⟨Gf, Gg, Pr, V, hGf, hGg, hPr, hV, hnd, r₀, hr₀, hval, hquot⟩ :=
    exists_imageData A₀ hf hg hfg x₀ (φ.map_target hat) hzb'
  rw [show extChartAt I x₀ (φ.symm (hpt c₀)) = hpt c₀ from φ.right_inv hat] at hnd hval hquot
  set Bl := Metric.ball (hpt c₀) r₀
  set Vc : NearbyPair n → EuclideanSpace ℝ (Fin N) := fun c =>
    V (hpt c, c.2.1, c.2.2.1, c.2.2.1 + c.2.2.2.1 • c.2.2.2.2) with hVc
  have hhs : ContDiff ℝ ∞ hpt := by
    refine contDiff_euclidean.2 fun i => Fin.cases ?_ (fun j => ?_) i
    · simpa [hhpt] using contDiff_const
    · have h : ContDiff ℝ ∞ fun c : NearbyPair n => EuclideanSpace.proj (𝕜 := ℝ) j c.1 :=
        (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp contDiff_fst
      simpa [hhpt] using h
  have hcs := (contDiff_nearbyPairMap (n := n))
  have hVcs : ContDiff ℝ ∞ Vc :=
    hV.comp (hhs.prodMk (contDiff_snd.fst.prodMk (contDiff_snd.snd.fst.prodMk
      (contDiff_snd.snd.fst.add (contDiff_snd.snd.snd.fst.smul contDiff_snd.snd.snd.snd)))))
  set R : NearbyPair n → ℝ × EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin N) :=
    fun c => (c.2.1, (nearbyPairMap c).2, Vc c) with hR
  have hRs : ContDiff ℝ ∞ R :=
    contDiff_snd.fst.prodMk ((contDiff_snd.comp hcs).prodMk hVcs)
  set Uc : Set (NearbyPair n) := hpt ⁻¹' Bl ∩ (fun c => (nearbyPairMap c).1) ⁻¹' Bl ∩
    (fun c => (nearbyPairMap c).2) ⁻¹' Bl ∩
    {c | Pr (nearbyPairMap c).2 (Vc c) ≠ 0} with hUc
  have hUo : IsOpen Uc :=
    (((Metric.isOpen_ball.preimage hhs.continuous).inter
      (Metric.isOpen_ball.preimage (continuous_fst.comp hcs.continuous))).inter
      (Metric.isOpen_ball.preimage (continuous_snd.comp hcs.continuous))).inter
      (isOpen_ne_fun ((hPr.continuous.comp (continuous_snd.comp hcs.continuous)).clm_apply
        hVcs.continuous) continuous_const)
  have hc₀U : c₀ ∈ Uc := by
    refine ⟨⟨⟨Metric.mem_ball_self hr₀, ?_⟩, ?_⟩, ?_⟩
    · simp only [mem_preimage, h1]
      exact Metric.mem_ball_self hr₀
    · simp only [mem_preimage, h2]
      exact Metric.mem_ball_self hr₀
    · show Pr (nearbyPairMap c₀).2 (Vc c₀) ≠ 0
      simp only [hVc, h2, ht0]
      refine hnd _ _ hp hq fun hcon => ?_
      rcases hor with h | h
      · exact h.ne' hcon.2
      · exact hw ((smul_eq_zero.1 (left_eq_add.1 hcon.1)).resolve_left h.ne')
  have hquot' : ∀ c ∈ Uc, c.2.1 • Vc c = Gf (nearbyPairMap c).1 - Gg (nearbyPairMap c).2 :=
    fun c hc => hquot _ _ _ _ (hh0 c) hc.1.1.1 hc.1.1.2 hc.1.2
  have hRdom : ∀ c ∈ Uc ∩ D, R c ∈ A₀.polarDomain x₀ := fun c hc => by
    have hm := hc.2.1.2.2.2.2.2.2.2
    have hv := hval _ ⟨hc.1.1.2, extChartAt_target_subset_range x₀ hm⟩
    refine ⟨hm, ?_⟩
    show A₀.proj (φ.symm (nearbyPairMap c).2) (Vc c) ≠ 0
    rw [← hv.2.2.2]
    exact hc.1.2
  refine ⟨Uc, hUo, hc₀U, fun c => (A₀.polar x₀ (R c)).compContinuousLinearMap (fderiv ℝ R c),
    ?_, ?_⟩
  · exact (Manifold.contDiff_alternating_compContinuousLinearMap.comp_contDiffOn
      (((A₀.contDiffOn_polar x₀).comp hRs.contDiffOn hRdom).prodMk
        (hRs.fderiv_right (by simp)).contDiffOn)).congr fun c _ => rfl
  rintro c ⟨hc, hcD⟩ htc hrc
  set ab := nearbyPairMap c with hab
  have hm1 := hcD.1.2.2.2.2.2.2.1
  have hm2 := hcD.1.2.2.2.2.2.2.2
  have hab' : ab ∈ (extChartAt II (x₀, x₀)).target := nearbyPairMap_mem_target hcD.1
  have habr : ab ∈ range II := extChartAt_target_subset_range _ hab'
  set G' : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) →
      EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin N) :=
    fun p => (p.2, Gf p.1 - Gg p.2) with hG'
  have hG's : ContDiff ℝ ∞ G' :=
    contDiff_snd.prodMk ((hGf.comp contDiff_fst).sub (hGg.comp contDiff_snd))
  have hJev : (extChartAt IF (x₀, (0 : EuclideanSpace ℝ (Fin N))) ∘ d ∘
      (extChartAt II (x₀, x₀)).symm) =ᶠ[𝓝[range II] ab] G' := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((Metric.isOpen_ball.prod
      Metric.isOpen_ball).mem_nhds (show ab ∈ Bl ×ˢ Bl from ⟨hc.1.1.2, hc.1.2⟩)),
      self_mem_nhdsWithin] with p hp hpr
    rw [ModelWithCorners.range_prod] at hpr
    have hv1 := hval _ ⟨hp.1, hpr.1⟩
    have hv2 := hval _ ⟨hp.2, hpr.2⟩
    simp only [IF, II, hd, hG', Function.comp_apply, PartialEquiv.prod_coe, extChartAt_prod,
      extChartAt_self_apply, mapDifference]
    rw [hv1.2.1, hv2.2.2.1]
    exact Prod.ext (φ.right_inv hv2.1) rfl
  have hfz : d ((extChartAt II (x₀, x₀)).symm ab) ∈
      (extChartAt IF (x₀, (0 : EuclideanSpace ℝ (Fin N)))).source := by
    simp only [IF, II, extChartAt_prod, hd, mapDifference]
    exact ⟨φ.map_target hm2, by simp [chartAt_self_eq]⟩
  have hread := formInChartB_pullback_apply_eq (I := II) (I' := IF)
    (y₀ := (x₀, (0 : EuclideanSpace ℝ (Fin N)))) hab' hfz
    ((contMDiff_mapDifference hf hg _).mdifferentiableAt (by simp)) A₀.angular
  rw [hJev.fderivWithin_eq_of_mem habr,
    ((hG's.differentiable (by simp)) ab).fderivWithin (II.uniqueDiffOn ab habr),
    show (extChartAt IF (x₀, (0 : EuclideanSpace ℝ (Fin N))) ∘ d ∘
      (extChartAt II (x₀, x₀)).symm) ab = G' ab from hJev.self_of_nhdsWithin habr] at hread
  set Pol : ℝ × EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin N) →
      EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin N) :=
    fun p => (p.2.1, p.1 • p.2.2) with hPol
  have hcomp : G' ∘ nearbyPairMap =ᶠ[𝓝 c] Pol ∘ R :=
    eventually_of_mem (hUo.mem_nhds hc) fun e he => Prod.ext rfl (hquot' e he).symm
  have hPols : ContDiff ℝ ∞ Pol :=
    (contDiff_fst.comp contDiff_snd).prodMk (contDiff_fst.smul (contDiff_snd.comp contDiff_snd))
  have hder := hcomp.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ (hG's.differentiable (by simp) _) (hcs.differentiable (by simp) c),
    fderiv_comp _ (hPols.differentiable (by simp) _) (hRs.differentiable (by simp) c)] at hder
  refine ContinuousAlternatingMap.ext fun v => ?_
  show A₀.polar x₀ (R c) (fderiv ℝ R c ∘ v) = _
  rw [A₀.polar_eq x₀ (hRdom c ⟨hc, hcD⟩) htc 0]
  show _ = Manifold.formInChartB II (x₀, x₀) η ab (fderiv ℝ nearbyPairMap c ∘ v)
  rw [hη, hread]
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  rw [show ((R c).2.1, (R c).1 • (R c).2.2) = G' ab from hcomp.self_of_nhds.symm]
  congr 1
  funext i
  exact (DFunLike.congr_fun hder (v i)).symm

end FieldTheoryResults.BVBFV
