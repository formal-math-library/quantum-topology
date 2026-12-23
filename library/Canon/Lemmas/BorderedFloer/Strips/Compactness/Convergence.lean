/-
Subsequences of tautological maps of curves that converge on compact parts of the strip.
-/
import Canon.Lemmas.BorderedFloer.Strips.Compactness.Equicontinuity
import Canon.Lemmas.BorderedFloer.Strips.Compactness.Tautological
import Canon.Lemmas.FloerAnalysis.Diag.HermitianMetric
import Canon.Lemmas.FloerAnalysis.TRI.TriangleSubsequence
import Canon.Lemmas.RiemannSurface.StripSheets
import Canon.Lemmas.SymmetricProduct.Orderings
import Canon.Lemmas.Topology.SurfaceHomogeneous
import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-!
# Subsequences of tautological maps

The tautological maps of curves with bounded multiplicities are equicontinuous on the closed
strip: near points of the strip the fibres are matched by short paths in the source.  So every
sequence of them has a subsequence that converges on compact parts of the closed strip, at east
infinity as elsewhere, to a continuous map.

## Main definitions

* `BorderedFloer.Strips.IsCurveMap`: the tautological maps of curves with bounded multiplicities.

## Main results

* `BorderedFloer.Strips.isMatched_of_image_small`: small images give matched tuples.
* `BorderedFloer.Strips.exists_matched_radius`: nearby tuples are matched closely.
* `BorderedFloer.Strips.exists_subseq_tendsto`: the convergent subsequence.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer Metric FloerAnalysis BorderedRiemannSurface

noncomputable section

namespace BorderedFloer.Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} (H : AnalyticBorderedDiagram Z)

/-- The map is the tautological map of an embedded curve none of whose multiplicities exceeds
`M`. -/
def IsCurveMap (J : H.StructureFamily) (x y : H.Generator)
    (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) (M : ℕ)
    (w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)) : Prop :=
  ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 2) X)
    (Pm Pp E : Set X) (u : X → H.Surface) (v : X → ℂ) (n : H.Surface → ℤ),
    H.IsEmbeddedCurve J x y ρs Pm Pp E u v ∧ H.IsDomain u n ∧
      (∀ a ∉ H.alphaSet ∪ H.betaSet, n a ≤ M) ∧ IsTautological H Pm Pp u v w

variable {H} {J : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] {e : H.Surface → G}

/-- The closed strip, in pairs of coordinates. -/
abbrev closedStrip : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ

/-- Two tuples have orderings whose entries are within `ε` of one another, read by `e`. -/
def IsMatched (e : H.Surface → G) (ε : ℝ)
    (s s' : SymmetricProductSpace H.Surface H.genus) : Prop :=
  ∃ P P' : Fin H.genus → H.Surface, SymmetricProductSpace.mk P = s ∧
    SymmetricProductSpace.mk P' = s' ∧ ∀ i, dist (e (P i)) (e (P' i)) ≤ ε

omit [NormedSpace ℝ G] [CompleteSpace G] in
/-- Matched tuples form a closed set of pairs. -/
theorem isClosed_setOf_isMatched (he : Continuous e) (ε : ℝ) :
    IsClosed {s : SymmetricProductSpace H.Surface H.genus × _ | IsMatched e ε s.1 s.2} := by
  have h : {s : SymmetricProductSpace H.Surface H.genus × _ | IsMatched e ε s.1 s.2} =
      Prod.map SymmetricProductSpace.mk SymmetricProductSpace.mk ''
        {P : (Fin H.genus → H.Surface) × _ | ∀ i, dist (e (P.1 i)) (e (P.2 i)) ≤ ε} := by
    ext s
    constructor
    · rintro ⟨P, P', h1, h2, h3⟩
      exact ⟨(P, P'), h3, Prod.ext h1 h2⟩
    · rintro ⟨⟨P, P'⟩, h3, rfl⟩
      exact ⟨P, P', rfl, rfl, h3⟩
  rw [h]
  refine (IsClosed.isCompact ?_).image
    (SymmetricProductSpace.mk.continuous.prodMap SymmetricProductSpace.mk.continuous) |>.isClosed
  simp only [ofPred_forall]
  exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const

omit [NormedSpace ℝ G] [CompleteSpace G] in
/-- Where the parts of a curve over the disc about a point have small image, the tuples at nearby
points are matched closely. -/
theorem isMatched_of_image_small {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 2) X] {Pm Pp E : Set X} {u : X → H.Surface} {v : X → ℂ}
    (h : H.IsEmbeddedCurve J x y ρs Pm Pp E u v)
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hT : IsTautological H Pm Pp u v w) (he : Continuous e) {δ ε : ℝ} (hδ : 0 < δ)
    {p : ℝ × ℝ} (hp : p ∈ closedStrip)
    (hsmall : ∀ P : Set X, IsPreconnected P → P ⊆ (𝓡∂ 2).interior X →
      MapsTo v P (ball (p.1 + p.2 * Complex.I) δ) → ∀ q ∈ P, ∀ r ∈ P, dist (e (u q)) (e (u r)) ≤ ε)
    {p' : ℝ × ℝ} (hp' : p' ∈ closedStrip) (hpp : dist p p' < δ / 4) :
    IsMatched e ε (stripForm w p) (stripForm w p') := by
  have := h.source.1
  have := h.source.2
  have hv := CurveProjection.isStripMap h
  obtain ⟨B₁, hB₁, hsheet⟩ := hv.exists_sheets
  rw [(CurveProjection.ncard_punctures h).1] at hsheet
  obtain ⟨B₂, hB₂, hfib⟩ := hT
  set ι : ℝ × ℝ → ℂ := fun q => q.1 + q.2 * Complex.I with hι
  have hιre : ∀ q, (ι q).re = q.1 := fun q => by simp [hι]
  have hιinj : Function.Injective ι := fun q q' h => Prod.ext
    (by simpa [hι] using congrArg Complex.re h) (by simpa [hι] using congrArg Complex.im h)
  set O : Set ℂ := (ball (ι p) δ ∩ {z | z.re ∈ Ioo (0 : ℝ) 1}) \ (B₁ ∪ ι '' B₂)
  have hBfin : (B₁ ∪ ι '' B₂).Finite := hB₁.union (hB₂.image ι)
  have hbase : IsOpen (ball (ι p) δ ∩ {z : ℂ | z.re ∈ Ioo (0 : ℝ) 1}) :=
    isOpen_ball.inter (isOpen_Ioo.preimage Complex.continuous_re)
  have hOo : IsOpen O := hbase.sdiff hBfin.isClosed
  have hOc : IsPreconnected O := SurfaceHomogeneous.isPreconnected_diff_finite hbase
    (((convex_ball _ _).inter ((convex_halfSpace_gt Complex.reLm.isLinear 0).inter
      (convex_halfSpace_lt Complex.reLm.isLinear 1))).isPreconnected) hBfin
  -- over `O` the tuple consists of the distinct values on the fibre
  have hnodup : ∀ q : ℝ × ℝ, ι q ∈ O →
      (SymmetricProductSpace.points (stripForm w q)).Nodup ∧
        ∀ a, a ∈ SymmetricProductSpace.points (stripForm w q) ↔
          ∃ r, r ∉ Pm ∪ Pp ∧ v r = ι q ∧ u r = a := fun q hq => by
    have hre : q.1 ∈ Ioo (0 : ℝ) 1 := hιre q ▸ hq.1.2
    obtain ⟨s, hs, hsw⟩ := hfib q (fun h' => hq.2 (.inr ⟨q, h', rfl⟩)) hre
    refine ⟨?_, fun a => ?_⟩
    · rw [hsw]
      refine (Finset.nodup _).map_on fun a ha b hb hab => ?_
      obtain ⟨ha1, ha2⟩ := (hs a).1 ha
      obtain ⟨hb1, hb2⟩ := (hs b).1 hb
      have hE : ∀ r, r ∉ Pm ∪ Pp → v r = ι q → r ∈ (Pm ∪ Pp ∪ E)ᶜ := fun r hr hvr hmem => by
        rcases hmem with hmem | hmem
        · exact hr hmem
        · have h1 := CurveProjection.re_east h hmem
          rw [hvr, hιre] at h1
          exact hre.2.ne h1
      exact h.embedded (hE a ha1 ha2) (hE b hb1 hb2) (Prod.ext hab (ha2.trans hb2.symm))
    · rw [hsw]
      simp only [Multiset.mem_map, Finset.mem_val, hs]
      exact ⟨fun ⟨r, ⟨h1, h2⟩, h3⟩ => ⟨r, h1, h2, h3⟩, fun ⟨r, h1, h2, h3⟩ => ⟨r, ⟨h1, h2⟩, h3⟩⟩
  have key : ∀ q q' : ℝ × ℝ, ι q ∈ O → ι q' ∈ O →
      IsMatched e ε (stripForm w q) (stripForm w q') := by
    intro q q' hq hq'
    obtain ⟨γ, hγ⟩ := ((hOo.isConnected_iff_isPathConnected).1 ⟨⟨_, hq⟩, hOc⟩).joinedIn _ hq _ hq'
    set π : ℝ → ℝ × ℝ := fun t => ((γ.extend t).re, (γ.extend t).im)
    have hπι : ∀ t, ι (π t) = γ.extend t := fun t => by simp [hι, π]
    have hπO : ∀ t, ι (π t) ∈ O := fun t => by
      rw [hπι]
      obtain ⟨t', ht'⟩ : γ.extend t ∈ range γ := γ.extend_range ▸ mem_range_self t
      exact ht' ▸ hγ t'
    have hπc : Continuous π := (Complex.continuous_re.comp γ.continuous_extend).prodMk
      (Complex.continuous_im.comp γ.continuous_extend)
    have hF : ContinuousOn (fun t => stripForm w (π t)) (Icc 0 1) :=
      (StripDisc.continuousOn_stripForm w).comp hπc.continuousOn fun t _ =>
        ⟨Ioo_subset_Icc_self (hιre (π t) ▸ (hπO t).1.2), mem_univ _⟩
    obtain ⟨P₀, hP₀⟩ := SymmetricProductSpace.mk_surjective (stripForm w (π 0))
    obtain ⟨T, hTc, -, hTmk⟩ := SymmetricProductSpace.exists_continuousOn_ordering
      (convex_Icc (0 : ℝ) 1) hF (fun t _ => (hnodup _ (hπO t)).1)
      (left_mem_Icc.2 zero_le_one) hP₀
    have hπ01 : π 0 = q ∧ π 1 = q' :=
      ⟨hιinj ((hπι 0).trans γ.extend_zero), hιinj ((hπι 1).trans γ.extend_one)⟩
    refine ⟨T 0, T 1, by rw [hTmk 0 (left_mem_Icc.2 zero_le_one), hπ01.1],
      by rw [hTmk 1 (right_mem_Icc.2 zero_le_one), hπ01.2], fun i => ?_⟩
    -- the points over the path with these values form a continuous path
    have : Nonempty X := ⟨(((hnodup _ (hπO 0)).2 (T 0 i)).1
      (by rw [← hTmk 0 (left_mem_Icc.2 zero_le_one), SymmetricProductSpace.mem_points_mk]
          exact ⟨i, rfl⟩)).choose⟩
    choose! L hL using fun t (ht : t ∈ Icc (0 : ℝ) 1) => ((hnodup _ (hπO t)).2 (T t i)).1
      (by rw [← hTmk t ht, SymmetricProductSpace.mem_points_mk]; exact ⟨i, rfl⟩)
    have hLc : ContinuousOn L (Icc 0 1) := fun t ht => by
      obtain ⟨r, hr, ch, φ, hs⟩ := hsheet (ι (π t)) (hπO t).1.2 fun h' => (hπO t).2 (.inl h')
      set σ : Fin H.genus → ℂ → X := fun j z => insideParam (ch j) (φ j z)
      have hσc : ∀ j, ∀ z ∈ ball (ι (π t)) r, ContinuousAt (σ j) z := fun j z hz =>
        (continuousAt_insideParam (hs.mem_insideTarget j z hz).2).comp
          ((hs.differentiableOn j).differentiableAt (isOpen_ball.mem_nhds hz)).continuousAt
      have hσi : ∀ j, ∀ z ∈ ball (ι (π t)) r, σ j z ∈ (𝓡∂ 2).interior X := fun j z hz =>
        insideParam_mem_interior (hs.chart j) (hs.mem_insideTarget j z hz)
      have hσn : ∀ j, ∀ z ∈ ball (ι (π t)) r, σ j z ∉ Pm ∪ Pp := fun j z hz hp' =>
        h.notMem_of_mem_interior (hσi j z hz) (.inl hp')
      obtain ⟨hLn, hLv, hLu⟩ := hL t ht
      obtain ⟨j, hj⟩ := hs.fibre _ (mem_ball_self hr) _ hLn hLv
      have hιπ : Continuous fun s => ι (π s) := by simp only [hπι]; exact γ.continuous_extend
      have hev : ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] t, L s = σ j (ι (π s)) := by
        have hball : ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] t, ι (π s) ∈ ball (ι (π t)) r :=
          nhdsWithin_le_nhds (hιπ.continuousAt.eventually (ball_mem_nhds _ hr))
        -- the other sheets have other values
        have hne : ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] t, ∀ j', σ j' (ι (π t)) ≠ σ j (ι (π t)) →
            u (σ j' (ι (π s))) ≠ T s i := by
          refine eventually_all.2 fun j' => ?_
          by_cases hjj : σ j' (ι (π t)) = σ j (ι (π t))
          · exact Eventually.of_forall fun _ h' => absurd hjj h'
          have h1 : Tendsto (fun s => (u (σ j' (ι (π s))), T s i)) (𝓝[Icc (0 : ℝ) 1] t)
              (𝓝 (u (σ j' (ι (π t))), T t i)) :=
            (((h.continuous.1.continuousAt.comp (hσc j' _ (mem_ball_self hr))).tendsto.comp
              (hιπ.continuousAt.mono_left nhdsWithin_le_nhds)).prodMk_nhds
              (((continuous_apply i).continuousAt.comp_continuousWithinAt (hTc t ht))))
          have h2 : u (σ j' (ι (π t))) ≠ T t i := fun h' => hjj <| by
            show σ j' (ι (π t)) = insideParam (ch j) (φ j (ι (π t)))
            rw [← hj]
            have hmem : ∀ r', r' ∉ Pm ∪ Pp → v r' = ι (π t) → r' ∈ (Pm ∪ Pp ∪ E)ᶜ :=
              fun r' hr' hvr hh => by
              rcases hh with hh | hh
              · exact hr' hh
              · have h3 := CurveProjection.re_east h hh
                rw [hvr] at h3
                exact (hπO t).1.2.2.ne h3
            exact h.embedded (hmem _ (hσn j' _ (mem_ball_self hr))
              (hs.section_eq j' _ (mem_ball_self hr))) (hmem _ hLn hLv)
              (Prod.ext (h'.trans hLu.symm)
                ((hs.section_eq j' _ (mem_ball_self hr)).trans hLv.symm))
          exact (h1.eventually (isClosed_diagonal.isOpen_compl.mem_nhds h2)).mono
            fun s hs' _ he' => hs' he'
        filter_upwards [hball, hne, self_mem_nhdsWithin] with s hs1 hs2 hs3
        obtain ⟨hn', hv', hu'⟩ := hL s hs3
        obtain ⟨j', hj'⟩ := hs.fibre _ hs1 _ hn' hv'
        by_cases hjj : σ j' (ι (π t)) = σ j (ι (π t))
        · obtain ⟨W, -, hWd, hWm⟩ := hs.separated
          obtain rfl : j' = j := by
            by_contra hne'
            exact disjoint_left.1 (hWd hne') (hWm j' _ (mem_ball_self hr))
              (show σ j' (ι (π t)) ∈ W j from hjj ▸ hWm j _ (mem_ball_self hr))
          exact hj'
        · exact absurd (hu' ▸ congrArg u hj'.symm) (hs2 j' hjj)
      refine (((hσc j _ (mem_ball_self hr)).comp (f := fun s => ι (π s))
        hιπ.continuousAt).continuousWithinAt).congr_of_eventuallyEq hev hj
    have hLi : ∀ t ∈ Icc (0 : ℝ) 1, L t ∈ (𝓡∂ 2).interior X := fun t ht => by
      obtain ⟨hLn, hLv, -⟩ := hL t ht
      rw [← (𝓡∂ 2).compl_boundary]
      intro hb
      rcases hv.boundary _ hb hLn with h' | h' <;> rw [hLv] at h'
      · exact (hπO t).1.2.1.ne' h'
      · exact (hπO t).1.2.2.ne h'
    have := hsmall (L '' Icc 0 1) (isPreconnected_Icc.image _ hLc)
      (image_subset_iff.2 hLi) (mapsTo_image_iff.2 fun t ht => by
        rw [Function.comp_apply, (hL t ht).2.1]
        exact (hπO t).1.1)
      _ (mem_image_of_mem _ (left_mem_Icc.2 zero_le_one))
      _ (mem_image_of_mem _ (right_mem_Icc.2 zero_le_one))
    rwa [(hL 0 (left_mem_Icc.2 zero_le_one)).2.2, (hL 1 (right_mem_Icc.2 zero_le_one)).2.2] at this
  -- both points are limits of points over `O`
  set D : Set (ℝ × ℝ) := closedStrip ∩ ι ⁻¹' O
  have hcl : ∀ q ∈ closedStrip, dist p q < δ / 4 → q ∈ closure D := fun q hq hqd => by
    rw [mem_closure_iff_nhds]
    intro U hU
    obtain ⟨η, hη, hηU⟩ := Metric.mem_nhds_iff.1 hU
    set η' := min η (δ / 4)
    have hη' : 0 < η' := lt_min hη (by positivity)
    obtain ⟨q', ⟨hq1, hq2⟩, hqB⟩ : ((ball q η' ∩ Ioo (0 : ℝ) 1 ×ˢ univ) \
        ι ⁻¹' (B₁ ∪ ι '' B₂)).Nonempty := by
      have hop : IsOpen (ball q η' ∩ Ioo (0 : ℝ) 1 ×ˢ univ) :=
        isOpen_ball.inter (isOpen_Ioo.prod isOpen_univ)
      have hne : (ball q η' ∩ Ioo (0 : ℝ) 1 ×ˢ univ).Nonempty := by
        have : q ∈ closure (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := by
          rw [closure_prod_eq, closure_Ioo zero_ne_one, closure_univ]
          exact hq
        exact mem_closure_iff_nhds.1 this _ (ball_mem_nhds q hη')
      exact ((infinite_of_mem_nhds hne.some (hop.mem_nhds hne.some_mem)).sdiff
        (hBfin.preimage hιinj.injOn)).nonempty
    refine ⟨q', hηU (ball_subset_ball (min_le_left _ _) hq1),
      ⟨⟨Ioo_subset_Icc_self hq2.1, mem_univ _⟩, ⟨mem_ball.2 ?_, by
        show (ι q').re ∈ Ioo (0 : ℝ) 1
        rw [hιre]
        exact hq2.1⟩, hqB⟩⟩
    have h1 : dist q' p < δ / 2 := by
      have := dist_triangle q' q p
      rw [dist_comm q p] at this
      linarith [mem_ball.1 hq1, min_le_right η (δ / 4)]
    rw [dist_eq_norm,
      show ι q' - ι p = ((q'.1 - p.1 : ℝ) : ℂ) + ((q'.2 - p.2 : ℝ) : ℂ) * Complex.I by
      simp [hι]; ring]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real]
    have h2 := Prod.dist_eq (x := q') (y := p)
    simp only [Real.dist_eq] at h2
    have h3 : |q'.1 - p.1| ≤ dist q' p := h2 ▸ le_max_left _ _
    have h4 : |q'.2 - p.2| ≤ dist q' p := h2 ▸ le_max_right _ _
    simp only [Real.norm_eq_abs]
    linarith
  have hp0 := hcl p hp (by rw [dist_self]; positivity)
  have hp1 := hcl p' hp' hpp
  have hcont : ContinuousOn (fun r : (ℝ × ℝ) × (ℝ × ℝ) => (stripForm w r.1, stripForm w r.2))
      (closedStrip ×ˢ closedStrip) :=
    ((StripDisc.continuousOn_stripForm w).comp continuousOn_fst fun r hr => hr.1).prodMk
      ((StripDisc.continuousOn_stripForm w).comp continuousOn_snd fun r hr => hr.2)
  have := ((hcont (p, p') ⟨hp, hp'⟩).mono (Set.prod_mono inter_subset_left inter_subset_left :
    D ×ˢ D ⊆ _)).mem_closure_image (by rw [closure_prod_eq]; exact ⟨hp0, hp1⟩)
  refine (isClosed_setOf_isMatched he ε).closure_subset_iff.2 ?_ this
  rintro _ ⟨r, hr, rfl⟩
  exact key r.1 r.2 hr.1.2 hr.2.2

/-- **Nearby tuples are matched.**  For curves with multiplicities at most `M` there is, for every
`ε`, a radius within which the tuples of the tautological maps are matched up to `ε`. -/
theorem exists_matched_radius
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
      fun p : H.Surface => TangentSpace 𝓘(ℝ, ℂ) p}
    (hg : IsInvariantI g) {V : Set H.Surface}
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (he : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, G) 1 e) (hinj : Function.Injective e) (M : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ (x y : H.Generator) (ρs : List (Finset (Fin (4 * k) × Fin (4 * k))))
      (w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)),
      IsCurveMap H J x y ρs M w → ∀ p ∈ closedStrip, ∀ p' ∈ closedStrip, dist p p' < δ →
        IsMatched e ε (stripForm w p) (stripForm w p') := by
  obtain ⟨δ, hδ, hequi⟩ := exists_equicontinuity_radius hg hJ he hinj M hε
  refine ⟨δ / 4, by positivity, fun x y ρs w hw p hp p' hp' hpp => ?_⟩
  obtain ⟨X, _, _, Pm, Pp, E, u, v, n, h, hn, hM, hT⟩ := hw
  exact isMatched_of_image_small h hT he.continuous hδ hp
    (hequi x y ρs X inferInstance inferInstance Pm Pp E u v n h hn hM _) hp' hpp

/-- **The convergent subsequence.**  A sequence of tautological maps of curves with bounded
multiplicities has a subsequence converging to a continuous map of the closed strip, near every
point uniformly. -/
theorem exists_subseq_tendsto {V : Set H.Surface}
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) (M : ℕ)
    {w : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hw : ∀ n, ∃ x y ρs, IsCurveMap H J x y ρs M (w n)) :
    ∃ (φ : ℕ → ℕ) (W : ℝ × ℝ → SymmetricProductSpace H.Surface H.genus), StrictMono φ ∧
      ContinuousOn W closedStrip ∧ ∀ p ∈ closedStrip,
        Tendsto (fun a : ℕ × (ℝ × ℝ) => stripForm (w (φ a.1)) a.2)
          (atTop ×ˢ 𝓝[closedStrip] p) (𝓝 (W p)) := by
  obtain ⟨g, hg⟩ := Diag.exists_hermitianMetric (S := H.Surface)
  obtain ⟨N, e, he, hemb, -⟩ :=
    exists_embedding_euclidean_of_compact (I := 𝓘(ℝ, ℂ)) (M := H.Surface)
  have he1 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) 1 e := he.of_le (by simp)
  let : MetricSpace H.Surface := (hemb.isEmbedding).comapMetricSpace e
  have : SecondCountableTopology H.Surface := hemb.isEmbedding.secondCountableTopology
  have : CompactSpace (SymmetricProductSpace H.Surface H.genus) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  have : SecondCountableTopology (SymmetricProductSpace H.Surface H.genus) :=
    SymmetricProductSpace.isOpenQuotientMap_mk.isQuotientMap.secondCountableTopology
      SymmetricProductSpace.isOpenMap_mk
  let : MetricSpace (SymmetricProductSpace H.Surface H.genus) :=
    TopologicalSpace.metrizableSpaceMetric _
  have huc : UniformContinuous (SymmetricProductSpace.mk : (Fin H.genus → H.Surface) →
      SymmetricProductSpace H.Surface H.genus) :=
    CompactSpace.uniformContinuous_of_continuous SymmetricProductSpace.mk.continuous
  have hequi : Equicontinuous fun n (p : closedStrip) => stripForm (w n) p := by
    refine fun p₀ => Metric.equicontinuousAt_iff.2 fun ε hε => ?_
    obtain ⟨η, hη, hηε⟩ := Metric.uniformContinuous_iff.1 huc ε hε
    obtain ⟨δ, hδ, hδm⟩ := exists_matched_radius hg hJ he1 hemb.injective M (half_pos hη)
    refine ⟨δ, hδ, fun p hp n => ?_⟩
    obtain ⟨x, y, ρs, hwn⟩ := hw n
    obtain ⟨P, P', h1, h2, h3⟩ := hδm x y ρs (w n) hwn p₀ p₀.2 p p.2 (by rwa [dist_comm] at hp)
    show dist (stripForm (w n) p₀) (stripForm (w n) p) < ε
    rw [← h1, ← h2]
    refine hηε ((dist_pi_lt_iff hη).2 fun i => ?_)
    exact lt_of_le_of_lt (h3 i) (half_lt_self hη)
  obtain ⟨φ, W₀, hφ, hW₀, hlim⟩ := FloerAnalysis.exists_subseq_tendstoLocallyUniformly hequi
  refine ⟨φ, fun p => if h : p ∈ closedStrip then W₀ ⟨p, h⟩ else stripForm (w 0) p, hφ, ?_,
    fun p hp => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact hW₀.congr fun a => by simp [Set.domRestrict]
  · simp only [dif_pos hp]
    rw [← map_nhds_subtype_val ⟨p, hp⟩, ← Filter.map_id (f := (atTop : Filter ℕ)),
      Filter.prod_map_map_eq, tendsto_map'_iff]
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨U, hU, hev⟩ := Metric.tendstoLocallyUniformly_iff.1 hlim (ε / 2) (half_pos hε) ⟨p, hp⟩
    have hU' : ∀ᶠ q in 𝓝 (⟨p, hp⟩ : closedStrip), dist (W₀ q) (W₀ ⟨p, hp⟩) < ε / 2 :=
      Metric.tendsto_nhds.1 hW₀.continuousAt _ (half_pos hε)
    filter_upwards [prod_mem_prod hev (inter_mem hU hU')] with a ha
    simp only [Function.comp_apply, id_eq]
    have h1 := ha.1 a.2 ha.2.1
    have h2 : dist (W₀ a.2) (W₀ ⟨p, hp⟩) < ε / 2 := ha.2.2
    rw [dist_comm] at h1
    linarith [dist_triangle (stripForm (w (φ a.1)) a.2) (W₀ a.2) (W₀ ⟨p, hp⟩)]

end BorderedFloer.Strips

end
