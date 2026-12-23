/-
Tests of the stretched stabilisations of embedded diagrams.
-/
import Canon.FloerAnalysis.Naturality.Stabilisation
import Canon.FloerAnalysis.Naturality.DiagramImage.Sanity
import Canon.Lemmas.FloerTheory.StabilisationExample.BranchPoints
import Canon.Lemmas.FloerTheory.Naturality.StabilisationPlacement
import Canon.Lemmas.FloerTheory.Naturality.System.TurnedEnd
import Canon.Lemmas.FloerTheory.StabilisationExample.ComplexPath
import Canon.Lemmas.FloerTheory.StabilisationExample.CrossingCount
import Canon.Lemmas.FloerTheory.StabilisationExample.PathTie
import Canon.Lemmas.FloerTheory.StabilisationExample.PathUnique
import Canon.Lemmas.FloerTheory.StabilisationExample.Witnesses.CrossingExample
import Canon.Lemmas.FloerTheory.StabilisationExample.Witnesses.LensCrossing
import Canon.Lemmas.FloerTheory.StabilisationExample.Witnesses.Value
import Canon.Lemmas.FloerTheory.TriangleStepTests.StepCircles
import Canon.Lemmas.FloerAnalysis.Naturality.Plumbing
import Canon.Lemmas.FloerAnalysis.Naturality.StabilisedSphere
import Canon.Lemmas.HeegaardFloer.FirstPower
import Canon.Lemmas.HeegaardFloer.PointModel
import Canon.Lemmas.HeegaardFloer.SmoothCircle
import Canon.Lemmas.HeegaardFloer.VanishingDifferential
import Canon.Lemmas.Surface.TypeCompact
import Canon.Lemmas.Surface.TypeGenus
import Mathlib.Geometry.Manifold.Complex

/-!
# Tests of stretched stabilisations

The stabilisation of the diagram of genus zero of the three-sphere: the data, the neck, and the
joined path on the torus; consequences of the definitions and things that fail them.

* The summand is a compact Riemann surface of genus one, its circles are regular, run outside the
  neck and cross for one pair of parameters only; the connected sums are compact; the interpolating
  structures change continuously, and in the inner half of the neck the path on the connected sum
  is its complex structure.
* The stabilisation map of the sphere, computed: both diagrams have a generator of each
  structure, and the class of `[x, j]` goes to that of `[x × {c}, j]` and to no other level, so no
  stabilisation map is zero there.
* In any genus a stretched stabilisation has the old circles, at their places in the manifold,
  and a new one in the ball; its generators are in bijection with those of the diagram, each
  being the old tuple, at its place, with one common point added, and a stabilisation map sends
  each generator to that one alone.
* The path of a stretched stabilisation is the one of the datum, carried by the placing, and unique:
  `J × j_E` away from the discs, so not the complex structure where `J` is another; the zero path is
  the path of none.
* General position with discs: on the diagram of `S² × S¹` with two crossings a point in the bigon
  is in general position and a disc of index one crosses it, positively; in general position the
  discs of index one meet the point at as many interior points as their multiplicity there; a
  branch point and a repeated point are no transverse crossings.
-/

noncomputable section

namespace FloerAnalysis.StabilisationTests

open scoped Manifold ContDiff Real
open Set Metric HeegaardFloer Canon.Models.RiemannSphereOnePoint

open StabilisationExample

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface
attribute [local instance 50] FirstPower.chartedSpace FirstPower.isManifold

/-! ### The neck of the example -/

/-- The torus without a disc, with the sphere without a disc, is a plumbing: the example of
the neck. -/
theorem isPlumbing_example {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    IsPlumbing chartInfty torusCoordinate ε (oldMap hε) (newMap ε hε1.le) :=
  isGlued_oldMap_newMap hε hε1

/-- Plumbings exist, for every pair of surfaces with discs. -/
theorem exists_isPlumbing {S T : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [TopologicalSpace T] [ChartedSpace ℂ T] [RiemannSurface T] {z : OpenPartialHomeomorph S ℂ}
    {w : OpenPartialHomeomorph T ℂ} (hzm : z ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    (hwm : w ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω T) (hz : closedBall (0 : ℂ) 1 ⊆ z.target)
    (hw : closedBall (0 : ℂ) 1 ⊆ w.target) {ε : ℝ} (hε₀ : 0 < ε) (hε : ε < 1) :
    ∃ (A : Type) (_ : TopologicalSpace A) (_ : ChartedSpace ℂ A) (_ : RiemannSurface A)
      (_ : Nonempty A) (e₁ : OpenPartialHomeomorph S A) (e₂ : OpenPartialHomeomorph T A),
      IsPlumbing z w ε e₁ e₂ :=
  exists_neckSum hzm hwm hz hw hε₀ hε

/-- **The connected sum of compact surfaces is compact**: the two summands without the open discs
of radius `√ε` cover it. -/
theorem isCompact_univ_of_isPlumbing {S T A : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [CompactSpace S] [TopologicalSpace T] [ChartedSpace ℂ T] [CompactSpace T] [TopologicalSpace A]
    [ChartedSpace ℂ A] {z : OpenPartialHomeomorph S ℂ} {w : OpenPartialHomeomorph T ℂ}
    (hz : closedBall (0 : ℂ) 1 ⊆ z.target) (hw : closedBall (0 : ℂ) 1 ⊆ w.target) {ε : ℝ}
    (hε₀ : 0 < ε) (hε : ε < 1) {e₁ : OpenPartialHomeomorph S A} {e₂ : OpenPartialHomeomorph T A}
    (h : IsPlumbing z w ε e₁ e₂) : IsCompact (univ : Set A) := by
  obtain ⟨h₁, h₂, -, -, hcov, hglue⟩ := h
  have hs : ε < √ε := by
    rw [Real.lt_sqrt hε₀.le]
    nlinarith
  have hs1 : √ε < 1 := (Real.sqrt_lt' one_pos).2 (by simpa using hε)
  have hsub : ∀ {R : Type} [TopologicalSpace R] {c : OpenPartialHomeomorph R ℂ}
      {e : OpenPartialHomeomorph R A}, e.source = (c.symm '' closedBall 0 ε)ᶜ →
      (c.symm '' ball 0 √ε)ᶜ ⊆ e.source := fun {R} _ {c e} he =>
    he ▸ compl_subset_compl.2 (image_mono (closedBall_subset_ball hs))
  have hcomp : ∀ {R : Type} [TopologicalSpace R] [CompactSpace R] {c : OpenPartialHomeomorph R ℂ}
      {e : OpenPartialHomeomorph R A}, closedBall (0 : ℂ) 1 ⊆ c.target →
      e.source = (c.symm '' closedBall 0 ε)ᶜ → IsCompact (e '' (c.symm '' ball 0 √ε)ᶜ) :=
    fun {R} _ _ {c e} hc he => (c.symm.isOpen_image_of_subset_source isOpen_ball
      ((ball_subset_closedBall.trans (closedBall_subset_closedBall hs1.le)).trans hc)
      ).isClosed_compl.isCompact.image_of_continuousOn (e.continuousOn.mono (hsub he))
  have hacross : ∀ {R R' : Type} [TopologicalSpace R] [TopologicalSpace R']
      {c : OpenPartialHomeomorph R ℂ} {c' : OpenPartialHomeomorph R' ℂ}
      {e : OpenPartialHomeomorph R A},
      closedBall (0 : ℂ) 1 ⊆ c.target → closedBall (0 : ℂ) 1 ⊆ c'.target →
      e.source = (c.symm '' closedBall 0 ε)ᶜ → ∀ x ∈ e.source, x ∈ c.symm '' ball 0 √ε →
      x ∈ c.source ∧ ‖c x‖ < 1 ∧ ∃ y ∈ (c'.symm '' ball 0 √ε)ᶜ, y ∈ c'.source ∧ ‖c' y‖ < 1 ∧
        c x * c' y = ε := by
    rintro R R' _ _ c c' e hc hc' he _ hx ⟨a, ha, rfl⟩
    have ha1 := mem_ball_zero_iff.1 ha
    have hat := hc (mem_closedBall_zero_iff.2 (ha1.trans hs1).le)
    have haε : ε < ‖a‖ := not_le.1 fun hle => by
      rw [he] at hx
      exact hx ⟨a, mem_closedBall_zero_iff.2 hle, rfl⟩
    have ha0 : 0 < ‖a‖ := hε₀.trans haε
    have hn : ‖(ε : ℂ) / a‖ = ε / ‖a‖ := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hε₀.le]
    have hb1 : ‖(ε : ℂ) / a‖ < 1 := hn ▸ (div_lt_one ha0).2 haε
    have hbs : √ε < ‖(ε : ℂ) / a‖ := by
      rw [hn, lt_div_iff₀ ha0]
      calc √ε * ‖a‖ < √ε * √ε := mul_lt_mul_of_pos_left ha1 (Real.sqrt_pos.2 hε₀)
        _ = ε := Real.mul_self_sqrt hε₀.le
    have hbt := hc' (mem_closedBall_zero_iff.2 hb1.le)
    refine ⟨c.map_target hat, by rw [c.right_inv hat]; exact ha1.trans hs1, c'.symm (ε / a), ?_,
      c'.map_target hbt, by rwa [c'.right_inv hbt], ?_⟩
    · rintro ⟨b, hb, hbe⟩
      have hb' := mem_ball_zero_iff.1 hb
      rw [c'.symm.injOn (hc' (mem_closedBall_zero_iff.2 (hb'.trans hs1).le)) hbt hbe] at hb'
      exact hb'.not_gt hbs
    · rw [c.right_inv hat, c'.right_inv hbt, mul_div_cancel₀ _ (norm_pos_iff.1 ha0)]
  refine ((hcomp hz h₁).union (hcomp hw h₂)).of_isClosed_subset isClosed_univ fun q _ => ?_
  rcases hcov.ge (mem_univ q) with hq | hq
  · by_cases hx : e₁.symm q ∈ z.symm '' ball 0 √ε
    · obtain ⟨hxs, hx1, y, hy, hys, -, hp⟩ := hacross hz hw h₁ _ (e₁.map_target hq) hx
      exact Or.inr ⟨y, hy, ((hglue _ (e₁.map_target hq) y (hsub h₂ hy)).2
        ⟨hxs, hys, hx1, hp⟩).symm.trans (e₁.right_inv hq)⟩
    · exact Or.inl ⟨_, hx, e₁.right_inv hq⟩
  · by_cases hy : e₂.symm q ∈ w.symm '' ball 0 √ε
    · obtain ⟨hys, -, x, hx, hxs, hx1, hp⟩ := hacross hw hz h₂ _ (e₂.map_target hq) hy
      exact Or.inl ⟨x, hx, ((hglue x (hsub h₁ hx) _ (e₂.map_target hq)).2
        ⟨hxs, hys, hx1, (mul_comm _ _).trans hp⟩).trans (e₂.right_inv hq)⟩
    · exact Or.inr ⟨_, hy, e₂.right_inv hq⟩

/-- On a connected sum the complex structure is the path built from the complex structure, when
the tuples of the old surface have distinct points, as tuples of at most one point do. -/
theorem isJoinedPath_complexStructure {S T A : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] [TopologicalSpace T] [ChartedSpace ℂ T] [RiemannSurface T]
    [TopologicalSpace A] [ChartedSpace ℂ A] [RiemannSurface A] [Nonempty A] {d d' : ℕ}
    (hd : ∀ p : Fin d → S, Function.Injective p) {z : OpenPartialHomeomorph S ℂ}
    {w : OpenPartialHomeomorph T ℂ} {ε : ℝ} (hε₀ : 0 < ε) (hε : ε < 1)
    {e₁ : OpenPartialHomeomorph S A} {e₂ : OpenPartialHomeomorph T A}
    (h : IsPlumbing z w ε e₁ e₂) :
    IsJoinedPath z w ε (fun _ _ => complexStructure (SymmetricProductSpace S d)) e₁ e₂
      (fun _ => complexStructure (SymmetricProductSpace A d')) :=
  ⟨ComplexStructurePath.isAlmostComplexPath_smul_I, fun _ _ =>
    ⟨fun p _ σ hp hy _ _ u hv => mfderiv_mk_joined_I h.2.2.1 h.2.2.2.1 σ (hd p)
      (fun k => mem_source_of_notMem_disc h.1 hε₀ hε (hp k))
      (mem_source_of_notMem_disc h.2.1 hε₀ hε hy) u hv, fun _ _ _ => rfl⟩⟩

/-- The two new circles cross positively: the velocities are `1` and `i`. -/
theorem velocity_pos (s t : Circle) :
    0 < ((starRingEnd ℂ) (velocity newLower s) * velocity newUpper t).im := by
  rw [newLower, newUpper, TorusCircles.velocity_meridianCurve, TorusCircles.velocity_longitudeCurve]
  simp

/-- A neck parameter is positive and less than one. -/
theorem neck_lt_one (ε : Ioo (0 : ℝ) (1 / 4)) : (ε : ℝ) < 1 := by linarith [ε.2.2]

/-- A datum of a stretched stabilisation of the diagram of genus zero: the sum is formed at
infinity with the torus of two angles at `(1, 1)`. -/
abbrev datum : StabilisationDatum base basePath where
  chart := chartInfty
  chart_mem := IsManifold.subset_maximalAtlas (Or.inr rfl)
  closedBall_subset := fun z _ => chartInfty_target.ge (mem_univ z)
  disjoint_disc := disjoint_disc_base
  mem_nearDiagonal _ := fun ⟨k, _⟩ => absurd k.isLt (Nat.not_lt_zero _)
  Torus := AngleTorus
  topology := inferInstanceAs (TopologicalSpace AngleTorus)
  chartedSpace := inferInstanceAs (ChartedSpace ℂ AngleTorus)
  riemannSurface := inferInstanceAs (RiemannSurface AngleTorus)
  isOfType := Surface.isOfType_torus
  lowerCircle := newLower
  upperCircle := newUpper
  isSmoothEmbedding_lowerCircle := TorusCircles.isSmoothEmbedding_meridianCurve _ _
  isSmoothEmbedding_upperCircle := TorusCircles.isSmoothEmbedding_longitudeCurve _ _
  crossing := AngleTorus.mk (Circle.exp π) (Circle.exp π)
  inter_eq := range_newLower_inter_range_newUpper
  positive s t _ := velocity_pos s t
  torusChart := torusCoordinate
  torusChart_mem := IsManifold.chart_mem_maximalAtlas (AngleTorus.mk 1 1)
  closedBall_subset_torusChart := closedBall_subset_target
  disjoint_torusDisc := disjoint_disc_circles
  interp := fun _ => basePath
  contMDiffOn_interp := contMDiffOn_baseInterp
  isNearlySymmetric_interp _ := isNearlySymmetric_baseInterp
  interp_of_one_le _ _ _ _ := rfl
  interp_of_le_half _ _ _ _ := rfl
  ConnectedSum _ := AngleTorus
  sumTopology _ := inferInstanceAs (TopologicalSpace AngleTorus)
  sumChartedSpace _ := inferInstanceAs (ChartedSpace ℂ AngleTorus)
  sumRiemannSurface _ := inferInstanceAs (RiemannSurface AngleTorus)
  nonemptyConnectedSum _ := ⟨AngleTorus.mk 1 1⟩
  oldPart ε := oldMap ε.2.1
  newPart ε := newMap ε.1 (neck_lt_one ε).le
  isPlumbing ε := isPlumbing_example ε.2.1 (neck_lt_one ε)
  path _ := fun _ => complexStructure (SymmetricProductSpace AngleTorus (base.genus + 1))
  isJoinedPath ε := isJoinedPath_complexStructure
    (fun _ i => absurd i.isLt (Nat.not_lt_zero _)) ε.2.1 (neck_lt_one ε)
    (isPlumbing_example ε.2.1 (neck_lt_one ε))

/-- Stabilisation data exist for the diagram of genus zero of the three-sphere. -/
theorem nonempty_datum : Nonempty (StabilisationDatum base basePath) := ⟨datum⟩

/-- The sum of the example is formed in the region of the basepoint, as in the source. -/
theorem centre_mem_region_basepoint : datum.chart.symm 0 ∈ connectedComponentIn
    ((⋃ i, range (base.lower i)) ∪ ⋃ i, range (base.upper i))ᶜ base.basepoint := by
  have : IsEmpty (Fin (base.genus + 1 - 1)) := inferInstanceAs (IsEmpty (Fin 0))
  have : PreconnectedSpace base.Surface := inferInstanceAs (PreconnectedSpace (OnePoint ℂ))
  rw [iUnion_of_empty, iUnion_of_empty, empty_union, compl_empty, connectedComponentIn_univ,
    PreconnectedSpace.connectedComponent_eq_univ]
  exact mem_univ _

/-- In genus zero every point is in general position: a tuple of no points misses it. -/
theorem isGeneralPosition_datum (s : Manifold.VectorFieldClass (𝓡 3) baseSphere.carrier) :
    datum.IsGeneralPosition s := by
  intro x y φ _ u _ ζ _ h
  obtain ⟨p, -, k, -⟩ := h
  exact absurd k.isLt (Nat.not_lt_zero _)

variable {X : BasedThreeManifold} {D : AnalyticDiagram X.orientation}
  {J : ℝ → ∀ x : SymmetricProductSpace D.Surface (D.genus + 1 - 1),
    TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x →L[ℝ]
      TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x}
  (K : StabilisationDatum D J)

/-- The point of the connected sum is not the basepoint. -/
theorem centre_ne_basepoint : K.chart.symm 0 ≠ D.basepoint := fun h =>
  (disjoint_left.1 K.disjoint_disc ⟨0, mem_closedBall_self zero_le_one, h⟩) (Or.inr rfl)

/-- The intersection number of the new lower circle with the new upper one is `+1`: they meet
only at `c`, where their velocities are a positive frame. -/
theorem positive_at_crossing {s t : Circle} (hs : K.lowerCircle s = K.crossing)
    (ht : K.upperCircle t = K.crossing) :
    0 < ((starRingEnd ℂ) (velocity K.lowerCircle s) * velocity K.upperCircle t).im :=
  K.positive s t (hs.trans ht.symm)

/-- The summand has genus one and no other genus. -/
theorem genus_torus {g : ℕ} (h : Surface.IsOfType K.Torus g 0 0) : g = 1 :=
  h.genus_unique K.isOfType

/-- The summand is a closed Riemann surface: holomorphic functions on it are constant. -/
theorem exists_eq_const {f : K.Torus → ℂ} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) :
    ∃ c, f = fun _ => c := by
  have := K.isOfType.compactSpace
  have := K.isOfType.connectedSpace
  exact hf.exists_eq_const_of_compactSpace

/-- The connected sums of a datum are closed surfaces: they are compact. -/
theorem isCompact_univ_connectedSum (ε : Ioo (0 : ℝ) (1 / 4)) :
    IsCompact (univ : Set (K.ConnectedSum ε)) := by
  have := Surface.IsOfType.compactSpace
    D.isDiagram.complexStructure.isHeegaardSplitting.isOfType_inter
  have : CompactSpace D.Surface := (D.isDiagram.complexStructure.isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr D.isDiagram.complexStructure.range_eq)).symm.compactSpace
  have := K.isOfType.compactSpace
  exact isCompact_univ_of_isPlumbing K.closedBall_subset K.closedBall_subset_torusChart ε.2.1
    (by linarith [ε.2.2]) (K.isPlumbing ε)

/-- The new circles run round their images once, so they cross for one pair of parameters only. -/
theorem existsUnique_crossing : ∃! a : Circle × Circle, K.lowerCircle a.1 = K.upperCircle a.2 := by
  obtain ⟨⟨s, hs⟩, t, ht⟩ := K.inter_eq.ge (mem_singleton K.crossing)
  refine ⟨(s, t), hs.trans ht.symm, fun a ha => ?_⟩
  have h : K.lowerCircle a.1 = K.crossing := K.inter_eq.le ⟨⟨_, rfl⟩, _, ha.symm⟩
  exact Prod.ext (K.isSmoothEmbedding_lowerCircle.isEmbedding.injective (h.trans hs.symm))
    (K.isSmoothEmbedding_upperCircle.isEmbedding.injective ((ha.symm.trans h).trans ht.symm))

/-- The new circles are regular everywhere, not only where they cross. -/
theorem velocity_ne_zero (t : Circle) :
    velocity K.lowerCircle t ≠ 0 ∧ velocity K.upperCircle t ≠ 0 := by
  have key : ∀ {c : Circle → K.Torus}, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c →
      velocity c t ≠ 0 := fun {c} hc =>
    (SmoothEmbedding.contMDiff_and_deriv_ne_zero_of_isSmoothEmbedding_comp (ι := id) (a := c)
      Topology.IsEmbedding.id contMDiff_id (fun x => by
        rw [mfderiv_id]
        exact Function.injective_id) (fun _ => rfl) hc).2 t
  exact ⟨key K.isSmoothEmbedding_lowerCircle, key K.isSmoothEmbedding_upperCircle⟩

/-- The crossing of the new circles is off the disc at which the sum is formed. -/
theorem crossing_notMem_disc : K.crossing ∉ K.torusChart.symm '' closedBall 0 1 := fun h =>
  (disjoint_left.1 K.disjoint_torusDisc h)
    (Or.inl ((K.inter_eq.ge (mem_singleton _)).1))

/-- The new circles run outside the neck: all their points have the radius `1`. -/
theorem neckRadius_circles (t : Circle) :
    neckRadius K.torusChart (K.lowerCircle t) = 1 ∧ neckRadius K.torusChart (K.upperCircle t) = 1 :=
  ⟨if_neg fun h => disjoint_left.1 K.disjoint_torusDisc h (Or.inl ⟨t, rfl⟩),
    if_neg fun h => disjoint_left.1 K.disjoint_torusDisc h (Or.inr ⟨t, rfl⟩)⟩

/-- The radius is `1` at the crossing: there the path on the new surface is `J × i`. -/
theorem interp_radius_crossing {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    K.interp (neckRadius K.torusChart K.crossing) s = J s := by
  have h : neckRadius K.torusChart K.crossing = 1 := if_neg (crossing_notMem_disc K)
  rw [h]
  exact K.interp_of_one_le 1 le_rfl s hs

/-- The interpolating structures change continuously with the radius: they do not jump. -/
theorem continuous_interp {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (x : SymmetricProductSpace D.Surface (D.genus + 1 - 1)) (v : Fin (D.genus + 1 - 1) → ℂ) :
    Continuous fun r : ℝ => (show Fin (D.genus + 1 - 1) → ℂ from K.interp r s x v) := by
  have h := K.contMDiffOn_interp.continuousOn.comp_continuous
    (f := fun r : ℝ => ((r, s), (⟨x, v⟩ : TangentBundle 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)
      (SymmetricProductSpace D.Surface (D.genus + 1 - 1))))) (by fun_prop)
    fun _ => ⟨⟨mem_univ _, hs⟩, mem_univ _⟩
  exact (FiberBundle.totalSpaceMk_isInducing (Fin (D.genus + 1 - 1) → ℂ)
    (TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)) x).continuous_iff.2 h

/-- All the interpolating structures are almost complex, and equal to the complex structure on the
open set of the data of the diagram. -/
theorem interp_interp (r : ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (x : SymmetricProductSpace D.Surface (D.genus + 1 - 1)) (v : Fin (D.genus + 1 - 1) → ℂ) :
    K.interp r s x (K.interp r s x v) = -v ∧
      (x ∈ D.nearDiagonal → K.interp r s x v = Complex.I • v) :=
  ⟨(K.isNearlySymmetric_interp r).1.1 s hs x v,
    fun hx => (K.isNearlySymmetric_interp r).2.1 s hs x hx v⟩

/-- The radius in the disc is the absolute value of the coordinate. -/
theorem radius_symm {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    neckRadius K.torusChart (K.torusChart.symm z) = ‖z‖ := by
  rw [neckRadius, if_pos ⟨z, hz, rfl⟩,
    K.torusChart.right_inv (K.closedBall_subset_torusChart hz)]

/-- The radius lies between `0` and `1`. -/
theorem radius_mem (y : K.Torus) : neckRadius K.torusChart y ∈ Icc (0 : ℝ) 1 := by
  by_cases h : y ∈ K.torusChart.symm '' closedBall 0 1
  · obtain ⟨z, hz, rfl⟩ := h
    rw [radius_symm K hz]
    exact ⟨norm_nonneg _, mem_closedBall_zero_iff.1 hz⟩
  · rw [neckRadius, if_neg h]
    exact ⟨zero_le_one, le_rfl⟩

/-- In the neck of a connected sum the circle of radius `√ε` of the one summand is glued to that
of the other: the points `z` and `w = ε / z` agree. -/
theorem glued_middle {ε : Ioo (0 : ℝ) (1 / 4)} {z : ℂ} (hz : ‖z‖ = Real.sqrt ε) :
    K.oldPart ε (K.chart.symm z) = K.newPart ε (K.torusChart.symm ((ε : ℂ) / z)) := by
  obtain ⟨ε, hε, hε4⟩ := ε
  have hε1 : ε < 1 := by linarith
  have h := K.isPlumbing ⟨ε, hε, hε4⟩
  change ‖z‖ = Real.sqrt ε at hz
  have hs : ε < Real.sqrt ε := Real.lt_sqrt hε.le |>.2 (by nlinarith)
  have hs1 : Real.sqrt ε < 1 := (Real.sqrt_lt' one_pos).2 (by linarith)
  have hw : ‖(ε : ℂ) / z‖ = Real.sqrt ε := by
    rw [norm_div, Complex.norm_real, hz, Real.norm_of_nonneg hε.le, Real.div_sqrt]
  have hz1 : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 (hz ▸ hs1.le)
  have hw1 : (ε : ℂ) / z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 (hw ▸ hs1.le)
  have hzt := K.closedBall_subset hz1
  have hwt := K.closedBall_subset_torusChart hw1
  obtain ⟨he₁, he₂, -, -, -, hglue⟩ := h
  refine (hglue _ ?_ _ ?_).2 ⟨K.chart.map_target hzt, K.torusChart.map_target hwt, ?_, ?_⟩
  · rw [he₁, mem_compl_iff]
    rintro ⟨a, ha, e⟩
    rw [K.chart.symm.injOn (K.closedBall_subset (closedBall_subset_closedBall hε1.le ha)) hzt e]
      at ha
    linarith [mem_closedBall_zero_iff.1 ha]
  · rw [he₂, mem_compl_iff]
    rintro ⟨a, ha, e⟩
    rw [K.torusChart.symm.injOn
      (K.closedBall_subset_torusChart (closedBall_subset_closedBall hε1.le ha)) hwt e] at ha
    linarith [mem_closedBall_zero_iff.1 ha]
  · rw [K.chart.right_inv hzt, hz]
    exact hs1
  · rw [K.chart.right_inv hzt, K.torusChart.right_inv hwt]
    refine mul_div_cancel₀ _ fun h0 => ?_
    rw [h0, norm_zero] at hz
    linarith [Real.sqrt_pos.2 hε]

/-- A stretched stabilisation has one more circle of each kind. -/
theorem genus_eq {ε : ℝ} {D' : AnalyticDiagram X.orientation}
    {J' : ℝ → ∀ x : SymmetricProductSpace D'.Surface (D'.genus + 1 - 1),
      TangentSpace 𝓘(ℝ, Fin (D'.genus + 1 - 1) → ℂ) x →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin (D'.genus + 1 - 1) → ℂ) x}
    (h : IsStretchedStabilisation K ε D' J') : D'.genus + 1 - 1 = D.genus + 1 := by
  have := h.1
  omega

/-- No diagram is a stretched stabilisation of itself. -/
theorem not_isStretchedStabilisation_self (ε : ℝ) : ¬ IsStretchedStabilisation K ε D J :=
  fun h => by
    have := h.1
    omega

/-- The neck parameter is small and positive. -/
theorem not_isStretchedStabilisation_half {D' : AnalyticDiagram X.orientation}
    {J' : ℝ → ∀ x : SymmetricProductSpace D'.Surface (D'.genus + 1 - 1),
      TangentSpace 𝓘(ℝ, Fin (D'.genus + 1 - 1) → ℂ) x →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin (D'.genus + 1 - 1) → ℂ) x} :
    ¬ IsStretchedStabilisation K (1 / 2) D' J' ∧ ¬ IsStretchedStabilisation K 0 D' J' :=
  ⟨fun ⟨_, hε, _⟩ => by linarith [hε.2], fun ⟨_, hε, _⟩ => lt_irrefl _ hε.1⟩

/-- The stabilisation keeps the basepoint of the manifold. -/
theorem inclusion_basepoint {ε : ℝ} {D' : AnalyticDiagram X.orientation}
    {J' : ℝ → ∀ x : SymmetricProductSpace D'.Surface (D'.genus + 1 - 1),
      TangentSpace 𝓘(ℝ, Fin (D'.genus + 1 - 1) → ℂ) x →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin (D'.genus + 1 - 1) → ℂ) x}
    (h : IsStretchedStabilisation K ε D' J') :
    D'.inclusion D'.basepoint = D.inclusion D.basepoint := by
  obtain ⟨-, _, h', -, -, -, -, -, hb, c, -, -, -, hout, -⟩ := h
  rw [hb]
  exact hout _ fun hd => disjoint_left.1 K.disjoint_disc hd (Or.inr rfl)

/-- No stabilisation map goes from a diagram to itself. -/
theorem not_isStabilisationMap_self (ε : ℝ) (f : Flavour)
    (s : Manifold.VectorFieldClass (𝓡 3) X.carrier)
    (m : D.homology J f (D.spinGenerators s) →ₗ[Polynomial (ZMod 2)]
      D.homology J f (D.spinGenerators s)) :
    ¬ IsStabilisationMap K ε f s D J m :=
  fun h => by
    have := h.1
    omega

/-- A stabilisation map goes to a stretched stabilisation. -/
theorem IsStabilisationMap.isStretchedStabilisation {ε : ℝ} {f : Flavour}
    {s : Manifold.VectorFieldClass (𝓡 3) X.carrier} {D' : AnalyticDiagram X.orientation}
    {J' : D'.StructurePath}
    {m : D.homology J f (D.spinGenerators s) →ₗ[Polynomial (ZMod 2)]
      D'.homology J' f (D'.spinGenerators s)}
    (h : IsStabilisationMap K ε f s D' J' m) : IsStretchedStabilisation K ε D' J' := by
  obtain ⟨hg, hε, h', hp, -⟩ := h
  exact ⟨hg, hε, h', hp⟩

/-- A point off the disc of the sum is off the disc of radius `√ε`. -/
theorem notMem_small {R : Type*} [TopologicalSpace R] {c : OpenPartialHomeomorph R ℂ}
    (ε : Ioo (0 : ℝ) (1 / 4)) {x : R} (hx : x ∉ c.symm '' closedBall 0 1) :
    x ∉ c.symm '' closedBall 0 (Real.sqrt ε) :=
  fun h => hx (image_mono (closedBall_subset_closedBall
    (Real.sqrt_le_one.2 (by linarith [ε.2.2]))) h)

/-- A point off the disc of the old surface lies in the source of the map into the sum. -/
theorem mem_oldPart_source (ε : Ioo (0 : ℝ) (1 / 4)) {x : D.Surface}
    (hx : x ∉ K.chart.symm '' closedBall 0 1) : x ∈ (K.oldPart ε).source :=
  mem_source_of_notMem_disc (K.isPlumbing ε).1 ε.2.1 (neck_lt_one ε) (notMem_small ε hx)

/-- A point off the disc of the torus lies in the source of the map into the sum. -/
theorem mem_newPart_source (ε : Ioo (0 : ℝ) (1 / 4)) {y : K.Torus}
    (hy : y ∉ K.torusChart.symm '' closedBall 0 1) : y ∈ (K.newPart ε).source :=
  mem_source_of_notMem_disc (K.isPlumbing ε).2.1 ε.2.1 (neck_lt_one ε) (notMem_small ε hy)

/-- Off the two discs nothing is glued: the old circles and the new ones stay apart. -/
theorem oldPart_ne_newPart (ε : Ioo (0 : ℝ) (1 / 4)) {x : D.Surface} {y : K.Torus}
    (hx : x ∉ K.chart.symm '' closedBall 0 1) (hy : y ∉ K.torusChart.symm '' closedBall 0 1) :
    K.oldPart ε x ≠ K.newPart ε y := fun h => by
  obtain ⟨-, -, -, -, -, hglue⟩ := K.isPlumbing ε
  obtain ⟨hxs, -, hn, -⟩ :=
    (hglue x (mem_oldPart_source K ε hx) y (mem_newPart_source K ε hy)).1 h
  exact hx ⟨_, mem_closedBall_zero_iff.2 hn.le, K.chart.left_inv hxs⟩

/-- Away from the two discs the path on the connected sum is `J × j_E`. -/
theorem path_eq_product (ε : Ioo (0 : ℝ) (1 / 4)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (p : Fin (D.genus + 1 - 1) → D.Surface) (hp : ∀ k, p k ∉ K.chart.symm '' closedBall 0 1)
    {y : K.Torus} (hy : y ∉ K.torusChart.symm '' closedBall 0 1)
    (σ : Fin (D.genus + 1) ≃ Option (Fin (D.genus + 1 - 1)))
    (v v₂ : Fin (D.genus + 1 - 1) → ℂ) (u : ℂ)
    (hv : mfderiv (ModelWithCorners.pi fun _ : Fin (D.genus + 1 - 1) => 𝓘(ℝ, ℂ))
        𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) SymmetricProductSpace.mk p v₂ =
      J t (SymmetricProductSpace.mk p)
        (mfderiv (ModelWithCorners.pi fun _ : Fin (D.genus + 1 - 1) => 𝓘(ℝ, ℂ))
          𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) SymmetricProductSpace.mk p v)) :
    mfderiv ((ModelWithCorners.pi fun _ : Fin (D.genus + 1 - 1) => 𝓘(ℝ, ℂ)).prod 𝓘(ℝ, ℂ))
        𝓘(ℝ, Fin (D.genus + 1) → ℂ)
        (fun a => SymmetricProductSpace.mk (joinTuple (K.oldPart ε) (K.newPart ε) σ a)) (p, y)
        (v₂, Complex.I * u) =
      K.path ε t (SymmetricProductSpace.mk (joinTuple (K.oldPart ε) (K.newPart ε) σ (p, y)))
        (mfderiv ((ModelWithCorners.pi fun _ : Fin (D.genus + 1 - 1) => 𝓘(ℝ, ℂ)).prod 𝓘(ℝ, ℂ))
          𝓘(ℝ, Fin (D.genus + 1) → ℂ)
          (fun a => SymmetricProductSpace.mk (joinTuple (K.oldPart ε) (K.newPart ε) σ a)) (p, y)
          (v, u)) := by
  refine ((K.isJoinedPath ε).2 t ht).1 p y σ (fun k => notMem_small ε (hp k))
    (notMem_small ε hy) v v₂ u ?_
  rw [neckRadius, if_neg hy, K.interp_of_one_le 1 le_rfl t ht]
  exact hv

/-- In the inner half of the neck, where the point in the torus has radius at most `1/2`, the path
on the connected sum is its complex structure, whatever `J` is. -/
theorem path_eq_complexStructure (ε : Ioo (0 : ℝ) (1 / 4)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {p : Fin (D.genus + 1 - 1) → D.Surface} (hinj : Function.Injective p)
    (hp : ∀ k, p k ∉ K.chart.symm '' closedBall 0 (Real.sqrt ε)) {z : ℂ}
    (hz : Real.sqrt ε < ‖z‖) (hz' : ‖z‖ ≤ 1 / 2)
    (σ : Fin (D.genus + 1) ≃ Option (Fin (D.genus + 1 - 1)))
    (v : Fin (D.genus + 1 - 1) → ℂ) (u : ℂ) :
    K.path ε t (SymmetricProductSpace.mk
        (joinTuple (K.oldPart ε) (K.newPart ε) σ (p, K.torusChart.symm z)))
        (mfderiv ((ModelWithCorners.pi fun _ : Fin (D.genus + 1 - 1) => 𝓘(ℝ, ℂ)).prod 𝓘(ℝ, ℂ))
          𝓘(ℝ, Fin (D.genus + 1) → ℂ)
          (fun a => SymmetricProductSpace.mk (joinTuple (K.oldPart ε) (K.newPart ε) σ a))
          (p, K.torusChart.symm z) (v, u)) =
      complexStructure (SymmetricProductSpace (K.ConnectedSum ε) (D.genus + 1))
        (SymmetricProductSpace.mk
          (joinTuple (K.oldPart ε) (K.newPart ε) σ (p, K.torusChart.symm z)))
        (mfderiv ((ModelWithCorners.pi fun _ : Fin (D.genus + 1 - 1) => 𝓘(ℝ, ℂ)).prod 𝓘(ℝ, ℂ))
          𝓘(ℝ, Fin (D.genus + 1) → ℂ)
          (fun a => SymmetricProductSpace.mk (joinTuple (K.oldPart ε) (K.newPart ε) σ a))
          (p, K.torusChart.symm z) (v, u)) := by
  have hε := Real.sqrt_nonneg (ε : ℝ)
  have hzt : z ∈ K.torusChart.target := K.closedBall_subset_torusChart
    (mem_closedBall_zero_iff.2 (hz'.trans (by norm_num)))
  have hy : K.torusChart.symm z ∉ K.torusChart.symm '' closedBall 0 (Real.sqrt ε) := by
    rintro ⟨a, ha, e⟩
    have ha' := mem_closedBall_zero_iff.1 ha
    rw [K.torusChart.symm.injOn (K.closedBall_subset_torusChart
      (mem_closedBall_zero_iff.2 (by linarith))) hzt e] at ha'
    exact ha'.not_gt hz
  have hv : mfderiv (ModelWithCorners.pi fun _ : Fin (D.genus + 1 - 1) => 𝓘(ℝ, ℂ))
        𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) SymmetricProductSpace.mk p (Complex.I • v) =
      complexStructure (SymmetricProductSpace D.Surface (D.genus + 1 - 1))
        (SymmetricProductSpace.mk p)
        (mfderiv (ModelWithCorners.pi fun _ : Fin (D.genus + 1 - 1) => 𝓘(ℝ, ℂ))
          𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) SymmetricProductSpace.mk p v) :=
    (ComplexStructurePath.mfderiv_mk_real p _).trans
      ((map_smul (show (Fin (D.genus + 1 - 1) → ℂ) →L[ℂ] (Fin (D.genus + 1 - 1) → ℂ) from
        mfderiv (ModelWithCorners.pi fun _ : Fin (D.genus + 1 - 1) => 𝓘(ℂ))
          𝓘(ℂ, Fin (D.genus + 1 - 1) → ℂ) SymmetricProductSpace.mk p) Complex.I v).trans
        (congrArg (fun q : Fin (D.genus + 1 - 1) → ℂ => Complex.I • q)
          (ComplexStructurePath.mfderiv_mk_real p v).symm))
  refine (((K.isJoinedPath ε).2 t ht).1 p _ σ hp hy v (Complex.I • v) u ?_).symm.trans
    (mfderiv_mk_joined_I (K.isPlumbing ε).2.2.1 (K.isPlumbing ε).2.2.2.1 σ hinj
      (fun k => mem_source_of_notMem_disc (K.isPlumbing ε).1 ε.2.1 (neck_lt_one ε) (hp k))
      (mem_source_of_notMem_disc (K.isPlumbing ε).2.1 ε.2.1 (neck_lt_one ε) hy) u hv)
  rw [radius_symm K (mem_closedBall_zero_iff.2 (hz'.trans (by norm_num))),
    K.interp_of_le_half _ hz' t ht]
  exact hv

/-- Appending the crossing adds one point. -/
theorem appendsCrossing_card_eq {ε : Ioo (0 : ℝ) (1 / 4)} {S' : Type*} [TopologicalSpace S']
    {n : ℕ} {h : K.ConnectedSum ε → S'} {x : SymmetricProductSpace D.Surface (D.genus + 1 - 1)}
    {x' : SymmetricProductSpace S' n} (hx : K.AppendsCrossing ε h x x') : n = D.genus + 1 := by
  obtain ⟨p, σ, -⟩ := hx
  simpa using Fintype.card_congr σ

/-- Every tuple has a tuple with the crossing appended. -/
theorem exists_appendsCrossing (ε : Ioo (0 : ℝ) (1 / 4)) {S' : Type*} [TopologicalSpace S']
    (h : K.ConnectedSum ε → S') (x : SymmetricProductSpace D.Surface (D.genus + 1 - 1)) :
    ∃ x' : SymmetricProductSpace S' (D.genus + 1), K.AppendsCrossing ε h x x' := by
  obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
  exact ⟨_, p, Fintype.equivOfCardEq (by simp), rfl, rfl⟩

/-- The tuple with the crossing appended depends on the tuple alone, not on the numberings. -/
theorem appendsCrossing_unique {ε : Ioo (0 : ℝ) (1 / 4)} {S' : Type*} [TopologicalSpace S']
    {n : ℕ} {h : K.ConnectedSum ε → S'} {x : SymmetricProductSpace D.Surface (D.genus + 1 - 1)}
    {x' x'' : SymmetricProductSpace S' n} (h' : K.AppendsCrossing ε h x x')
    (h'' : K.AppendsCrossing ε h x x'') : x' = x'' := by
  obtain ⟨p, σ, rfl, rfl⟩ := h'
  obtain ⟨q, τ, hq, rfl⟩ := h''
  obtain ⟨ρ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff q p).1 hq
  refine ((SymmetricProductSpace.mk_eq_mk_iff _ _).2
    ⟨σ.trans ((Equiv.optionCongr ρ).trans τ.symm), ?_⟩).symm
  funext i
  simp only [Function.comp_apply, joinTuple, Equiv.trans_apply, Equiv.apply_symm_apply]
  cases hi : σ i <;> simp

/-- The places of the new crossing by two placings agree. -/
theorem newPart_crossing_eq {ε : Ioo (0 : ℝ) (1 / 4)} {D' : AnalyticDiagram X.orientation}
    {J' : D'.StructurePath} {h h' : K.ConnectedSum ε ≃ₜ D'.Surface}
    (hh : K.IsPlacedBy ε D' J' h) (hh' : K.IsPlacedBy ε D' J' h') :
    h (K.newPart ε K.crossing) = h' (K.newPart ε K.crossing) := by
  obtain ⟨-, -, -, hl, hu, -, c, -, -, -, hout, -⟩ := hh
  obtain ⟨-, -, -, hl', hu', -, c', -, -, -, hout', -⟩ := hh'
  -- off the disc the two placings agree
  have hold : ∀ x ∉ K.chart.symm '' closedBall 0 1,
      h (K.oldPart ε x) = h' (K.oldPart ε x) := fun x hx =>
    D'.isDiagram.complexStructure.isEmbedding.injective ((hout x hx).trans (hout' x hx).symm)
  -- so they place each new circle at the same circle
  have key : ∀ {n : ℕ} (γ : Fin n → Circle → D.Surface) (δ : Circle → K.Torus),
      (∀ i, Disjoint (K.chart.symm '' closedBall 0 1) (range (γ i))) →
      Disjoint (K.torusChart.symm '' closedBall 0 1) (range δ) →
      insert (h ∘ K.newPart ε '' range δ) (range fun i => h ∘ K.oldPart ε '' range (γ i)) =
        insert (h' ∘ K.newPart ε '' range δ) (range fun i => h' ∘ K.oldPart ε '' range (γ i)) →
      h ∘ K.newPart ε '' range δ = h' ∘ K.newPart ε '' range δ := by
    intro n γ δ hγ hδ heq
    have hS : (fun i => h ∘ K.oldPart ε '' range (γ i)) =
        fun i => h' ∘ K.oldPart ε '' range (γ i) :=
      funext fun i => image_congr fun x hx => hold x fun hd => disjoint_left.1 (hγ i) hd hx
    rw [← hS] at heq
    rcases heq.le (mem_insert _ _) with e | ⟨i, e⟩
    · exact e
    · obtain ⟨x, hx, hxe⟩ := e.ge (mem_image_of_mem _ (mem_range_self 1))
      exact absurd (h.injective hxe) (oldPart_ne_newPart K ε
        (fun hd => disjoint_left.1 (hγ i) hd hx) fun hd => disjoint_left.1 hδ hd (mem_range_self 1))
  have hd1 : ∀ i, Disjoint (K.chart.symm '' closedBall 0 1) (range (D.lower i)) := fun i =>
    disjoint_left.2 fun q hq hi => disjoint_left.1 K.disjoint_disc hq
      (Or.inl (Or.inl (mem_iUnion.2 ⟨i, hi⟩)))
  have hd2 : ∀ i, Disjoint (K.chart.symm '' closedBall 0 1) (range (D.upper i)) := fun i =>
    disjoint_left.2 fun q hq hi => disjoint_left.1 K.disjoint_disc hq
      (Or.inl (Or.inr (mem_iUnion.2 ⟨i, hi⟩)))
  have hA := key _ _ hd1 (K.disjoint_torusDisc.mono_right subset_union_left) (hl.symm.trans hl')
  have hB := key _ _ hd2 (K.disjoint_torusDisc.mono_right subset_union_right) (hu.symm.trans hu')
  obtain ⟨hcl, hcu⟩ := K.inter_eq.ge (mem_singleton K.crossing)
  obtain ⟨a, ha, e₁⟩ := hA.le (mem_image_of_mem _ hcl)
  obtain ⟨b, hb, e₂⟩ := hB.le (mem_image_of_mem _ hcu)
  have hab : a = b := (K.newPart ε).injOn
    (mem_newPart_source K ε fun hd => disjoint_left.1 K.disjoint_torusDisc hd (Or.inl ha))
    (mem_newPart_source K ε fun hd => disjoint_left.1 K.disjoint_torusDisc hd (Or.inr hb))
    (h'.injective (e₁.trans e₂.symm))
  obtain rfl : a = K.crossing := K.inter_eq.le ⟨ha, hab ▸ hb⟩
  exact e₁.symm

/-- The stabilisation map is determined by the datum and the stabilised diagram. -/
theorem isStabilisationMap_unique {ε : ℝ} {f : Flavour}
    {s : Manifold.VectorFieldClass (𝓡 3) X.carrier} {D' : AnalyticDiagram X.orientation}
    {J' : D'.StructurePath}
    {m m' : D.homology J f (D.spinGenerators s) →ₗ[Polynomial (ZMod 2)]
      D'.homology J' f (D'.spinGenerators s)}
    (hm : IsStabilisationMap K ε f s D' J' m) (hm' : IsStabilisationMap K ε f s D' J' m') :
    m = m' := by
  obtain ⟨-, hε, h, hh, hind⟩ := hm
  obtain ⟨-, hε', h', hh', hind'⟩ := hm'
  have hsame : ∀ (x : D.spinGenerators s) (y : D'.spinGenerators s),
      K.AppendsCrossing ⟨ε, hε⟩ h x.1.1 y.1.1 ↔ K.AppendsCrossing ⟨ε, hε⟩ h' x.1.1 y.1.1 := by
    intro x y
    refine exists_congr fun p => exists_congr fun σ => and_congr_right fun hp => ?_
    suffices e : h ∘ joinTuple (K.oldPart ⟨ε, hε⟩) (K.newPart ⟨ε, hε⟩) σ (p, K.crossing) =
        h' ∘ joinTuple (K.oldPart ⟨ε, hε⟩) (K.newPart ⟨ε, hε⟩) σ (p, K.crossing) by rw [e]
    funext i
    show h ((σ i).elim _ _) = h' ((σ i).elim _ _)
    cases σ i with
    | none => exact newPart_crossing_eq K hh hh'
    | some k =>
      obtain ⟨-, -, -, -, -, -, c, -, -, -, hout, -⟩ := hh
      obtain ⟨-, -, -, -, -, -, c', -, -, -, hout', -⟩ := hh'
      obtain ⟨q, hq, hqe⟩ := x.1.2.1
      obtain ⟨ρ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff q p).1 (hqe.trans hp.symm)
      have hoff : q (ρ k) ∉ K.chart.symm '' closedBall 0 1 := fun hd =>
        disjoint_left.1 K.disjoint_disc hd (Or.inl (Or.inl (mem_iUnion.2 ⟨ρ k, hq (ρ k)⟩)))
      exact D'.isDiagram.complexStructure.isEmbedding.injective
        ((hout _ hoff).trans (hout' _ hoff).symm)
  have hc : (pointCoefficient fun (x : D.spinGenerators s) (y : D'.spinGenerators s) =>
      K.AppendsCrossing ⟨ε, hε⟩ h x.1.1 y.1.1) = pointCoefficient
      fun (x : D.spinGenerators s) (y : D'.spinGenerators s) =>
        K.AppendsCrossing ⟨ε, hε⟩ h' x.1.1 y.1.1 :=
    congrArg pointCoefficient (funext fun x => funext fun y => propext (hsame x y))
  rw [hc] at hind
  exact LevelMapSanity.inducesOnHomology_unique hind hind'

/-- The inclusion of the coordinate `z` of the neck in the surface is holomorphic. -/
theorem mdifferentiableOn_chart : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) K.chart K.chart.source :=
  (contMDiffOn_of_mem_maximalAtlas (n := ω) K.chart_mem).mdifferentiableOn (by simp)

/-- The coordinate `w` of the neck is holomorphic on the torus. -/
theorem mdifferentiableOn_torusChart :
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) K.torusChart K.torusChart.source :=
  (contMDiffOn_of_mem_maximalAtlas (n := ω) K.torusChart_mem).mdifferentiableOn (by simp)

/-- The divisor of the centre, on which the necks are attached, lies in the open set of the
triple, where every path is the complex structure. -/
theorem centre_mem_nearDiagonal {p : Fin (D.genus + 1 - 1) → D.Surface}
    {k : Fin (D.genus + 1 - 1)} (hk : p k = K.chart.symm 0) :
    SymmetricProductSpace.mk p ∈ D.nearDiagonal :=
  K.mem_nearDiagonal p ⟨k, 0, mem_closedBall_self zero_le_one, hk.symm⟩

/-- In general position no disc of index one contains the point twice. -/
theorem eq_of_isGeneralPosition {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}
    (h : K.IsGeneralPosition s) {x y : D.spinGenerators s}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1.1 y.1.1}
    (hφ : ∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) φ μ
      ↔ μ = 1)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface (D.genus + 1 - 1))}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1.1 y.1.1 φ)
    {ζ : ℂ} (hζ : ζ ∈ closedBall (0 : ℂ) 1) {p : Fin (D.genus + 1 - 1) → D.Surface}
    (hp : SymmetricProductSpace.mk p = diskExtension u ζ) {k k' : Fin (D.genus + 1 - 1)}
    (hk : p k = K.chart.symm 0) (hk' : p k' = K.chart.symm 0) : k = k' := by
  obtain ⟨_, hcross⟩ := h x y φ hφ u hu ζ hζ ⟨p, hp, k, hk⟩
  exact (hcross.1 p hp).unique hk hk'

/-- In general position no disc of index one rests at a tuple containing the point: the crossing
is transversal. -/
theorem not_isGeneralPosition_of_eventually_eq {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}
    {x y : D.spinGenerators s}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1.1 y.1.1}
    (hφ : ∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) φ μ
      ↔ μ = 1)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface (D.genus + 1 - 1))}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1.1 y.1.1 φ)
    {ζ : ℂ} (hζ : ζ ∈ closedBall (0 : ℂ) 1) {p : Fin (D.genus + 1 - 1) → D.Surface}
    (hp : SymmetricProductSpace.mk p = diskExtension u ζ) {k : Fin (D.genus + 1 - 1)}
    (hk : p k = K.chart.symm 0)
    (hconst : ∀ᶠ ζ' in nhds ζ, diskExtension u ζ' = diskExtension u ζ) :
    ¬ K.IsGeneralPosition s := by
  intro h
  obtain ⟨ε, -, r, L, hr, hcont, hev, hL, -, hdet⟩ := h x y φ hφ u hu ζ hζ ⟨p, hp, k, hk⟩
  have hS : IsClosed (range p \ {K.chart.symm 0}) :=
    ((finite_range p).subset sdiff_subset).isClosed
  have hrw : ∀ᶠ ζ' in nhds ζ, r ζ' = K.chart.symm 0 := by
    have hout := hcont.preimage_mem_nhds (hS.isOpen_compl.mem_nhds fun hm => hm.2 hr)
    filter_upwards [hev, hconst, hout] with ζ' ⟨q, hq, k', hk'⟩ he ho
    obtain ⟨ρ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff p q).1 (hp.trans (he.symm.trans hq.symm))
    by_contra hne
    exact ho ⟨⟨_, hk'⟩, hne⟩
  have hL0 : L = 0 := hL.unique ((hasFDerivAt_const
    (chartAt ℂ (K.chart.symm 0) (K.chart.symm 0)) ζ).congr_of_eventuallyEq
      (hrw.mono fun ζ' e => congrArg _ e))
  rw [hL0] at hdet
  simp [ContinuousLinearMap.det] at hdet

/-! ### The standard diagram of genus one -/

section GenusOne

/-- A connected sum of two tori for each neck parameter. -/
theorem exists_cliffordSum (ε : Ioo (0 : ℝ) (1 / 4)) :
    ∃ (A : Type) (_ : TopologicalSpace A) (_ : ChartedSpace ℂ A) (_ : RiemannSurface A)
      (_ : Nonempty A) (e₁ : OpenPartialHomeomorph AngleTorus A)
      (e₂ : OpenPartialHomeomorph AngleTorus A),
      IsPlumbing (StabilisationExample.discChart (1 / 2)) torusCoordinate ε.1 e₁ e₂ :=
  exists_isPlumbing (discChart_mem _) (IsManifold.chart_mem_maximalAtlas (AngleTorus.mk 1 1))
    (closedBall_subset_discChart_target _) closedBall_subset_target ε.2.1 (neck_lt_one ε)

/-- A datum in genus one: a disc inside the open set of the triple, off the basepoint and the
circles. -/
abbrev cliffordDatum : StabilisationDatum cliffordBase cliffordPath where
  chart := StabilisationExample.discChart (1 / 2)
  chart_mem := discChart_mem _
  closedBall_subset := closedBall_subset_discChart_target _
  disjoint_disc := disjoint_disc_clifford le_rfl (by linarith [Real.two_le_pi])
  mem_nearDiagonal := disc_half_mem_nearDiagonal
  Torus := AngleTorus
  topology := inferInstanceAs (TopologicalSpace AngleTorus)
  chartedSpace := inferInstanceAs (ChartedSpace ℂ AngleTorus)
  riemannSurface := inferInstanceAs (RiemannSurface AngleTorus)
  isOfType := Surface.isOfType_torus
  lowerCircle := newLower
  upperCircle := newUpper
  isSmoothEmbedding_lowerCircle := TorusCircles.isSmoothEmbedding_meridianCurve _ _
  isSmoothEmbedding_upperCircle := TorusCircles.isSmoothEmbedding_longitudeCurve _ _
  crossing := AngleTorus.mk (Circle.exp π) (Circle.exp π)
  inter_eq := range_newLower_inter_range_newUpper
  positive s t _ := velocity_pos s t
  torusChart := torusCoordinate
  torusChart_mem := IsManifold.chart_mem_maximalAtlas (AngleTorus.mk 1 1)
  closedBall_subset_torusChart := closedBall_subset_target
  disjoint_torusDisc := disjoint_disc_circles
  interp := fun _ => cliffordPath
  contMDiffOn_interp := contMDiffOn_cliffordInterp
  isNearlySymmetric_interp _ := isNearlySymmetric_cliffordInterp
  interp_of_one_le _ _ _ _ := rfl
  interp_of_le_half _ _ _ _ := rfl
  ConnectedSum ε := (exists_cliffordSum ε).choose
  sumTopology ε := (exists_cliffordSum ε).choose_spec.choose
  sumChartedSpace ε := (exists_cliffordSum ε).choose_spec.choose_spec.choose
  sumRiemannSurface ε := (exists_cliffordSum ε).choose_spec.choose_spec.choose_spec.choose
  nonemptyConnectedSum ε :=
    (exists_cliffordSum ε).choose_spec.choose_spec.choose_spec.choose_spec.choose
  oldPart ε :=
    (exists_cliffordSum ε).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  newPart ε :=
    (exists_cliffordSum ε).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
      |>.choose
  isPlumbing ε :=
    (exists_cliffordSum ε).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
      |>.choose_spec
  path ε :=
    let _ := (exists_cliffordSum ε).choose_spec.choose
    let _ := (exists_cliffordSum ε).choose_spec.choose_spec.choose
    have := (exists_cliffordSum ε).choose_spec.choose_spec.choose_spec.choose
    have := (exists_cliffordSum ε).choose_spec.choose_spec.choose_spec.choose_spec.choose
    fun _ => complexStructure
      (SymmetricProductSpace (exists_cliffordSum ε).choose (cliffordBase.genus + 1))
  isJoinedPath ε :=
    let _ := (exists_cliffordSum ε).choose_spec.choose
    let _ := (exists_cliffordSum ε).choose_spec.choose_spec.choose
    have := (exists_cliffordSum ε).choose_spec.choose_spec.choose_spec.choose
    have := (exists_cliffordSum ε).choose_spec.choose_spec.choose_spec.choose_spec.choose
    isJoinedPath_complexStructure
      (fun p i j _ => Subsingleton.elim (α := Fin 1) i j) ε.2.1 (neck_lt_one ε)
      ((exists_cliffordSum ε).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
        |>.choose_spec.choose_spec)

/-- Stabilisation data exist in genus one. -/
theorem exists_genus_one_datum : ∃ (D : AnalyticDiagram baseSphere.orientation)
    (J : D.StructurePath), D.genus = 1 ∧ Nonempty (StabilisationDatum D J) :=
  ⟨cliffordBase, cliffordPath, rfl, ⟨cliffordDatum⟩⟩

/-- No class between points of the two tori of the standard circles has index one. -/
theorem not_hasClassMaslovIndex_one {x y : SymmetricProductSpace AngleTorus 1}
    (hx : x ∈ torus (range ∘ TorusSphereMaps.lowerCircle) ∩
      torus (range ∘ TorusSphereMaps.upperCircle))
    (hy : y ∈ torus (range ∘ TorusSphereMaps.lowerCircle) ∩
      torus (range ∘ TorusSphereMaps.upperCircle))
    (φ : WhitneyClass (torus (range ∘ TorusSphereMaps.lowerCircle))
      (torus (range ∘ TorusSphereMaps.upperCircle)) x y) :
    ¬ HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ TorusSphereMaps.lowerCircle)
      (range ∘ TorusSphereMaps.upperCircle) φ 1 := by
  suffices ∀ (a b : Fin 1 → Set AngleTorus) (x y : SymmetricProductSpace AngleTorus 1),
      a = TorusModel.meridian (Circle.exp π) → b = TorusModel.longitude (Circle.exp π) →
      x ∈ torus a ∩ torus b → y ∈ torus a ∩ torus b →
      ∀ φ : WhitneyClass (torus a) (torus b) x y,
        ¬ HasClassMaslovIndex SymmetricProductSpace.mk a b φ 1 from
    this _ _ _ _ TorusSphereMaps.range_lowerCircle TorusSphereMaps.range_upperCircle hx hy φ
  rintro _ _ x y rfl rfl hx hy φ hφ
  exact one_ne_zero ((TorusModel.isMaslovIndex_iff hx hy φ 1).1 hφ)

/-- The standard diagram has no class of index one, so the point is in general position. -/
theorem isGeneralPosition_cliffordDatum (s : Manifold.VectorFieldClass (𝓡 3) baseSphere.carrier) :
    cliffordDatum.IsGeneralPosition s :=
  fun x y φ h => absurd ((h 1).2 rfl) (not_hasClassMaslovIndex_one x.1.2 y.1.2 φ)

/-- Example of `x ↦ x × {c}`: the point of genus zero, with the crossing appended, is the
generator of the standard diagram. -/
theorem appendsCrossing_sphere (ε : Ioo (0 : ℝ) (1 / 4))
    (x : SymmetricProductSpace base.Surface (base.genus + 1 - 1)) :
    datum.AppendsCrossing ε id x
      (SymmetricProductSpace.mk fun _ : Fin 1 => AngleTorus.mk (Circle.exp π) (Circle.exp π)) := by
  obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
  refine ⟨p, (finSuccEquiv 0 : Fin 1 ≃ Option (Fin 0)), rfl, congrArg _ (funext fun i => ?_)⟩
  rw [show i = (0 : Fin 1) from Subsingleton.elim (α := Fin 1) _ _]
  rfl

end GenusOne

/-- Example of a joined path: on the torus, with no old point, the complex structure. -/
theorem isJoinedPath_example {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    IsJoinedPath chartInfty torusCoordinate ε
      (fun _ _ => complexStructure (SymmetricProductSpace (OnePoint ℂ) 0)) (oldMap hε)
      (newMap ε hε1.le) (fun _ => complexStructure (SymmetricProductSpace AngleTorus 1)) :=
  isJoinedPath_complexStructure (fun _ i => absurd i.isLt (Nat.not_lt_zero _)) hε hε1
    (isPlumbing_example hε hε1)

/-- The path with the opposite complex structure is not the joined path. -/
theorem not_isJoinedPath_conjugate {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ¬ IsJoinedPath datum.chart datum.torusChart ε datum.interp (oldMap hε) (newMap ε hε1.le)
      (fun _ x => -complexStructure (SymmetricProductSpace AngleTorus 1) x) := by
  rintro ⟨-, h⟩
  have hy : torusCoordinate.symm 0 ∈ datum.torusChart.symm '' closedBall 0 (Real.sqrt ε) :=
    ⟨0, mem_closedBall_self (Real.sqrt_nonneg ε), rfl⟩
  have hno : ¬ ∃ (p : Fin (base.genus + 1 - 1) → base.Surface) (y : datum.Torus)
      (σ : Fin 1 ≃ Option (Fin (base.genus + 1 - 1))),
      (∀ k, p k ∉ datum.chart.symm '' closedBall 0 (Real.sqrt ε)) ∧
      y ∉ datum.torusChart.symm '' closedBall 0 (Real.sqrt ε) ∧
      SymmetricProductSpace.mk (joinTuple (oldMap hε) (newMap ε hε1.le) σ (p, y)) =
        SymmetricProductSpace.mk fun _ => torusCoordinate.symm 0 := by
    rintro ⟨p, y, σ, -, hy', he⟩
    have := congrFun (FirstPower.mk_injective he) (σ.symm none)
    simp only [joinTuple, Equiv.apply_symm_apply, Option.elim_none] at this
    change y = _ at this
    exact hy' (this.symm ▸ hy)
  have := congrArg Complex.im (congrFun ((h 0 (by simp)).2 _ hno fun _ => 1) 0)
  change (-(Complex.I * 1)).im = (Complex.I * 1).im at this
  norm_num at this

/-! ### A stabilisation of the diagram of genus zero -/

/-- The disc at infinity of the chart is the part `x₀ ≥ 0` of the equator. -/
theorem mem_disc_iff_coord (x : OnePoint ℂ) :
    x ∈ chartInfty.symm '' closedBall 0 1 ↔
      0 ≤ (SphereDiagram.embed x : EuclideanSpace ℝ (Fin 4)) 0 := by
  induction x using OnePoint.rec with
  | infty =>
    refine iff_of_true ⟨0, mem_closedBall_self zero_le_one, by simp [chartInfty_symm_apply]⟩ ?_
    rw [SphereDiagram.embed_infty, SphereDiagram.coe_zPt]
    simp
  | coe ζ =>
    rw [SphereDiagram.coe_embed_coe, SphereDiagram.planeVec_zero]
    have hp : (0 : ℝ) < ‖ζ‖ ^ 2 + 1 := by positivity
    rw [le_div_iff₀ hp, zero_mul, sub_nonneg, one_le_sq_iff₀ (norm_nonneg ζ)]
    constructor
    · rintro ⟨z, hz, hzx⟩
      rw [chartInfty_symm_apply] at hzx
      have h0 : z ≠ 0 := by
        rintro rfl
        simp at hzx
      rw [sphereInv_coe_of_ne h0] at hzx
      obtain rfl := OnePoint.coe_injective hzx
      rw [norm_inv]
      exact (one_le_inv₀ (norm_pos_iff.2 h0)).2 (mem_closedBall_zero_iff.1 hz)
    · intro h
      have h0 : ζ ≠ 0 := by
        rintro rfl
        norm_num at h
      refine ⟨ζ⁻¹, mem_closedBall_zero_iff.2 ?_, ?_⟩
      · rw [norm_inv]
        exact inv_le_one_of_one_le₀ h
      · rw [chartInfty_symm_apply, sphereInv_coe_of_ne (inv_ne_zero h0), inv_inv]

/-- The neck parameter `1/8` of the example. -/
abbrev eighth : Ioo (0 : ℝ) (1 / 4) := ⟨1 / 8, by norm_num⟩

/-- The torus, as the connected sum of the sphere and the torus, placed by the straightened
standard embedding. -/
theorem isPlacedBy_example :
    datum.IsPlacedBy eighth stabilisedBase (fun _ => complexStructure stabilisedBase.SymProduct)
      (Homeomorph.refl AngleTorus) := by
  have hε : (0 : ℝ) < 1 / 8 := by norm_num
  have hε1 : (1 / 8 : ℝ) < 1 := by norm_num
  have hcirc : ∀ {γ : Circle → AngleTorus} {n : ℕ} (a : Fin n → Circle → OnePoint ℂ),
      n = 0 → range (fun _ : Fin 1 => range γ) =
        insert (newMap (1 / 8) hε1.le '' range γ) (range fun i => oldMap hε '' range (a i)) := by
    rintro γ n a rfl
    rw [range_eq_empty (f := fun i => oldMap hε '' range (a i)), insert_empty_eq, range_const,
      show newMap (1 / 8) hε1.le '' range γ = range γ from image_id _]
  refine ⟨mdifferentiable_id, mdifferentiable_id, DiagramImageSanity.intertwinesPaths_id _,
    hcirc base.lower rfl, hcirc base.upper rfl, ?_, ballChart, ballChart_mem,
    ballChart_target.symm ▸ subset_univ _, ?_, ?_, ?_, ?_, ?_⟩
  · show AngleTorus.mk 1 1 = oldMap hε ((0 : ℂ) : OnePoint ℂ)
    rw [oldMap_coe, mul_zero, torusCoordinate_symm]
    simp
  · ext x
    constructor
    · rintro ⟨hx, q, rfl⟩
      exact ⟨q, (mem_disc_iff_coord q).2 ((mem_ball_iff _).1 hx), rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨(mem_ball_iff _).2 ((mem_disc_iff_coord q).1 hq), q, rfl⟩
  · intro q hq
    induction q using OnePoint.rec with
    | infty =>
      exact absurd ⟨0, mem_closedBall_self zero_le_one,
        (chartInfty_symm_apply 0).trans sphereInv_zero⟩ hq
    | coe ζ =>
      have hζ : ‖ζ‖ < 1 := by
        by_contra h
        refine hq ((mem_disc_iff_coord _).2 ?_)
        rw [SphereDiagram.coe_embed_coe, SphereDiagram.planeVec_zero]
        have := one_le_sq_iff₀ (norm_nonneg ζ) |>.2 (not_lt.1 h)
        exact div_nonneg (by linarith) (by positivity)
      exact (congrArg (straightening ∘ torusEmbed) (oldMap_coe hε ζ)).trans
        (straightening_torusEmbed hζ)
  · intro p hp
    refine (mem_ball_iff _).2 (not_lt.1 fun hneg => hp ?_)
    obtain ⟨ζ, hζ, rfl⟩ := StabilisationExample.exists_angles hneg
    refine ⟨(ζ : OnePoint ℂ), fun hd => ?_, oldMap_coe hε ζ⟩
    have h := (mem_disc_iff_coord _).1 hd
    rw [SphereDiagram.coe_embed_coe, SphereDiagram.planeVec_zero,
      le_div_iff₀ (by positivity), zero_mul, sub_nonneg, one_le_sq_iff₀ (norm_nonneg ζ)] at h
    linarith
  · ext x
    have hx : x ∉ ballChart.symm '' closedBall 0 1 → _ := fun h =>
      mem_body_iff (not_le.1 fun hh => h ((mem_ball_iff x).2 hh))
    exact ⟨fun h => ⟨(hx h.2).1.1 h.1, h.2⟩, fun h => ⟨(hx h.2).1.2 h.1, h.2⟩⟩
  · ext x
    have hx : x ∉ ballChart.symm '' closedBall 0 1 → _ := fun h =>
      mem_body_iff (not_le.1 fun hh => h ((mem_ball_iff x).2 hh))
    exact ⟨fun h => ⟨(hx h.2).2.1 h.1, h.2⟩, fun h => ⟨(hx h.2).2.2 h.1, h.2⟩⟩

/-- Example of a stretched stabilisation: the diagram of genus zero of the three-sphere and the
standard diagram of genus one moved to agree with it in the half `x₀ < 0`. -/
theorem isStretchedStabilisation_example :
    IsStretchedStabilisation datum (1 / 8) stabilisedBase
      (fun _ => complexStructure stabilisedBase.SymProduct) :=
  ⟨rfl, eighth.2, Homeomorph.refl AngleTorus, isPlacedBy_example⟩

/-- The stabilised diagram has the basepoint of the diagram of genus zero. -/
theorem stabilisedBase_basepoint :
    stabilisedBase.inclusion stabilisedBase.basepoint = base.inclusion base.basepoint :=
  inclusion_basepoint datum isStretchedStabilisation_example

/-- A map given by a matching of generators keeps the level. -/
theorem levelMap_pointCoefficient_single {G G' : Type*} [Fintype G'] (r : G → G' → Prop)
    {L : Set ℤ} (x : G) (j : L) :
    levelMap (pointCoefficient r) L (Finsupp.single (x, j) 1) =
      ∑ y : G', Finsupp.single (y, j) (pointCoefficient r x y 0) := by
  rw [levelMap, Finsupp.linearCombination_single, one_smul]
  rw [finsum_eq_sum_of_support_subset (s := Finset.univ.map ⟨fun y : G' => (y, j),
    fun a b h => congrArg Prod.fst h⟩), Finset.sum_map]
  · refine Finset.sum_congr rfl fun y _ => ?_
    show Finsupp.single (y, j) (pointCoefficient r x y ((j : ℤ) - j)) = _
    rw [sub_self]
  · intro p hp
    have h : pointCoefficient r x p.1 ((j : ℤ) - p.2) ≠ 0 := fun h => hp (by simp [h])
    simp only [pointCoefficient, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at h
    exact Finset.mem_coe.2 (Finset.mem_map.2
      ⟨p.1, Finset.mem_univ _, Prod.ext rfl (Subtype.ext (sub_eq_zero.1 h.1))⟩)

/-- Without differentials every matching of generators induces a map of the homologies. -/
theorem exists_inducesOnHomology_pointCoefficient {G G' : Type*} [Fintype G'] (r : G → G' → Prop)
    {L : Set ℤ} {c : G → G → ℤ → ZMod 2} {c' : G' → G' → ℤ → ZMod 2}
    (hc : ∀ x y n, c x y n = 0) (hc' : ∀ x y n, c' x y n = 0) :
    ∃ m, InducesOnHomology (cG := c) (cG' := c') (levelMap (pointCoefficient r) L) m := by
  have hδ : levelDifferential c L = 0 := Finsupp.lhom_ext fun p t => by
    simp [levelDifferential, hc]
  have hδ' : levelDifferential c' L = 0 := Finsupp.lhom_ext fun p t => by
    simp [levelDifferential, hc']
  set F := levelMap (pointCoefficient r) L
  have hU : ∀ v, F (lowerLevel (ZMod 2) G L v) = lowerLevel (ZMod 2) G' L (F v) := fun v => by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add u w hu hw => simp [hu, hw]
    | single p t =>
      obtain ⟨x, j⟩ := p
      rw [← Finsupp.smul_single_one, map_smul, map_smul, map_smul, map_smul]
      refine congrArg (t • ·) ?_
      rw [levelMap_pointCoefficient_single, map_sum, lowerLevel,
        Finsupp.linearCombination_single, one_smul]
      by_cases h : (j : ℤ) - 1 ∈ L
      · rw [dif_pos h, levelMap_pointCoefficient_single]
        simp [lowerLevel, h]
      · rw [dif_neg h, map_zero]
        simp [lowerLevel, h]
  let g : Module.AEval' (lowerLevel (ZMod 2) G L) →ₗ[Polynomial (ZMod 2)]
      Module.AEval' (lowerLevel (ZMod 2) G' L) :=
    LinearMap.ofAEval (lowerLevel (ZMod 2) G L)
      ((Module.AEval'.of (lowerLevel (ZMod 2) G' L)).toLinearMap ∘ₗ F) fun v => by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Module.End.smul_def, hU]
        exact (Module.AEval'.X_smul_of _ _).symm
  have hcyc : ∀ w, w ∈ stableCycles (lowerLevel (ZMod 2) G' L) (levelDifferential c' L) :=
    fun w P => by rw [hδ']; rfl
  let m₀ := (Submodule.mkQ ((Submodule.span (Polynomial (ZMod 2))
      (Module.AEval'.of (lowerLevel (ZMod 2) G' L) '' (LinearMap.range (levelDifferential c' L) :
        Set _))).submoduleOf (stableCycles _ (levelDifferential c' L)))).comp
    ((g.domRestrict (stableCycles _ (levelDifferential c L))).codRestrict
      (stableCycles _ (levelDifferential c' L)) fun _ => hcyc _)
  refine ⟨Submodule.liftQ _ m₀ ?_, by rw [hδ, hδ']; simp, LinearMap.ext hU,
    fun v hv => ⟨hcyc _, rfl⟩⟩
  rintro ⟨w, hw⟩ hmem
  have hw0 : w = 0 := by
    simpa [Submodule.submoduleOf, hδ] using hmem
  subst hw0
  exact map_zero m₀

/-- Example of a stabilisation map: for every flavour and `Spin^c` structure, from the diagram of
genus zero to the diagram of genus one. -/
theorem exists_isStabilisationMap_example (f : Flavour)
    (s : Manifold.VectorFieldClass (𝓡 3) baseSphere.carrier) :
    ∃ m, IsStabilisationMap datum (1 / 8) f s stabilisedBase
      (fun _ => complexStructure stabilisedBase.SymProduct) m := by
  have hone : Subsingleton stabilisedBase.Generator := by
    have h : torus (range ∘ TorusSphereMaps.lowerCircle) ∩
        torus (range ∘ TorusSphereMaps.upperCircle) =
        {SymmetricProductSpace.mk fun _ : Fin 1 =>
          AngleTorus.mk (Circle.exp π) (Circle.exp π)} := by
      rw [TorusSphereMaps.range_lowerCircle, TorusSphereMaps.range_upperCircle]
      exact TorusModel.torus_inter_torus
    exact ⟨fun x y => Subtype.ext
      (((Set.ext_iff.1 h _).1 x.2).trans ((Set.ext_iff.1 h _).1 y.2).symm)⟩
  have : Fintype (stabilisedBase.spinGenerators s) := Fintype.ofFinite _
  have hc : ∀ (x y : base.spinGenerators s) (n : ℤ), levelCount SymmetricProductSpace.mk
      (range ∘ base.lower) (range ∘ base.upper) base.basepoint basePath (x.1 : base.SymProduct)
      (y.1 : base.SymProduct) n = 0 := fun x y n => by
    unfold levelCount
    split_ifs
    · rfl
    · have key : ∀ (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
          [Nonempty S] (a b : Fin 0 → Set S) (u v : SymmetricProductSpace S 0)
          (φ : WhitneyClass (torus a) (torus b) u v),
          ¬ HasClassMaslovIndex SymmetricProductSpace.mk a b φ 1 :=
        fun S _ _ _ _ a b u v φ h => by
          have := SphereDiagram.subsingleton_symmetricProduct S
          exact one_ne_zero ((PointModel.hasClassMaslovIndex_iff _ a b φ 1).mp h)
      exact VanishingDifferential.diskCount_eq_zero _ (key base.Surface _ _ _ _) _
  have hc' : ∀ (x y : stabilisedBase.spinGenerators s) (n : ℤ), levelCount SymmetricProductSpace.mk
      (range ∘ stabilisedBase.lower) (range ∘ stabilisedBase.upper) stabilisedBase.basepoint
      (fun _ => complexStructure stabilisedBase.SymProduct) (x.1 : stabilisedBase.SymProduct)
      (y.1 : stabilisedBase.SymProduct) n = 0 := fun x y n => by
    unfold levelCount
    split_ifs
    · rfl
    · exact VanishingDifferential.diskCount_eq_zero _
        (not_hasClassMaslovIndex_one x.1.2 y.1.2) _
  obtain ⟨m, hm⟩ := exists_inducesOnHomology_pointCoefficient
    (fun (x : base.spinGenerators s) (y : stabilisedBase.spinGenerators s) =>
      datum.AppendsCrossing eighth (Homeomorph.refl AngleTorus) x.1.1 y.1.1) (L := f.levels) hc hc'
  exact ⟨m, rfl, eighth.2, Homeomorph.refl AngleTorus, isPlacedBy_example, hm⟩

/-! ### The value of the stabilisation map on the sphere -/

/-- Both diagrams of the sphere have a generator of each `Spin^c` structure, so `x` and `x × {c}`
have the same structure. -/
theorem nonempty_spinGenerators (s : Manifold.VectorFieldClass (𝓡 3) baseSphere.carrier) :
    Nonempty (base.spinGenerators s) ∧ Nonempty (stabilisedBase.spinGenerators s) :=
  FloerTheory.StabilisationValue.nonempty_spinGenerators s

section Value

open FloerTheory.StabilisationValue (singleClass levelCount_base levelCount_stabilisedBase)

variable {L : StabilisationDatum base basePath} {ε : ℝ} {f : Flavour}
  {s : Manifold.VectorFieldClass (𝓡 3) baseSphere.carrier} {J' : stabilisedBase.StructurePath}
  {m : base.homology basePath f (base.spinGenerators s) →ₗ[Polynomial (ZMod 2)]
    stabilisedBase.homology J' f (stabilisedBase.spinGenerators s)}

/-- **The value on the sphere**: the class of `[x, j]` goes to the class of `[x × {c}, j]`. -/
theorem isStabilisationMap_value (hm : IsStabilisationMap L ε f s stabilisedBase J' m)
    (x : base.spinGenerators s) (y : stabilisedBase.spinGenerators s) (j : f.levels) :
    m (singleClass (fun a b => levelCount_base basePath a.1 b.1) x j) =
      singleClass (fun a b => levelCount_stabilisedBase J' a.1 b.1) y j :=
  FloerTheory.StabilisationValue.isStabilisationMap_apply_single hm x y j

/-- The level is kept: the class goes to the class at no other level. -/
theorem isStabilisationMap_value_iff (hm : IsStabilisationMap L ε f s stabilisedBase J' m)
    (x : base.spinGenerators s) (y : stabilisedBase.spinGenerators s) (j j' : f.levels) :
    m (singleClass (fun a b => levelCount_base basePath a.1 b.1) x j) =
      singleClass (fun a b => levelCount_stabilisedBase J' a.1 b.1) y j' ↔ j' = j :=
  FloerTheory.StabilisationValue.isStabilisationMap_apply_eq_iff hm x y j j'

/-- On the sphere no stabilisation map is zero, whatever the flavour and the structure. -/
theorem isStabilisationMap_ne_zero (hm : IsStabilisationMap L ε f s stabilisedBase J' m) :
    m ≠ 0 :=
  FloerTheory.StabilisationValue.isStabilisationMap_ne_zero hm

end Value

/-- So the map of the example is not zero for any flavour. -/
theorem exists_isStabilisationMap_ne_zero (f : Flavour)
    (s : Manifold.VectorFieldClass (𝓡 3) baseSphere.carrier) :
    ∃ m, IsStabilisationMap datum (1 / 8) f s stabilisedBase
      (fun _ => complexStructure stabilisedBase.SymProduct) m ∧ m ≠ 0 :=
  have ⟨m, hm⟩ := exists_isStabilisationMap_example f s
  ⟨m, hm, isStabilisationMap_ne_zero hm⟩

/-- Some pair of diagrams has stabilisation maps for the hat flavour, all different from zero. -/
theorem exists_forall_isStabilisationMap_ne_zero :
    ∃ (L : StabilisationDatum base basePath) (ε : ℝ)
      (s : Manifold.VectorFieldClass (𝓡 3) baseSphere.carrier) (J' : stabilisedBase.StructurePath),
      (∃ m, IsStabilisationMap L ε Flavour.hat s stabilisedBase J' m) ∧
        ∀ m, IsStabilisationMap L ε Flavour.hat s stabilisedBase J' m → m ≠ 0 :=
  ⟨datum, 1 / 8, Manifold.VectorFieldClass.mk _
      Manifold3.isRelativeVectorField_quatFrame_single, _,
    exists_isStabilisationMap_example _ _, fun _ hm => isStabilisationMap_ne_zero hm⟩

/-! ### The path of a stretched stabilisation -/

/-- The placing carries the almost complex path of the datum, so no diagram with the zero path is
a stretched stabilisation. -/
theorem not_isStretchedStabilisation_zero_path (ε : ℝ) (D' : AnalyticDiagram X.orientation) :
    ¬ IsStretchedStabilisation K ε D' (fun _ x =>
      (0 : TangentSpace 𝓘(ℝ, Fin (D'.genus + 1 - 1) → ℂ) x →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin (D'.genus + 1 - 1) → ℂ) x)) := by
  rintro ⟨hg, hε, h, h1, h2, hint, -⟩
  exact FloerTheory.TriangleStepTests.not_intertwinesPaths_zero (Nat.succ_pos _) (by omega) ⟨h1, h2⟩
    (K.isJoinedPath ⟨ε, hε⟩).1 hint

/-- The orientation of the path counts: the sphere's stabilisation with the opposite complex
structure is no stretched stabilisation, for any neck and placing. -/
theorem not_isStretchedStabilisation_opposite (ε : ℝ) :
    ¬ IsStretchedStabilisation datum ε stabilisedBase
      (fun _ x => -complexStructure stabilisedBase.SymProduct x) :=
  FloerTheory.StabilisationExample.not_isStretchedStabilisation_neg datum (fun _ => rfl)
    stabilisedBase

/-- **The path of a stretched stabilisation is unique**: the placing is holomorphic, so the old
surface determines it, and it carries the path of the datum to one path only. -/
theorem path_unique {ε : ℝ} {D' : AnalyticDiagram X.orientation}
    {J₁ J₂ : ℝ → ∀ x : SymmetricProductSpace D'.Surface (D'.genus + 1 - 1),
      TangentSpace 𝓘(ℝ, Fin (D'.genus + 1 - 1) → ℂ) x →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin (D'.genus + 1 - 1) → ℂ) x}
    (h₁ : IsStretchedStabilisation K ε D' J₁) (h₂ : IsStretchedStabilisation K ε D' J₂) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : J₁ t = J₂ t :=
  FloerTheory.StabilisationExample.path_eq_of_isStretchedStabilisation h₁ h₂ ht

/-- The path of a stretched stabilisation is, away from the two discs and carried to its surface
by the placing, `J × j_E`: the differentials of the carried joined map take `(v₂, i u)`, `v₂` the
image of `v` by `J`, to the image of those of `(v, u)` by the new path. -/
theorem exists_carried_path_eq_product {ε : ℝ} {D' : AnalyticDiagram X.orientation}
    {J' : ℝ → ∀ x : SymmetricProductSpace D'.Surface (D'.genus + 1 - 1),
      TangentSpace 𝓘(ℝ, Fin (D'.genus + 1 - 1) → ℂ) x →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin (D'.genus + 1 - 1) → ℂ) x}
    (hst : IsStretchedStabilisation K ε D' J') :
    ∃ (hε : ε ∈ Ioo (0 : ℝ) (1 / 4)) (h : K.ConnectedSum ⟨ε, hε⟩ ≃ₜ D'.Surface)
      (G : SymmetricProductSpace (K.ConnectedSum ⟨ε, hε⟩) (D.genus + 1) →
        SymmetricProductSpace D'.Surface (D'.genus + 1 - 1)),
      (∀ x, Carries h x (G x)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ (p : Fin (D.genus + 1 - 1) → D.Surface) (y : K.Torus)
        (σ : Fin (D.genus + 1) ≃ Option (Fin (D.genus + 1 - 1))),
        (∀ k, p k ∉ K.chart.symm '' closedBall 0 1) →
        y ∉ K.torusChart.symm '' closedBall 0 1 →
        ∀ (v v₂ : Fin (D.genus + 1 - 1) → ℂ) (u : ℂ),
          mfderiv (ModelWithCorners.pi fun _ : Fin (D.genus + 1 - 1) => 𝓘(ℝ, ℂ))
              𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) SymmetricProductSpace.mk p v₂ =
            J t (SymmetricProductSpace.mk p)
              (mfderiv (ModelWithCorners.pi fun _ : Fin (D.genus + 1 - 1) => 𝓘(ℝ, ℂ))
                𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) SymmetricProductSpace.mk p v) →
          let q := fun a => SymmetricProductSpace.mk
            (joinTuple (K.oldPart ⟨ε, hε⟩) (K.newPart ⟨ε, hε⟩) σ a)
          let L : ((Fin (D.genus + 1 - 1) → ℂ) × ℂ) → Fin (D'.genus + 1 - 1) → ℂ := fun a =>
            mfderiv 𝓘(ℝ, Fin (D.genus + 1) → ℂ) 𝓘(ℝ, Fin (D'.genus + 1 - 1) → ℂ) G (q (p, y))
              (mfderiv ((ModelWithCorners.pi fun _ : Fin (D.genus + 1 - 1) => 𝓘(ℝ, ℂ)).prod
                𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (D.genus + 1) → ℂ) q (p, y) a)
          L (v₂, Complex.I * u) = J' t (G (q (p, y))) (L (v, u)) := by
  obtain ⟨-, hε, h, -, -, ⟨G, hG, hJ⟩, -⟩ := hst
  exact ⟨hε, h, G, hG, fun t ht p y σ hp hy v v₂ u hv =>
    (congrArg _ (path_eq_product K ⟨ε, hε⟩ ht p hp hy σ v v₂ u hv)).trans (hJ t ht _ _)⟩

/-- So where `J` is not the complex structure, at a tuple of distinct points off the disc, the
complex structure of the new surface is the path of no stretched stabilisation. -/
theorem not_isStretchedStabilisation_complexStructure (ε : ℝ) (D' : AnalyticDiagram X.orientation)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {p : Fin (D.genus + 1 - 1) → D.Surface}
    (hinj : Function.Injective p) (hp : ∀ k, p k ∉ K.chart.symm '' closedBall 0 1)
    {v : Fin (D.genus + 1 - 1) → ℂ} (hne : J t (SymmetricProductSpace.mk p) v ≠ Complex.I • v) :
    ¬ IsStretchedStabilisation K ε D'
      (fun _ => complexStructure (SymmetricProductSpace D'.Surface (D'.genus + 1 - 1))) := by
  rintro ⟨hg, hε, h, h1, h2, hint, -⟩
  obtain ⟨w, hw⟩ := (SymmetricProductSpace.bijective_mfderiv_mk hinj).2 v
  obtain ⟨w₂, hw₂⟩ := (SymmetricProductSpace.bijective_mfderiv_mk hinj).2
    (J t (SymmetricProductSpace.mk p) v)
  have hy := crossing_notMem_disc K
  let σ : Fin (D.genus + 1) ≃ Option (Fin (D.genus + 1 - 1)) :=
    (finCongr (by omega)).trans (finSuccEquiv _)
  have key := path_eq_product K ⟨ε, hε⟩ ht p hp hy σ w w₂ 0
    ((ComplexStructurePath.mfderiv_mk_real p w₂).trans (hw₂.trans (congrArg _
      (((ComplexStructurePath.mfderiv_mk_real p w).trans hw).symm))))
  obtain ⟨-, -, hd₁, hd₂, -, -⟩ := K.isPlumbing ⟨ε, hε⟩
  have hww := FloerTheory.StabilisationExample.eq_smul_I_of_mfderiv_mk_joined hd₁ hd₂ σ hinj
    (fun k => mem_oldPart_source K _ (hp k)) (mem_newPart_source K _ hy)
    (fun k => oldPart_ne_newPart K _ (hp k) hy) (key.trans
      (FloerTheory.StabilisationExample.eq_smul_I_of_intertwinesPaths (by omega) h1 h2 hint ht _ _))
  refine hne (hw₂.symm.trans ?_)
  rw [hww]
  exact (map_smul (mfderiv (ModelWithCorners.pi fun _ : Fin (D.genus + 1 - 1) => 𝓘(ℂ))
    𝓘(ℂ, Fin (D.genus + 1 - 1) → ℂ) SymmetricProductSpace.mk p) Complex.I w).trans
      (congrArg (fun q : Fin (D.genus + 1 - 1) → ℂ => Complex.I • q) hw)

/-- Near the basepoint the lower body of a stretched stabilisation is that of the diagram. -/
theorem eventually_mem_lowerBody_iff {ε : ℝ} {D' : AnalyticDiagram X.orientation}
    {J' : ℝ → ∀ x : SymmetricProductSpace D'.Surface (D'.genus + 1 - 1),
      TangentSpace 𝓘(ℝ, Fin (D'.genus + 1 - 1) → ℂ) x →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin (D'.genus + 1 - 1) → ℂ) x}
    (hst : IsStretchedStabilisation K ε D' J') :
    ∀ᶠ q in nhds (D.inclusion D.basepoint), q ∈ D'.lowerBody ↔ q ∈ D.lowerBody :=
  have ⟨_, _, _, hp⟩ := hst
  FloerTheory.NaturalitySystem.eventually_mem_lowerBody_iff_of_isPlacedBy K hp

/-- At a tuple with a point in the disc every member of the interpolation is multiplication by
`i`, so the neck only joins complex structures there. -/
theorem interp_eq_smul_I {p : Fin (D.genus + 1 - 1) → D.Surface}
    {k : Fin (D.genus + 1 - 1)} (hk : p k ∈ K.chart.symm '' closedBall 0 1) (r : ℝ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (v : Fin (D.genus + 1 - 1) → ℂ) :
    K.interp r t (SymmetricProductSpace.mk p) v = Complex.I • v :=
  (K.isNearlySymmetric_interp r).2.1 t ht _ (K.mem_nearDiagonal p ⟨k, hk⟩) v

/-- So some diagram is a stretched stabilisation with one path and not with another. -/
theorem exists_isStretchedStabilisation_path_ne :
    ∃ (Y : BasedThreeManifold) (E : AnalyticDiagram Y.orientation) (I : E.StructurePath)
      (L : StabilisationDatum E I) (ε : ℝ) (E' : AnalyticDiagram Y.orientation)
      (I₁ I₂ : E'.StructurePath),
      IsStretchedStabilisation L ε E' I₁ ∧ ¬ IsStretchedStabilisation L ε E' I₂ :=
  ⟨baseSphere, base, basePath, datum, 1 / 8, stabilisedBase, _, _,
    isStretchedStabilisation_example, not_isStretchedStabilisation_zero_path datum _ stabilisedBase⟩

/-- The neck parameter counts: some diagram is a stretched stabilisation with one parameter and not
with another. -/
theorem exists_isStretchedStabilisation_neck_ne :
    ∃ (Y : BasedThreeManifold) (E : AnalyticDiagram Y.orientation) (I : E.StructurePath)
      (L : StabilisationDatum E I) (ε₁ ε₂ : ℝ) (E' : AnalyticDiagram Y.orientation)
      (I' : E'.StructurePath),
      IsStretchedStabilisation L ε₁ E' I' ∧ ¬ IsStretchedStabilisation L ε₂ E' I' :=
  ⟨baseSphere, base, basePath, datum, 1 / 8, 1 / 2, stabilisedBase, _,
    isStretchedStabilisation_example, (not_isStretchedStabilisation_half datum).1⟩

/-! ### General position with discs through the point -/

section Bigon

open FloerTheory.CrossingExample (manifold diagram path exists_datum exists_crossed)

attribute [local instance] SphereCircleModel.fact_finrank SphereCircleModel.chartedSpace
  SphereCircleModel.isManifold

/-- **General position with a crossing disc**: on the diagram of `S² × S¹` with two crossings some
point is in general position for every structure, and a disc of index one between the two
crossings meets it once, transversally and positively. -/
theorem exists_isGeneralPosition_crossed :
    ∃ L : StabilisationDatum diagram path, (∀ s, L.IsGeneralPosition s) ∧
      ∃ (x y : diagram.Generator)
        (φ : WhitneyClass (torus (range ∘ diagram.lower)) (torus (range ∘ diagram.upper)) x.1 y.1),
        (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ diagram.lower)
          (range ∘ diagram.upper) φ μ ↔ μ = 1) ∧
        ∃ u ∈ moduliSpace 𝓘(ℝ, Fin (diagram.genus + 1 - 1) → ℂ) path
            (torus (range ∘ diagram.lower)) (torus (range ∘ diagram.upper)) x.1 y.1 φ,
          HasMultiplicity SymmetricProductSpace.mk (L.chart.symm 0) u 1 ∧
          ∃ ζ : ℂ, ‖ζ‖ < 1 ∧
            IsTransverseCrossing SymmetricProductSpace.mk (L.chart.symm 0) u ζ 1 ∧
            ¬ IsTransverseCrossing SymmetricProductSpace.mk (L.chart.symm 0) u ζ (-1) := by
  obtain ⟨L, hL⟩ := exists_datum
  obtain ⟨x, y, φ, hφ, -, u, hu, hn, ζ, hζ, -, hpos, hneg⟩ := exists_crossed L hL
  exact ⟨L, FloerTheory.CrossingExample.isGeneralPosition L hL, x, y, φ, hφ, u, hu, hn, ζ, hζ,
    hpos, hneg⟩

end Bigon

/-- **A crossed point in general position, between generators of the structure**: on a diagram of
the three-sphere a disc of index one between generators of `s` meets a point in general position
for `s`, and crosses it positively and not negatively. -/
theorem exists_isGeneralPosition_positive :
    ∃ (X : BasedThreeManifold) (D : AnalyticDiagram X.orientation) (J : D.StructurePath)
      (L : StabilisationDatum D J) (s : Manifold.VectorFieldClass (𝓡 3) X.carrier),
      L.IsGeneralPosition s ∧ ∃ (x y : D.spinGenerators s)
        (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1.1 y.1.1),
        (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) φ μ
          ↔ μ = 1) ∧
        ∃ u ∈ moduliSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J (torus (range ∘ D.lower))
            (torus (range ∘ D.upper)) x.1.1 y.1.1 φ,
          ∃ ζ ∈ closedBall (0 : ℂ) 1,
            (∃ p, SymmetricProductSpace.mk p = diskExtension u ζ ∧ ∃ k, p k = L.chart.symm 0) ∧
            ¬ IsTransverseCrossing SymmetricProductSpace.mk (L.chart.symm 0) u ζ (-1) := by
  obtain ⟨s, L, hs, x, y, φ, hφ, -, u, hu, -, ζ, hζ, hmeet, -, hneg⟩ :=
    FloerTheory.LensCrossing.exists_isGeneralPosition_crossed
  exact ⟨FloerTheory.GenusOneExample.basedSphere, _, _, L, s, hs, x, y, φ, hφ, u, hu, ζ,
    mem_closedBall_zero_iff.2 hζ.le, hmeet, hneg⟩

/-- **The points at which a disc of index one meets a point in general position**: finitely many,
inside, all of sign one, as many as the multiplicity of its class at the point. -/
theorem exists_crossings_isGeneralPosition
    {s : Manifold.VectorFieldClass (𝓡 3) X.carrier} (h : K.IsGeneralPosition s)
    {x y : D.spinGenerators s}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1.1 y.1.1}
    (hφ : ∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) φ μ
      ↔ μ = 1)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface (D.genus + 1 - 1))}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1.1 y.1.1 φ) :
    ∃ Z : Finset ℂ, (∀ ζ ∈ Z, ‖ζ‖ < 1 ∧
        IsTransverseCrossing SymmetricProductSpace.mk (K.chart.symm 0) u ζ 1) ∧
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
        (K.chart.symm 0) φ Z.card :=
  have ⟨Z, _, hZ, _, hn⟩ := FloerTheory.CrossingCount.exists_crossings K h hφ hu
  ⟨Z, hZ, hn⟩

/-! ### Old circles, generators and the map in any genus -/

section Transfer

open FloerTheory.NaturalityStabilisation (exists_generatorEquiv notMem_disc)

variable {ε : ℝ} {D' : AnalyticDiagram X.orientation} {J' : D'.StructurePath}

/-- **The circles are carried over**: every circle of the diagram is, in the manifold, a circle of
its stretched stabilisation, lower as lower and upper as upper. -/
theorem exists_circle_inclusion_eq (hst : IsStretchedStabilisation K ε D' J') :
    (∀ i, ∃ j, D'.inclusion '' range (D'.lower j) = D.inclusion '' range (D.lower i)) ∧
      ∀ i, ∃ j, D'.inclusion '' range (D'.upper j) = D.inclusion '' range (D.upper i) := by
  obtain ⟨-, hε, h, -, -, -, hl, hu, -, c, -, -, -, hout, -⟩ := hst
  constructor
  · intro i
    obtain ⟨j, hj⟩ : h ∘ K.oldPart ⟨ε, hε⟩ '' range (D.lower i) ∈ range (range ∘ D'.lower) :=
      hl.ge (mem_insert_of_mem _ (mem_range_self i))
    exact ⟨j, (congrArg (D'.inclusion '' ·) hj).trans ((image_image _ _ _).trans
      (image_congr fun x hx => hout x (notMem_disc (Or.inl (mem_iUnion.2 ⟨i, hx⟩)))))⟩
  · intro i
    obtain ⟨j, hj⟩ : h ∘ K.oldPart ⟨ε, hε⟩ '' range (D.upper i) ∈ range (range ∘ D'.upper) :=
      hu.ge (mem_insert_of_mem _ (mem_range_self i))
    exact ⟨j, (congrArg (D'.inclusion '' ·) hj).trans ((image_image _ _ _).trans
      (image_congr fun x hx => hout x (notMem_disc (Or.inr (mem_iUnion.2 ⟨i, hx⟩)))))⟩

/-- A placing gives a bijection of the generators that adds one common point to the points of
each, as placed in the manifold. -/
theorem exists_generatorEquiv_inclusion {η : Ioo (0 : ℝ) (1 / 4)}
    {h : K.ConnectedSum η ≃ₜ D'.Surface} (hh : K.IsPlacedBy η D' J' h) :
    ∃ (e : D.Generator ≃ D'.Generator) (c : D'.Surface),
      (∀ x y, K.AppendsCrossing η h x.1 y.1 ↔ y = e x) ∧
      ∀ x, ∃ (p : Fin (D.genus + 1 - 1) → D.Surface) (q : Fin (D'.genus + 1 - 1) → D'.Surface)
        (σ : Fin (D'.genus + 1 - 1) ≃ Option (Fin (D.genus + 1 - 1))),
        SymmetricProductSpace.mk p = x.1 ∧ SymmetricProductSpace.mk q = (e x).1 ∧
          ∀ i, D'.inclusion (q i) =
            (σ i).elim (D'.inclusion c) fun k => D.inclusion (p k) := by
  obtain ⟨e, he⟩ := exists_generatorEquiv hh
  refine ⟨e, h (K.newPart η K.crossing), he, fun x => ?_⟩
  obtain ⟨p, σ, hp, hq⟩ := (he x (e x)).2 rfl
  refine ⟨p, h ∘ joinTuple (K.oldPart η) (K.newPart η) σ (p, K.crossing), σ, hp, hq, fun i => ?_⟩
  show D'.inclusion (h ((σ i).elim _ _)) = _
  cases σ i with
  | none => rfl
  | some k =>
    obtain ⟨-, -, -, -, -, -, b, -, -, -, hout, -⟩ := hh
    obtain ⟨a, ha, hax⟩ := x.2.1
    obtain ⟨ρ, hρ⟩ := (SymmetricProductSpace.mk_eq_mk_iff a p).1 (hax.trans hp.symm)
    exact hout _ (notMem_disc (Or.inl (mem_iUnion.2 ⟨ρ k, by rw [hρ]; exact ha (ρ k)⟩)))

/-- **The generators of a stretched stabilisation** are in bijection with those of the diagram:
each is a generator of the diagram, at its place in the manifold, with one common point added. -/
theorem exists_generatorEquiv_of_isStretchedStabilisation
    (hst : IsStretchedStabilisation K ε D' J') :
    ∃ (e : D.Generator ≃ D'.Generator) (c : D'.Surface),
      ∀ x, ∃ (p : Fin (D.genus + 1 - 1) → D.Surface) (q : Fin (D'.genus + 1 - 1) → D'.Surface)
        (σ : Fin (D'.genus + 1 - 1) ≃ Option (Fin (D.genus + 1 - 1))),
        SymmetricProductSpace.mk p = x.1 ∧ SymmetricProductSpace.mk q = (e x).1 ∧
          ∀ i, D'.inclusion (q i) =
            (σ i).elim (D'.inclusion c) fun k => D.inclusion (p k) := by
  obtain ⟨-, hε, h, hh⟩ := hst
  obtain ⟨e, c, -, he⟩ := exists_generatorEquiv_inclusion (η := ⟨ε, hε⟩) K hh
  exact ⟨e, c, he⟩

/-- **The value on every generator, in any genus**: along that bijection `e` a stabilisation map is
induced by a map of chains that sends `[x, i]` to `[e x, i]`, and to nothing else, where `e x`
has the structure of the map. -/
theorem exists_value_of_isStabilisationMap {f : Flavour}
    {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}
    {m : D.homology J f (D.spinGenerators s) →ₗ[Polynomial (ZMod 2)]
      D'.homology J' f (D'.spinGenerators s)}
    (hm : IsStabilisationMap K ε f s D' J' m) :
    ∃ (e : D.Generator ≃ D'.Generator) (c : D'.Surface)
      (F : (D.spinGenerators s × f.levels →₀ ZMod 2) →ₗ[ZMod 2]
        (D'.spinGenerators s × f.levels →₀ ZMod 2)),
      InducesOnHomology F m ∧
      (∀ x, ∃ (p : Fin (D.genus + 1 - 1) → D.Surface) (q : Fin (D'.genus + 1 - 1) → D'.Surface)
        (σ : Fin (D'.genus + 1 - 1) ≃ Option (Fin (D.genus + 1 - 1))),
        SymmetricProductSpace.mk p = x.1 ∧ SymmetricProductSpace.mk q = (e x).1 ∧
          ∀ i, D'.inclusion (q i) =
            (σ i).elim (D'.inclusion c) fun k => D.inclusion (p k)) ∧
      (∀ (x : D.spinGenerators s) (i : f.levels) (hy : e x.1 ∈ D'.spinGenerators s),
        F (Finsupp.single (x, i) 1) = Finsupp.single (⟨e x.1, hy⟩, i) 1) ∧
      ∀ (x : D.spinGenerators s) (i : f.levels), e x.1 ∉ D'.spinGenerators s →
        F (Finsupp.single (x, i) 1) = 0 := by
  obtain ⟨-, hε, h, hh, hind⟩ := hm
  obtain ⟨e, c, happ, hplace⟩ := exists_generatorEquiv_inclusion (η := ⟨ε, hε⟩) K hh
  refine ⟨e, c, _, hind, hplace, fun x i hy => ?_, fun x i hy => ?_⟩
  · rw [Finsupp.linearCombination_single, one_smul,
      finsum_eq_single _ (⟨e x.1, hy⟩, i) fun p hp => ?_]
    · simp [pointCoefficient, (happ x.1 (e x.1)).2 rfl]
    · rw [Finsupp.single_eq_zero, pointCoefficient]
      refine if_neg fun hc => hp ?_
      exact Prod.ext (Subtype.ext ((happ _ _).1 hc.2)) (Subtype.ext (sub_eq_zero.1 hc.1).symm)
  · rw [Finsupp.linearCombination_single, one_smul]
    refine finsum_eq_zero_of_forall_eq_zero fun p => ?_
    rw [Finsupp.single_eq_zero, pointCoefficient]
    refine if_neg fun hc => hy ?_
    exact (happ x.1 p.1.1).1 hc.2 ▸ p.1.2

end Transfer

/-- A tuple containing the point twice is no transverse crossing, in any genus. -/
theorem not_isTransverseCrossing_repeated {ζ : ℂ}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface (D.genus + 1 - 1))}
    {p : Fin (D.genus + 1 - 1) → D.Surface} (hp : SymmetricProductSpace.mk p = diskExtension u ζ)
    {k k' : Fin (D.genus + 1 - 1)} (hne : k ≠ k') (hk : p k = K.chart.symm 0)
    (hk' : p k' = K.chart.symm 0) (ε : ℤ) :
    ¬ IsTransverseCrossing SymmetricProductSpace.mk (K.chart.symm 0) u ζ ε :=
  FloerTheory.BranchPoints.not_isTransverseCrossing_twice hp hne hk hk' ε

/-- A disc of index one that is tangent to the divisor of the point, its local lift having
derivative zero there, puts the point out of general position. -/
theorem not_isGeneralPosition_of_tangent {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}
    {x y : D.spinGenerators s}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1.1 y.1.1}
    (hφ : ∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) φ μ
      ↔ μ = 1)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface (D.genus + 1 - 1))}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1.1 y.1.1 φ)
    {ζ : ℂ} (hζ : ζ ∈ closedBall (0 : ℂ) 1)
    (hmeet : ∃ p, SymmetricProductSpace.mk p = diskExtension u ζ ∧ ∃ k, p k = K.chart.symm 0)
    (htan : ∀ r : ℂ → D.Surface, r ζ = K.chart.symm 0 → ContinuousAt r ζ →
      (∀ᶠ z in nhds ζ, ∃ p, SymmetricProductSpace.mk p = diskExtension u z ∧ ∃ k, p k = r z) →
      HasFDerivAt (fun z => chartAt ℂ (K.chart.symm 0) (r z)) (0 : ℂ →L[ℝ] ℂ) ζ) :
    ¬ K.IsGeneralPosition s := by
  intro h
  obtain ⟨ε, -, r, L, hr, hcont, hev, hL, -, hdet⟩ := h x y φ hφ u hu ζ hζ hmeet
  rw [hL.unique (htan r hr hcont hev)] at hdet
  simp [ContinuousLinearMap.det] at hdet

/-- A branch point is no transverse crossing: the disc `z ↦ z ^ 2` at `0`. -/
theorem not_isTransverseCrossing_branch (ε : ℤ) :
    ¬ IsTransverseCrossing (fun p : Fin 1 → ℂ => p) 0
      (PlaneModel.planeDisk FloerTheory.BranchPoints.squareDisc) 0 ε :=
  FloerTheory.BranchPoints.not_isTransverseCrossing_sq ε

/-! ### The example in genus one, under the names of the tests over the integers -/

/-- The datum of the stabilisation of the sphere. -/
abbrev _root_.FloerAnalysis.GenusOne.datum : StabilisationDatum base basePath :=
  StabilisationTests.datum

/-- The neck parameter of the example. -/
abbrev _root_.FloerAnalysis.GenusOne.eighth : Ioo (0 : ℝ) (1 / 4) := StabilisationTests.eighth

/-- The torus is placed by the straightened standard embedding. -/
theorem _root_.FloerAnalysis.GenusOne.isPlacedBy_example :
    datum.IsPlacedBy eighth stabilisedBase (fun _ => complexStructure stabilisedBase.SymProduct)
      (Homeomorph.refl AngleTorus) :=
  StabilisationTests.isPlacedBy_example

/-- The tuple of no points goes to the crossing. -/
theorem _root_.FloerAnalysis.GenusOne.appendsCrossing_sphere (ε : Ioo (0 : ℝ) (1 / 4))
    (x : SymmetricProductSpace base.Surface (base.genus + 1 - 1)) :
    datum.AppendsCrossing ε id x
      (SymmetricProductSpace.mk fun _ : Fin 1 => AngleTorus.mk (Circle.exp π) (Circle.exp π)) :=
  StabilisationTests.appendsCrossing_sphere ε x

end FloerAnalysis.StabilisationTests

end
