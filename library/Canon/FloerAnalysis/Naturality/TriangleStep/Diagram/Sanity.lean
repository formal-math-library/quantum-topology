/-
Tests for triple-diagrams and their data for holomorphic triangles.
-/
import Canon.FloerAnalysis.Naturality.TriangleStep.Diagram
import Canon.Lemmas.FurtherTheory.CutPieces.Minimal
import Canon.Lemmas.FloerTheory.AbsoluteGrading.DiagramSystems
import Canon.Lemmas.FloerTheory.TriangleStepTests.SmallThirdCircle
import Canon.Lemmas.FloerAnalysis.Diagram.AnalyticTriple
import Canon.Lemmas.FloerAnalysis.HS.MultiDataExists
import Canon.Lemmas.FloerAnalysis.Naturality.TorusNeck
import Canon.Lemmas.FloerAnalysis.Naturality.TripleData
import Canon.Lemmas.FloerAnalysis.SphereCircle.WaveTriple
import Canon.Lemmas.FloerAnalysis.TripleDiagram.Antidiagonal
import Canon.Lemmas.FloerAnalysis.TripleDiagram.CornerBasepoint
import Canon.Lemmas.FloerAnalysis.TripleDiagram.ThirdFamily
import Canon.Lemmas.FloerAnalysis.TripleDiagram.Translate
import Canon.Lemmas.HeegaardFloer.SphereDiagram
import Canon.Lemmas.Surface.TypeGenus
import Mathlib.Tactic

/-!
# Tests for `Canon.FloerAnalysis.Naturality.TriangleStep.Diagram`

* Triple-diagrams are three families of disjoint circles off the basepoint, each of which cuts the
  surface into a sphere with two holes for each circle.  Each family is complete: with any further
  circle off it, it separates the surface.  The number of circles is the genus.
* Links: those in general position are the pointed triples (`IsPointedTriple`), and the
  multi-diagrams with three families and one basepoint are triple-diagrams.
* Examples: three circles of the torus that meet each other once, three that meet each other twice,
  circles isotopic to the upper ones of any diagram, a family taken twice, the sphere without
  circles.
* Non-examples: circles through the basepoint, a small circle that bounds a disc, one circle on the
  sphere.
* Triangle data: a third family has them exactly when it makes a pointed triple with the circles of
  the diagram, and in positive genus they are the data for polygons of a triple diagram.  The
  complex structure is nearly symmetric for all pairs, the open set contains every tuple through the
  basepoint and stays away from the tori, and the basepoint alone need not serve as marked point.
-/

noncomputable section

namespace FloerAnalysis

namespace TriangleStepSanity

open scoped Manifold ContDiff Real
open Set Topology HeegaardFloer

/-! ### Triple-diagrams -/

section Triples

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {a b c : Fin d → Circle → S} {z : S}

/-- On a closed surface of genus `d` a triple-diagram is three families of disjoint smooth circles
off the basepoint, each of which cuts the surface into a sphere with `2 d` holes. -/
theorem isTripleDiagram_iff (hS : Surface.IsOfType S d 0 0) : IsTripleDiagram a b c z ↔
    ∀ g ∈ ({a, b, c} : Set (Fin d → Circle → S)),
      (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (g i)) ∧
      (Pairwise fun i j => Disjoint (range (g i)) (range (g j))) ∧ z ∉ ⋃ i, range (g i) ∧
      Surface.IsOfType ↥(⋃ i, range (g i))ᶜ 0 0 (2 * d) := by
  have key : ∀ g : Fin d → Circle → S, IsAttachingFamily g z ↔
      (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (g i)) ∧
      (Pairwise fun i j => Disjoint (range (g i)) (range (g j))) ∧ z ∉ ⋃ i, range (g i) ∧
      Surface.IsOfType ↥(⋃ i, range (g i))ᶜ 0 0 (2 * d) := fun g => by
    refine ⟨fun ⟨he, hdis, hc, hz⟩ => ⟨he, hdis, hz, ?_⟩, fun ⟨he, hdis, hz, hg⟩ =>
      ⟨he, hdis, (isConnected_iff_connectedSpace.2 hg.connectedSpace).isPreconnected, hz⟩⟩
    obtain ⟨h, hh, hT⟩ := FurtherTheory.CutPieces.exists_isOfType_compl hS
      (c := fun i => range (g i)) (fun i => ⟨g i, (he i).isEmbedding, rfl⟩) hdis ⟨⟨z, hz⟩, hc⟩
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hh hT
    obtain rfl : h = 0 := by omega
    exact hT
  simp only [mem_insert_iff, mem_singleton_iff, forall_eq_or_imp, forall_eq, ← key]
  exact ⟨fun h => ⟨h.first, h.second, h.third⟩, fun ⟨ha, hb, hc⟩ => ⟨hS, ha, hb, hc⟩⟩

/-- The basepoint lies on none of the circles. -/
theorem mem_offTriple (h : IsTripleDiagram a b c z) : z ∈ offTriple a b c := by
  rintro ((hz | hz) | hz)
  exacts [h.first.2.2.2 hz, h.second.2.2.2 hz, h.third.2.2.2 hz]

/-- The number of circles in each family is the genus. -/
theorem genus_eq (h : IsTripleDiagram a b c z) {g : ℕ} (hS : Surface.IsOfType S g 0 0) : g = d :=
  hS.genus_unique h.isOfType

/-- Each family is complete: with any further circle off it, it separates the surface. -/
theorem not_isConnected_compl_insert (h : IsTripleDiagram a b c z) {g : Fin d → Circle → S}
    (hg : g ∈ ({a, b, c} : Set (Fin d → Circle → S))) {γ : Circle → S} (hγ : IsEmbedding γ)
    (hd : Disjoint (range γ) (⋃ i, range (g i))) :
    ¬ IsConnected (range γ ∪ ⋃ i, range (g i))ᶜ := by
  intro hc
  obtain ⟨he, hdis, -, -⟩ := (isTripleDiagram_iff h.isOfType).1 h g hg
  have hd' : ∀ i, Disjoint (range γ) (range (g i)) := disjoint_iUnion_right.1 hd
  obtain ⟨k, hk, -⟩ := FurtherTheory.CutPieces.exists_isOfType_compl h.isOfType
    (c := fun o : Option (Fin d) => o.elim (range γ) fun i => range (g i))
    (Option.rec ⟨γ, hγ, rfl⟩ fun i => ⟨g i, (he i).isEmbedding, rfl⟩)
    (Option.rec (Option.rec (fun h => absurd rfl h) fun j _ => hd' j) fun i =>
      Option.rec (fun _ => (hd' i).symm) fun j h => hdis fun e => h (congrArg _ e))
    (by rwa [iUnion_option])
  rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin] at hk
  omega

/-- The order of the families does not matter, and a family may stand twice. -/
theorem isTripleDiagram_swap (h : IsTripleDiagram a b c z) :
    IsTripleDiagram b a c z ∧ IsTripleDiagram a c b z ∧ IsTripleDiagram a b b z :=
  ⟨⟨h.1, h.3, h.2, h.4⟩, ⟨h.1, h.2, h.4, h.3⟩, h.1, h.2, h.3, h.3⟩

/-- Link: the triple-diagrams in general position are the pointed triples. -/
theorem isPointedTriple_iff : IsPointedTriple a b c z ↔ IsTripleDiagram a b c z ∧
    IsTransversePair a b ∧ IsTransversePair a c ∧ IsTransversePair b c ∧
      Manifold3.circleSet a ∩ Manifold3.circleSet b ∩ Manifold3.circleSet c = ∅ :=
  ⟨fun ⟨hS, ha, hb, hc, h⟩ => ⟨⟨hS, ha, hb, hc⟩, h⟩, fun ⟨h, h'⟩ => ⟨h.1, h.2, h.3, h.4, h'⟩⟩

/-- Link: a multi-diagram with three families and one basepoint is a triple-diagram. -/
theorem isTripleDiagram_of_multiDiagram (M : MultiDiagram 3) (hk : M.k = 1) (m : Fin M.k) :
    IsTripleDiagram (M.curve 0) (M.curve 1) (M.curve 2) (M.w m) := by
  have : Subsingleton (Fin M.k) := by rw [hk]; infer_instance
  have key : ∀ i, IsAttachingFamily (M.curve i) (M.w m) := fun i =>
    ⟨M.curve_isSmoothEmbedding i, M.curve_disjoint i,
      isPreconnected_of_forall (M.w m) fun p hp => ⟨connectedComponentIn _ p,
        connectedComponentIn_subset _ _, by
          obtain ⟨l, hl, -⟩ := M.component i p hp
          rwa [Subsingleton.elim m l], mem_connectedComponentIn hp,
        isPreconnected_connectedComponentIn⟩, M.w_notMem m i⟩
  have hd : M.genus = M.d := by have := M.d_add_one; omega
  exact ⟨hd ▸ M.isOfType, key 0, key 1, key 2⟩

end Triples

/-! ### Triangle data -/

section Data

variable {X : BasedThreeManifold} {D : AnalyticDiagram X.orientation}

/-- Existence: a third family has triangle data exactly when it makes with the circles of the
diagram a triple-diagram in general position. -/
theorem exists_third_eq_iff {γ : Fin (D.genus + 1 - 1) → Circle → D.Surface} :
    (∃ σ : TripleData D, σ.third = γ) ↔ IsPointedTriple D.lower D.upper γ D.basepoint := by
  refine ⟨fun ⟨σ, h⟩ => h ▸ σ.isPointedTriple, fun h => ?_⟩
  have h' := (isPointedTriple_iff.1 h).1
  obtain ⟨-, -, -, -, -, hl, hu, h3⟩ := h
  have h3' : ∀ i j l, range (D.lower i) ∩ range (D.upper j) ∩ range (γ l) = ∅ := fun i j l =>
    subset_empty_iff.1 ((inter_subset_inter (inter_subset_inter (subset_iUnion _ i)
      (subset_iUnion _ j)) (subset_iUnion (fun l => range (γ l)) l)).trans h3.subset)
  rcases Nat.eq_zero_or_pos (D.genus + 1 - 1) with h0 | hd
  · have : IsEmpty (Fin (D.genus + 1 - 1)) := by rw [h0]; infer_instance
    obtain ⟨J, hJ⟩ := D.exists_isNearlySymmetric
    have e : ∀ a b : Fin (D.genus + 1 - 1) → Set D.Surface, a = b := Subsingleton.elim
    have key : ∀ a b, HeegaardFloer.IsNearlySymmetric a b D.marked D.nearDiagonal D.metric J :=
      fun a b => by rwa [e a (range ∘ D.lower), e b (range ∘ D.upper)]
    refine ⟨{
      third := γ
      isTripleDiagram := h'
      transverse_lower := isTransversePair_iff.1 hl
      transverse_upper := isTransversePair_iff.1 hu
      no_triple_point := h3'
      marked := D.marked
      basepoint_mem := D.basepoint_mem_marked
      nearDiagonal := D.nearDiagonal
      metric := D.metric
      exists_isNearlySymmetric := ⟨J, key _ _, key _ _, key _ _⟩
      meetsEveryRegion := fun p _ => ?_
      disjoint_closure := ?_ }, rfl⟩
    · have := D.meetsEveryRegion p
      simp only [iUnion_of_empty] at this ⊢
      exact this (notMem_empty p)
    · rw [e (range ∘ γ) (range ∘ D.upper), union_assoc, union_self]
      exact D.disjoint_closure
  · exact ⟨h'.triangleData (isTransversePair_iff.1 hl) (isTransversePair_iff.1 hu) h3' hd, rfl⟩

variable (hd : 0 < D.genus + 1 - 1) (σ : TripleData D)

/-- Non-example: the third family shares no circle with either family of the diagram. -/
theorem range_third_ne (i j : Fin (D.genus + 1 - 1)) :
    range (σ.third j) ≠ range (D.upper i) ∧ range (σ.third j) ≠ range (D.lower i) := by
  obtain ⟨⟨ha, hb, hc⟩, -, hac, hbc⟩ := σ.isCurveFamily
  have : Nontrivial Circle := ⟨⟨_, _, Circle.exp_pi_ne_one⟩⟩
  have : Infinite Circle := PreconnectedSpace.infinite
  have inf : ∀ {c : Fin (D.genus + 1 - 1) → Circle → D.Surface},
      CurveFamily.IsCurveFamily c → CurveFamily.Crosses c σ.third →
        range (σ.third j) ≠ range (c i) := fun hcur hcr h =>
    (infinite_range_of_injective (hc.injective j)).mono
      (subset_inter (h.trans_subset (subset_iUnion_of_subset i subset_rfl))
        (subset_iUnion (fun k => range (σ.third k)) j))
      (finite_curves_inter hcur hc hcr)
  exact ⟨inf hb hbc, inf ha hac⟩

/-- The complex structure of the symmetric product is nearly symmetric for each two of the three
families. -/
theorem isNearlySymmetric_complexStructure :
    HeegaardFloer.IsNearlySymmetric (range ∘ D.lower) (range ∘ D.upper) σ.marked σ.nearDiagonal
      σ.metric (complexStructure D.SymProduct) ∧
    HeegaardFloer.IsNearlySymmetric (range ∘ D.upper) (range ∘ σ.third) σ.marked σ.nearDiagonal
      σ.metric (complexStructure D.SymProduct) ∧
    HeegaardFloer.IsNearlySymmetric (range ∘ σ.third) (range ∘ D.lower) σ.marked σ.nearDiagonal
      σ.metric (complexStructure D.SymProduct) := by
  obtain ⟨J, h1, h2, h3⟩ := σ.exists_isNearlySymmetric
  have h := ComplexStructurePath.isNearlySymmetricPathFor_smul_I h1.1.2.2.2.1 σ.metric
  exact ⟨⟨h1.1, h⟩, ⟨h2.1, h⟩, h3.1, h⟩

/-- The open set contains every tuple through the basepoint, so that multiplicities at the
basepoint are not negative. -/
theorem mk_mem_nearDiagonal {p : Fin (D.genus + 1 - 1) → D.Surface} {k : Fin (D.genus + 1 - 1)}
    (hk : p k = D.basepoint) : SymmetricProductSpace.mk p ∈ σ.nearDiagonal := by
  obtain ⟨J, ⟨⟨-, -, -, -, hB, -⟩, -⟩, -⟩ := σ.exists_isNearlySymmetric
  exact hB ⟨p, ⟨k, hk.symm ▸ σ.basepoint_mem⟩, rfl⟩

/-- Every point of the three tori has a neighbourhood that misses the open set, in which the
structures may be perturbed. -/
theorem exists_isOpen_disjoint_nearDiagonal {x : D.SymProduct}
    (hx : x ∈ torus (range ∘ D.lower) ∪ torus (range ∘ D.upper) ∪ torus (range ∘ σ.third)) :
    ∃ W : Set D.SymProduct, IsOpen W ∧ x ∈ W ∧ Disjoint W σ.nearDiagonal :=
  ⟨(closure σ.nearDiagonal)ᶜ, isClosed_closure.isOpen_compl,
    disjoint_right.1 σ.disjoint_closure hx, disjoint_compl_left_iff_subset.2 subset_closure⟩

include hd in
/-- The three tori have no common point, so that no constant triangle has its edges on them. -/
theorem torus_inter_eq_empty :
    torus (range ∘ D.lower) ∩ torus (range ∘ D.upper) ∩ torus (range ∘ σ.third) = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro _ ⟨⟨⟨p, hp, rfl⟩, q, hq, hqp⟩, r, hr, hrp⟩
  have hmem : p ⟨0, hd⟩ ∈ SymmetricProductSpace.points (SymmetricProductSpace.mk p) :=
    SymmetricProductSpace.mem_points_mk.2 ⟨_, rfl⟩
  obtain ⟨j, hj⟩ := SymmetricProductSpace.mem_points_mk.1 (hqp ▸ hmem)
  obtain ⟨l, hl⟩ := SymmetricProductSpace.mem_points_mk.1 (hrp ▸ hmem)
  exact (σ.no_triple_point ⟨0, hd⟩ j l).subset ⟨⟨hp _, hj ▸ hq j⟩, hl ▸ hr l⟩

/-- The triple diagram of triangle data of positive genus. -/
abbrev tripleDiagram : MultiDiagram 3 :=
  AnalyticBridge.tripleOf hd σ.third_isSmoothEmbedding σ.third_disjoint σ.transverse_lower
    σ.transverse_upper σ.no_triple_point σ.isTripleDiagram.third.2.2.2 σ.third_component

/-- Link: triangle data of positive genus are a triple diagram with data for polygons. -/
theorem exists_multiAnalyticData :
    ∃ Δ : MultiAnalyticData (tripleDiagram hd σ),
      Δ.marked = σ.marked ∧ Δ.nearDiagonal = σ.nearDiagonal ∧ Δ.metric = σ.metric := by
  obtain ⟨J, h01, h12, h20⟩ := σ.exists_isNearlySymmetric
  have hcl := disjoint_union_right.1 σ.disjoint_closure
  have hcl' := disjoint_union_right.1 hcl.1
  have hdisj : ∀ i : Fin 3, Disjoint σ.marked (⋃ k, range (![D.lower, D.upper, σ.third] i k)) := by
    have h1 := h01.1.2.1
    have h2 := h20.1.2.1
    refine Fin.forall_fin_succ.2 ⟨h1.mono_right (iUnion_mono fun k => subset_union_left),
      Fin.forall_fin_succ.2 ⟨h1.mono_right (iUnion_mono fun k => subset_union_right),
        Fin.forall_fin_one.2 (h2.mono_right (iUnion_mono fun k => subset_union_left))⟩⟩
  refine ⟨⟨σ.marked, σ.nearDiagonal, σ.metric, ⟨J, fun i j => ?_⟩, ?_, fun _ => σ.basepoint_mem,
    Fin.forall_fin_succ.2 ⟨hcl'.1, Fin.forall_fin_succ.2 ⟨hcl'.2, Fin.forall_fin_one.2 hcl.2⟩⟩⟩,
    rfl, rfl, rfl⟩
  · obtain ⟨⟨hfin, -, hopen, hdiag, hdiv, -, hg⟩, hJ⟩ := h01
    refine ⟨⟨hfin, (hdisj i).union_right (hdisj j) |>.mono_right ?_, hopen, hdiag, hdiv, ?_, hg⟩,
      hJ⟩
    · exact iUnion_subset fun k => union_subset
        (subset_union_of_subset_left (subset_iUnion (fun k => range (_ : Circle → D.Surface)) k) _)
        (subset_union_of_subset_right (subset_iUnion (fun k => range (_ : Circle → D.Surface)) k) _)
    · have hc : ∀ i : Fin 3, Disjoint σ.nearDiagonal
          (torus (range ∘ (![D.lower, D.upper, σ.third] i))) :=
        Fin.forall_fin_succ.2 ⟨hcl'.1.mono_left subset_closure,
          Fin.forall_fin_succ.2 ⟨hcl'.2.mono_left subset_closure,
            Fin.forall_fin_one.2 (hcl.2.mono_left subset_closure)⟩⟩
      exact disjoint_union_right.2 ⟨hc i, hc j⟩
  · simp only [tripleDiagram, AnalyticBridge.tripleOf]
    rw [AnalyticBridge.iUnion_three]
    exact σ.meetsEveryRegion

/-- Conversely all data for polygons of this triple diagram are triangle data of the third
family. -/
theorem exists_tripleData (Δ : MultiAnalyticData (tripleDiagram hd σ)) :
    ∃ σ' : TripleData D, σ'.third = σ.third ∧ σ'.marked = Δ.marked ∧
      σ'.nearDiagonal = Δ.nearDiagonal ∧ σ'.metric = Δ.metric := by
  refine ⟨{ σ with
    marked := Δ.marked
    basepoint_mem := Δ.w_mem 0
    nearDiagonal := Δ.nearDiagonal
    metric := Δ.metric
    exists_isNearlySymmetric := Δ.exists_isNearlySymmetric.imp fun J h => ⟨h 0 1, h 1 2, h 2 0⟩
    meetsEveryRegion := ?_
    disjoint_closure := disjoint_union_right.2 ⟨disjoint_union_right.2
      ⟨Δ.disjoint_closure 0, Δ.disjoint_closure 1⟩, Δ.disjoint_closure 2⟩ }, rfl, rfl, rfl, rfl⟩
  have h := Δ.meetsEveryRegion
  simp only [tripleDiagram, AnalyticBridge.tripleOf] at h
  rwa [AnalyticBridge.iUnion_three D.lower D.upper σ.third] at h

/-- The metric is free: any Hermitian metric of the surface serves. -/
theorem exists_metric_eq {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
      fun p : D.Surface => TangentSpace 𝓘(ℝ, ℂ) p}
    (hg : ∀ p (v w : ℂ), g.inner p (Complex.I * v) (Complex.I * w) = g.inner p v w) :
    ∃ σ' : TripleData D, σ'.third = σ.third ∧ σ'.metric = g := by
  obtain ⟨⟨h1, -⟩, ⟨h2, -⟩, h3, -⟩ := isNearlySymmetric_complexStructure σ
  have h := ComplexStructurePath.isNearlySymmetricPathFor_smul_I h1.2.2.2.1 g
  exact ⟨{ σ with
    metric := g
    exists_isNearlySymmetric := ⟨complexStructure D.SymProduct,
      ⟨⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1, hg⟩, h⟩,
      ⟨⟨h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2.1, h2.2.2.2.2.2.1, hg⟩, h⟩,
      ⟨h3.1, h3.2.1, h3.2.2.1, h3.2.2.2.1, h3.2.2.2.2.1, h3.2.2.2.2.2.1, hg⟩, h⟩ }, rfl, rfl⟩

end Data

/-! ### Examples -/

section Examples

open ScaledTriangle (curveA curveB curveC)
open StabilisationExample (baseSphere cliffordBase base)

/-- Example in genus one: the meridian, the longitude and the circle on which the angles add up to
`π` cross each other once; they are a triple-diagram for every basepoint off them. -/
theorem isTripleDiagram_curves {z : AngleTorus} (hz : z ∈ offTriple curveA curveB curveC) :
    IsTripleDiagram curveA curveB curveC z :=
  (isPointedTriple_iff.1 (CornerBasepoint.isPointedTriple hz)).1

/-- Example in genus one: three circles of the torus, each two of which are a diagram of `S² × S¹`
with two crossings. -/
theorem isTripleDiagram_waves {z : AngleTorus} (hz : z ∈ SphereCircleWaves.waveRegions) :
    IsTripleDiagram (SphereCircleWaves.curve 0) (SphereCircleWaves.curve Complex.I)
      (SphereCircleWaves.curve SphereCircleWaves.vertex) z :=
  (isPointedTriple_iff.1 (SphereCircleWaves.isPointedTriple hz)).1

/-- Example 8.1 of the source, for every diagram: circles isotopic to the upper ones are a third
family, here in general position and so with triangle data. -/
theorem exists_isotopic_third {X : BasedThreeManifold} (D : AnalyticDiagram X.orientation) :
    ∃ σ : TripleData D, IsSmoothCircleIsotopy {D.basepoint} D.upper σ.third := by
  obtain ⟨b, hiso, he, hdis, hl, hu, h3, hcomp⟩ := exists_upper_translate D
  obtain ⟨-, -, hlu⟩ := DiagramClasses.isCurveFamily_and_crosses D.isDiagram (a := D.lower)
    (b := D.upper) fun _ _ => ⟨rfl, rfl⟩
  obtain ⟨σ, rfl⟩ := exists_third_eq_iff.2 (isPointedTriple_iff.2
    ⟨isTripleDiagram_of_third he hdis hcomp, isTransversePair_iff.2 hlu, isTransversePair_iff.2 hl,
      isTransversePair_iff.2 hu, by
        simp only [Manifold3.circleSet, iUnion_inter, inter_iUnion, iUnion_eq_empty]
        exact fun l j i => h3 i j l⟩)
  exact ⟨σ, hiso⟩

/-- Example: the antidiagonal of the torus has triangle data with the standard diagram of the
three-sphere. -/
theorem exists_third_antidiagonal : ∃ σ : TripleData (X := baseSphere) cliffordBase,
    σ.third = Antidiagonal.circle :=
  ⟨(isTripleDiagram_of_third (D := cliffordBase)
    (fun _ => TorusTriple.isSmoothEmbedding_curve 2)
    (fun i j h => absurd (Subsingleton.elim (α := Fin 1) i j) h)
    fun _ => Antidiagonal.mem_component).triangleData
      (fun i j s t _ => Antidiagonal.transverse_lower i j s t)
      (fun i j s t _ => Antidiagonal.transverse_upper i j s t) Antidiagonal.no_triple_point
      Nat.one_pos, rfl⟩

/-- Example in genus zero: no circles on the sphere, with no open set. -/
theorem exists_triangleData_genus_zero : ∃ σ : TripleData (X := baseSphere) base,
    σ.nearDiagonal = ∅ ∧ σ.metric = base.metric := by
  have := (FloerTheory.AbsoluteGrading.isOfType_surface base).connectedSpace
  have key : ∀ (c : Fin 0 → Set base.Surface) (p q : base.Surface),
      q ∈ connectedComponentIn (⋃ i, c i)ᶜ p := fun c p q => by
    rw [iUnion_of_empty, compl_empty, connectedComponentIn_univ]
    exact PreconnectedSpace.connectedComponent_eq_univ p ▸ mem_univ _
  exact ⟨{
    third := fun k => k.elim0
    isTripleDiagram := isTripleDiagram_of_third (fun i => i.elim0) (fun i => i.elim0) fun p _ =>
      key _ p _
    transverse_lower := fun i => i.elim0
    transverse_upper := fun i => i.elim0
    no_triple_point := fun i => i.elim0
    marked := base.marked
    basepoint_mem := base.basepoint_mem_marked
    nearDiagonal := ∅
    metric := base.metric
    exists_isNearlySymmetric := ⟨_, SphereDiagram.isNearlySymmetric_id _ _,
      SphereDiagram.isNearlySymmetric_id _ _, SphereDiagram.isNearlySymmetric_id _ _⟩
    meetsEveryRegion := fun p _ => ⟨_, base.basepoint_mem_marked, key _ p _⟩
    disjoint_closure := by rw [closure_empty]; exact empty_disjoint _ }, rfl, rfl⟩

/-- Non-example: the basepoint alone is no set of marked points for the meridian, the longitude and
the antidiagonal, as it misses the triangles that the three circles cut off. -/
theorem marked_ne_singleton_antidiagonal (σ : TripleData (X := baseSphere) cliffordBase)
    (h : σ.third = Antidiagonal.circle) : σ.marked ≠ {AngleTorus.mk 1 1} := by
  intro hm
  obtain ⟨p, hp, hz⟩ := Antidiagonal.exists_region
  have hmeet := σ.meetsEveryRegion
  rw [h] at hmeet
  obtain ⟨q, hq, hqc⟩ := hmeet p hp
  rw [hm] at hq
  exact hz (mem_singleton_iff.1 hq ▸ hqc)

/-- Non-example: a small circle of the torus, bounding a disc, belongs to no triple-diagram. -/
theorem not_isTripleDiagram_dotCircle (a b : Fin 1 → Circle → AngleTorus) (z : AngleTorus) (h : ℝ) :
    ¬ IsTripleDiagram a b (fun _ => FloerTheory.TorusSmallCircles.dotCircle h) z := fun hT =>
  FloerTheory.TriangleStepTests.not_isPreconnected_compl_iUnion_dotCircle (ι := Fin 1) h
    hT.third.2.2.1

end Examples

end TriangleStepSanity

end FloerAnalysis

end
