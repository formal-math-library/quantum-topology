/-
Domains and Euler characteristics of curves near a curve.
-/
import Canon.Lemmas.BorderedFloer.CountModule.CurveClasses
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.Adjunction
import Canon.Lemmas.BorderedFloer.Strips.Assembly.OrbitSpace
import Canon.Lemmas.BorderedFloer.Strips.Source.Approximation
import Canon.Lemmas.FloerAnalysis.CLS.WindingStable

/-!
# Constancy of domains and Euler characteristics

The multiplicity of the domain of a simple curve at a point off the curves is a winding of its
tautological map, and windings are stable.  So the domain is locally constant in the tautological
map, for all structures at once.  For embedded curves the adjunction then fixes the Euler
characteristic of the source by the domain, the generators and the chords.

## Main results

* `BorderedFloer.Strips.IsSimpleCurve.eventually_isDomain`: domains are locally constant.
* `BorderedFloer.Strips.eulerCharacteristic_eq_of_twiceIota`, `eulerCharacteristic_eq_of_isDomain`:
  the class fixes the Euler characteristic of an embedded curve.
* `BorderedFloer.Strips.IsApproximation.eventually_isDomain`: late curves have the domain of the
  limit.
* `BorderedFloer.Strips.IsEmbeddedApproximation.eventually_eulerCharacteristic_eq`: their sources
  have the Euler characteristic of its source.
* `BorderedFloer.Strips.eventually_mem_tautMaps`: so the classes are open among all of them.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer FloerAnalysis AlgebraicTopology

noncomputable section

namespace BorderedFloer.Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {J : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ} {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  {N : Set H.Surface} {V : H.Surface → ℂ} {n : H.Surface → ℤ}

/-- **Domains are locally constant.**  The simple curves whose tautological maps are near that of
a simple curve, for any structures split over `N`, have its domain. -/
theorem IsSimpleCurve.eventually_isDomain (h : IsSimpleCurve H J x y ρs Pm Pp E u v)
    (hw : IsTautological H Pm Pp u v w)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver N)
    (hn : H.IsDomain u n) :
    ∀ᶠ w' in 𝓝 w, ∀ (Y : Type) [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 2) Y]
      (J' : H.StructureFamily) (x' y' : H.Generator)
      (ρs' : List (Finset (Fin (4 * k) × Fin (4 * k)))) (Pm' Pp' E' : Set Y) (u' : Y → H.Surface)
      (v' : Y → ℂ), IsSimpleCurve H J' x' y' ρs' Pm' Pp' E' u' v' →
      (J' : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver N →
      IsTautological H Pm' Pp' u' v' w' → H.IsDomain u' n := by
  obtain ⟨P, hP, hPoff, hPmeet⟩ := DomainFiniteness.exists_finite_meetsEveryRegion H
  have hoff : ∀ a ∈ P, a ∉ H.alphaSet ∪ H.betaSet := fun a ha hh => disjoint_left.1 hPoff ha hh
  filter_upwards [hP.eventually_all.2 fun a ha =>
    (Adjunction.hasWindingAt_domain h hw hJ hn (hoff a ha)).eventually_nhds fun z hz =>
      Adjunction.notMem_points_sphere h hw (hoff a ha) hz] with w' hwind Y _ _ J' x' y' ρs' Pm' Pp'
    E' u' v' hc hJ' hw'
  have := hc.source.1
  have := hc.source.2
  obtain ⟨n', hn', -⟩ := CurveLocalDegree.exists_isDomain hJ' hc
  obtain ⟨hconst', B, hB, hnB⟩ := id hn'
  refine ⟨hn.1, B, hB, fun a ha => ?_⟩
  have haC : a ∉ H.alphaSet ∪ H.betaSet := fun hh => ha (.inl hh)
  obtain ⟨b, hb, hab⟩ := hPmeet a haC
  rw [← hnB a ha, ← hconst' a haC b hab, ← hn.1 a haC b hab]
  exact (hwind b hb).unique (Adjunction.hasWindingAt_domain hc hw' hJ' hn' (hoff b hb))

/-- **The class and the chords' `ι` fix the Euler characteristic.**  The sources of two embedded
curves with the same domain, generators and `ι` of the chords have the same Euler
characteristic. -/
theorem eulerCharacteristic_eq_of_twiceIota {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace 2) Y] {J' : H.StructureFamily} {Pm' Pp' E' : Set Y}
    {u' : Y → H.Surface} {v' : Y → ℂ} {ρs' : List (Finset (Fin (4 * k) × Fin (4 * k)))}
    (hι : twiceIotaSequence ρs' = twiceIotaSequence ρs) (hN : N ∈ 𝓝 H.puncture)
    (hV : IsAngularField H V)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver N)
    (hJ' : (J' : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver N)
    (hc : H.IsEmbeddedCurve J x y ρs Pm Pp E u v)
    (hc' : H.IsEmbeddedCurve J' x y ρs' Pm' Pp' E' u' v') (hn : H.IsDomain u n)
    (hn' : H.IsDomain u' n) :
    eulerCharacteristic Y = eulerCharacteristic X := by
  have hjump := DomainCorners.hasCornerJumps (isSimpleCurve_of_isCurve hc) hJ.1
    (fun s hs => (hJ.2 s hs).1) hn
  choose! m hm using fun p (hp : p ∈ H.alphaSet ∩ H.betaSet) =>
    IndexAdditivity.exists_hasQuadrantSum hjump hp
  have hm' : ∀ a ∈ x.1 ∪ y.1, H.HasQuadrantSum n a (m a) := fun a ha => hm a
    (ha.elim (fun ha => ⟨(x.2.1 ha).1.1, (x.2.1 ha).2⟩) fun ha => ⟨(y.2.1 ha).1.1, (y.2.1 ha).2⟩)
  have h1 := Adjunction.adjunction_of_isCurve hc hN hJ hV hn hm'
  have h2 := Adjunction.adjunction_of_isCurve hc' hN hJ' hV hn' hm'
  rw [hι] at h2
  linarith

/-- **The class fixes the Euler characteristic.**  The sources of two embedded curves with the
same domain, generators and chords have the same Euler characteristic. -/
theorem eulerCharacteristic_eq_of_isDomain {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace 2) Y] {J' : H.StructureFamily} {Pm' Pp' E' : Set Y}
    {u' : Y → H.Surface} {v' : Y → ℂ} (hN : N ∈ 𝓝 H.puncture) (hV : IsAngularField H V)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver N)
    (hJ' : (J' : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver N)
    (hc : H.IsEmbeddedCurve J x y ρs Pm Pp E u v)
    (hc' : H.IsEmbeddedCurve J' x y ρs Pm' Pp' E' u' v') (hn : H.IsDomain u n)
    (hn' : H.IsDomain u' n) :
    eulerCharacteristic Y = eulerCharacteristic X :=
  eulerCharacteristic_eq_of_twiceIota rfl hN hV hJ hJ' hc hc' hn hn'

variable {Jn : ℕ → H.StructureFamily} {Xn : ℕ → Type} [∀ j, TopologicalSpace (Xn j)]
  [∀ j, ChartedSpace (EuclideanHalfSpace 2) (Xn j)] {Pmn Ppn En : ∀ j, Set (Xn j)}
  {un : ∀ j, Xn j → H.Surface} {vn : ∀ j, Xn j → ℂ}

/-- **Late curves have the domain of the limit.** -/
theorem IsApproximation.eventually_isDomain
    (hA : IsApproximation H J Jn x y ρs Pm Pp E u v w Pmn Ppn En un vn)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver N)
    (hJn : ∀ j, (Jn j : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver N)
    (hn : H.IsDomain u n) : ∀ᶠ j in atTop, H.IsDomain (un j) n := by
  obtain ⟨wn, hwn, hlim⟩ := hA.converges
  exact (hlim.eventually (hA.curve.eventually_isDomain hA.tautological hJ hn)).mono fun j hj =>
    hj (Xn j) (Jn j) x y ρs (Pmn j) (Ppn j) (En j) (un j) (vn j) (hA.curves j) (hJn j) (hwn j)

/-- **Late sources have the Euler characteristic of the limit.** -/
theorem IsEmbeddedApproximation.eventually_eulerCharacteristic_eq
    (hA : IsEmbeddedApproximation H J Jn x y ρs Pm Pp E u v w Pmn Ppn En un vn)
    (hN : N ∈ 𝓝 H.puncture) (hV : IsAngularField H V)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver N)
    (hJn : ∀ j, (Jn j : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver N) :
    ∀ᶠ j in atTop, eulerCharacteristic (Xn j) = eulerCharacteristic X := by
  have := hA.curve.source.1
  have := hA.curve.source.2
  obtain ⟨n, hn, -⟩ := CurveLocalDegree.exists_isDomain hJ hA.curve
  exact (hA.eventually_isDomain hJ hJn hn).mono fun j hj =>
    eulerCharacteristic_eq_of_isDomain hN hV hJ (hJn j) hA.embedded (hA.embeddeds j) hn hj

/-- **The classes are open.**  Near a tautological map of one class those for any structure split
over `N` and any class are of that class. -/
theorem eventually_mem_tautMaps (hw : w ∈ tautMaps H J x y n ρs)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver N) :
    ∀ᶠ w' in 𝓝 w, ∀ (J' : H.StructureFamily) (n' : H.Surface → ℤ)
      (ρs' : List (Finset (Fin (4 * k) × Fin (4 * k)))),
      (J' : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver N →
      w' ∈ tautMaps H J' x y n' ρs' → w' ∈ tautMaps H J' x y n ρs' := by
  obtain ⟨X, _, _, Pm, Pp, E, u, v, hc, hn, hw⟩ := hw
  filter_upwards [(isSimpleCurve_of_isCurve hc).eventually_isDomain hw hJ hn] with w' hev J' n' ρs'
    hJ' hw'
  obtain ⟨Y, _, _, Pm', Pp', E', u', v', hc', -, hT'⟩ := hw'
  exact ⟨Y, _, _, Pm', Pp', E', u', v', hc',
    hev Y J' x y ρs' Pm' Pp' E' u' v' (isSimpleCurve_of_isCurve hc') hJ' hT', hT'⟩

end BorderedFloer.Strips

end
