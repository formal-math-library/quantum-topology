/-
The properties of the absolute grading determine it.
-/
import Canon.Lemmas.AdditionalLemmas.AbsoluteGrading.Proofs.Triangle
import Canon.Lemmas.FloerTheory.GradingAgreement.Proofs.Assembly
import Canon.Lemmas.HeegaardFloer.DiagramTransport
import Canon.Lemmas.HeegaardFloer.Invariance.GenericPaths
import Canon.Lemmas.HeegaardFloer.TorsionChernClass
import Canon.Lemmas.FurtherNotions.CarriedTorsionClass

/-!
# Uniqueness of the absolute grading

A class of triangles leads from each generator of a structure with torsion first Chern class to a
diagram of a rational homology sphere, and the properties of an absolute grading fix the degrees
there and the difference of the degrees at the two ends.  The same class serves the diagram carried
along a diffeomorphism, so diffeomorphisms keep the degrees of a rational grading.

## Main results

* `AdditionalLemmas.AbsoluteGrading.isAbsoluteGrading_iff`: rational gradings are absolute.
* `AdditionalLemmas.AbsoluteGrading.eq_of_isRationalGrading`: two rational gradings agree at all
  generators of structures with torsion first Chern class, in positive genus.
-/

open scoped Manifold ContDiff Polynomial
open Set HeegaardFloer FloerAnalysis

noncomputable section

namespace AdditionalLemmas.AbsoluteGrading

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}
  {Y' : Type} [TopologicalSpace Y'] [T2Space Y'] [CompactSpace Y']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
  {o' : Manifold.Orientation (𝓡 3) Y'}
  {s : Manifold.VectorFieldClass (𝓡 3) Y} {s' : Manifold.VectorFieldClass (𝓡 3) Y'}
  {deg deg' : DegreeFamily}

/-- **The carried diagram has the same degrees**: one class of triangles leads from both diagrams
to one of a rational homology sphere. -/
theorem deg_pushforwardDiagram (hdeg : HasCobordismDegrees deg) {D : AnalyticDiagram o}
    (hg : 0 < D.genus) (Φ : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y') (hΦ : o.Preserves o' Φ) (hss' : IsCarriedBy Φ s s')
    (hs : HasTorsionChernClass o s) (hs' : HasTorsionChernClass o' s') {x : D.Generator}
    (hx : x ∈ D.spinGenerators s) : deg (pushforwardDiagram D Φ hΦ) x = deg D x := by
  obtain ⟨Z, _, _, _, _, _, oZ, E, t, y, q, hZ, -, hy, h⟩ := exists_hasTriangleDegree D hg hs hx
  have ht := hasTorsionChernClass_of_isRationalHomologySphere oZ hZ t
  have h₁ := h.sub_eq hdeg hs ht hx hy hg
  have h₂ := HasTriangleDegree.sub_eq (D := pushforwardDiagram D Φ hΦ) (x := x) h hdeg hs' ht
    (by rwa [spinGenerators_pushforwardDiagram D Φ hΦ hss']) hy hg
  linarith

/-- An isomorphism that keeps the degrees of the carried diagram is one for the diagram. -/
theorem hasDegreeEquiv_of_pushforwardDiagram {D : AnalyticDiagram o} (Φ : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y')
    (hΦ : o.Preserves o' Φ) (hss' : IsCarriedBy Φ s s') (hs : HasTorsionChernClass o s)
    (hs' : HasTorsionChernClass o' s')
    (h : ∀ x ∈ D.spinGenerators s, deg (pushforwardDiagram D Φ hΦ) x = deg D x)
    {D' : AnalyticDiagram o'} {t : Manifold.VectorFieldClass (𝓡 3) Y'} {J : D.StructurePath}
    {J' : D'.StructurePath}
    (hJ : HasDegreeEquiv deg (pushforwardDiagram D Φ hΦ) s' J deg D' t J') :
    HasDegreeEquiv deg D s J deg D' t J' := by
  -- the degrees of the classes, for generators in any set
  let H : ∀ G : Set D.Generator, (D.Generator → ℚ) → ℚ → D.homology J .plus G → Prop :=
    fun G f q g => ∃ (M : D.Generator → ℤ) (a : ℚ) (k : ℤ), ∃ hM : D.IsRelativeGrading G M,
      (∀ x ∈ G, f x = M x + a) ∧ g ∈ D.homologyDegree J .plus G ⟨M, hM⟩ k ∧ q = k + a
  have key : ∀ G : Set D.Generator, G = D.spinGenerators s →
      ∀ φ : D.homology J .plus G ≃ₗ[(ZMod 2)[X]] D'.homology J' .plus (D'.spinGenerators t),
        (∀ q g, H G (deg (pushforwardDiagram D Φ hΦ)) q g ↔ HasPlusDegree deg D' t J' q (φ g)) →
          HasDegreeEquiv deg D s J deg D' t J' := by
    rintro _ rfl φ hφ
    refine ⟨φ, fun q g => Iff.trans ⟨?_, ?_⟩ (hφ q g)⟩
    · rintro ⟨M, a, k, hM, hg, hq⟩
      exact ⟨M, a, k, hM.1, fun x hx => (h x hx).trans (hM.2 x hx), hg, hq⟩
    · rintro ⟨M, a, k, hM, hd, hg, hq⟩
      exact ⟨M, a, k, ⟨hM, fun x hx => (h x hx).symm.trans (hd x hx), hs⟩, hg, hq⟩
  obtain ⟨φ, hφ⟩ := hJ
  refine key _ (spinGenerators_pushforwardDiagram D Φ hΦ hss') φ fun q g =>
    Iff.trans ⟨?_, ?_⟩ (hφ q g)
  · rintro ⟨M, a, k, hM, hd, hg, hq⟩
    exact ⟨M, a, k, ⟨hM, hd, hs'⟩, hg, hq⟩
  · rintro ⟨M, a, k, hM, hg, hq⟩
    exact ⟨M, a, k, hM.1, hM.2, hg, hq⟩

/-- **Rational gradings are absolute**: orientation preserving diffeomorphisms keep them. -/
theorem isAbsoluteGrading_iff : IsAbsoluteGrading deg ↔ IsRationalGrading deg := by
  refine ⟨fun h => h.toIsRationalGrading, fun hdeg => ⟨hdeg, ?_⟩⟩
  intro Y _ _ _ _ _ _ Y' _ _ _ _ _ _ o o' Φ s s' D D' hΦ hss' hs hg hg' hD hD'
  have hs' : HasTorsionChernClass o' s' := FurtherNotions.hasTorsionChernClass_of_isCarriedBy Φ.symm
    hΦ.diffeomorph_symm (hss'.symm Φ) hs
  refine AnalyticDiagram.holdsForGenericPath_mono
    ((holdsForGenericPath_pushforwardDiagram_iff D Φ hΦ _).1 (hdeg.diagrams s'
      (pushforwardDiagram D Φ hΦ) D' hs' hg hg' (isAdmissibleFor_pushforwardDiagram hD Φ hΦ hss')
      hD')) fun J hJ => AnalyticDiagram.holdsForGenericPath_mono hJ fun J' hJ' => ?_
  exact hasDegreeEquiv_of_pushforwardDiagram Φ hΦ hss' hs hs'
    (fun x hx => deg_pushforwardDiagram hdeg.cobordisms hg Φ hΦ hss' hs hs' hx) hJ'

/-- **Two rational gradings agree** at the generators of every structure with torsion first Chern
class, in the diagrams of positive genus. -/
theorem eq_of_isRationalGrading (hdeg : IsRationalGrading deg) (hdeg' : IsRationalGrading deg')
    {D : AnalyticDiagram o} (hg : 0 < D.genus) (hs : HasTorsionChernClass o s) :
    ∀ x ∈ D.spinGenerators s, deg D x = deg' D x := by
  intro x hx
  obtain ⟨Z, _, _, _, _, _, oZ, E, t, y, q, hZ, hE, hy, h⟩ := exists_hasTriangleDegree D hg hs hx
  have ht := hasTorsionChernClass_of_isRationalHomologySphere oZ hZ t
  have h₁ := h.sub_eq hdeg.cobordisms hs ht hx hy hg
  have h₂ := h.sub_eq hdeg'.cobordisms hs ht hx hy hg
  have h₃ := FloerTheory.GradingAgreement.agree_of_isAbsoluteGrading oZ hZ t
    (isAbsoluteGrading_iff.2 hdeg) (isAbsoluteGrading_iff.2 hdeg') E hE y hy
  linarith

end AdditionalLemmas.AbsoluteGrading

end
