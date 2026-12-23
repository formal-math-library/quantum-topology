/-
Vertices of the system of a based three-manifold from admissible diagrams.
-/
import Canon.FloerAnalysis.Naturality.Vertex
import Canon.Lemmas.HeegaardFloer.DiagramTransport
import Canon.Lemmas.HeegaardFloer.Proofs.StronglyAdmissibleExists
import Canon.Lemmas.HeegaardFloer.SpinClassIsotopy
import Canon.Lemmas.Manifold.MovePoints

/-!
# Vertices exist

A diffeomorphism smoothly isotopic to the identity carries any point to any other and every
`Spin^c` structure to itself, so a diagram admissible for a structure can be moved through the
basepoint; a generic path on it, whose existence is a hypothesis, makes it a vertex.  Every
structure has a diagram admissible for it in every flavour.

## Main results

* `FloerAnalysis.nonempty_floerVertex_of_isAdmissibleFor`: vertices from diagrams.
* `FloerAnalysis.nonempty_floerVertex`: every system has a vertex, given generic paths.
-/

open Set
open scoped Manifold ContDiff

open HeegaardFloer

noncomputable section

namespace FloerAnalysis

/-- **Vertices exist.**  If the manifold has a diagram admissible for a structure and a flavour,
and every diagram has a generic path, then the system of the structure and the flavour has a
vertex. -/
theorem nonempty_floerVertex_of_isAdmissibleFor {X : BasedThreeManifold} {f : Flavour}
    {s : X.SpinClass} {D : AnalyticDiagram X.orientation} (hD : D.IsAdmissibleFor f s)
    (hgen : ∀ D' : AnalyticDiagram X.orientation, (GenericPaths D').Nonempty) :
    Nonempty (FloerVertex X f s) := by
  obtain ⟨φ, hφw, -, hφo, hφi⟩ := Manifold.exists_diffeomorph_apply_eq_of_isPreconnected
    (I := 𝓡 3) (M := X.carrier) isOpen_univ isPreconnected_univ
    (fun x _ => BoundarylessManifold.isInteriorPoint) (mem_univ (D.inclusion D.basepoint))
    (mem_univ X.basepoint)
  let D' := pushforwardDiagram D φ (hφo X.orientation)
  obtain ⟨J, hJP⟩ := hgen D'
  exact ⟨{
    diagram := D'
    path := J
    inclusion_basepoint := hφw
    isAdmissible := isAdmissibleFor_pushforwardDiagram hD φ (hφo X.orientation)
      (isCarriedBy_self_of_isSmoothlyIsotopicRefl hφi s)
    mem_generic := hJP }⟩

/-- **Every system has a vertex**, when every diagram has a generic path. -/
theorem nonempty_floerVertex (X : BasedThreeManifold) (f : Flavour) (s : X.SpinClass)
    (hgen : ∀ D : AnalyticDiagram X.orientation, (GenericPaths D).Nonempty) :
    Nonempty (FloerVertex X f s) := by
  obtain ⟨D, hD⟩ := exists_analyticDiagram_isAdmissibleFor X.orientation s
  exact nonempty_floerVertex_of_isAdmissibleFor (hD f) hgen

end FloerAnalysis

end
