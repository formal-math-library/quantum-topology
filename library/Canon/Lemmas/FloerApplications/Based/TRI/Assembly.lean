/-
Abbreviations for paths, families and moduli on based multi-diagrams.
-/
import Canon.Lemmas.FloerApplications.Based.TRI.MultiDiagramDomains
import Canon.Lemmas.FloerAnalysis.TRI.RestrictedAssociativity
import Canon.Lemmas.FloerApplications.Based.TRI.RestrictedCounts
import Canon.Lemmas.FloerApplications.Based.TRI.TriangleClassFinite
import Canon.Lemmas.FloerApplications.Based.MultiDiagram
import Canon.Lemmas.FloerAnalysis.TRI.Assembly

/-!
# Paths and families on based multi-diagrams

The paths and families of endomorphisms on the symmetric product of a based multi-diagram, whose
circles need not be `genus + k - 1` in number, and their moduli of triangles.

## Main definitions

* `FarFloer.Based.MultiDiagram.PathOn`, `FarFloer.Based.MultiDiagram.FamilyOn`: the endomorphisms.
* `FarFloer.Based.MultiDiagram.ModuliPoints`: the triangles of a family, class by class.
-/

noncomputable section

open scoped Manifold TensorProduct
open HeegaardFloer Set

namespace FarFloer.Based

open FloerAnalysis

/-- The paths of endomorphisms of the tangent spaces of the symmetric product of a multi-diagram. -/
abbrev MultiDiagram.PathOn {n : ℕ} (D : MultiDiagram n) : Type :=
  ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x

/-- The families of endomorphisms indexed by the plane. -/
abbrev MultiDiagram.FamilyOn {n : ℕ} (D : MultiDiagram n) : Type :=
  ℂ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x

/-- The triangles of the family `K`, class by class. -/
abbrev MultiDiagram.ModuliPoints {n : ℕ} (D : MultiDiagram n) {i j l : Fin n} (K : D.FamilyOn)
    (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l)
    (ψ : D.TriClass x y v) : Type :=
  ↥(triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K ψ)

end FarFloer.Based
