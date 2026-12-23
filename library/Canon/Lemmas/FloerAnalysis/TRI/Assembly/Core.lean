/-
The theorem on triangles and associativity from the parities of the ends of the moduli spaces.
-/
import Canon.Lemmas.FloerAnalysis.TRI.FiniteDomains
import Canon.Lemmas.FloerAnalysis.TRI.RestrictedCounts

/-!
# Triangles of a family, and even breakings

* `FloerAnalysis.MultiDiagram.PathOn`: the paths of endomorphisms of the tangent spaces of the
  symmetric product of a multi-diagram.
* `FloerAnalysis.MultiDiagram.FamilyOn`: the families of endomorphisms indexed by the plane.
* `FloerAnalysis.MultiDiagram.ModuliPoints`: the triangles of the family `K`, class by class.
* `FloerAnalysis.MultiAnalyticData.HasEvenBreakings`: the classes of index zero have finitely many
  triangles, and the broken configurations of each class of index one are evenly many.
-/

noncomputable section

open scoped Manifold TensorProduct
open HeegaardFloer Set

namespace FloerAnalysis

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

namespace MultiAnalyticData

variable {n : ℕ} {D : MultiDiagram n} (Δ : MultiAnalyticData D)

/-- The classes of index zero have finitely many triangles, and the broken configurations of each
class of index one are evenly many. -/
def HasEvenBreakings (J : Fin n → Fin n → D.PathOn) (i j l : Fin n) (K : D.FamilyOn) : Prop :=
  (∀ x y v (ψ : D.TriClass (i := i) (j := j) (l := l) x y v), IsWFreeTriangle D.w ψ →
    IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0 →
    Finite (D.ModuliPoints K x y v ψ)) ∧
  ∀ x y v (k : D.TriClass (i := i) (j := j) (l := l) x y v), IsWFreeTriangle D.w k →
    IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) k 1 →
    (Nat.card {t // D.breakingClass (J i j) (J j l) (J i l) (fun _ _ _ _ => True) 0
      (D.ModuliPoints K) t = k} : ZMod 2) = 0

end MultiAnalyticData

end FloerAnalysis
