/-
Lemmas on holomorphic discs for diagrams without a count of circles.
-/
import Canon.Lemmas.FloerApplications.Based.TRI.RestrictedPoints
import Canon.Lemmas.FloerAnalysis.TRI.RestrictedCounts

/-!
# Identities of restricted counts, for based diagrams

The results of
`Canon.Lemmas.FloerAnalysis.TRI.RestrictedCounts`
that concern the diagram, for a
`FarFloer.Based.BasedDiagram`, whose circles need not be `genus + k - 1` in number.
-/

noncomputable section

open scoped Manifold TensorProduct
open HeegaardFloer Set

namespace FarFloer.Based.MultiDiagram

open FloerAnalysis

variable {n : ℕ} (D : MultiDiagram n) {i j l : Fin n}
  (Jij Jjl Jil : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x)
  (S : ∀ x y v, D.TriClass (i := i) (j := j) (l := l) x y v → Prop) (μ : ℤ)
  (M : ∀ x y v, D.TriClass (i := i) (j := j) (l := l) x y v → Type)

/-- The configurations of a counted disc broken off at a vertex of a counted triangle. -/
abbrev TriangleBreakings (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l) :
    Type :=
  ((Σ x', D.DiscPoints Jij x x' × D.TrianglePoints S μ M x' y v) ⊕
      (Σ y', D.DiscPoints Jjl y y' × D.TrianglePoints S μ M x y' v)) ⊕
    (Σ v', D.TrianglePoints S μ M x y v' × D.DiscPoints Jil v' v)

/-- The class to which a broken configuration splices. -/
def breakingClass {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l} :
    D.TriangleBreakings Jij Jjl Jil S μ M x y v → D.TriClass x y v
  | .inl (.inl t) => spliceFirst t.2.1.1.1 t.2.2.1.1
  | .inl (.inr t) => spliceSecond t.2.1.1.1 t.2.2.1.1
  | .inr t => spliceThird t.2.1.1.1 t.2.2.1.1

variable {Jij Jjl Jil S μ M} (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)

include hij hjl hil in
/-- A broken configuration splices to a selected `w`-free class whose index is one more. -/
theorem selected_breakingClass (hS : D.IsSpliceInvariant S) {x : D.Generator i j}
    {y : D.Generator j l} {v : D.Generator i l}
    (t : D.TriangleBreakings Jij Jjl Jil S μ M x y v) :
    IsWFreeTriangle D.w (D.breakingClass Jij Jjl Jil S μ M t) ∧
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
        (D.breakingClass Jij Jjl Jil S μ M t) (μ + 1) ∧
      S x y v (D.breakingClass Jij Jjl Jil S μ M t) := by
  have ha := D.isCurveFamily_curve i
  have hb := D.isCurveFamily_curve j
  have hc := D.isCurveFamily_curve l
  rcases t with ((⟨x', ⟨⟨φ, hφw, hφ⟩, _⟩, ⟨⟨ψ, hψw, hψ, hψS⟩, _⟩⟩ |
    ⟨y', ⟨⟨φ, hφw, hφ⟩, _⟩, ⟨⟨ψ, hψw, hψ, hψS⟩, _⟩⟩) |
    ⟨v', ⟨⟨ψ, hψw, hψ, hψS⟩, _⟩, ⟨⟨φ, hφw, hφ⟩, _⟩⟩)
  · refine ⟨D.isWFreeTriangle_spliceFirst hφw hψw, ?_, (hS.first x x' y v φ ψ hφw).2 hψS⟩
    rw [add_comm]
    exact Polygon.isTriangleIndex_spliceFirst ha hb hc (D.transverse i j hij)
      (D.transverse j l hjl) (D.transverse i l hil) hφ hψ
  · refine ⟨D.isWFreeTriangle_spliceSecond hφw hψw, ?_, (hS.second x y y' v φ ψ hφw).2 hψS⟩
    rw [add_comm]
    exact Polygon.isTriangleIndex_spliceSecond ha hb hc (D.transverse i j hij)
      (D.transverse j l hjl) (D.transverse i l hil) hφ hψ
  · exact ⟨D.isWFreeTriangle_spliceThird hψw hφw,
      Polygon.isTriangleIndex_spliceThird ha hb hc (D.transverse i j hij)
        (D.transverse j l hjl) (D.transverse i l hil) hψ hφ,
      (hS.third x y v' v ψ φ hφw).2 hψS⟩

end FarFloer.Based.MultiDiagram
