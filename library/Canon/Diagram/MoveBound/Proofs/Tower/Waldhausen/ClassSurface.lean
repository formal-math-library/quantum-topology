/-
The surface of a bounded class.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.ClassNumbers
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.NumbersSurface

/-!
# The surface of a bounded class

In a space whose boundary is incompressible a bounded class is carried by a band whose surface is
incompressible and reaches the boundary in every component.

## Main results

* `LowDimensionalTopology.Tower.exists_classSurface`: the surface.

This file contains auxiliary lemmas only.
-/

open Set Function Topology Real NormalSurface NormalSurfaces NormalSurfaces.Retriangulate Manifold3
open NormalSurfaces.Haken NormalSurfaces.Haken.Hierarchy Diagram Canon.Chartwise
open NormalSurfaces.Knottedness

noncomputable section

namespace LowDimensionalTopology.Tower

variable {dY : ℕ × List (List ℕ)}

/-- **The surface of a bounded class.** -/
theorem exists_classSurface {s cT : ℕ} (hcT : cT ≤ 1900) (hY : IsTetrahedronList dY)
    (hs : (tetraList dY).length ≤ s) (hl : dY.1 ≤ s)
    (hman : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace dY))
    (hirr : Manifold3.IsIrreducible (tetrahedraSpace dY))
    (hemb : ∃ e : tetrahedraSpace dY → EuclideanSpace ℝ (Fin 3), IsEmbedding e)
    (hinc : DiscsRetreat univ (edgeSet (univ : Set (tetrahedraSpace dY))))
    {z : Fin (dY.1 + 1) → Fin (dY.1 + 1) → ℤ} (hzb : ∀ u v, |z u v| ≤ iteratedExp 3 (s + 10))
    (hz : ∀ l ∈ dY.2, ∀ u v w : Fin (dY.1 + 1), (u : ℕ) ∈ l → (v : ℕ) ∈ l → (w : ℕ) ∈ l →
      z u v + z v w = z u w)
    {G : tetrahedraSpace dY → Circle}
    (hGz : ∀ l ∈ dY.2, ∀ o : Fin (dY.1 + 1), (o : ℕ) ∈ l → ∀ p : tetrahedraSpace dY,
      (∀ i : Fin (dY.1 + 1), (i : ℕ) ∉ l → p.1 i = 0) →
        G p = Circle.exp (2 * π * ∑ v, p.1 v * z o v))
    (hcomp : ∀ (d : ℕ × List (List ℕ)), IsTetrahedronList d →
      TopManifold.IsTopologicalManifold 3 (tetrahedraSpace d) →
      Manifold3.IsIrreducible (tetrahedraSpace d) →
      (∃ e : tetrahedraSpace d → EuclideanSpace ℝ (Fin 3), IsEmbedding e) →
      DiscsRetreat univ (edgeSet (univ : Set (tetrahedraSpace d))) →
      ∀ (V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)) (h : IsStageData V),
      (∀ t, ∃ σ : Equiv.Perm (Fin 4), ∀ a,
        (V t a : ℕ) = cornerLabel (tetraList d) (t : Fin (tetraList d).length) (σ a)) →
      ∀ (c : ℕ) (Q : h.simplicialComplex.Pattern)
        (t : PatternedComplex.Point Q.count → Bool), Q.IsCoorientation t → Q.complexity ≤ c →
      (∀ e (i j : Fin (Q.count e)), Q.SameCurve ⟨e, i⟩ ⟨e, j⟩ → i = j) →
      (∀ x, CarriesPattern x Q → DiscsRetreat (tetrahedraSpace d) (placedBand V x {0})) ∨
        ∃ (D : (h.simplicialComplex.cut Q).Pattern) (b : Bool),
          PatternedComplex.Pattern.IsCompressor D t b ∧ D.IsDisc ∧
          ¬ PatternedComplex.Pattern.IsRimNull D ∧
          Fintype.card (PatternedComplex.Point D.count) ≤
            (h.simplicialComplex.size + 3 * Fintype.card (PatternedComplex.Point Q.count)) *
              (2 * (iteratedExp cT (h.simplicialComplex.size + d.1 + c + 10) *
                (Fintype.card (PatternedComplex.Point Q.count) + 2) ^
                  iteratedExp cT (h.simplicialComplex.size + d.1 + c + 10)))) :
    ∃ (S : Set (tetrahedraSpace dY)) (c : S × ℝ → tetrahedraSpace dY),
      IsBandFamily (iteratedExp 2000 (s + 10)) S c ∧ DiscsRetreat univ S ∧
      TopManifold.IsTopologicalManifold 3 ↥(c '' {p | |p.2| < 1})ᶜ ∧
      (∀ p : S, ∃ w ∈ connectedComponent p,
        (w : tetrahedraSpace dY) ∈ edgeSet (univ : Set (tetrahedraSpace dY))) ∧
      ∃ θ : C(tetrahedraSpace dY, ℝ),
        ∀ p ∈ (c '' {p | |p.2| < 1})ᶜ, G p = Circle.exp (θ p) := by
  obtain ⟨V, x, ν, hV, hx, hw, hν, hinj, hzV, -⟩ :=
    exists_classNumbers hY hs hl hman hirr hemb hinc hzb hz hcomp
  obtain ⟨S, c, hb, hret, hmanc, hedge, -, θ, hoff, -⟩ :=
    exists_bandFamily_of_classNumbers hY hman hemb hV hx hw hν hinj hzV hGz
  refine ⟨S, c, hb.mono ?_, hret, hmanc, hedge, θ, hoff⟩
  have h₁ : (tetraList dY).length + dY.1 + iteratedExp (cT + 50) (s + 10) + 10 ≤
      iteratedExp (cT + 52) (s + 10) := by
    have := self_le_iteratedExp (cT + 50) (s + 10)
    have : 2 * iteratedExp (cT + 50) (s + 10) ≤ iteratedExp (cT + 51) (s + 10) :=
      two_mul_iteratedExp_le (cT + 50) (by omega)
    have : 2 * iteratedExp (cT + 51) (s + 10) ≤ iteratedExp (cT + 52) (s + 10) :=
      two_mul_iteratedExp_le (cT + 51) (by omega)
    omega
  refine (iteratedExp_mono_right 3 h₁).trans ?_
  rw [← iteratedExp_add]
  exact iteratedExp_le_iteratedExp (by omega) le_rfl

end LowDimensionalTopology.Tower
