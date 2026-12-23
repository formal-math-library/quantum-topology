/-
The triangle map of the minus complexes commutes with the differentials.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Differential
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.Map
import Canon.Lemmas.FloerAnalysis.TRI.TriangleMultiplicity
import Canon.Lemmas.HeegaardFloer.DiagramClasses

/-!
# The chain map identity of the minus triangle map

A disc of index one next to a triangle of index zero splices to a class of index one, and the
multiplicities at the basepoints add.  Let all these discs and triangles be finitely many and
non-negative at the basepoints, and let the configurations that splice to one class be evenly
many, which is what the ends of the one-dimensional spaces of triangles give.  Then
`∂ F(u, v) = F(∂ u, v) + F(u, ∂ v)` for the triangle map `F` with all multiplicities.  The squares
of the differentials need not vanish for this.

## Main definitions

* `FloerAnalysis.MinusTriangle.Configurations`: a disc of index one next to a rigid triangle.
* `FloerAnalysis.MinusTriangle.glue`: the class that they splice to.
-/

open scoped Manifold ContDiff

open HeegaardFloer HeegaardFloer.CurveFamily Set

noncomputable section

namespace FloerAnalysis.MinusTriangle

/-- A polynomial whose coefficient at `k` is the number of the elements of exponent `k` of a
finite type is the sum of their monomials. -/
theorem eq_sum_monomial {l : ℕ} {T : Type*} [Fintype T] (e : T → Fin l →₀ ℕ)
    {p : MvPolynomial (Fin l) (ZMod 2)}
    (h : ∀ k, MvPolynomial.coeff k p = (Nat.card {t // e t = k} : ZMod 2)) :
    p = ∑ t, MvPolynomial.monomial (e t) 1 := by
  classical
  ext k
  rw [h, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial, Finset.sum_boole]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d l : ℕ}

variable (a b c : Fin d → Set S)
  (Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
  (K : ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)

/-- The discs of index one next to a rigid triangle, at each of the three vertices. -/
abbrev Configurations (x : ↥(torus a ∩ torus b)) (y : ↥(torus b ∩ torus c))
    (v : ↥(torus a ∩ torus c)) : Type _ :=
  ((Σ x' : ↥(torus a ∩ torus b),
      MinusDifferential.IndexOneDiscs SymmetricProductSpace.mk a b Jab
          (x : SymmetricProductSpace S d) x' ×
        RigidTriangles a b c K (x' : SymmetricProductSpace S d) y v) ⊕
    (Σ y' : ↥(torus b ∩ torus c),
      MinusDifferential.IndexOneDiscs SymmetricProductSpace.mk b c Jbc
          (y : SymmetricProductSpace S d) y' ×
        RigidTriangles a b c K (x : SymmetricProductSpace S d) y' v)) ⊕
    (Σ v' : ↥(torus a ∩ torus c),
      RigidTriangles a b c K (x : SymmetricProductSpace S d) y v' ×
        MinusDifferential.IndexOneDiscs SymmetricProductSpace.mk a c Jac
          (v' : SymmetricProductSpace S d) v)

/-- The class that a configuration splices to. -/
def glue (x : ↥(torus a ∩ torus b)) (y : ↥(torus b ∩ torus c)) (v : ↥(torus a ∩ torus c)) :
    Configurations a b c Jab Jbc Jac K x y v →
      TriangleClass (torus a) (torus b) (torus c) (x : SymmetricProductSpace S d) y v :=
  Sum.elim (Sum.elim (fun t => spliceFirst t.2.1.1.1 t.2.2.1.1)
    fun t => spliceSecond t.2.1.1.1 t.2.2.1.1) fun t => spliceThird t.2.1.1.1 t.2.2.1.1

end FloerAnalysis.MinusTriangle
