import Canon.DerivedGeometry.DerivationComponents
import Canon.DerivedGeometry.CotangentComplex
import Canon.InfinityCat.CoCartesian
import Mathlib.RingTheory.Kaehler.Basic

/-!
# The cotangent complex of an animated algebra

The step of geometric Langlands that fixes cotangent complexes of maps of animated algebras.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  SSet InfinityCat

namespace DerivedGeometry

/-- The cotangent complex of an animated algebra.  Let `k` be a field of characteristic zero.
Every map `A → B` of animated algebras has a universal derivation, whose module `L_{B/A}` is a
connective `B`-module.  For a triangle `A → B → C` the universal derivations are joined by maps
`e₁` and `e₂` over the two squares of the triangle, and for any such maps `L_{B/A} → L_{C/A}`
factors through a coCartesian map to `M = C ⊗_B L_{B/A}`, and `M → L_{C/A} → L_{C/B}` is a
pushout square with a zero object among the modules over `C`.  Over a pushout square of algebras
the universal derivations are joined by a map, and any such map is coCartesian on modules.  Over
`k → k[x₁,…,xₙ]` the module is the discrete free one, with `d xⱼ` the `j`th basis vector.  In
general the components of `L_{B/A}` are the Kähler differentials of the components of `B` over
those of `A`, and the universal derivation is the classical one there.

Catalogue: qt-thm-w-gl-cotangent-complex-of-animated-algebras
First proved or stated (we believe): André (1967), Méthode simpliciale en algèbre homologique et algèbre commutative; Quillen (1970), On the (co-)homology of commutative rings. -/
theorem cotangentComplex_animatedAlgebras (k : Type u) [Field k] [CharZero k] :
    (∀ f : (animatedAlgebraMaps k) _⦋0⦌,
      ∃ d, IsCotangentComplex (k := k) f d) ∧
    (∀ σ : (animatedAlgebras k) _⦋2⦌,
      ∀ (dF : (derivationsOf ((animatedAlgebraMaps k).δ 1 (firstSquare σ))) _⦋0⦌)
        (dH : (derivationsOf ((animatedAlgebraMaps k).δ 0 (firstSquare σ))) _⦋0⦌)
        (dG : (derivationsOf ((animatedAlgebraMaps k).δ 0 (secondSquare σ))) _⦋0⦌),
        IsCotangentComplex _ dF → IsCotangentComplex _ dH → IsCotangentComplex _ dG →
        (∃ e₁ e₂, derivations.IsMapOver (firstSquare σ) dF dH e₁ ∧
          derivations.IsMapOver (secondSquare σ) dH dG e₂) ∧
        ∀ e₁ e₂, derivations.IsMapOver (firstSquare σ) dF dH e₁ →
          derivations.IsMapOver (secondSquare σ) dH dG e₂ →
          animatedModules.IsCofibreSequenceAlong ((animatedAlgebras k).δ 0 σ)
            ((derivations.toPair k).app _ e₁) ((derivations.toPair k).app _ e₂)) ∧
    (∀ q : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ animatedAlgebras k, animatedAlgebras.IsPushout q →
      let s := yonedaEquiv (curry q)
      ∀ (d : (derivationsOf ((animatedAlgebraMaps k).δ 1 s)) _⦋0⦌)
        (d' : (derivationsOf ((animatedAlgebraMaps k).δ 0 s)) _⦋0⦌),
        IsCotangentComplex _ d → IsCotangentComplex _ d' →
        (∃ e, derivations.IsMapOver s d d' e) ∧
        ∀ e, derivations.IsMapOver s d d' e →
          IsCoCartesianEdge (animatedModules.toAlgebra k) ((derivations.toPair k).app _ e)) ∧
    (∀ n : ℕ, ∃ f : (animatedAlgebraMaps k) _⦋0⦌,
      (homOfVertex f).app _ (stdSimplex.obj₀Equiv.symm 0) =
        animatedAlgebras.ofAlgebra k ∧
      ∃ d, IsCotangentComplex (k := k) f d ∧
        derivationsOf.pair d =
          animatedModules.ofModule (MvPolynomial (Fin n) k) (Fin n → MvPolynomial (Fin n) k) ∧
        ∃ a l, derivationsOf.InducesOnComponents (A₀ := k) (B₀ := MvPolynomial (Fin n) k)
          (M₀ := Fin n → MvPolynomial (Fin n) k) d a l fun p j => MvPolynomial.pderiv j p) ∧
    ∀ (f : (animatedAlgebraMaps k) _⦋0⦌) (d : (derivationsOf f) _⦋0⦌), IsCotangentComplex f d →
      ∃ (A₀ B₀ : Type u) (_ : CommRing A₀) (_ : CommRing B₀) (_ : Algebra k A₀)
        (_ : Algebra k B₀) (_ : Algebra A₀ B₀) (_ : IsScalarTower k A₀ B₀),
        ∃ a l, derivationsOf.InducesOnComponents (A₀ := A₀) (B₀ := B₀)
          (M₀ := KaehlerDifferential A₀ B₀) d a l
          (KaehlerDifferential.D A₀ B₀) := sorry

end DerivedGeometry
