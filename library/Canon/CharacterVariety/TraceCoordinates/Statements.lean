import Canon.AffineVariety.AlgebraicSet
import Canon.CharacterVariety.InvariantRing
import Canon.CharacterVariety.TraceCoordinates
import Mathlib.RingTheory.Nullstellensatz

/-!
# The trace-coordinate realisation of the character variety

Statement of the identification, due to Culler and Shalen, of the set of trace coordinates of
the representations of a finitely generated group with its character variety: as sets of points
and by their coordinate rings.
-/

namespace CharacterVariety

/-- Let `a 0, …, a (n-1)` generate the group `G`.  The set `X` of trace coordinates of the
representations of `G` in `SL₂(ℂ)` is an algebraic subset of the affine space with
coordinates indexed by the nonempty subsets of `Fin n`; there is a bijection from it onto
the set of points of the character variety of `G` that sends the trace coordinates of each
representation `ρ` to the point determined by `ρ`; and it is an isomorphism of varieties: the
coordinate ring of `X`, polynomials modulo those vanishing on `X`, is isomorphic as a `ℂ`-algebra
to the invariant regular functions, the class of `p` going to `ρ ↦ p` at the trace coordinates
of `ρ`.

Catalogue: qt-thm-culler-shalen-correspondence-between-x-g-and-the-character-v
First proved or stated (we believe): Culler, Shalen (1983), Varieties of group representations and splittings of 3-manifolds (characters as an algebraic set); Sibirskii (1968), Algebraic invariants for a set of matrices (invariant ring by traces); Procesi (1976), The invariant theory of n × n matrices (invariant ring by traces). -/
theorem range_traceCoordinates_isAlgebraicSet_and_equiv_point {G : Type*} [Group G] {n : ℕ}
    (a : Fin n → G) (ha : Subgroup.closure (Set.range a) = ⊤) :
    AffineVariety.IsAlgebraicSet (Set.range (traceCoordinates a)) ∧
      (∃ e : Set.range (traceCoordinates a) ≃ Point G,
        ∀ ρ : G →* Matrix.SpecialLinearGroup (Fin 2) ℂ,
          e ⟨traceCoordinates a ρ, Set.mem_range_self ρ⟩ = Point.ofRep ρ) ∧
      ∃ φ : (MvPolynomial {I : Finset (Fin n) // I.Nonempty} ℂ ⧸
          MvPolynomial.vanishingIdeal ℂ (Set.range (traceCoordinates a))) ≃ₐ[ℂ] invariantRing G,
        ∀ p ρ, (φ (Ideal.Quotient.mk _ p)).1 ρ = MvPolynomial.eval (traceCoordinates a ρ) p :=
  sorry

end CharacterVariety
