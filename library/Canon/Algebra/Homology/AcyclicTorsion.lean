import Canon.Algebra.Homology.WhiteheadTorsion

/-!
# The torsion of an acyclic based chain complex, and the Reidemeister torsion

Two relations on based chain complexes.

* `BasedChainComplex.IsTorsion C τ`: the class `τ` of the reduced `K₁` of the ring is the torsion
  of the based complex `C`, computed from simple complexes `E`, `F` and a chain isomorphism
  `E ≅ C ⊕ F`.
* `BasedChainComplex.IsReidemeisterTorsion C f Δ`: the class `Δ` of a unit of the commutative ring
  `R` up to sign is the Reidemeister torsion of the based complex `C` over `S` with respect to
  the ring homomorphism `f : S → R`: the determinant of the torsion of `C ⊗_S R`.
-/

universe u v

namespace BasedChainComplex

/-- `C.IsTorsion τ`: the element `τ` of `K̄₁(R)` is the torsion `τ(C)` of the based chain complex
`C` over the ring `R`: there are simple complexes `E` and `F` and a chain isomorphism
`f : E ≅ C ⊕ F`, onto the sum with the bases of `C` and `F` combined and of equal ranks in every
degree, whose torsion `τ(f)` is `τ`.
See more: Ranicki, Algebraic and Geometric Surgery, Definition 8.10; Lück, A Basic Introduction to
Surgery Theory, §2.2; Nicolaescu, Notes on the Reidemeister Torsion, Definition 1.4
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.349.
See more: Ranicki, Algebraic and Geometric Surgery, Definition 8.10; Lück, A Basic Introduction to
Surgery Theory, §2.2; Nicolaescu, Notes on the Reidemeister Torsion, Definition 1.4
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.350.
See more: Ranicki, Algebraic and Geometric Surgery, Definition 8.10; Lück, A Basic Introduction to
Surgery Theory, §2.2; Nicolaescu, Notes on the Reidemeister Torsion, Definition 1.4
Convention: `K̄₁(R)` is written multiplicatively; any ring, the equality of the ranks of `E` and `C ⊕ F` being asked for where a standard treatment assumes invariant basis number; a relation, which holds for at most one `τ` and only for acyclic `C`. -/
def IsTorsion {R : Type u} [Ring R] (C : BasedChainComplex R)
    (τ : AlgebraicKTheory.ReducedK₁ R) : Prop :=
  ∃ s : C.SimpleStabilization, isoTorsion s.iso s.rank_eq = τ

/-- `C.IsReidemeisterTorsion f Δ`: the class `Δ` in `Rˣ/±1` is the Reidemeister torsion
`Δ_R(C)` of the based chain complex `C` over the ring `S` with respect to the ring homomorphism
`f : S → R` into a commutative ring: `Δ` is the determinant `det τ(C ⊗_S R)` of the torsion of
the based complex `C ⊗_S R`.
See more: Mnev, Lecture notes on torsions, arXiv:1406.3705, §5.1
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.361.
See more: Mnev, Lecture notes on torsions, arXiv:1406.3705, §5.1
Convention: a relation, which holds for at most one `Δ` and only if `C ⊗_S R` is acyclic. -/
def IsReidemeisterTorsion {S : Type v} [Ring S] {R : Type u} [CommRing R]
    (C : BasedChainComplex S) (f : S →+* R) (Δ : Rˣ ⧸ Subgroup.zpowers (-1 : Rˣ)) : Prop :=
  ∃ τ : AlgebraicKTheory.ReducedK₁ R,
    (C.baseChange f).IsTorsion τ ∧ AlgebraicKTheory.ReducedK₁.det R τ = Δ

end BasedChainComplex
