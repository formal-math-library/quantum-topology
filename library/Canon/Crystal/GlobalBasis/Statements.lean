/-
Kashiwara's global bases and their comparison with Lusztig's canonical bases.
-/
import Canon.Crystal.Lattice
import Canon.Crystal.GlobalBasis
import Canon.Crystal.IntegralGlobalBasis
import Mathlib.FieldTheory.RatFunc.Valuation

/-!
# Global bases: statements
-/

namespace QuantumGroup

open scoped Pointwise

open scoped Classical in
/-- Kashiwara's theorem on global bases, for the quantum group of a Cartan datum over `ℚ(q)`,
with `A = ℚ[q, q⁻¹]`.  The modules are the integrable highest weight modules `V(lam)` of the
dominant weights `lam` of a weight lattice `W` of the Cartan datum, for every such lattice.

1. The triple formed by the `A`-form of the negative part, the crystal lattice `L(∞)` and its
   image under the bar involution is balanced; so is, for every dominant weight `lam`, the triple
   formed by the `A`-form of `V(lam)`, the crystal lattice `L(lam)` and its image under the bar
   involution of `V(lam)`.  In both cases the image of the crystal lattice under the bar
   involution is stable under the ring `A_∞` of the rational functions regular at `q = ∞`, which
   is the valuation ring of the place at infinity of `ℚ(q)`.
2. There is a family `G(b)`, `b` in `B(∞)`, of elements of `L(∞)` in which `G(b)` is the only
   element of the `A`-form in `L(∞)` that is fixed by the bar involution and has class `b` in
   `L(∞) / q L(∞)`.  Its members are the members of the lower global basis of the negative part,
   and the family is a basis of the `A`-form over `A` and a basis of the negative part over
   `ℚ(q)`.  In the same way, for every dominant weight `lam`, there is a family `G(b)`, `b` in
   `B(lam)`, of elements of `L(lam)` in which `G(b)` is the only element of the `A`-form of
   `V(lam)` in `L(lam)` that is fixed by the bar involution and has class `b` in
   `L(lam) / q L(lam)`.  Its members are the members of the lower global basis of `V(lam)`, and
   the family is a basis of the `A`-form of `V(lam)` over `A` and a basis of `V(lam)` over `ℚ(q)`.

Catalogue: qt-thm-newst-030
First proved or stated (we believe): Kashiwara (1991), On crystal bases of the q-analogue of universal enveloping algebras. -/
theorem global_basis_existence {I : Type*} (C : CartanDatum I) :
    Crystal.IsBalanced
        (Subalgebra.toSubmodule (LusztigAlgebraB.rationalForm C)).toAddSubgroup
        (LusztigAlgebraB.crystalLattice C)
        (AddSubgroup.map (LusztigAlgebraB.bar C).toAddMonoidHom
          (LusztigAlgebraB.crystalLattice C).toAddSubgroup) ∧
      (∀ c ∈ (RatFunc.inftyValuation ℚ).valuationSubring,
        ∀ x ∈ LusztigAlgebraB.crystalLattice C,
          c • LusztigAlgebraB.bar C x ∈ AddSubgroup.map (LusztigAlgebraB.bar C).toAddMonoidHom
            (LusztigAlgebraB.crystalLattice C).toAddSubgroup) ∧
      (∃ G : LusztigAlgebraB.crystal C → LusztigAlgebraB.crystalLattice C,
        (∀ b : LusztigAlgebraB.crystal C,
          ((G b : LusztigAlgebraB C) ∈ LusztigAlgebraB.rationalForm C ∧
              LusztigAlgebraB.bar C (G b) = G b ∧ Submodule.Quotient.mk (G b) = b.1) ∧
            ∀ G' : LusztigAlgebraB.crystalLattice C,
              (G' : LusztigAlgebraB C) ∈ LusztigAlgebraB.rationalForm C →
                LusztigAlgebraB.bar C G' = G' → Submodule.Quotient.mk G' = b.1 → G' = G b) ∧
          Set.range (fun b => (G b : LusztigAlgebraB C)) = LusztigAlgebraB.globalBasis C ∧
          LinearIndependent (laurentSubalgebra ℚ ℚ) (fun b => (G b : LusztigAlgebraB C)) ∧
          Submodule.span (laurentSubalgebra ℚ ℚ) (Set.range fun b => (G b : LusztigAlgebraB C)) =
            Subalgebra.toSubmodule (LusztigAlgebraB.rationalForm C) ∧
          LinearIndependent (RatFunc ℚ) (fun b => (G b : LusztigAlgebraB C)) ∧
          Submodule.span (RatFunc ℚ) (Set.range fun b => (G b : LusztigAlgebraB C)) = ⊤) ∧
      ∀ (P : Type*) [AddCommGroup P] (W : WeightLattice C P) (lam : P) (hlam : W.IsDominant lam),
        Crystal.IsBalanced
            (IntegrableModule.rationalForm W lam hlam).toAddSubgroup
            (IntegrableModule.crystalLattice W lam hlam)
            (AddSubgroup.map (IntegrableModule.bar W lam hlam)
              (IntegrableModule.crystalLattice W lam hlam).toAddSubgroup) ∧
          (∀ c ∈ (RatFunc.inftyValuation ℚ).valuationSubring,
            ∀ x ∈ IntegrableModule.crystalLattice W lam hlam,
              c • IntegrableModule.bar W lam hlam x ∈
                AddSubgroup.map (IntegrableModule.bar W lam hlam)
                  (IntegrableModule.crystalLattice W lam hlam).toAddSubgroup) ∧
          ∃ G : IntegrableModule.crystal W lam hlam → IntegrableModule.crystalLattice W lam hlam,
            (∀ b : IntegrableModule.crystal W lam hlam,
              ((G b : IntegrableModule W lam hlam) ∈ IntegrableModule.rationalForm W lam hlam ∧
                  IntegrableModule.bar W lam hlam (G b) = G b ∧
                  Submodule.Quotient.mk (G b) = b.1) ∧
                ∀ G' : IntegrableModule.crystalLattice W lam hlam,
                  (G' : IntegrableModule W lam hlam) ∈ IntegrableModule.rationalForm W lam hlam →
                    IntegrableModule.bar W lam hlam G' = G' →
                      Submodule.Quotient.mk G' = b.1 → G' = G b) ∧
              Set.range (fun b => (G b : IntegrableModule W lam hlam)) =
                IntegrableModule.globalBasis W lam hlam ∧
              LinearIndependent (laurentSubalgebra ℚ ℚ)
                (fun b => (G b : IntegrableModule W lam hlam)) ∧
              Submodule.span (laurentSubalgebra ℚ ℚ)
                  (Set.range fun b => (G b : IntegrableModule W lam hlam)) =
                IntegrableModule.rationalForm W lam hlam ∧
              LinearIndependent (RatFunc ℚ) (fun b => (G b : IntegrableModule W lam hlam)) ∧
              Submodule.span (RatFunc ℚ)
                  (Set.range fun b => (G b : IntegrableModule W lam hlam)) = ⊤ :=
  sorry

/-- The comparison theorem of Grojnowski and Lusztig.  For the quantum group of a Cartan datum
over `ℚ(q)`, Lusztig's canonical basis of the negative part is the same set as Kashiwara's global
crystal basis; and for every weight lattice `W` of the Cartan datum and every dominant weight
`lam` of `W`, Lusztig's canonical basis of the integrable highest weight module `V(lam)` is the
same set as Kashiwara's lower global basis of `V(lam)`.

Lusztig also defines the canonical basis by perverse sheaves on spaces of representations of a
quiver.  For the Cartan datum of a finite graph without loops, the theorem
`ComparisonTheorems.GeometricCanonicalBasis.geometricBasis_eq_canonicalBasis` says that this geometric
basis is the canonical basis used here.

Catalogue: qt-thm-newst-031
First proved or stated (we believe): Lusztig (1990), Canonical bases arising from quantized enveloping algebras II [simply laced finite types]; Grojnowski, Lusztig (1993), A comparison of bases of quantized enveloping algebras [symmetric data]; Ma, Shoji, Zhou (2024), Foldings of KLR algebras [symmetrizable data]. -/
theorem canonical_basis_eq_global_basis {I : Type*} (C : CartanDatum I) :
    LusztigAlgebraB.canonicalBasis C = LusztigAlgebraB.integralGlobalBasis C ∧
      ∀ (P : Type*) [AddCommGroup P] (W : WeightLattice C P) (lam : P) (hlam : W.IsDominant lam),
        IntegrableModule.canonicalBasis W lam hlam = IntegrableModule.globalBasis W lam hlam :=
  sorry

end QuantumGroup
