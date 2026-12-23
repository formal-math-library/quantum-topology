/-
The graded Lie algebra of homology cylinders: the theorem of Cheptea, Habiro and Massuyeau.
-/
import Canon.FiniteTypeFoundations.CylinderLie.YValueImage
import Canon.FiniteTypeFoundations.CylinderLie.YFiltration
import Canon.FiniteTypeFoundations.SymplecticJacobi.Matching
import Canon.FiniteTypeFoundations.SymplecticJacobi.Phi
import Canon.FurtherTheorems.CylinderLieRing
import Canon.StrandChord.Associator
import Canon.StrandChord.Completion
import Mathlib.Algebra.Lie.BaseChange

/-!
# The Lie algebra of homology cylinders

The LMO invariant identifies the rational graded Lie algebra of the Y-filtration of homology
cylinders with the connected symplectic Jacobi diagrams.
-/

open FurtherTheorems StrandChord
open scoped TensorProduct

namespace FiniteTypeFoundations.CylinderLie

/-- **The rational graded Lie algebra of homology cylinders is that of connected symplectic Jacobi
diagrams.**  For `g ≥ 0` and a Drinfeld associator `Φ`: every homology cylinder over `F_g` is
`Y₁`-equivalent to the product; the `Y_k`-equivalences form a filtration of the monoid `C`, so
that the quotients are groups; the sum `L = Gr^Y C` of the groups `C[k]/Y_{k+1}` is a graded Lie
ring, whose bracket the commutators of cylinders induce, `cl k M` being the class of `M ∈ C[k]`;
there is one intersection form `ω` on `H_ℚ`, and each cylinder has one series `Z̃^Y`, carried to
`H_ℚ` by `χ⁻¹ ∘ s ∘ φ`.  For `k ≥ 1` and `M ∈ C[k]` that series is (i) the empty diagram plus terms
of internal degree at least `k`, (ii) connected in degree `k`, (iii) in that degree the same for
cylinders of `C[k]` that are `Y_{k+1}`-equivalent, and (iv) these degree-`k` terms give an
isomorphism of graded Lie algebras from `Gr^Y C ⊗ ℚ` onto `A^c(H_ℚ)` with the bracket
`[D, E] = D ⋆ E - E ⋆ D`.  This bracket is the sum over the matchings of odd size `n` with the
weights `2^(1-n)`; of two trees it is the sum of the single contractions up to diagrams with loops.

Catalogue: qt-thm-w-rational-y-graded-lie-algebra-of-homology-cylind
Convention: the associator is rational and group-like; the sum over the degrees `k ≥ 1` is a direct sum and the isomorphism respects them by its values on the classes; the first factor of a product lies below; topological cylinders over the model surface with its standard meridians and parallels.
First proved or stated (we believe): Cheptea, Habiro, Massuyeau (2007), A functorial LMO invariant for Lagrangian cobordisms; Habiro, Massuyeau (2007), Symplectic Jacobi diagrams and the Lie algebra of homology cylinders [symplectic form, published 2009]; Goussarov (1999), Finite type invariants and n-equivalence of 3-manifolds [Y-filtration groups, also Habiro 2000]. -/
theorem exists_rationalGr_equiv_connected (Φ : CompletedChordAlgebra ℚ (Fin 3))
    (hΦ : IsAssociator ℚ Φ) (hgrp : IsGroupLike Φ) (g : ℕ) :
    (∀ x : Cylinder g, x ∈ yTerm g 1) ∧
    ∃ (T : CongruenceFiltration (Cylinder g)) (L : Type 1) (_ : LieRing L)
      (cl : ∀ k : ℕ+, yTerm g k → L)
      (ω : RationalHomology g →ₗ[ℚ] RationalHomology g →ₗ[ℚ] ℚ)
      (Z : Cylinder g → SymplecticJacobi.Series (RationalHomology g)),
      IsYFiltration T ∧ IsCylinderLieRing cl ∧
      IsIntersectionForm ω ∧ (∀ ω', IsIntersectionForm ω' → ω' = ω) ∧
      (∀ (x : Cylinder g) (s : SymplecticJacobi.Series (RationalHomology g)),
        IsYValueImage
            (SymplecticJacobi.Series.chiInverseSPhi ω rationalMeridian rationalParallel) Φ x s ↔
          s = Z x) ∧
      (∀ (a m b m' : ℕ) (D : Jacobi.Diagram (Fin a) (Fin m)) (c : Fin m → RationalHomology g)
          (E : Jacobi.Diagram (Fin b) (Fin m')) (d : Fin m' → RationalHomology g),
        SymplecticJacobi.Space.bracket ω (SymplecticJacobi.Space.ofFin D c)
            (SymplecticJacobi.Space.ofFin E d) =
          ∑ n ∈ Finset.range (m + 1) with Odd n,
            ((2 : ℚ) / 2 ^ n) • SymplecticJacobi.Space.matchingSum ω n D c E d) ∧
      (∀ (a b : ℕ) (D : Jacobi.Diagram (Fin a) (Fin (a + 2)))
          (c : Fin (a + 2) → RationalHomology g) (E : Jacobi.Diagram (Fin b) (Fin (b + 2)))
          (d : Fin (b + 2) → RationalHomology g), D.Connected → E.Connected →
        SymplecticJacobi.Space.bracket ω (SymplecticJacobi.Space.ofFin D c)
              (SymplecticJacobi.Space.ofFin E d) -
            SymplecticJacobi.Space.matchingSum ω 1 D c E d ∈
          SymplecticJacobi.Space.loopPart (RationalHomology g) (a + b)) ∧
      (∀ (k : ℕ+) (x : Cylinder g), x ∈ yTerm g k →
        (((Z x).component 0 = SymplecticJacobi.Space.emptyDiagram (RationalHomology g)) ∧
          ∀ j : ℕ, 1 ≤ j → j < (k : ℕ) → (Z x).component j = 0) ∧
        (Z x).component k ∈ SymplecticJacobi.Space.connectedPart (RationalHomology g) k ∧
        ∀ y ∈ yTerm g k, YEquivalent ((k : ℕ) + 1) x y →
          (Z x).component k = (Z y).component k) ∧
      ∃ e : ℚ ⊗[ℤ] L ≃ₗ[ℚ] SymplecticJacobi.Space.connected (RationalHomology g),
        (∀ (k : ℕ+) (x : yTerm g k),
          (e (1 ⊗ₜ cl k x) : SymplecticJacobi.Space (RationalHomology g)) = (Z x).component k) ∧
        ∀ a b : ℚ ⊗[ℤ] L, (e ⁅a, b⁆ : SymplecticJacobi.Space (RationalHomology g)) =
          SymplecticJacobi.Space.bracket ω (e a : SymplecticJacobi.Space (RationalHomology g))
            (e b : SymplecticJacobi.Space (RationalHomology g)) :=
  sorry

end FiniteTypeFoundations.CylinderLie
