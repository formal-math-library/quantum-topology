/-
The Cardy condition and the reconstruction of an open-closed TQFT from its algebra.
-/
import Canon.Bordism.OpenClosed.AssociatedAlgebra

/-!
# The Cardy condition and reconstruction

* `OpenClosedTQFT.cardy_condition`: the two forms are nondegenerate and the map of the zipper
  after its adjoint is the sum over dual bases of two-sided multiplications.
* `OpenClosedTQFT.reconstruction`: every knowledgeable Frobenius algebra comes from a TQFT, which
  it determines up to monoidal isomorphism.
-/

open CategoryTheory Module

universe u

noncomputable section

namespace OpenClosedTQFT

open OpenClosedWord

/-- The Cardy condition: in an open-closed TQFT with values in vector spaces the closed and open
states are finite-dimensional with nondegenerate forms, commutative closed product and cyclic
open form, the zipper's map `ι` has a unique adjoint `ι*`, and for every basis `e` of the open
states with dual basis `e'` one has `ι (ι* a) = ∑ e j * a * e' j`.

Catalogue: qt-thm-w-cardy-condition-for-openclosed-2d-tqfts
First proved or stated (we believe): Lazaroiu (2001), On the structure of open-closed topological field theory in two dimensions; Moore–Segal (2006), D-branes and K-theory in 2D topological field theory. -/
theorem cardy_condition (k : Type u) [Field k] (Z : OpenClosedTQFT (ModuleCat.{u} k)) :
    (FiniteDimensional k (Z.obj circle) ∧ FiniteDimensional k (Z.obj interval) ∧
      (∀ c c', Z.closedMul c c' = Z.closedMul c' c) ∧
      (∀ c, (∀ c', Z.closedCounit (Z.closedMul c c') = 0) → c = 0) ∧
      (∀ a, (∀ a', Z.openCounit (Z.openMul a a') = 0) → a = 0) ∧
      ∀ a a', Z.openCounit (Z.openMul a a') = Z.openCounit (Z.openMul a' a)) ∧
    (∃! g : Z.obj interval →ₗ[k] Z.obj circle,
      ∀ a c, Z.closedCounit (Z.closedMul (g a) c) =
        Z.openCounit (Z.openMul a (Z.closedToOpen c))) ∧
    ∀ g : Z.obj interval →ₗ[k] Z.obj circle,
      (∀ a c, Z.closedCounit (Z.closedMul (g a) c) =
        Z.openCounit (Z.openMul a (Z.closedToOpen c))) →
      ∀ (n : ℕ) (e : Basis (Fin n) k (Z.obj interval)),
        ∃ e' : Basis (Fin n) k (Z.obj interval),
          (∀ i j, Z.openCounit (Z.openMul (e' i) (e j)) = if i = j then 1 else 0) ∧
            ∀ a, Z.closedToOpen (g a) = ∑ j, Z.openMul (Z.openMul (e j) a) (e' j) :=
  sorry

/-- The reconstruction theorem: the data of an open-closed TQFT in finite-dimensional vector
spaces always form a knowledgeable Frobenius algebra; every knowledgeable Frobenius algebra is,
up to isomorphism, that of some TQFT; and two TQFTs with algebras isomorphic to it are isomorphic
by a monoidal natural isomorphism.

Catalogue: qt-thm-w-reconstruction-of-an-openclosed-2d-tqft-from-a-k
First proved or stated (we believe): Alexeevski, Natanzon (2006), Noncommutative two-dimensional topological field theories and Hurwitz numbers for real algebraic curves [proof over the complex numbers]; Moore, Segal (2006), D-branes and K-theory in 2D topological field theory [algebraic structure and full proof]; Lauda, Pfeiffer (2008), Open-closed strings: Two-dimensional extended TQFTs and Frobenius algebras [full proof]. -/
theorem reconstruction (k : Type u) [Field k] :
    (∀ Z : BraidedFunctor CompactOrientedCurve (FGModuleCat.{u} k),
        ∃ K : OpenClosed.KnowledgeableAlgebra.{u, u} k,
          HasAssociatedAlgebra Z K) ∧
      ∀ K : OpenClosed.KnowledgeableAlgebra.{u, u} k,
        (∃ Z : BraidedFunctor CompactOrientedCurve (FGModuleCat.{u} k),
          HasAssociatedAlgebra Z K) ∧
          ∀ Z Z' : BraidedFunctor CompactOrientedCurve (FGModuleCat.{u} k),
            HasAssociatedAlgebra Z K →
              HasAssociatedAlgebra Z' K → Nonempty (Z ≅ Z') :=
  sorry

end OpenClosedTQFT
