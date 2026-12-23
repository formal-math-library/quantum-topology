/-
The classification of two-dimensional oriented extended topological field theories.
-/
import Canon.Bordism.BordismBicat
import Canon.CategoryTheory.Bicategory.Transformation
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricHomBicategory
import Canon.FurtherTheorems.SeparableFrobenius.Frob
import Canon.Morita.SymmetricMonoidal

/-!
# Oriented extended field theories in dimension two and separable symmetric Frobenius algebras

* `FurtherTheorems.SeparableFrobenius.exists_equivalence_symBicat_frob`: over a commutative ring `k`,
  the bicategory of symmetric monoidal homomorphisms from the oriented bordism bicategory in
  dimension two to the symmetric monoidal Morita bicategory `Morita.Alg2.symMonBicat k` is
  equivalent to the bicategory `Frob` of separable symmetric Frobenius algebras.
-/

open CategoryTheory CategoryTheory.Bicategory Morita

namespace FurtherTheorems.SeparableFrobenius

/-- Two-dimensional oriented extended topological field theories with values in the Morita
bicategory are classified by separable symmetric Frobenius algebras.  Let `k` be a commutative ring.
The bicategory of symmetric monoidal homomorphisms from the oriented bordism bicategory
`BordismB.BordismBicat 0` (closed oriented 0-manifolds, oriented 1-dimensional bordisms between
them and classes of oriented 2-dimensional bordisms with corners between those, under disjoint
union) to the symmetric monoidal Morita bicategory (`k`-algebras, bimodules and maps of bimodules
under the tensor product over `k`), of symmetric monoidal transformations and of symmetric monoidal
modifications is equivalent to the bicategory `Frob k` of separable symmetric Frobenius algebras,
Morita contexts `f` with `f_* e_A = e_B` and `f_* λ_A = λ_B`, and isomorphisms of Morita contexts.

Catalogue: qt-thm-w-part-tqft-2d-extended-1
Convention: the source builds Bord_2 from chosen collars; here it is `BordismB.BordismBicat 0`, where a bordism carries collars as part of its data. -/
theorem exists_equivalence_symBicat_frob.{u} (k : Type u) [CommRing k] :
    ∃ Φ : Pseudofunctor
        (SymmetricMonoidalHomomorphism (BordismB.BordismBicat 0) (Alg2.symMonBicat k)) (Frob k),
      Φ.IsEquivalence :=
  sorry

end FurtherTheorems.SeparableFrobenius
