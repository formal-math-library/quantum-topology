/-
The symmetric monoidal equivalence from the Moore model to the unoriented bordism bicategory.
-/
import Canon.Bordism.Unoriented.BordismBicat
import Canon.Bridge.Proofs.Bord2.Geometry.UnorientedBiequivalence
import Canon.Bridge.Proofs.Bord2.Geometry.UnorientedCores
import Canon.Bridge.Proofs.Bord2.Geometry.UnorientedTight
import Canon.Bridge.Proofs.SymmetricMonoidal.Hom.Companions
import Canon.Bridge.Proofs.SymmetricMonoidal.Structure
import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.Equivalence

/-!
# The Moore model without signs is the unoriented bordism bicategory

The slab functor with the comparison of disjoint unions is a symmetric monoidal homomorphism from
the Moore model with signs of any kind to the unoriented bordism bicategory of dimension two.  For
one sign it is an equivalence.

## Main definitions

* `Bridge.Bord2.Unsigned.homomorphism`: the homomorphism.

## Main results

* `Bridge.Bord2.Unsigned.comparison_isCoherent`: the comparison is coherent.
* `Bridge.Bord2.Unsigned.exists_isEquivalence`: the equivalence.
-/

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

noncomputable section

namespace Bridge.Bord2.Unsigned

open Canon Canon.Bridge Unoriented Unoriented.CobBicat BordismPoints
open SymmetricMonoidalBicategoryData

variable {ε : Type} [InvolutiveNeg ε]

/-- The comparison of the two disjoint unions is coherent. -/
theorem comparison_isCoherent : (comparison (ε := ε)).IsCoherent where
  chi_canonical f g _ _ := isCanonical_chiNat f g
  assoc_app a b c := comparison_assoc a b c
  left_app a := comparison_left a
  right_app a := comparison_right a
  braid_app a b := comparison_braid a b
  assoc_core f g h := comparison_assoc_core f g h
  left_core f := comparison_left_core f
  right_core f := comparison_right_core f
  braid_core f g := comparison_braid_core f g

/-- The slab functor as a symmetric monoidal homomorphism. -/
def homomorphism :
    @Canon.SymmetricMonoidalHomomorphism (BordismPoints ε) _ _ (CobBicat 0) _
      (companionsData (symMonCompanions 0)) :=
  comparison_isCoherent.homomorphism

/-- For one sign the Moore model has an equivalence of symmetric monoidal bicategories to the
unoriented bordism bicategory. -/
theorem exists_isEquivalence [Unique ε] :
    letI := symMon (BordismBicat 0)
    ∃ W : Canon.SymmetricMonoidalHomomorphism (BordismPoints ε) (BordismBicat 0).carrier,
      W.IsEquivalence := by
  letI := symMon (BordismBicat 0)
  exact ⟨homomorphism, isBiequivalence_unorientedSlabFunctor⟩

end Bridge.Bord2.Unsigned
