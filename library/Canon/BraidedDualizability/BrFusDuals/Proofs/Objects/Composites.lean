import Canon.BraidedDualizability.BrFusDuals.Proofs.Objects.UnitProducts
import Canon.BraidedDualizability.CentralAdjunction.Proofs.CompositeBack
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.UnitLaw.Left
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.UnitLaw.Right

/-!
# Composites with restricted identities

An identity algebra restricted along a braided functor composes with an algebra to that algebra
restricted along the same functor.

## Main results

* `BraidedDualizability.Objects.exists_composite_source`, `exists_composite_target`
-/

open CategoryTheory Limits MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
open Canon.Bridge.PrTensorCells PrTensor

namespace BraidedDualizability.Objects

universe u

variable {k : Type u} [Field k] {X P B : BrTensCat k}

attribute [local instance] brBraided

/-- The tensor product of a translated tensor category is additive. -/
local instance (E : CentralAlg X B) : MonoidalPreadditive (alg E).carrier :=
  (alg E).monoidalPreadditive

/-- The tensor product of a translated tensor category is linear. -/
local instance (E : CentralAlg X B) : MonoidalLinear k (alg E).carrier :=
  (alg E).monoidalLinear

/-- A restricted identity followed by an algebra is that algebra restricted on the first side. -/
theorem exists_composite_source (H : (br X).carrier ⥤ (br P).carrier) [H.Braided]
    (hH : Canon.IsCocontinuousLinear k H) (E : CentralAlg P B)
    {s : Canon.CentralStructure k (br X).carrier (br B).carrier (alg E).toTensorCat.carrier}
    (e : CentralStructureIso (restrictSource (alg E) H hH).central s) :
    Nonempty (CentralAlg.Composite (algBack (restrictSource (Canon.CentralAlgebra.id (br P)) H hH))
      E (algBack (Canon.CentralAlgebra.mk (alg E).toTensorCat s))) :=
  ⟨compositeBack (CentralStructureIso.compositionTarget
    (e.trans (algBackIso (Canon.CentralAlgebra.mk (alg E).toTensorCat s)).symm)
    (CentralStructureIso.compositionFst
      (algBackIso (restrictSource (Canon.CentralAlgebra.id (br P)) H hH)).symm
      (compositionRestrictSource H (Canon.CentralAlgebraComposition.leftUnit (C := alg E)) hH)))⟩

/-- An algebra followed by a restricted identity is that algebra restricted on the second side. -/
theorem exists_composite_target (H : (br X).carrier ⥤ (br P).carrier) [H.Braided]
    (hH : Canon.IsCocontinuousLinear k H) (E : CentralAlg B P)
    {s : Canon.CentralStructure k (br B).carrier (br X).carrier (alg E).toTensorCat.carrier}
    (e : CentralStructureIso (restrictTarget (alg E) H hH).central s) :
    Nonempty (CentralAlg.Composite E
      (algBack (restrictTarget (Canon.CentralAlgebra.id (br P)) H hH))
      (algBack (Canon.CentralAlgebra.mk (alg E).toTensorCat s))) :=
  ⟨compositeBack (CentralStructureIso.compositionTarget
    (e.trans (algBackIso (Canon.CentralAlgebra.mk (alg E).toTensorCat s)).symm)
    (CentralStructureIso.compositionSnd
      (algBackIso (restrictTarget (Canon.CentralAlgebra.id (br P)) H hH)).symm
      (compositionRestrictTarget H (Canon.CentralAlgebraComposition.rightUnit (C := alg E)) hH)))⟩

end BraidedDualizability.Objects
