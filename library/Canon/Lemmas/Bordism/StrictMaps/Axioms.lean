/-
The axioms of a symmetric monoidal homomorphism, for a strict homomorphism.
-/
import Canon.Lemmas.Bordism.StrictMaps.Cells
import Canon.Lemmas.Bordism.StrictMaps.StructureCells
import Canon.Lemmas.Bicategory.IdentitySymmetricHomomorphism

/-!
# The axioms of a strict homomorphism

Both sides of each axiom are those of the identity homomorphism of the target at the values, once
the structure 2-cells of the source are replaced by their values.

## Main results

* `BordismB.StrictMaps.hta1`, `BordismB.StrictMaps.hta2`: the monoidal axioms.
* `BordismB.StrictMaps.bha1`, `BordismB.StrictMaps.bha2`: the braided axioms.
* `BordismB.StrictMaps.sha1`: the sylleptic axiom.
-/

open CategoryTheory Bicategory

open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

universe w₁ v₁ u₁ w₂ v₂ u₂

noncomputable section

namespace BordismB.StrictMaps

open BordismPresentation.Universal BicategoryCells

variable {M : SymMonBicat.{w₁, v₁, u₁}} {N : SymMonBicat.{w₂, v₂, u₂}} {F : StrictPseudofunctor M N}
  (K : MonoidalCells N M F.obj F.map F.map₂) (V : ∀ x, ObjVal F x)

set_option maxHeartbeats 6400000 in
-- each value is abstracted from a large goal
/-- A strict homomorphism satisfies the axiom (HTA1). -/
theorem hta1 :
    TensorComparison.HTA1 (tensorComparison K V).hom (omegaCell K V) M.monoidal.pentagonator
      N.monoidal.pentagonator := by
  intro x y z t
  dsimp +instances only [TensorComparison.hta1Left, TensorComparison.hta1Right,
    TensorComparison.hta1Source, TensorComparison.hta1Target, TensorComparison.ωFig,
    TensorComparison.χApp, TensorComparison.χNat, Pseudofunctor.mapComp₃, pseudofunctor_map₂]
  dsimp +instances only [omegaCell, comp_pseudofunctor_obj, prod_pseudofunctor_obj,
    pseudofunctor_obj, pseudofunctor_map, pseudofunctor_mapId, pseudofunctor_mapComp,
    tensorComparison_app, tensorComparisonNat_tensorComparison]
  have : KnownObj K x := ⟨V x⟩
  have : KnownObj K y := ⟨V y⟩
  have : KnownObj K z := ⟨V z⟩
  have : KnownObj K t := ⟨V t⟩
  iterate 16
    generalize V _ = l
    obtain rfl : l = objOf K _ := Subsingleton.elim _ _
  iterate 12
    generalize homVal (F := F) _ _ _ = l
    obtain rfl : l = homOf K _ := Subsingleton.elim _ _
  erw [twoVal_eq (val_pentagonator K (objOf K x) (objOf K y) (objOf K z) (objOf K t))]
  exact SymBicatId.monoidalId_hta1 N.monoidal (objOf K x).1 (objOf K y).1 (objOf K z).1
    (objOf K t).1

set_option maxHeartbeats 1600000 in
-- each value is abstracted from a large goal
/-- A strict homomorphism satisfies the axiom (HTA2). -/
theorem hta2 :
    TensorComparison.HTA2 (U := M.monoidal.tensorUnit) (U' := N.monoidal.tensorUnit)
      (tensorComparison K V).hom (unitComparison K V).hom (omegaCell K V) (gammaCell K V)
      (deltaCell K V) M.monoidal.twoUnitors N.monoidal.twoUnitors := by
  intro x y
  dsimp +instances only [TensorComparison.hta2Left, TensorComparison.hta2Right,
    TensorComparison.hta2Source, TensorComparison.ωFig, TensorComparison.γFig,
    TensorComparison.δFig, TensorComparison.χApp, TensorComparison.χNat, Pseudofunctor.mapComp₃,
    pseudofunctor_map₂, pseudofunctor_map₂Iso]
  dsimp +instances only [omegaCell, gammaCell, deltaCell, unitComparison_hom,
    comp_pseudofunctor_obj, prod_pseudofunctor_obj, pseudofunctor_obj, pseudofunctor_map,
    pseudofunctor_mapId, pseudofunctor_mapComp, tensorComparison_app,
    tensorComparisonNat_tensorComparison]
  have : KnownObj K x := ⟨V x⟩
  have : KnownObj K y := ⟨V y⟩
  iterate 8
    generalize V _ = l
    obtain rfl : l = objOf K _ := Subsingleton.elim _ _
  iterate 13
    generalize homVal (F := F) _ _ _ = l
    obtain rfl : l = homOf K _ := Subsingleton.elim _ _
  erw [twoValIso_rUnitIso K (objOf K x), twoVal_hom (twoValIso_μFig K (objOf K x) (objOf K y))]
  exact SymBicatId.monoidalId_hta2 N.monoidal (objOf K x).1 (objOf K y).1

set_option maxHeartbeats 6400000 in
-- each value is abstracted from a large goal
/-- A strict homomorphism satisfies the axiom (BHA1). -/
theorem bha1 (x y z : M.carrier) :
    (TensorComparison.bha1a (tensorComparison K V).hom (omegaCell K V) (braidCell K V) x y z).hom =
      (TensorComparison.bha1b (tensorComparison K V).hom (omegaCell K V) (braidCell K V) x y
          z).hom := by
  dsimp +instances only [TensorComparison.bha1a, TensorComparison.bha1b,
    Pseudofunctor.mapComp₃, pseudofunctor_map₂Iso]
  dsimp +instances only [omegaCell, braidCell, comp_pseudofunctor_obj, prod_pseudofunctor_obj,
    pseudofunctor_obj, pseudofunctor_map, pseudofunctor_mapId, pseudofunctor_mapComp,
    tensorComparison_app, tensorComparisonNat_tensorComparison]
  have : KnownObj K x := ⟨V x⟩
  have : KnownObj K y := ⟨V y⟩
  have : KnownObj K z := ⟨V z⟩
  iterate 14
    generalize V _ = l
    obtain rfl : l = objOf K _ := Subsingleton.elim _ _
  iterate 14
    generalize homVal (F := F) _ _ _ = l
    obtain rfl : l = homOf K _ := Subsingleton.elim _ _
  erw [twoValIso_eq_symm (val_hexR K (objOf K x) (objOf K y) (objOf K z))]
  exact SymBicatId.braidedId_bha1 (Sm := N.symmetric) (objOf K x).1 (objOf K y).1 (objOf K z).1

set_option maxHeartbeats 6400000 in
-- each value is abstracted from a large goal
/-- A strict homomorphism satisfies the axiom (BHA2). -/
theorem bha2 (x y z : M.carrier) :
    (TensorComparison.bha2a (tensorComparison K V).hom (omegaCell K V) (braidCell K V) x y z).hom =
      (TensorComparison.bha2b (tensorComparison K V).hom (omegaCell K V) (braidCell K V) x y
          z).hom := by
  dsimp +instances only [TensorComparison.bha2a, TensorComparison.bha2b, TensorComparison.ωStar,
    Pseudofunctor.mapComp₃, pseudofunctor_map₂Iso]
  dsimp +instances only [omegaCell, braidCell, comp_pseudofunctor_obj, prod_pseudofunctor_obj,
    pseudofunctor_obj, pseudofunctor_map, pseudofunctor_mapId, pseudofunctor_mapComp,
    tensorComparison_app, tensorComparisonNat_tensorComparison]
  have : KnownObj K x := ⟨V x⟩
  have : KnownObj K y := ⟨V y⟩
  have : KnownObj K z := ⟨V z⟩
  iterate 14
    generalize V _ = l
    obtain rfl : l = objOf K _ := Subsingleton.elim _ _
  iterate 23
    generalize homVal (F := F) _ _ _ = l
    obtain rfl : l = homOf K _ := Subsingleton.elim _ _
  erw [twoValIso_symm (twoValIso_assocUnitIso K (objOf K x) (objOf K y) (objOf K z)),
    twoValIso_symm (twoValIso_assocUnitIso K (objOf K z) (objOf K x) (objOf K y)),
    twoValIso_symm (twoValIso_assocUnitIso K (objOf K x) (objOf K z) (objOf K y)),
    twoValIso_eq_symm (val_hexS K (objOf K x) (objOf K y) (objOf K z))]
  exact SymBicatId.braidedId_bha2 N.symmetric (objOf K x).1 (objOf K y).1 (objOf K z).1

set_option maxHeartbeats 1600000 in
-- each value is abstracted from a large goal
/-- A strict homomorphism satisfies the axiom (SHA1). -/
theorem sha1 :
    TensorComparison.SyllepsisCompatible (Sy := M.sylleptic) (Sy' := N.sylleptic)
      (tensorComparison K V).hom (braidCell K V) := by
  intro x y
  dsimp +instances only [pseudofunctor_map₂]
  dsimp +instances only [braidCell, comp_pseudofunctor_obj, prod_pseudofunctor_obj,
    pseudofunctor_obj, pseudofunctor_map, pseudofunctor_mapId, pseudofunctor_mapComp,
    tensorComparison_app, tensorComparisonNat_tensorComparison]
  have : KnownObj K x := ⟨V x⟩
  have : KnownObj K y := ⟨V y⟩
  iterate 4
    generalize V _ = l
    obtain rfl : l = objOf K _ := Subsingleton.elim _ _
  iterate 4
    generalize homVal (F := F) _ _ _ = l
    obtain rfl : l = homOf K _ := Subsingleton.elim _ _
  erw [twoVal_hom (twoValIso_fullTwistIso K (objOf K x) (objOf K y))]
  exact SymBicatId.law_sha1 N.symmetric (objOf K x).1 (objOf K y).1

end BordismB.StrictMaps
