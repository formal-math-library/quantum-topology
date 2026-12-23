/-
The cells of a strict symmetric monoidal homomorphism are modifications.
-/
import Canon.Lemmas.Bordism.StrictMaps.Cells
import Canon.Lemmas.Bordism.StrictMaps.StructureCells
import Canon.Lemmas.Bicategory.IdentitySymmetricHomomorphism

/-!
# Naturality of the cells of a strict homomorphism

The naturality squares of the cells `ω`, `γ`, `δ` and `u` are those of the identity homomorphism of
the target at the values, so the four families are modifications.
-/

open CategoryTheory Bicategory

open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

universe w₁ v₁ u₁ w₂ v₂ u₂

noncomputable section

namespace BordismB.StrictMaps

open BordismPresentation.Universal BicategoryCells

variable {M : SymMonBicat.{w₁, v₁, u₁}} {N : SymMonBicat.{w₂, v₂, u₂}} {F : StrictPseudofunctor M N}
  (K : MonoidalCells N M F.obj F.map F.map₂)

variable (V : ∀ x, ObjVal F x)

set_option maxHeartbeats 1600000 in
-- each value is abstracted from a large goal
/-- The associativity cells `ω` form a modification. -/
theorem omega_naturality :
    TensorComparison.AssocCellNatural (tensorComparison K V).hom (omegaCell K V) := by
  intro x y z x' y' z' f g h
  dsimp +instances only [Pseudofunctor.mapSquare, pseudofunctor_map₂Iso]
  dsimp +instances only [omegaCell, comp_pseudofunctor_obj, prod_pseudofunctor_obj,
    pseudofunctor_obj, pseudofunctor_map, pseudofunctor_mapId, pseudofunctor_mapComp,
    tensorComparison_app, tensorComparisonNat_tensorComparison]
  have : KnownObj K x := ⟨V x⟩
  have : KnownObj K y := ⟨V y⟩
  have : KnownObj K z := ⟨V z⟩
  have : KnownObj K x' := ⟨V x'⟩
  have : KnownObj K y' := ⟨V y'⟩
  have : KnownObj K z' := ⟨V z'⟩
  have : KnownHom K f := ⟨homVal _ _ f⟩
  have : KnownHom K g := ⟨homVal _ _ g⟩
  have : KnownHom K h := ⟨homVal _ _ h⟩
  iterate 14
    generalize V _ = l
    obtain rfl : l = objOf K _ := Subsingleton.elim _ _
  iterate 11
    generalize homVal (F := F) _ _ _ = l
    obtain rfl : l = homOf K _ := Subsingleton.elim _ _
  erw [twoValIso_eq (val_assocNat K (homOf K f) (homOf K g) (homOf K h))]
  exact SymBicatId.law_omega_naturality (S := N.monoidal.toTensorAssociator) (homOf K f).1
    (homOf K g).1 (homOf K h).1

set_option maxHeartbeats 1600000 in
-- each value is abstracted from a large goal
/-- The left unit cells `γ` form a modification. -/
theorem gamma_naturality :
    TensorComparison.LeftUnitCellNatural (U := M.monoidal.tensorUnit) (U' := N.monoidal.tensorUnit)
      (tensorComparison K V).hom (unitComparison K V).hom (gammaCell K V) := by
  intro x x' f
  dsimp +instances only [Pseudofunctor.mapSquare, pseudofunctor_map₂Iso]
  dsimp +instances only [gammaCell, unitComparison_hom, comp_pseudofunctor_obj,
    prod_pseudofunctor_obj, pseudofunctor_obj, pseudofunctor_map, pseudofunctor_mapId,
    pseudofunctor_mapComp, tensorComparison_app, tensorComparisonNat_tensorComparison]
  have : KnownObj K x := ⟨V x⟩
  have : KnownObj K x' := ⟨V x'⟩
  have : KnownHom K f := ⟨homVal _ _ f⟩
  iterate 5
    generalize V _ = l
    obtain rfl : l = objOf K _ := Subsingleton.elim _ _
  iterate 7
    generalize homVal (F := F) _ _ _ = l
    obtain rfl : l = homOf K _ := Subsingleton.elim _ _
  erw [twoValIso_eq (val_lNat K (homOf K f))]
  exact SymBicatId.law_gamma_naturality (U := N.monoidal.tensorUnit) (homOf K f).1

set_option maxHeartbeats 1600000 in
-- each value is abstracted from a large goal
/-- The right unit cells `δ` form a modification. -/
theorem delta_naturality :
    TensorComparison.RightUnitCellNatural (U := M.monoidal.tensorUnit)
      (U' := N.monoidal.tensorUnit)
      (tensorComparison K V).hom (unitComparison K V).hom (deltaCell K V) := by
  intro x x' f
  dsimp +instances only [Pseudofunctor.mapSquare, pseudofunctor_map₂Iso]
  dsimp +instances only [deltaCell, unitComparison_hom, comp_pseudofunctor_obj,
    prod_pseudofunctor_obj, pseudofunctor_obj, pseudofunctor_map, pseudofunctor_mapId,
    pseudofunctor_mapComp, tensorComparison_app, tensorComparisonNat_tensorComparison]
  have : KnownObj K x := ⟨V x⟩
  have : KnownObj K x' := ⟨V x'⟩
  have : KnownHom K f := ⟨homVal _ _ f⟩
  iterate 5
    generalize V _ = l
    obtain rfl : l = objOf K _ := Subsingleton.elim _ _
  iterate 7
    generalize homVal (F := F) _ _ _ = l
    obtain rfl : l = homOf K _ := Subsingleton.elim _ _
  erw [twoValIso_eq (val_rNat K (homOf K f))]
  exact SymBicatId.law_delta_naturality (U := N.monoidal.tensorUnit) (homOf K f).1

set_option maxHeartbeats 1600000 in
-- each value is abstracted from a large goal
/-- The braiding cells `u` form a modification. -/
theorem u_naturality :
    TensorComparison.BraidingCellNatural (tensorComparison K V).hom (braidCell K V) := by
  intro x y x' y' f g
  dsimp +instances only [Pseudofunctor.mapSquare, pseudofunctor_map₂Iso]
  dsimp +instances only [braidCell, comp_pseudofunctor_obj,
    prod_pseudofunctor_obj, pseudofunctor_obj, pseudofunctor_map, pseudofunctor_mapId,
    pseudofunctor_mapComp, tensorComparison_app, tensorComparisonNat_tensorComparison]
  have : KnownObj K x := ⟨V x⟩
  have : KnownObj K y := ⟨V y⟩
  have : KnownObj K x' := ⟨V x'⟩
  have : KnownObj K y' := ⟨V y'⟩
  have : KnownHom K f := ⟨homVal _ _ f⟩
  have : KnownHom K g := ⟨homVal _ _ g⟩
  iterate 8
    generalize V _ = l
    obtain rfl : l = objOf K _ := Subsingleton.elim _ _
  iterate 8
    generalize homVal (F := F) _ _ _ = l
    obtain rfl : l = homOf K _ := Subsingleton.elim _ _
  erw [twoValIso_eq (val_bNat K (homOf K f) (homOf K g))]
  exact SymBicatId.law_u_naturality (Sm := N.symmetric) (homOf K f).1 (homOf K g).1

end BordismB.StrictMaps
