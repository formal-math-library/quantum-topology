/-
The unit of a symmetric monoidal bicategory as a constant symmetric monoidal homomorphism.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricHomomorphism
import Canon.Lemmas.ComplementaryLemmas.UnitHomomorphism.Constant
import Canon.Lemmas.ComplementaryLemmas.UnitHomomorphism.Loop
import Canon.Lemmas.ComplementaryLemmas.UnitHomomorphism.UnitCells
import Canon.Lemmas.FurtherTheory.Bicategory.ReplacedTensor

/-!
# The constant homomorphism at the unit

Let `C` be a symmetric monoidal bicategory with unit object `I`.  Every symmetric monoidal category
`D` has a symmetric monoidal homomorphism to `C` that takes all objects to `I` and all morphisms to
the identity, with the left unitor `I ⊗ I ⟶ I` as comparison of tensor products and the identity as
comparison of units.

The cells of `C` at copies of `I` need not be identities: they are elements of the abelian group of
invertible 2-cells from `𝟙 I` to itself.  The proof goes through the symmetric monoidal bicategory
with one object, one 1-cell and this group of 2-cells.

## Main definitions

* `ComplementaryLemmas.UnitHomomorphism.unitHomomorphism D C`: this homomorphism.
-/

universe w v u v₀ u₀

open CategoryTheory Bicategory DiscDeloop
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace ComplementaryLemmas.UnitHomomorphism

variable (D : Type u₀) [Category.{v₀} D] [MonoidalCategory D] [SymmetricCategory D]

/-- The cells of the constant homomorphism to a bicategory with one object and one 1-cell. -/
def constantSymmetricData {K : Type w} [AddCommGroup K] (p s : K) :
    SymmetricMonoidalHomomorphismData (LocallyDiscrete.symMonBicat D).symmetric
      (pointSymmetric K p s).symmetric where
  toBraidedMonoidalHomomorphismData := constantBraidedData D p s
  sha1 := constantBraidedData_sha1 D p s

variable (C : SymMonBicat.{w, v, u})

/-- The pentagonator at the unit. -/
def unitPentagonator : Loops C.monoidal.tensorUnit.unit :=
  (exists_loop C.sylleptic).choose

/-- The second hexagonator at the unit. -/
def unitHexagonator : Loops C.monoidal.tensorUnit.unit :=
  (exists_loop C.sylleptic).choose_spec.choose

/-- The symmetric monoidal cells of the loops at the unit. -/
def loopSymmetricData : SymmetricMonoidalHomomorphismData
    (pointSymmetric (Loops C.monoidal.tensorUnit.unit) (unitPentagonator C)
      (unitHexagonator C)).symmetric C.symmetric where
  toBraidedMonoidalHomomorphismData :=
    loopBraidedData C.sylleptic.toBraidedMonoidalBicategory (unitPentagonator C) (unitHexagonator C)
  sha1 := (exists_loop C.sylleptic).choose_spec.choose_spec.2.2.2

/-- The cells of the constant homomorphism at the unit, with the unitor as comparison of tensor
products. -/
def unitData : BraidedMonoidalHomomorphismData
    (LocallyDiscrete.symMonBicat D).sylleptic.toBraidedMonoidalBicategory
    C.sylleptic.toBraidedMonoidalBicategory :=
  (SymBicatComp.compBraided (constantSymmetricData D _ _) (loopSymmetricData C)).replaceTensor
    (fun _ _ => C.monoidal.tensorUnit.lApp C.monoidal.tensorUnit.unit) fun _ _ => ρ_ _

/-- The cells satisfy (HTA1). -/
theorem unitData_hta1 : (unitData D C).toMonoidalHomomorphismData.HTA1
    (LocallyDiscrete.symMonBicat D).monoidal C.monoidal :=
  MonoidalHomomorphismData.replaceTensor_hta1 _ _ _
    (MonoidalHomomorphismData.compMonoidal_hta1
      (constantSymmetricData D _ _).toMonoidalHomomorphismData
      (loopSymmetricData C).toMonoidalHomomorphismData (constantData_hta1 D _)
      (exists_loop C.sylleptic).choose_spec.choose_spec.1)

/-- The cells have unit cells for which the comparison of units is an identity. -/
theorem exists_unitData_unitCells :
    ∃ (γ : ∀ X, TensorComparison.LeftUnitCell
        (U := (LocallyDiscrete.symMonBicat D).monoidal.tensorUnit) (U' := C.monoidal.tensorUnit)
        (unitData D C).χ.hom (𝟙 C.monoidal.tensorUnit.unit) X)
      (δ : ∀ X, TensorComparison.RightUnitCell
        (unitData D C).χ.hom (𝟙 C.monoidal.tensorUnit.unit) X),
      TensorComparison.LeftUnitCellNatural (unitData D C).χ.hom (𝟙 C.monoidal.tensorUnit.unit) γ ∧
      TensorComparison.RightUnitCellNatural (unitData D C).χ.hom (𝟙 C.monoidal.tensorUnit.unit) δ ∧
      TensorComparison.HTA2 (unitData D C).χ.hom (𝟙 C.monoidal.tensorUnit.unit) (unitData D C).ω γ δ
        (LocallyDiscrete.symMonBicat D).monoidal.twoUnitors C.monoidal.twoUnitors :=
  exists_unitCells (MB := (LocallyDiscrete.symMonBicat D).monoidal)
    (MB' := C.monoidal) (unitData D C).χ (unitData D C).ω (unitData D C).ω_naturality
    (unitData_hta1 D C) (Bicategory.Equivalence.id C.monoidal.tensorUnit.unit)
    (whiskerRightIso
      (C.monoidal.tensorIdIso C.monoidal.tensorUnit.unit C.monoidal.tensorUnit.unit) _ ≪≫
        λ_ _ ≪≫ ρ_ _ ≪≫ C.monoidal.twoUnitors.unitorsIso)

/-- **The constant homomorphism at the unit object** of a symmetric monoidal bicategory. -/
def unitHomomorphism : SymmetricMonoidalHomomorphism (LocallyDiscrete.symMonBicat D) C where
  toPseudofunctor := (unitData D C).toPseudofunctor
  χ := (unitData D C).χ
  ι := Bicategory.Equivalence.id C.monoidal.tensorUnit.unit
  ω := (unitData D C).ω
  ω_naturality := (unitData D C).ω_naturality
  γ := (exists_unitData_unitCells D C).choose
  γ_naturality := (exists_unitData_unitCells D C).choose_spec.choose_spec.1
  δ := (exists_unitData_unitCells D C).choose_spec.choose
  δ_naturality := (exists_unitData_unitCells D C).choose_spec.choose_spec.2.1
  u := (unitData D C).u
  u_naturality := (unitData D C).u_naturality
  hta1 := unitData_hta1 D C
  hta2 := (exists_unitData_unitCells D C).choose_spec.choose_spec.2.2
  bha1 := BraidedMonoidalHomomorphismData.replaceTensor_bha1 _ _ _
    (SymBicatComp.compBraided_bha1 (constantSymmetricData D _ _) (loopSymmetricData C)
      (constantBraidedData_bha1 D _ _) (exists_loop C.sylleptic).choose_spec.choose_spec.2.1)
  bha2 := BraidedMonoidalHomomorphismData.replaceTensor_bha2 _ _ _
    (SymBicatComp.compBraided_bha2 (constantSymmetricData D _ _) (loopSymmetricData C)
      (constantBraidedData_bha2 D _ _) (exists_loop C.sylleptic).choose_spec.choose_spec.2.2.1)
  sha1 := replaceTensor_sha1 (Sy := (LocallyDiscrete.symMonBicat D).sylleptic)
    (Sy' := C.sylleptic) _ _ _
    (SymBicatComp.law_sha1 (constantSymmetricData D _ _) (loopSymmetricData C))

variable {D}

/-- The homomorphism takes every object to the unit. -/
@[simp] theorem unitHomomorphism_obj (X : LocallyDiscrete D) :
    (unitHomomorphism D C).obj X = C.monoidal.tensorUnit.unit := rfl

/-- The homomorphism takes every morphism to the identity of the unit. -/
@[simp] theorem unitHomomorphism_map {X Y : LocallyDiscrete D} (f : X ⟶ Y) :
    (unitHomomorphism D C).map f = 𝟙 C.monoidal.tensorUnit.unit := rfl

/-- The comparison of tensor products is the left unitor of the unit. -/
@[simp] theorem unitHomomorphism_χ (X Y : LocallyDiscrete D) :
    (unitHomomorphism D C).χ.hom.app (X, Y) =
      C.monoidal.tensorUnit.lApp C.monoidal.tensorUnit.unit := rfl

/-- The comparison of units is an identity. -/
@[simp] theorem unitHomomorphism_ι :
    (unitHomomorphism D C).ι.hom = 𝟙 C.monoidal.tensorUnit.unit := rfl

end ComplementaryLemmas.UnitHomomorphism
