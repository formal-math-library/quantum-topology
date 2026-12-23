import Canon.Lemmas.ClassicalLanglands.DeRham.SheafFunctor
import Canon.Lemmas.ClassicalLanglands.DeRham.TensorDifferential

/-!
# The de Rham complex of differential forms with values in a D-module

For a left `D_X`-module `M` on a smooth scheme `X` over a field `k` of characteristic zero the
sheaves `Ωʲ_{X/k} ⊗ M` over `O_X` form a complex of sheaves of vector spaces over `k`. In
coordinates its differential is `d(ω ⊗ m) = dω ⊗ m + ∑ᵢ dxᵢ ∧ ω ⊗ ∂ᵢ m`.

## Main definitions

* `ClassicalLanglands.kaehlerDeRham`: the complex, functorially in `M`.

## Main results

* `ClassicalLanglands.kaehlerDiff_tmul_coordinates`: the differential in coordinates.
* `ClassicalLanglands.kaehlerDeRhamIso`: the complex is that of the forms on vector fields.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace DerivedGeometry

namespace ClassicalLanglands

open FormsPairing
open Scheme.Modules (tensorObj tmul)

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

attribute [local instance] sectionsAlgebra

/-- The sheaf `Ωʲ_{X/k} ⊗ M` of vector spaces over `k`, for left `D_X`-modules `M`. -/
def kaehlerForms (j : ℕ) : SheafOfModules.{u} (differentialOperatorSheaf X) ⥤
    TopCat.Sheaf (ModuleCat.{u} k) X.left.toTopCat :=
  forgetAction X ⋙ (Scheme.Modules.tensorFunctor X.left).obj (X.hom.relativeDifferentialForms j) ⋙
    Scheme.Modules.toConstantScalars (R := CommRingCat.of k) (structureMap X)

variable [CharZero k] [Smooth X.hom]

/-- A section `ω ⊗ m` as the form `v ↦ ω(v) m` on vector fields. -/
def kaehlerFormsIso (j : ℕ) : kaehlerForms X j ≅ formsSheaf X j :=
  (forgetAction X).isoWhiskerLeft (Functor.isoWhiskerRight (asIso (formsTensorHom X j))
    (Scheme.Modules.toConstantScalars (R := CommRingCat.of k) (structureMap X)))

/-- The differential of `Ω_{X/k} ⊗ M`. -/
def kaehlerFormsD (j : ℕ) : kaehlerForms X j ⟶ kaehlerForms X (j + 1) :=
  (kaehlerFormsIso X j).hom ≫ formsSheafD X j ≫ (kaehlerFormsIso X (j + 1)).inv

theorem kaehlerFormsD_comp (j : ℕ) : kaehlerFormsD X j ≫ kaehlerFormsD X (j + 1) = 0 := by
  simp only [kaehlerFormsD, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc (formsSheafD X j), formsSheafD_comp]
  simp

/-- The complex `Ω_{X/k} ⊗ M` in degrees `0, 1, …`. -/
def kaehlerDeRhamNat : SheafOfModules.{u} (differentialOperatorSheaf X) ⥤
    CochainComplex (TopCat.Sheaf (ModuleCat.{u} k) X.left.toTopCat) ℕ :=
  (CochainComplex.of (kaehlerForms X) (kaehlerFormsD X) (kaehlerFormsD_comp X)).asFunctor

/-- The de Rham complex `Ω_{X/k} ⊗ M` of a left `D_X`-module `M`, with `Ωʲ_{X/k} ⊗ M` in degree `j`,
as a bounded below complex of sheaves of vector spaces over `k`. -/
def kaehlerDeRham : SheafOfModules.{u} (differentialOperatorSheaf X) ⥤
    CochainComplex.Plus (TopCat.Sheaf (ModuleCat.{u} k) X.left.toTopCat) :=
  ObjectProperty.lift _ (kaehlerDeRhamNat X ⋙ ComplexShape.embeddingUpNat.extendFunctor _) fun M =>
    ⟨0, inferInstanceAs (CochainComplex.IsStrictlyGE
      (((kaehlerDeRhamNat X).obj M).extend ComplexShape.embeddingUpNat) 0)⟩

/-- The isomorphism of complexes in degrees `0, 1, …`. -/
def kaehlerDeRhamNatIso : kaehlerDeRhamNat X ≅ deRhamSheafNat X :=
  HomologicalComplex.complexOfFunctorsToFunctorToComplex.mapIso
    (HomologicalComplex.Hom.isoOfComponents (kaehlerFormsIso X) fun i j hij => by
      obtain rfl : i + 1 = j := hij
      refine (congrArg ((kaehlerFormsIso X i).hom ≫ ·) (CochainComplex.of_d ..)).trans
        (Eq.trans ?_ (congrArg (· ≫ (kaehlerFormsIso X (i + 1)).hom) (CochainComplex.of_d ..)).symm)
      rw [kaehlerFormsD, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id])

/-- The complex `Ω_{X/k} ⊗ M` is that of the forms on vector fields with values in `M`. -/
def kaehlerDeRhamIso : kaehlerDeRham X ≅ deRhamSheaf X :=
  let e := Functor.isoWhiskerRight (kaehlerDeRhamNatIso X)
    (ComplexShape.embeddingUpNat.extendFunctor _)
  NatIso.ofComponents (fun M => ObjectProperty.isoMk _ (e.app M)) fun f =>
    ObjectProperty.hom_ext _ (e.hom.naturality f)

section Sections

variable {X} (M : SheafOfModules.{u} (differentialOperatorSheaf X)) (j : ℕ) (U : X.left.Opens)

/-- The differential on the sections over an open. -/
def kaehlerDiff : Γ(tensorObj (X.hom.relativeDifferentialForms j) ((forgetAction X).obj M), U) →+
    Γ(tensorObj (X.hom.relativeDifferentialForms (j + 1)) ((forgetAction X).obj M), U) :=
  (((kaehlerFormsD X j).app M).hom.app (op U)).hom.toAddMonoidHom

/-- The differential is that of the forms on vector fields. -/
theorem formsTensorOn_kaehlerDiff
    (x : Γ(tensorObj (X.hom.relativeDifferentialForms j) ((forgetAction X).obj M), U)) :
    formsTensorOn ((forgetAction X).obj M) (j + 1) U (kaehlerDiff M j U x) =
      dForm M j U (formsTensorOn ((forgetAction X).obj M) j U x) := by
  have h : kaehlerFormsD X j ≫ (kaehlerFormsIso X (j + 1)).hom =
      (kaehlerFormsIso X j).hom ≫ formsSheafD X j := by
    rw [kaehlerFormsD, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact congrArg (fun φ : kaehlerForms X j ⟶ formsSheaf X (j + 1) =>
    ((φ.app M).hom.app (op U)).hom x) h

variable {M j U}

/-- A section of `Ωʲ_{X/k} ⊗ M` is determined by its form on vector fields. -/
theorem injective_formsTensorOn (N : X.left.Modules) (j : ℕ) (U : X.left.Opens) :
    Function.Injective (formsTensorOn N j U) :=
  (ConcreteCategory.bijective_of_isIso ((formsTensor N j).app U)).1

/-- **The differential of `ω ⊗ m`** for `ω = b da₁ ∧ … ∧ daⱼ` is `dω ⊗ m + ∑ᵢ dyᵢ ∧ ω ⊗ nᵢ`, where
`∇m = ∑ᵢ dyᵢ ⊗ nᵢ`. -/
theorem kaehlerDiff_tmul {ι : Type*} [Fintype ι] {m : Γ((forgetAction X).obj M, U)}
    {y : ι → Γ(X.left, U)} {n : ι → Γ((forgetAction X).obj M, U)}
    (h : IsCovariantDerivative m y n) (b : Γ(X.left, U)) (a : Fin j → Γ(X.left, U)) :
    kaehlerDiff M j U (tmul (b • wedgeD a) m) =
      tmul (wedgeD (Fin.cons b a : Fin (j + 1) → Γ(X.left, U))) m +
        ∑ i, tmul (b • wedgeD (Fin.cons (y i) a : Fin (j + 1) → Γ(X.left, U))) (n i) := by
  have hb {i : ℕ} (ω : Γ(X.hom.relativeDifferentialForms i, U)) (s : Γ((forgetAction X).obj M, U)) :
      tmul (b • ω) s = tmul ω (b • s) := by
    rw [Scheme.Modules.smul_tmul_left, Scheme.Modules.tmul_smul_right]
  refine injective_formsTensorOn _ _ _ ((formsTensorOn_kaehlerDiff M j U _).trans ?_)
  rw [hb, map_add, map_sum]
  refine (dForm_formsTensorOn (h.smul b) a).trans ((Fintype.sum_option _).trans ?_)
  exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i _ => congrArg _ (hb _ _).symm)

/-- In coordinates **the differential of `ω ⊗ m`** for `ω = b da₁ ∧ … ∧ daⱼ` is
`dω ⊗ m + ∑ᵢ dxᵢ ∧ ω ⊗ ∂ᵢ m`. -/
theorem kaehlerDiff_tmul_coordinates {W : X.left.Opens} (hW : IsAffineOpen W) {r : ℕ}
    (c : CoordinateSystem k Γ(X.left, W) (Fin r)) (hU : U ≤ W) (b : Γ(X.left, U))
    (a : Fin j → Γ(X.left, U)) (m : Γ((forgetAction X).obj M, U)) :
    kaehlerDiff M j U (tmul (b • wedgeD a) m) =
      tmul (wedgeD (Fin.cons b a : Fin (j + 1) → Γ(X.left, U))) m +
        ∑ i, tmul (b • wedgeD (Fin.cons (coordinateOn c hU i) a : Fin (j + 1) → Γ(X.left, U)))
          (tautologicalAct M le_rfl (coordinateField hW c hU i) m) :=
  kaehlerDiff_tmul (isCovariantDerivative_coordinateField hW c hU m) b a

end Sections

end ClassicalLanglands

end
