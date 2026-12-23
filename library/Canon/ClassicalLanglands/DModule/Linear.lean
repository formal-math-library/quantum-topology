import Canon.DerivedGeometry.DModules
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.CategoryTheory.Linear.Basic

/-!
# Sheaves of left D-modules form a linear category

For a scheme `X` over `Spec k` the constants are central in `D_X`, so the sheaves of left
`D_X`-modules and their maps form a `k`-linear category.

## Main definitions

* `ClassicalLanglands.constantSmul`: a constant times a map of sheaves of left `D_X`-modules.
-/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite DerivedGeometry

noncomputable section

namespace ClassicalLanglands

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}

/-- A constant, as a differential operator on an open. -/
def constantOperator (X : Over (Spec (CommRingCat.of k))) (U : (Opens X.left)ᵒᵖ) :
    k →+* (differentialOperatorSheaf X).obj.obj U :=
  algebraMap k (differentialOperatorsOn X U.unop)

/-- The constants are central. -/
theorem constantOperator_comm (U : (Opens X.left)ᵒᵖ) (c : k)
    (P : (differentialOperatorSheaf X).obj.obj U) :
    constantOperator X U c * P = P * constantOperator X U c :=
  Algebra.commutes (A := differentialOperatorsOn X U.unop) c P

/-- The constants restrict to the constants. -/
theorem map_constantOperator {U V : (Opens X.left)ᵒᵖ} (i : U ⟶ V) (c : k) :
    (differentialOperatorSheaf X).obj.map i (constantOperator X U c) = constantOperator X V c :=
  (restrictOperators X i.unop.le).commutes c

/-- A constant times a map of sheaves of left `D_X`-modules: apply the map, then the constant. -/
def constantSmul {M N : SheafOfModules.{u} (differentialOperatorSheaf X)} (c : k) (f : M ⟶ N) :
    M ⟶ N :=
  ⟨PresheafOfModules.homMk
    { app := fun U => AddCommGrpCat.ofHom
        { toFun := fun s : M.val.obj U => constantOperator X U c • (f.val.app U s : N.val.obj U)
          map_zero' := by simp
          map_add' := fun s t => by rw [map_add, smul_add] }
      naturality := fun U V i => by
        ext s
        change constantOperator X V c • f.val.app V (M.val.map i s) =
          N.val.map i (constantOperator X U c • f.val.app U s)
        refine (congrArg (constantOperator X V c • ·)
          (PresheafOfModules.naturality_apply f.val i (s : M.val.obj U))).trans ?_
        refine Eq.trans ?_ (PresheafOfModules.map_smul N.val i (constantOperator X U c)
          (f.val.app U (s : M.val.obj U))).symm
        rw [map_constantOperator]
        rfl }
    fun U r s => by
      change constantOperator X U c • f.val.app U (r • s) =
        r • constantOperator X U c • f.val.app U s
      rw [map_smul, smul_smul, constantOperator_comm, mul_smul]⟩

/-- The multiples of a map on sections. -/
theorem constantSmul_app {M N : SheafOfModules.{u} (differentialOperatorSheaf X)} (c : k)
    (f : M ⟶ N) (U : (Opens X.left)ᵒᵖ) (s : M.val.obj U) :
    (constantSmul c f).val.app U s = constantOperator X U c • (f.val.app U s : N.val.obj U) :=
  rfl

/-- The maps between two sheaves of left `D_X`-modules form a `k`-module. -/
instance (M N : SheafOfModules.{u} (differentialOperatorSheaf X)) : Module k (M ⟶ N) where
  smul := constantSmul
  one_smul f := by
    ext U s
    exact (constantSmul_app 1 f U s).trans (by rw [map_one, one_smul])
  mul_smul c d f := by
    ext U s
    refine (constantSmul_app (c * d) f U s).trans ?_
    rw [map_mul, mul_smul]
    rfl
  smul_zero c := by
    ext U s
    refine (constantSmul_app c (0 : M ⟶ N) U s).trans ?_
    change constantOperator X U c • (0 : N.val.obj U) = 0
    simp
  smul_add c f g := by
    ext U s
    exact (constantSmul_app c (f + g) U s).trans (smul_add _ _ _)
  add_smul c d f := by
    ext U s
    refine (constantSmul_app (c + d) f U s).trans ?_
    rw [map_add, add_smul]
    rfl
  zero_smul f := by
    ext U s
    exact (constantSmul_app 0 f U s).trans (by rw [map_zero, zero_smul]; rfl)

/-- Sheaves of left `D_X`-modules form a `k`-linear category. -/
instance : Linear k (SheafOfModules.{u} (differentialOperatorSheaf X)) where
  smul_comp M N P c f g := by
    ext U s
    exact (g.val.app U).hom.map_smul _ _
  comp_smul M N P f c g := by
    ext U s
    rfl

end ClassicalLanglands
