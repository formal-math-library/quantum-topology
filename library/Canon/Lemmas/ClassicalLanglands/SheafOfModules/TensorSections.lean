import Canon.ClassicalLanglands.VectorBundle
import Canon.Lemmas.ClassicalLanglands.CurveBridge.SheafifyFrame

/-!
# Maps out of associated sheaves and tensor products on sections

Maps out of the sheaf associated to a presheaf of modules, in particular out of a tensor product,
are determined by their values on the sections of the presheaf.

## Main results

* `AlgebraicGeometry.Scheme.Modules.sheafify_hom_ext`, `tensorObj_hom_ext`.
* `AlgebraicGeometry.Scheme.Modules.map_toSheafify`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace MonoidalCategory TensorProduct
open ClassicalLanglands.CurveBridge (toSheafify_app_eq)

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- Maps out of an associated sheaf agree if they agree on the sections of the presheaf. -/
theorem sheafify_hom_ext {P : Presheaves X} {N : X.Modules} {φ ψ : sheafify P ⟶ N}
    (h : ∀ (U : X.Opens) (x : P.obj (op U)), φ.app U ((toSheafify P).app (op U) x) =
      ψ.app U ((toSheafify P).app (op U) x)) : φ = ψ := by
  refine (_root_.PresheafOfModules.sheafificationHomEquiv (𝟙 X.ringCatSheaf.obj)).injective ?_
  refine (_root_.PresheafOfModules.toPresheaf _).map_injective ?_
  ext U x
  exact (congrArg (φ.app U.unop) (toSheafify_app_eq P U.unop x).symm).trans
    ((h U.unop x).trans (congrArg (ψ.app U.unop) (toSheafify_app_eq P U.unop x)))

/-- The map of associated sheaves of a map of presheaves of modules. -/
def sheafifyHom {P Q : Presheaves X} (φ : P ⟶ Q) : sheafify P ⟶ sheafify Q :=
  (_root_.PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).map φ

/-- The map of associated sheaves on the sections of the presheaf. -/
theorem map_toSheafify {P Q : Presheaves X} (φ : P ⟶ Q) (U : X.Opens) (x : P.obj (op U)) :
    (sheafifyHom φ).app U ((toSheafify P).app (op U) x) =
      (toSheafify Q).app (op U) (φ.app (op U) x) := by
  rw [toSheafify_app_eq, toSheafify_app_eq]
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (CategoryTheory.toSheafify_naturality
    (Opens.grothendieckTopology X) ((_root_.PresheafOfModules.toPresheaf _).map φ)) (op U)) x).symm

/-- Maps out of a tensor product agree if they agree on products of sections. -/
theorem tensorObj_hom_ext {M N Q : X.Modules} {φ ψ : tensorObj M N ⟶ Q}
    (h : ∀ (U : X.Opens) (m : Γ(M, U)) (n : Γ(N, U)),
      φ.app U (tmul m n) = ψ.app U (tmul m n)) : φ = ψ := by
  refine sheafify_hom_ext fun U x => ?_
  let t := ((toSheafify (MonoidalCategory.tensorObj (C := Presheaves X) M.val N.val)).app
    (op U)).hom.toAddMonoidHom
  let a := (φ.app U).hom.comp t
  let b := (ψ.app U).hom.comp t
  show a x = b x
  induction x using TensorProduct.induction_on with
  | zero => exact a.map_zero.trans b.map_zero.symm
  | tmul m n => exact h U m n
  | add x y hx hy =>
    exact (a.map_add x y).trans ((congrArg₂ (· + ·) hx hy).trans (b.map_add x y).symm)

end AlgebraicGeometry.Scheme.Modules
