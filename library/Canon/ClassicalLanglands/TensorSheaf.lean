import Canon.ClassicalLanglands.ConnectionAlong
import Canon.ClassicalLanglands.DModule.Resolution
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification

/-!
# The pullback of a D-module tensored with a module

For `p : Z ⟶ X`, an `O_Z`-module `P` is a bimodule relative to `p`, and a left `D_X`-module `M`
gives the `O_Z`-module `p^* M ⊗ P = p⁻¹M ⊗_{p⁻¹O_X} P`.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace DerivedGeometry MulOpposite

namespace ClassicalLanglands

variable {k : Type u} [CommRing k] {X Z : Over (Spec (CommRingCat.of k))}

attribute [local instance] sectionsAlgebra

/-- Multiplication by a pulled back function, as a ring map into the endomorphisms of the
sections. -/
def pullSectionEnd (p : Z ⟶ X) (P : Z.left.Modules) {V : Z.left.Opens} {U : X.left.Opens}
    (h : V ≤ p.left ⁻¹ᵁ U) :
    (Γ(X.left, U))ᵐᵒᵖ →+* Module.End Γ(Z.left, V) Γ(P, V) :=
  (algebraMap Γ(Z.left, V) (Module.End Γ(Z.left, V) Γ(P, V))).comp
    ((pullSection p h).comp ((RingHom.id Γ(X.left, U)).fromOpposite mul_comm))

/-- An `O_Z`-module as a bimodule relative to `p : Z ⟶ X`, the functions on `X` acting through
pullback. -/
def moduleBimodule (p : Z ⟶ X) (P : Z.left.Modules) :
    RelativeBimodule p.left.base Z.left.ringCatSheaf.obj X.left.ringCatSheaf.obj where
  carrier := P.val
  act h := pullSectionEnd p P h
  act_map_left {V V' U} i h (r : Γ(X.left, U)) (t : Γ(P, V)) :=
    (Scheme.Modules.map_smul P i (pullSection p h r) t).trans
      (congrArg (fun a : Γ(Z.left, V') => a • (P.presheaf.map i.op t : Γ(P, V')))
        (ConcreteCategory.congr_hom (Scheme.Hom.appLE_map p.left h i.op) r))
  act_map_right {V U U'} j h (r : Γ(X.left, U)) (t : Γ(P, V)) :=
    congrArg (fun a : Γ(Z.left, V) => a • t)
      (ConcreteCategory.congr_hom (Scheme.Hom.map_appLE p.left h j.op) r)

namespace ConnectionAlong

/-- The `O_X`-module underlying a D-module. -/
abbrev underlyingModule (M : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    PresheafOfModules.{u} X.left.ringCatSheaf.obj :=
  ((forgetAction X).obj M).val

/-- The sheaf `p^* M ⊗ P = p⁻¹M ⊗_{p⁻¹O_X} P` of a left `D_X`-module `M` and an `O_Z`-module `P`,
through the `O_X`-module underlying `M`.

See more: standard textbooks -/
abbrev tensorSheaf (p : Z ⟶ X) (P : Z.left.Modules)
    (M : SheafOfModules.{u} (differentialOperatorSheaf X)) : Z.left.Modules :=
  (moduleBimodule p P).sheafTensor.obj (underlyingModule M)

end ConnectionAlong

end ClassicalLanglands
