import Canon.Lemmas.Algebra.Homology.DerivedCategory.KInjectiveDerivedTriangulated
import Canon.Lemmas.Algebra.Homology.GrothendieckComplex.Fibrant
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.Augmentation
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.TensorHomSheaf

/-!
# The derived homomorphisms out of a relative bimodule

For a relative bimodule `T` along `f`, the sheaves `Hom_S(T, -)` derive to a triangulated functor
`D(S) ⥤ D(R)`, computed on K-injective complexes.

## Main results

* `ClassicalLanglands.RelativeBimodule.derivedHom`, an instance of
  `DerivedCategory.kInjectiveDerived`, hence triangulated.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite

universe w w' u

namespace ClassicalLanglands.RelativeBimodule

variable {X Y : TopCat.{u}} {f : X ⟶ Y} {S : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}} (T : RelativeBimodule f S.obj R.obj)

/-- Tensor product with `T` is left adjoint to `Hom_S(T, -)` on sheaves. -/
abbrev sheafTensorHomAdjunction : T.sheafTensorOnSheaves ⊣ T.sheafHom :=
  T.sheafTensorAdjunction

instance : T.sheafHom.Additive := T.sheafTensorHomAdjunction.right_adjoint_additive

variable [HasDerivedCategory.{w'} (SheafOfModules.{u} R)]
  [HasDerivedCategory.{w} (SheafOfModules.{u} S)]

instance : (DerivedCategory.Qh (C := SheafOfModules.{u} S)).IsLeftAdjoint := by
  have := SheafOfModules.isGrothendieckAbelian S
  obtain ⟨I, η, h⟩ :=
    CochainComplex.exists_functorial_kInjective_resolution.{u} (SheafOfModules.{u} S)
  exact DerivedCategory.isLeftAdjoint_Qh fun K => ⟨I.obj K, η.app K, (h K).2.2.1, (h K).2.1⟩

/-- The derived functor `N ↦ RHom_S(T, N)`: `Hom_S(T, -)` on a K-injective complex. It commutes
with shifts and is triangulated. -/
abbrev derivedHom :
    DerivedCategory (SheafOfModules.{u} S) ⥤ DerivedCategory (SheafOfModules.{u} R) :=
  DerivedCategory.kInjectiveDerived T.sheafHom

end ClassicalLanglands.RelativeBimodule
