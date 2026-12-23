import Canon.Lemmas.ClassicalLanglands.DerivedTensor.Augmentation

/-!
# The sections of a sheafified tensor product

A section of the presheaf `T ⊗ M` of a bimodule along `f` gives one of the associated sheaf. This
map commutes with restriction and is natural in `M`.

## Main definitions

* `ClassicalLanglands.RelativeBimodule.tensorSection`
-/

noncomputable section

open CategoryTheory TopologicalSpace Opposite

universe u

namespace ClassicalLanglands.RelativeBimodule

variable {X Y : TopCat.{u}} {f : X ⟶ Y} {S : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}} (T : RelativeBimodule f S.obj R.obj)
  (M : SheafOfModules.{u} R)

/-- The map from the sections of the presheaf `T ⊗ M` to those of the sheaf. -/
def tensorSection (U : Opens X) :
    T.TensorObj M.val U →ₗ[S.obj.obj (op U)] (T.sheafTensorOnSheaves.obj M).val.obj (op U) :=
  (((PresheafOfModules.sheafificationAdjunction (𝟙 S.obj)).unit.app
    (T.tensor.obj M.val)).app (op U)).hom

lemma tensorSection_eq_toSheafify (U : Opens X) (x : T.TensorObj M.val U) :
    T.tensorSection M U x =
      (CategoryTheory.toSheafify (Opens.grothendieckTopology X)
        (T.tensor.obj M.val).presheaf).app (op U) x :=
  rfl

/-- The map to the sections of the sheaf commutes with restriction. -/
lemma map_tensorSection {U U' : Opens X} (i : U' ⟶ U) (x : T.TensorObj M.val U) :
    (T.sheafTensorOnSheaves.obj M).val.map i.op (T.tensorSection M U x) =
      T.tensorSection M U' (T.restrict i x) :=
  (NatTrans.naturality_apply (CategoryTheory.toSheafify (Opens.grothendieckTopology X)
    (T.tensor.obj M.val).presheaf) i.op x).symm

variable {M}

/-- The map to the sections of the sheaf is natural in the module. -/
lemma sheafTensor_map_tensorSection {M' : SheafOfModules.{u} R} (g : M ⟶ M') {U : Opens X}
    (x : T.TensorObj M.val U) :
    (T.sheafTensorOnSheaves.map g).val.app (op U) (T.tensorSection M U x) =
      T.tensorSection M' U (T.tensorMapApp g.val U x) :=
  (congrArg (fun φ => φ.app (op U) x)
    ((PresheafOfModules.sheafificationAdjunction (𝟙 S.obj)).unit.naturality
      (T.tensorMap g.val))).symm

end ClassicalLanglands.RelativeBimodule

end
