import Canon.AlgebraicTopology.Quasicategory.Yoneda

namespace YonedaEmbeddingWidening

open CategoryTheory Opposite

theorem yoneda_type_obj_bool_punit :
    Nonempty ((yoneda.obj (Bool : Type)).obj (op (PUnit.{1} : Type)) ≃ Bool) :=
  ⟨{ toFun := fun (f : PUnit.{1} ⟶ Bool) => f PUnit.unit
     invFun := fun b => ↾(fun _ : PUnit.{1} => b)
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl }⟩

theorem yoneda_type_fullyFaithful : Nonempty (yoneda (C := Type)).FullyFaithful :=
  ⟨Yoneda.fullyFaithful⟩

theorem type_not_small : ¬ Small.{0} (Type 0) :=
  not_small_type.{0, 0}

theorem yoneda_simplexCategory_obj_obj (a b : SimplexCategory) :
    (yoneda.obj a).obj (op b) = (b ⟶ a) :=
  rfl

end YonedaEmbeddingWidening
