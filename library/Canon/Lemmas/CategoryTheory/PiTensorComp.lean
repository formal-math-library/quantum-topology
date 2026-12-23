import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-!
# Composition of tensors of families of morphisms

The composition of a linear category extends to the tensor products `⨂ a, (V a ⟶ W a)` over a family
of pairs of objects.

## Main results

* `CategoryTheory.Linear.map₂_id_comp`, `CategoryTheory.Linear.map₂_comp_id`,
  `CategoryTheory.Linear.map₂_assoc`: it is unital and associative.
-/

open PiTensorProduct
open scoped TensorProduct

namespace CategoryTheory.Linear

variable {k : Type*} [CommRing k] {A : Type*} {D : Type*} [Category* D] [Preadditive D] [Linear k D]
  {U V W X : A → D}

theorem map₂_id_comp (f : ⨂[k] a, (V a ⟶ W a)) :
    map₂ (fun _ => comp _ _ _) (tprod k fun a => 𝟙 (V a)) f = f := by
  induction f using PiTensorProduct.induction_on <;> simp_all [map₂_tprod_tprod]

theorem map₂_comp_id (f : ⨂[k] a, (V a ⟶ W a)) :
    map₂ (fun _ => comp _ _ _) f (tprod k fun a => 𝟙 (W a)) = f := by
  induction f using PiTensorProduct.induction_on <;> simp_all [map₂_tprod_tprod]

theorem map₂_assoc (f : ⨂[k] a, (U a ⟶ V a)) (g : ⨂[k] a, (V a ⟶ W a)) (h : ⨂[k] a, (W a ⟶ X a)) :
    map₂ (fun _ => comp _ _ _) (map₂ (fun _ => comp _ _ _) f g) h =
      map₂ (fun _ => comp _ _ _) f (map₂ (fun _ => comp _ _ _) g h) := by
  induction f using PiTensorProduct.induction_on with
  | add => simp_all
  | smul_tprod r f =>
    simp only [map_smul, LinearMap.smul_apply]
    congr 1
    induction g using PiTensorProduct.induction_on with
    | add => simp_all
    | smul_tprod s g =>
      simp only [map_smul, LinearMap.smul_apply]
      congr 1
      induction h using PiTensorProduct.induction_on <;> simp_all [map₂_tprod_tprod]

end CategoryTheory.Linear
