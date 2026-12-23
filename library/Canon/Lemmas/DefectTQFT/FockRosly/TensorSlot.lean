/-
Endomorphisms of a triple tensor product that act on two of its factors.
-/
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# Operators on two slots of three

For modules `Y`, `X`, `M` an endomorphism of `Y ⊗ X` acts on the front two slots of
`Y ⊗ (X ⊗ M)` and one of `Y ⊗ M` acts on the outer two, past `X`.

## Main definitions

* `DefectTQFT.FockRosly.front`: the action on the first two slots.
* `DefectTQFT.FockRosly.past`: the action on the first and the last slot.
-/

open TensorProduct

namespace DefectTQFT.FockRosly

variable {R : Type*} [CommSemiring R]
  {Y Y' X X' M M' : Type*} [AddCommMonoid Y] [Module R Y] [AddCommMonoid Y'] [Module R Y']
  [AddCommMonoid X] [Module R X] [AddCommMonoid X'] [Module R X'] [AddCommMonoid M] [Module R M]
  [AddCommMonoid M'] [Module R M']

variable (M) in
/-- A map of the first two slots, on three slots. -/
noncomputable def front (f : Y ⊗[R] X →ₗ[R] Y' ⊗[R] X') :
    Y ⊗[R] (X ⊗[R] M) →ₗ[R] Y' ⊗[R] (X' ⊗[R] M) :=
  (TensorProduct.assoc R Y' X' M).toLinearMap ∘ₗ f.rTensor M ∘ₗ
    (TensorProduct.assoc R Y X M).symm.toLinearMap

variable (X) in
/-- A map of the first and the last slot, on three slots. -/
noncomputable def past (f : Y ⊗[R] M →ₗ[R] Y' ⊗[R] M') :
    Y ⊗[R] (X ⊗[R] M) →ₗ[R] Y' ⊗[R] (X ⊗[R] M') :=
  (TensorProduct.leftComm R X Y' M').toLinearMap ∘ₗ f.lTensor X ∘ₗ
    (TensorProduct.leftComm R Y X M).toLinearMap

/-- The value on pure tensors of a map of the first two slots. -/
theorem front_tmul (f : Y ⊗[R] X →ₗ[R] Y' ⊗[R] X') (y : Y) (x : X) (m : M) :
    front M f (y ⊗ₜ[R] (x ⊗ₜ[R] m)) =
      TensorProduct.assoc R Y' X' M (f (y ⊗ₜ[R] x) ⊗ₜ[R] m) :=
  rfl

/-- The value on pure tensors of a map of the outer slots. -/
theorem past_tmul (f : Y ⊗[R] M →ₗ[R] Y' ⊗[R] M') (y : Y) (x : X) (m : M) :
    past X f (y ⊗ₜ[R] (x ⊗ₜ[R] m)) =
      TensorProduct.leftComm R X Y' M' (x ⊗ₜ[R] f (y ⊗ₜ[R] m)) :=
  rfl

/-- A map of the outer slots commutes with a map of the middle slot. -/
theorem past_comp_map_middle (f : Y ⊗[R] M →ₗ[R] Y' ⊗[R] M') (g : X →ₗ[R] X') :
    past X' f ∘ₗ (g.rTensor M).lTensor Y = (g.rTensor M').lTensor Y' ∘ₗ past X f := by
  refine TensorProduct.ext' fun y z => ?_
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [tmul_add, map_add, ha, hb]
  | tmul x m =>
    simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, past_tmul]
    induction f (y ⊗ₜ[R] m) using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [tmul_add, map_add, ha, hb]
    | tmul y' m' => simp

/-- A map of the first two slots commutes with a map of the last one. -/
theorem front_comp_map_last (f : Y ⊗[R] X →ₗ[R] Y' ⊗[R] X') (g : M →ₗ[R] M') :
    front M' f ∘ₗ (g.lTensor X).lTensor Y = (g.lTensor X').lTensor Y' ∘ₗ front M f := by
  refine TensorProduct.ext' fun y z => ?_
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [tmul_add, map_add, ha, hb]
  | tmul x m =>
    simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, front_tmul]
    induction f (y ⊗ₜ[R] x) using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [add_tmul, map_add, ha, hb]
    | tmul y' x' => simp

/-- A map of the middle slot may be moved into a map of the first two. -/
theorem front_comp_map_middle (f : Y ⊗[R] X' →ₗ[R] Y' ⊗[R] X') (g : X →ₗ[R] X') :
    front M f ∘ₗ (g.rTensor M).lTensor Y = front M (f ∘ₗ g.lTensor Y) := by
  refine TensorProduct.ext' fun y z => ?_
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [tmul_add, map_add, ha, hb]
  | tmul x m => simp [front_tmul]

/-- A map of the middle slot after a map of the first two is one map of the first two. -/
theorem map_middle_comp_front (f : Y ⊗[R] X →ₗ[R] Y' ⊗[R] X) (g : X →ₗ[R] X') :
    (g.rTensor M).lTensor Y' ∘ₗ front M f = front M (g.lTensor Y' ∘ₗ f) := by
  refine TensorProduct.ext' fun y z => ?_
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [tmul_add, map_add, ha, hb]
  | tmul x m =>
    simp only [LinearMap.comp_apply, front_tmul]
    induction f (y ⊗ₜ[R] x) using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [add_tmul, map_add, ha, hb]
    | tmul y' x' => simp

/-- Maps of the outer slots compose. -/
theorem past_comp_past {Y'' M'' : Type*} [AddCommMonoid Y''] [Module R Y''] [AddCommMonoid M'']
    [Module R M''] (f : Y' ⊗[R] M' →ₗ[R] Y'' ⊗[R] M'') (f' : Y ⊗[R] M →ₗ[R] Y' ⊗[R] M') :
    past X f ∘ₗ past X f' = past X (f ∘ₗ f') := by
  refine TensorProduct.ext' fun y z => ?_
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [tmul_add, map_add, ha, hb]
  | tmul x m =>
    simp only [LinearMap.comp_apply, past_tmul]
    induction f' (y ⊗ₜ[R] m) using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [tmul_add, map_add, ha, hb]
    | tmul y' m' => simp [past_tmul]

/-- The identity of two slots is the identity of three. -/
@[simp]
theorem past_id : past X (LinearMap.id : Y ⊗[R] M →ₗ[R] Y ⊗[R] M) = LinearMap.id := by
  refine TensorProduct.ext' fun y z => ?_
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [tmul_add, map_add, ha, hb]
  | tmul x m => simp [past_tmul]

/-- The identity of the first two slots is the identity of three. -/
@[simp]
theorem front_id : front M (LinearMap.id : Y ⊗[R] X →ₗ[R] Y ⊗[R] X) = LinearMap.id := by
  refine LinearMap.ext fun z => ?_
  simp [front]

end DefectTQFT.FockRosly
