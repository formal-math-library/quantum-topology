/-
The action of an affine group scheme on the modules over an algebra as a comonad.
-/
import Canon.Lemmas.ComplementaryLemmas.HarishChandraModules.Twist
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Monad.Basic

/-!
# The comonad of an action on modules

Let an affine group scheme `H = Spec A` act on an algebra `U`.  For a `U`-module `M`, the functions
on `H` with values in `M` form a `U`-module `act*(M)`: an element of `U` acts at a point `h` through
its image under `h`.  The value at the unit and the product of the group make `act*` a comonad on
the category of `U`-modules.

## Main results

All names are in `ComplementaryLemmas.HarishChandraModules`.

* `functions`: the module `act*(M)`; `functionsEnd`: the action of the functions on it.
* `lift`: the morphisms from `act*(M)` that are linear over the functions.
* `atUnit`, `ofProduct`: the value at the unit, and a function of a product.
* `comonad`: the comonad `act*`.
-/

noncomputable section

open CategoryTheory TensorProduct WithConv ModuleCat

universe u

namespace ComplementaryLemmas.HarishChandraModules

variable {k : Type u} [Field k] {U : Type u} [Ring U] [Algebra k U]

section Tensor

variable {M N : ModuleCat.{u} U} {B : Type u} [CommRing B] [Algebra k B]
  (ρ : U →ₐ[k] Module.End B (B ⊗[k] M))

/-- The module `B ⊗ M` with an action `ρ` of `U` that is linear over `B`: a family of modules over
`Spec B`. -/
def tensorModule : ModuleCat.{u} U :=
  letI : Module U (B ⊗[k] M) := Module.compHom _ ρ.toRingHom
  ModuleCat.of U (B ⊗[k] M)

/-- The elements of `B ⊗ M` as the elements of the family of modules. -/
def toTensorModule : B ⊗[k] M ≃ₗ[k] tensorModule ρ where
  toFun z := z
  invFun z := z
  map_add' _ _ := rfl
  map_smul' c z := (LinearMap.congr_fun (ρ.commutes c) z).symm
  left_inv _ := rfl
  right_inv _ := rfl

/-- The action of `U` on a family of modules. -/
theorem smul_toTensorModule (x : U) (z : B ⊗[k] M) :
    x • toTensorModule ρ z = toTensorModule ρ (ρ x z) :=
  rfl

variable {ρ}

/-- A linear map on `B ⊗ M` that commutes with the action of `U`, as a linear map on the family of
modules. -/
def ofTensorLinear (L : B ⊗[k] M →ₗ[k] N) (h : ∀ x b m, L (ρ x (b ⊗ₜ m)) = x • L (b ⊗ₜ m)) :
    tensorModule ρ →ₗ[U] N where
  toFun z := L ((toTensorModule ρ).symm z)
  map_add' y z := by rw [map_add, map_add]
  map_smul' x z := by
    obtain ⟨z, rfl⟩ := (toTensorModule ρ).surjective z
    rw [smul_toTensorModule, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a m => exact h x a m
    | add y z hy hz => rw [map_add, map_add, hy, hz, map_add, smul_add]

/-- A linear map on `B ⊗ M` that commutes with the action of `U`, as a morphism from the family of
modules. -/
def ofTensor (L : B ⊗[k] M →ₗ[k] N) (h : ∀ x b m, L (ρ x (b ⊗ₜ m)) = x • L (b ⊗ₜ m)) :
    tensorModule ρ ⟶ N :=
  ModuleCat.ofHom (X := tensorModule ρ) (Y := N) (ofTensorLinear L h)

/-- The values of `ofTensor`. -/
@[simp]
theorem ofTensor_toTensorModule (L : B ⊗[k] M →ₗ[k] N)
    (h : ∀ x b m, L (ρ x (b ⊗ₜ m)) = x • L (b ⊗ₜ m)) (z : B ⊗[k] M) :
    (ofTensor L h).hom (toTensorModule ρ z) = L z :=
  rfl

/-- Morphisms from a family of modules are equal if they are so on pure tensors. -/
theorem tensorModule_hom_ext {f g : tensorModule ρ ⟶ N}
    (h : ∀ b m, f.hom (toTensorModule ρ (b ⊗ₜ m)) = g.hom (toTensorModule ρ (b ⊗ₜ m))) :
    f = g := by
  refine ModuleCat.hom_ext (LinearMap.ext fun z ↦ ?_)
  obtain ⟨z, rfl⟩ := (toTensorModule ρ).surjective z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a m => exact h a m
  | add y z hy hz => rw [map_add, map_add, hy, hz, map_add]

variable (ρ)

/-- The multiplication with an element of `B`, as an endomorphism of the family of modules. -/
def scaleBy (r : B) : tensorModule ρ ⟶ tensorModule ρ :=
  ofTensor ((toTensorModule ρ).toLinearMap ∘ₗ Algebra.lsmul k k (B ⊗[k] M) r)
    fun x b m ↦ congrArg (toTensorModule ρ) (map_smul (ρ x) r (b ⊗ₜ m)).symm

/-- The action of `B` on the family of modules. -/
def tensorEnd : B →ₐ[k] End (tensorModule ρ) :=
  AlgHom.ofLinearMap
    { toFun := scaleBy ρ
      map_add' r s := tensorModule_hom_ext fun b m ↦
        (congrArg (toTensorModule ρ) (add_smul r s (b ⊗ₜ[k] m))).trans
          (map_add (toTensorModule ρ) (r • b ⊗ₜ[k] m) (s • b ⊗ₜ[k] m))
      map_smul' r s := tensorModule_hom_ext fun b m ↦
        (congrArg (toTensorModule ρ) (smul_assoc r s (b ⊗ₜ[k] m))).trans
          (map_smul (toTensorModule ρ) r (s • b ⊗ₜ[k] m)) }
    (tensorModule_hom_ext fun b m ↦ congrArg (toTensorModule ρ) (one_smul B (b ⊗ₜ[k] m)))
    fun r s ↦ tensorModule_hom_ext fun b m ↦
      congrArg (toTensorModule ρ) (mul_smul r s (b ⊗ₜ[k] m))

/-- The values of `tensorEnd`. -/
@[simp]
theorem tensorEnd_toTensorModule (r : B) (z : B ⊗[k] M) :
    ModuleCat.Hom.hom (tensorEnd ρ r) (toTensorModule ρ z) = toTensorModule ρ (r • z) :=
  rfl

end Tensor

variable {A : Type u} [CommRing A] [HopfAlgebra k A] (γ : AlgebraAction k A U)

/-- The action of `U` on the functions on the group with values in a module `M`: an element acts at
the point `h` through its image under `h`. -/
def functionsHom (M : ModuleCat.{u} U) : U →ₐ[k] Module.End A (A ⊗[k] M) :=
  γ.twistHom (AlgHom.id k A) ((Module.End.baseChangeHom k A M).comp (Algebra.lsmul k k M))

/-- The module `act*(M)` of the functions on the group with values in `M`. -/
def functions (M : ModuleCat.{u} U) : ModuleCat.{u} U :=
  tensorModule (functionsHom γ M)

/-- The functions with values in `M` as the elements of `act*(M)`. -/
def toFunctions (M : ModuleCat.{u} U) : A ⊗[k] M ≃ₗ[k] functions γ M :=
  toTensorModule (functionsHom γ M)

/-- The action of the functions on the group on `act*(M)`. -/
def functionsEnd (M : ModuleCat.{u} U) : A →ₐ[k] End (functions γ M) :=
  tensorEnd (functionsHom γ M)

variable {γ} {M N : ModuleCat.{u} U}

section Pair

variable {B : Type*} [CommRing B] [Algebra k B]

/-- The linear maps `m ↦ b (f (x m))` for the elements `x ⊗ b` of `U ⊗ B`, for a module with an
action `c` of the algebra `B`. -/
def pair (c : B →ₐ[k] End N) (f : M →ₗ[k] N) : U ⊗[k] B →ₗ[k] M →ₗ[k] N :=
  TensorProduct.lift (LinearMap.mk₂ k (fun x b ↦
      (ModuleCat.Hom.hom (c b)).restrictScalars k ∘ₗ f ∘ₗ Algebra.lsmul k k M x)
    (fun x y b ↦ by rw [map_add, LinearMap.comp_add, LinearMap.comp_add])
    (fun r x b ↦ by rw [map_smul, LinearMap.comp_smul, LinearMap.comp_smul])
    (fun x a b ↦ by rw [map_add]; rfl) (fun r x b ↦ by rw [map_smul]; rfl))

/-- The values of `pair` on pure tensors. -/
@[simp]
theorem pair_tmul (c : B →ₐ[k] End N) (f : M →ₗ[k] N) (x : U) (b : B) (m : M) :
    pair c f (x ⊗ₜ b) m = (c b).hom (f (x • m)) :=
  rfl

/-- The map `pair` after a change of algebras. -/
theorem pair_comp {B' : Type*} [CommRing B'] [Algebra k B'] (φ : B →ₐ[k] B') (c : B' →ₐ[k] End N)
    (f : M →ₗ[k] N) (z : U ⊗[k] B) :
    pair (c.comp φ) f z = pair c f (φ.toLinearMap.lTensor U z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add y z hy hz => rw [map_add, hy, hz, map_add, map_add]
  | tmul y b => rfl

/-- The linear map `b ⊗ v ↦ b (f v)`, for a module with an action `c` of an algebra. -/
def liftLinear {V : Type*} [AddCommGroup V] [Module k V] (c : B →ₐ[k] End N) (f : V →ₗ[k] N) :
    B ⊗[k] V →ₗ[k] N :=
  TensorProduct.lift (LinearMap.mk₂ k (fun b v ↦ (c b).hom (f v))
    (fun a b v ↦ by rw [map_add]; rfl) (fun r a v ↦ by rw [map_smul]; rfl)
    (fun a v w ↦ by rw [map_add, map_add])
    (fun r a v ↦ by rw [map_smul, LinearMap.map_smul_of_tower]))

/-- The values of `liftLinear` on pure tensors. -/
@[simp]
theorem liftLinear_tmul {V : Type*} [AddCommGroup V] [Module k V] (c : B →ₐ[k] End N)
    (f : V →ₗ[k] N) (b : B) (v : V) : liftLinear c f (b ⊗ₜ v) = (c b).hom (f v) :=
  rfl

end Pair

/-- The values of `functionsEnd`. -/
@[simp]
theorem functionsEnd_toFunctions (r : A) (z : A ⊗[k] M) :
    ModuleCat.Hom.hom (functionsEnd γ M r) (toFunctions γ M z) = toFunctions γ M (r • z) :=
  rfl

/-- Morphisms from `act*(M)` are equal if they are so on pure tensors. -/
theorem functions_hom_ext {f g : functions γ M ⟶ N}
    (h : ∀ a m, f.hom (toFunctions γ M (a ⊗ₜ m)) = g.hom (toFunctions γ M (a ⊗ₜ m))) : f = g :=
  tensorModule_hom_ext (ρ := functionsHom γ M) h

/-- The map `a ⊗ m ↦ a (f m)` on the image of `a ⊗ m` under an element of `U`. -/
theorem liftLinear_functionsHom_tmul (c : A →ₐ[k] End N) (f : M →ₗ[k] N) (x : U) (a : A) (m : M) :
    liftLinear c f (functionsHom γ M x (a ⊗ₜ m)) = (c a).hom (pair c f (γ.coact x) m) := by
  rw [functionsHom, AlgebraAction.twistHom_apply]
  induction γ.coact x using TensorProduct.induction_on with
  | zero => simp
  | add y z hy hz =>
    rw [map_add, LinearMap.add_apply, map_add, hy, hz, map_add, LinearMap.add_apply, map_add]
  | tmul y b =>
    rw [AlgebraAction.eval_tmul, pair_tmul]
    change liftLinear c f ((b * a) ⊗ₜ (y • m)) = _
    rw [liftLinear_tmul, mul_comm, map_mul]
    rfl

/-- The morphism `a ⊗ m ↦ a (f m)`. -/
def lift (c : A →ₐ[k] End N) (f : M →ₗ[k] N) (h : ∀ x m, pair c f (γ.coact x) m = x • f m) :
    functions γ M ⟶ N :=
  ofTensor (liftLinear c f) fun x a m ↦ by
    rw [liftLinear_functionsHom_tmul, h, map_smul, liftLinear_tmul]

/-- The values of `lift`. -/
@[simp]
theorem lift_tmul (c : A →ₐ[k] End N) (f : M →ₗ[k] N)
    (h : ∀ x m, pair c f (γ.coact x) m = x • f m) (a : A) (m : M) :
    (lift c f h).hom (toFunctions γ M (a ⊗ₜ m)) = (c a).hom (f m) :=
  rfl

/-- The morphism `a ⊗ m ↦ a (f m)` is linear over the functions. -/
theorem functionsEnd_lift (c : A →ₐ[k] End N) (f : M →ₗ[k] N)
    (h : ∀ x m, pair c f (γ.coact x) m = x • f m) (r : A) :
    functionsEnd γ M r ≫ lift c f h = lift c f h ≫ c r :=
  functions_hom_ext fun a m ↦ by
    change (c (r * a)).hom (f m) = (c r).hom ((c a).hom (f m))
    rw [map_mul]
    rfl

/-- Morphisms from `act*(M)` that are linear over the functions are determined by their values on
the constant functions. -/
theorem hom_ext_of_semilinear {c : A → End N} {f g : functions γ M ⟶ N}
    (hf : ∀ r, functionsEnd γ M r ≫ f = f ≫ c r) (hg : ∀ r, functionsEnd γ M r ≫ g = g ≫ c r)
    (h : ∀ m, f.hom (toFunctions γ M (1 ⊗ₜ m)) = g.hom (toFunctions γ M (1 ⊗ₜ m))) : f = g :=
  functions_hom_ext fun a m ↦ by
    have key : ∀ f : functions γ M ⟶ N, (∀ r, functionsEnd γ M r ≫ f = f ≫ c r) →
        f.hom (toFunctions γ M (a ⊗ₜ m)) =
          ModuleCat.Hom.hom (c a) (f.hom (toFunctions γ M (1 ⊗ₜ m))) :=
      fun f hf ↦ by
        rw [← ModuleCat.comp_apply, ← hf a, ModuleCat.comp_apply, functionsEnd_toFunctions,
          TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [key f hf, key g hg, h]

variable (γ) in
/-- The morphism `act*(f)` for a morphism `f` of modules. -/
def functionsMap (f : M ⟶ N) : functions γ M ⟶ functions γ N :=
  ofTensor ((toFunctions γ N).toLinearMap ∘ₗ (f.hom.restrictScalars k).lTensor A)
    fun x a m ↦ congrArg (toFunctions γ N) (LinearMap.congr_fun
      (γ.comp_twistHom (AlgHom.id k A) (f := (f.hom.restrictScalars k).baseChange A)
        (fun y ↦ TensorProduct.AlgebraTensorModule.ext fun b n ↦
          congrArg (b ⊗ₜ[k] ·) (map_smul f.hom y n)) x) (a ⊗ₜ m))

/-- The values of `functionsMap`. -/
@[simp]
theorem functionsMap_tmul (f : M ⟶ N) (a : A) (m : M) :
    (functionsMap γ f).hom (toFunctions γ M (a ⊗ₜ m)) = toFunctions γ N (a ⊗ₜ f.hom m) :=
  rfl

variable (γ) in
/-- The functor `act*` from the modules to the families of modules over the group. -/
def functionsFunctor : ModuleCat.{u} U ⥤ ModuleCat.{u} U where
  obj := functions γ
  map := functionsMap γ
  map_id _ := functions_hom_ext fun _ _ ↦ rfl
  map_comp _ _ := functions_hom_ext fun _ _ ↦ rfl

/-- The functor `act*` on compositions. -/
theorem functionsMap_comp {L : ModuleCat.{u} U} (f : M ⟶ N) (g : N ⟶ L) :
    functionsMap γ (f ≫ g) = functionsMap γ f ≫ functionsMap γ g :=
  (functionsFunctor γ).map_comp f g

/-- The functor `act*` is compatible with the action of the functions on the group. -/
theorem functionsEnd_map (f : M ⟶ N) (r : A) :
    functionsEnd γ M r ≫ functionsMap γ f = functionsMap γ f ≫ functionsEnd γ N r :=
  functions_hom_ext fun _ _ ↦ rfl

instance : (functionsFunctor γ).Additive where
  map_add {_ N f g} := functions_hom_ext fun a m ↦
    (congrArg (toFunctions γ N) (tmul_add a (f.hom m) (g.hom m))).trans
      (map_add (toFunctions γ N) _ _)

instance : (functionsFunctor γ).Linear k where
  map_smul {_ N} f r := functions_hom_ext fun a m ↦
    (congrArg (toFunctions γ N) (tmul_smul r a (f.hom m))).trans
      (map_smul (toFunctions γ N) r _)

variable (M) in
/-- The functions on the group act on a module through their values at the unit. -/
def counitEnd : A →ₐ[k] End M :=
  (Algebra.ofId k (End M)).comp (Bialgebra.counitAlgHom k A)

/-- The values of `counitEnd`. -/
theorem counitEnd_hom (a : A) (m : M) :
    ModuleCat.Hom.hom (counitEnd (k := k) M a) m = Coalgebra.counit (R := k) a • m :=
  rfl

/-- The coaction at the unit of the group. -/
theorem pair_counitEnd (f : M →ₗ[k] N) (x : U) (m : M) :
    pair (counitEnd N) f (γ.coact x) m = f (x • m) := by
  have h : ∀ z : U ⊗[k] A, pair (counitEnd N) f z m =
      f (TensorProduct.rid k U (Coalgebra.counit.lTensor U z) • m) := fun z ↦ by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz =>
      rw [map_add, LinearMap.add_apply, hy, hz, map_add, map_add, add_smul, map_add]
    | tmul y b =>
      rw [pair_tmul, counitEnd_hom, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, smul_assoc,
        LinearMap.map_smul f]
  rw [h]
  exact congrArg (fun y : U ↦ f (y • m)) (LinearMap.congr_fun γ.coact_counit x)

variable (γ M) in
/-- The value of a function at the unit of the group. -/
def atUnit : functions γ M ⟶ M :=
  lift (counitEnd M) LinearMap.id (pair_counitEnd LinearMap.id)

/-- The values of `atUnit`. -/
theorem atUnit_tmul (a : A) (m : M) :
    (atUnit γ M).hom (toFunctions γ M (a ⊗ₜ m)) = Coalgebra.counit (R := k) a • m :=
  rfl

/-- The value at the unit is linear over the functions. -/
theorem functionsEnd_atUnit (r : A) :
    functionsEnd γ M r ≫ atUnit γ M = atUnit γ M ≫ counitEnd (k := k) M r :=
  functionsEnd_lift _ _ _ r

variable (γ M) in
/-- The functor `act*` on the endomorphisms of a module. -/
def mapEnd : End M →ₐ[k] End (functions γ M) :=
  AlgHom.ofLinearMap ((functionsFunctor γ).mapLinearMap k) ((functionsFunctor γ).map_id M)
    fun f g ↦ (functionsFunctor γ).map_comp g f

variable (γ M) in
/-- The functions on the square of the group act on the functions on it with values in `M`. -/
def squareEnd : A ⊗[k] A →ₐ[k] End (functions γ (functions γ M)) :=
  Algebra.TensorProduct.lift ((mapEnd γ (functions γ M)).comp (functionsEnd γ M))
    (functionsEnd γ (functions γ M)) fun _ _ ↦ functions_hom_ext fun _ _ ↦ rfl

/-- The action of a product of functions on the two factors. -/
theorem squareEnd_tmul (r s : A) : squareEnd γ M (r ⊗ₜ s) =
    (functionsEnd γ (functions γ M) s ≫ functionsMap γ (functionsEnd γ M r) : _ ⟶ _) :=
  Algebra.TensorProduct.lift_tmul _ _ _ r s

/-- The values of `squareEnd`. -/
theorem squareEnd_tmul_tmul (r s a b : A) (m : M) :
    ModuleCat.Hom.hom (squareEnd γ M (r ⊗ₜ s))
      (toFunctions γ _ (b ⊗ₜ toFunctions γ M (a ⊗ₜ m))) =
        toFunctions γ _ ((s * b) ⊗ₜ toFunctions γ M ((r * a) ⊗ₜ m)) := by
  rw [squareEnd_tmul]
  rfl

variable (γ M) in
/-- The constant functions with values in `M`. -/
def constants : M →ₗ[k] functions γ M :=
  (toFunctions γ M).toLinearMap ∘ₗ TensorProduct.mk k A M 1

/-- The value of a constant function at the unit. -/
theorem atUnit_constants (m : M) : (atUnit γ M).hom (constants γ M m) = m :=
  (atUnit_tmul 1 m).trans (by rw [Bialgebra.counit_one, one_smul])

/-- A function is a multiple of a constant one. -/
theorem functionsEnd_constants (a : A) (m : M) :
    ModuleCat.Hom.hom (functionsEnd γ M a) (constants γ M m) = toFunctions γ M (a ⊗ₜ m) :=
  congrArg (fun b ↦ toFunctions γ M (b ⊗ₜ[k] m)) (mul_one a)

/-- The action of `U` on the constant functions. -/
theorem smul_constants (x : U) (m : M) :
    x • constants γ M m = pair (functionsEnd γ M) (constants γ M) (γ.coact x) m := by
  have h : liftLinear (functionsEnd γ M) (constants γ M) = (toFunctions γ M).toLinearMap :=
    TensorProduct.ext' functionsEnd_constants
  have h' := liftLinear_functionsHom_tmul (γ := γ) (functionsEnd γ M) (constants γ M) x 1 m
  rw [h, map_one] at h'
  exact h'

/-- A product of functions of two variables is a multiple of a constant one. -/
theorem squareEnd_constants (a b : A) (m : M) :
    ModuleCat.Hom.hom (squareEnd γ M (a ⊗ₜ b)) (constants γ (functions γ M) (constants γ M m)) =
      toFunctions γ (functions γ M) (b ⊗ₜ toFunctions γ M (a ⊗ₜ m)) := by
  refine (squareEnd_tmul_tmul a b 1 1 m).trans ?_
  rw [mul_one, mul_one]

/-- The action of `U` on the constant functions of two variables. -/
theorem pair_constants (m : M) (z : U ⊗[k] A) :
    pair (functionsEnd γ (functions γ M)) (constants γ (functions γ M)) z (constants γ M m) =
      pair (squareEnd γ M) (constants γ (functions γ M) ∘ₗ constants γ M)
        (TensorProduct.assoc k U A A (γ.coact.rTensor A z)) m := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add y z hy hz => simp only [map_add, LinearMap.add_apply, hy, hz]
  | tmul y b =>
    rw [pair_tmul, smul_constants, LinearMap.rTensor_tmul]
    induction γ.coact y using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz => simp only [map_add, LinearMap.add_apply, hy, hz, add_tmul]
    | tmul y a =>
      rw [TensorProduct.assoc_tmul, pair_tmul, pair_tmul, functionsEnd_constants,
        functionsEnd_constants]
      exact (squareEnd_constants a b (y • m)).symm

variable (γ M) in
/-- A function on the group as a function of the product of two elements. -/
def ofProduct : functions γ M ⟶ functions γ (functions γ M) :=
  lift ((squareEnd γ M).comp (Bialgebra.comulAlgHom k A))
    (constants γ (functions γ M) ∘ₗ constants γ M) fun x m ↦ by
      rw [LinearMap.comp_apply, smul_constants, pair_constants, pair_comp]
      exact congrArg (fun z ↦ pair (squareEnd γ M) _ z m) (LinearMap.congr_fun γ.coassoc x).symm

variable (γ M) in
/-- The map `a ⊗ b ↦ b ⊗ (a ⊗ m)`, linear in `m` and `a ⊗ b`. -/
def spread : M →ₗ[k] A ⊗[k] A →ₗ[k] functions γ (functions γ M) :=
  LinearMap.mk₂ k (fun m z ↦ ModuleCat.Hom.hom (squareEnd γ M z)
    (constants γ (functions γ M) (constants γ M m)))
    (fun m n z ↦ by rw [map_add, map_add, map_add])
    (fun r m z ↦ by rw [map_smul, map_smul, LinearMap.map_smul_of_tower])
    (fun m y z ↦ by rw [map_add]; rfl) fun r m z ↦ by rw [map_smul]; rfl

/-- The values of `spread` on pure tensors. -/
theorem spread_tmul (m : M) (a b : A) : spread γ M m (a ⊗ₜ b) =
    toFunctions γ (functions γ M) (b ⊗ₜ toFunctions γ M (a ⊗ₜ m)) :=
  squareEnd_constants a b m

/-- The functions of two variables are linear over the functions. -/
theorem functionsEnd_ofProduct (r : A) : functionsEnd γ M r ≫ ofProduct γ M =
    ofProduct γ M ≫ squareEnd γ M (Bialgebra.comulAlgHom k A r) :=
  functionsEnd_lift _ _ _ r

/-- The values of `ofProduct`. -/
theorem ofProduct_tmul (a : A) (m : M) :
    (ofProduct γ M).hom (toFunctions γ M (a ⊗ₜ m)) = spread γ M m (Coalgebra.comul a) :=
  rfl

/-- A morphism from the functions of two variables, on the values of `spread`. -/
theorem comp_spread {f : functions γ (functions γ M) ⟶ N} {m : M} {L : A ⊗[k] A →ₗ[k] N}
    (h : ∀ a b, f.hom (toFunctions γ _ (b ⊗ₜ toFunctions γ M (a ⊗ₜ m))) = L (a ⊗ₜ b))
    (z : A ⊗[k] A) : f.hom (spread γ M m z) = L z :=
  LinearMap.congr_fun (f := f.hom.restrictScalars k ∘ₗ spread γ M m)
    (TensorProduct.ext' fun a b ↦ (congrArg f.hom (spread_tmul m a b)).trans (h a b)) z

/-- The value at the unit in the second variable. -/
theorem atUnit_spread (m : M) (z : A ⊗[k] A) : (atUnit γ (functions γ M)).hom (spread γ M m z) =
    toFunctions γ M (TensorProduct.rid k A (Coalgebra.counit.lTensor A z) ⊗ₜ m) :=
  comp_spread (f := atUnit γ (functions γ M)) (L := (toFunctions γ M).toLinearMap ∘ₗ
    (TensorProduct.mk k A M).flip m ∘ₗ (TensorProduct.rid k A).toLinearMap ∘ₗ
      Coalgebra.counit.lTensor A) (fun b c ↦ by
    refine (atUnit_tmul c (toFunctions γ M (b ⊗ₜ m))).trans ?_
    rw [← map_smul, smul_tmul']
    rfl) z

/-- The value at the unit in the first variable. -/
theorem map_atUnit_spread (m : M) (z : A ⊗[k] A) :
    (functionsMap γ (atUnit γ M)).hom (spread γ M m z) =
      toFunctions γ M (TensorProduct.lid k A (Coalgebra.counit.rTensor A z) ⊗ₜ m) :=
  comp_spread (f := functionsMap γ (atUnit γ M)) (L := (toFunctions γ M).toLinearMap ∘ₗ
    (TensorProduct.mk k A M).flip m ∘ₗ (TensorProduct.lid k A).toLinearMap ∘ₗ
      Coalgebra.counit.rTensor A) (fun b c ↦ by
    refine (functionsMap_tmul (atUnit γ M) c _).trans (congrArg (toFunctions γ M) ?_)
    rw [atUnit_tmul, tmul_smul, smul_tmul']
    rfl) z

variable (γ M) in
/-- The map `a ⊗ (b ⊗ c) ↦ c ⊗ (b ⊗ (a ⊗ m))`. -/
def spreadCube (m : M) :
    A ⊗[k] (A ⊗[k] A) →ₗ[k] functions γ (functions γ (functions γ M)) :=
  TensorProduct.lift (spread γ (functions γ M) ∘ₗ (toFunctions γ M).toLinearMap ∘ₗ
    (TensorProduct.mk k A M).flip m)

/-- The product of the last two variables. -/
theorem ofProduct_spread (m : M) (z : A ⊗[k] A) :
    (ofProduct γ (functions γ M)).hom (spread γ M m z) =
      spreadCube γ M m (Coalgebra.comul.lTensor A z) :=
  comp_spread (f := ofProduct γ (functions γ M))
    (L := spreadCube γ M m ∘ₗ Coalgebra.comul.lTensor A) (fun _ _ ↦ rfl) z

/-- The product of the first two variables. -/
theorem map_ofProduct_spread (m : M) (z : A ⊗[k] A) :
    (functionsMap γ (ofProduct γ M)).hom (spread γ M m z) =
      spreadCube γ M m (TensorProduct.assoc k A A A (Coalgebra.comul.rTensor A z)) := by
  refine comp_spread (f := functionsMap γ (ofProduct γ M))
    (L := spreadCube γ M m ∘ₗ (TensorProduct.assoc k A A A).toLinearMap ∘ₗ
      Coalgebra.comul.rTensor A) (fun b c ↦ ?_) z
  refine (functionsMap_tmul (ofProduct γ M) c _).trans ?_
  have key : ∀ w : A ⊗[k] A, toFunctions γ (functions γ (functions γ M)) (c ⊗ₜ spread γ M m w) =
      spreadCube γ M m (TensorProduct.assoc k A A A (w ⊗ₜ c)) := fun w ↦ by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz => rw [map_add, tmul_add, map_add, hy, hz, add_tmul, map_add, map_add]
    | tmul a b =>
      rw [spread_tmul, TensorProduct.assoc_tmul]
      exact (spread_tmul (toFunctions γ M (a ⊗ₜ m)) b c).symm
  exact key (Coalgebra.comul b)

/-- The value at the unit is natural. -/
theorem functionsMap_atUnit (f : M ⟶ N) : functionsMap γ f ≫ atUnit γ N = atUnit γ M ≫ f :=
  functions_hom_ext fun _ m ↦ (LinearMap.map_smul_of_tower f.hom _ m).symm

/-- The functions of a product are natural. -/
theorem functionsMap_ofProduct (f : M ⟶ N) :
    functionsMap γ f ≫ ofProduct γ N = ofProduct γ M ≫ functionsMap γ (functionsMap γ f) :=
  functions_hom_ext fun a m ↦ by
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply, functionsMap_tmul, ofProduct_tmul,
      ofProduct_tmul]
    exact (comp_spread (f := functionsMap γ (functionsMap γ f)) (L := spread γ N (f.hom m))
      (fun b c ↦ by rw [functionsMap_tmul, functionsMap_tmul, spread_tmul]) _).symm

/-- The functions of a product of three elements. -/
theorem ofProduct_map_ofProduct : ofProduct γ M ≫ functionsMap γ (ofProduct γ M) =
    ofProduct γ M ≫ ofProduct γ (functions γ M) :=
  functions_hom_ext fun a m ↦ by
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply, ofProduct_tmul, map_ofProduct_spread,
      ofProduct_spread, Coalgebra.coassoc_apply]

/-- The functions of a product with the unit on one side. -/
theorem ofProduct_atUnit : ofProduct γ M ≫ atUnit γ (functions γ M) = 𝟙 (functions γ M) :=
  functions_hom_ext fun a m ↦ by
    rw [ModuleCat.comp_apply, ofProduct_tmul, atUnit_spread, Coalgebra.lTensor_counit_comul,
      TensorProduct.rid_tmul, one_smul]
    rfl

/-- The functions of a product with the unit on the other side. -/
theorem ofProduct_map_atUnit : ofProduct γ M ≫ functionsMap γ (atUnit γ M) = 𝟙 (functions γ M) :=
  functions_hom_ext fun a m ↦ by
    rw [ModuleCat.comp_apply, ofProduct_tmul, map_atUnit_spread, Coalgebra.rTensor_counit_comul,
      TensorProduct.lid_tmul, one_smul]
    rfl

variable (γ) in
/-- The comonad `act*` of an action on an algebra, on the category of modules. -/
def comonad : Comonad (ModuleCat.{u} U) where
  toFunctor := functionsFunctor γ
  ε.app := atUnit γ
  ε.naturality _ _ := functionsMap_atUnit
  δ.app := ofProduct γ
  δ.naturality _ _ := functionsMap_ofProduct
  coassoc _ := ofProduct_map_ofProduct
  left_counit _ := ofProduct_atUnit
  right_counit _ := ofProduct_map_atUnit

end ComplementaryLemmas.HarishChandraModules
