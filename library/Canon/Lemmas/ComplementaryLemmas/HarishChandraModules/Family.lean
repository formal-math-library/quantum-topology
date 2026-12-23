/-
Families of modules over an algebra, with a strict base change.
-/
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Families of modules over an algebra

Let `U` be an algebra over a commutative ring `k`.  A family of `U`-modules over `Spec R` is taken
here in the form of a `k`-module `V` with an action of `U` on `R ⊗ V` by `R`-linear maps.  In this
form the base change along `R → R'` keeps the module `V`, so that it is a functor on the nose and
the families are a functor from the commutative `k`-algebras to the categories.

## Main results

All names are in `ComplementaryLemmas.HarishChandraModules`.

* `push`: the base change of linear maps between extended modules.
* `Family`, `Family.baseChange`: the families over `Spec R` and their base change.
* `families`: the functor of the families.
-/

noncomputable section

open CategoryTheory TensorProduct

universe u

namespace ComplementaryLemmas.HarishChandraModules

section BaseChange

variable {k : Type*} [CommRing k] {R R' R'' : Type*} [CommRing R] [Algebra k R] [CommRing R']
  [Algebra k R'] [CommRing R''] [Algebra k R''] {V W X : Type*} [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] [AddCommGroup X] [Module k X]

/-- The base change of a linear map between extended modules along a homomorphism `f : R → R'` of
algebras: the `R'`-linear map with the same values, carried along `f`, on the vectors `1 ⊗ v`. -/
def push (f : R →ₐ[k] R') (φ : R ⊗[k] V →ₗ[R] R ⊗[k] W) : R' ⊗[k] V →ₗ[R'] R' ⊗[k] W :=
  (f.toLinearMap.rTensor W ∘ₗ φ.restrictScalars k ∘ₗ TensorProduct.mk k R V 1).liftBaseChange R'

/-- The base change carries along the values on the vectors `1 ⊗ v`. -/
@[simp]
theorem push_one_tmul (f : R →ₐ[k] R') (φ : R ⊗[k] V →ₗ[R] R ⊗[k] W) (v : V) :
    push f φ (1 ⊗ₜ v) = f.toLinearMap.rTensor W (φ (1 ⊗ₜ v)) := by
  simp [push]

/-- Linear maps out of an extended module that agree on the vectors `1 ⊗ v` are equal. -/
theorem ext_one_tmul {N : Type*} [AddCommGroup N] [Module R N] {φ ψ : R ⊗[k] V →ₗ[R] N}
    (h : ∀ v, φ (1 ⊗ₜ v) = ψ (1 ⊗ₜ v)) : φ = ψ := by
  refine LinearMap.ext fun x ↦ ?_
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul r v =>
    have : r ⊗ₜ[k] v = r • ((1 : R) ⊗ₜ[k] v) := by rw [smul_tmul', smul_eq_mul, mul_one]
    rw [this, map_smul, map_smul, h]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- The base change is compatible with the change of scalars on all vectors. -/
theorem push_rTensor (f : R →ₐ[k] R') (φ : R ⊗[k] V →ₗ[R] R ⊗[k] W) (x : R ⊗[k] V) :
    push f φ (f.toLinearMap.rTensor V x) = f.toLinearMap.rTensor W (φ x) := by
  have hs : ∀ (r : R) (y : R ⊗[k] W),
      f.toLinearMap.rTensor W (r • y) = f r • f.toLinearMap.rTensor W y := fun r y ↦ by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul s w => simp [smul_tmul']
    | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul r v =>
    have h₁ : r ⊗ₜ[k] v = r • ((1 : R) ⊗ₜ[k] v) := by rw [smul_tmul', smul_eq_mul, mul_one]
    have h₂ : f r ⊗ₜ[k] v = f r • ((1 : R') ⊗ₜ[k] v) := by rw [smul_tmul', smul_eq_mul, mul_one]
    rw [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, h₂, map_smul, push_one_tmul, h₁,
      map_smul, hs]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

/-- The base change of the identity is the identity. -/
@[simp]
theorem push_id (f : R →ₐ[k] R') : push f (LinearMap.id : R ⊗[k] V →ₗ[R] R ⊗[k] V) =
    LinearMap.id :=
  ext_one_tmul fun v ↦ by simp

/-- The base change of a composite is the composite of the base changes. -/
theorem push_comp (f : R →ₐ[k] R') (ψ : R ⊗[k] W →ₗ[R] R ⊗[k] X)
    (φ : R ⊗[k] V →ₗ[R] R ⊗[k] W) : push f (ψ ∘ₗ φ) = push f ψ ∘ₗ push f φ :=
  ext_one_tmul fun v ↦ by simp [push_rTensor]

/-- The base change along the identity is the identity. -/
@[simp]
theorem push_algHom_id (φ : R ⊗[k] V →ₗ[R] R ⊗[k] W) : push (AlgHom.id k R) φ = φ :=
  ext_one_tmul fun v ↦ by simp

/-- The base change along a composite is done in two steps. -/
theorem push_algHom_comp (f : R →ₐ[k] R') (g : R' →ₐ[k] R'') (φ : R ⊗[k] V →ₗ[R] R ⊗[k] W) :
    push (g.comp f) φ = push g (push f φ) :=
  ext_one_tmul fun v ↦ by
    rw [push_one_tmul, push_one_tmul, push_one_tmul, AlgHom.comp_toLinearMap,
      LinearMap.rTensor_comp_apply]

/-- The base change is additive. -/
theorem push_add (f : R →ₐ[k] R') (φ ψ : R ⊗[k] V →ₗ[R] R ⊗[k] W) :
    push f (φ + ψ) = push f φ + push f ψ :=
  ext_one_tmul fun v ↦ by simp

/-- The base change is semilinear. -/
theorem push_smul (f : R →ₐ[k] R') (r : R) (φ : R ⊗[k] V →ₗ[R] R ⊗[k] W) :
    push f (r • φ) = f r • push f φ :=
  ext_one_tmul fun v ↦ by
    have hs : ∀ y : R ⊗[k] W,
        f.toLinearMap.rTensor W (r • y) = f r • f.toLinearMap.rTensor W y := fun y ↦ by
      induction y using TensorProduct.induction_on with
      | zero => simp
      | tmul s w => simp [smul_tmul']
      | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
    simp [hs]

/-- The base change of endomorphisms, as a homomorphism of algebras over `k`. -/
def pushEnd (f : R →ₐ[k] R') (V : Type*) [AddCommGroup V] [Module k V] :
    Module.End R (R ⊗[k] V) →ₐ[k] Module.End R' (R' ⊗[k] V) :=
  AlgHom.ofLinearMap
    { toFun := push f
      map_add' := push_add f
      map_smul' := fun c φ ↦ by
        rw [← algebraMap_smul R c φ, push_smul, AlgHom.commutes, algebraMap_smul]
        rfl }
    (push_id f) (push_comp f)

/-- The values of `pushEnd`. -/
@[simp]
theorem pushEnd_apply (f : R →ₐ[k] R') (φ : Module.End R (R ⊗[k] V)) :
    pushEnd f V φ = push f φ :=
  rfl

end BaseChange

variable (k : Type u) [CommRing k] (U : Type u) [Ring U] [Algebra k U]

/-- A family of `U`-modules over `Spec R` for a commutative `k`-algebra `R`: a `k`-module `V` with
an action of `U` on the extended module `R ⊗ V` by `R`-linear maps. -/
structure Family (R : Type u) [CommRing R] [Algebra k R] where
  /-- The module `V`. -/
  carrier : ModuleCat.{u} k
  /-- The action on `R ⊗ V`. -/
  act : U →ₐ[k] Module.End R (R ⊗[k] carrier)

namespace Family

variable {k U} {R : Type u} [CommRing R] [Algebra k R]

/-- A morphism of families: an `R`-linear map of the extended modules that commutes with `U`. -/
@[ext]
structure Hom (X Y : Family k U R) where
  /-- The map `R ⊗ V → R ⊗ W`. -/
  toLinearMap : R ⊗[k] X.carrier →ₗ[R] R ⊗[k] Y.carrier
  comm (x : U) : toLinearMap ∘ₗ X.act x = Y.act x ∘ₗ toLinearMap

instance : Category (Family k U R) where
  Hom := Hom
  id X := ⟨LinearMap.id, fun _ ↦ rfl⟩
  comp f g := ⟨g.toLinearMap ∘ₗ f.toLinearMap, fun x ↦ by
    rw [LinearMap.comp_assoc, f.comm, ← LinearMap.comp_assoc, g.comm, LinearMap.comp_assoc]⟩

/-- The linear map of a morphism. -/
abbrev Hom.lin {X Y : Family k U R} (f : X ⟶ Y) :
    R ⊗[k] X.carrier →ₗ[R] R ⊗[k] Y.carrier :=
  Hom.toLinearMap f

/-- Two morphisms of families with the same linear map are equal. -/
theorem hom_ext {X Y : Family k U R} {f g : X ⟶ Y} (h : Hom.lin f = Hom.lin g) : f = g :=
  Hom.ext h

/-- The linear map of the identity. -/
@[simp]
theorem lin_id (X : Family k U R) : Hom.lin (𝟙 X) = LinearMap.id :=
  rfl

/-- The linear map of a composite. -/
@[simp]
theorem lin_comp {X Y Z : Family k U R} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Hom.lin (f ≫ g) = Hom.lin g ∘ₗ Hom.lin f :=
  rfl

/-- The linear map of an equality between two actions on one module is the identity. -/
theorem lin_eqToHom {V : ModuleCat.{u} k}
    {a b : U →ₐ[k] Module.End R (R ⊗[k] V)} (h : (⟨V, a⟩ : Family k U R) = ⟨V, b⟩) :
    Hom.lin (eqToHom h) = LinearMap.id := by
  have : a = b := by simpa using h
  subst this
  rfl

/-- Morphisms with the same linear map agree up to equalities between their ends. -/
theorem eq_eqToHom_comp {V W : ModuleCat.{u} k}
    {a a' : U →ₐ[k] Module.End R (R ⊗[k] V)} {b b' : U →ₐ[k] Module.End R (R ⊗[k] W)}
    (ha : (⟨V, a⟩ : Family k U R) = ⟨V, a'⟩) (hb : (⟨W, b'⟩ : Family k U R) = ⟨W, b⟩)
    (φ : (⟨V, a⟩ : Family k U R) ⟶ ⟨W, b⟩) (ψ : (⟨V, a'⟩ : Family k U R) ⟶ ⟨W, b'⟩)
    (h : Hom.lin φ = Hom.lin ψ) : φ = eqToHom ha ≫ ψ ≫ eqToHom hb :=
  hom_ext (by rw [lin_comp, lin_comp, lin_eqToHom, lin_eqToHom, LinearMap.id_comp,
    LinearMap.comp_id, h])

variable {R' R'' : Type u} [CommRing R'] [Algebra k R'] [CommRing R''] [Algebra k R'']

/-- The base change of families along a homomorphism of algebras. The module `V` stays. -/
@[simps obj_carrier obj_act]
def baseChange (f : R →ₐ[k] R') : Family k U R ⥤ Family k U R' where
  obj X := ⟨X.carrier, (pushEnd f X.carrier).comp X.act⟩
  map φ := ⟨push f (Hom.lin φ), fun x ↦ by
    change push f _ ∘ₗ push f _ = push f _ ∘ₗ push f _
    rw [← push_comp, ← push_comp]
    exact congrArg (push f) (φ.comm x)⟩
  map_id X := hom_ext (push_id f)
  map_comp φ ψ := hom_ext (push_comp f _ _)

/-- The linear map of a base change. -/
@[simp]
theorem lin_baseChange_map (f : R →ₐ[k] R') {X Y : Family k U R} (φ : X ⟶ Y) :
    Hom.lin ((baseChange f).map φ) = push f (Hom.lin φ) :=
  rfl

/-- The base change along the identity is the identity. -/
theorem baseChange_id : (baseChange (AlgHom.id k R) : Family k U R ⥤ Family k U R) = 𝟭 _ :=
  CategoryTheory.Functor.ext
    (fun X ↦ congrArg (fun a ↦ (⟨X.carrier, a⟩ : Family k U R))
      (AlgHom.ext fun x ↦ push_algHom_id (X.act x)))
    fun _ _ φ ↦ eq_eqToHom_comp _ _ _ _ (push_algHom_id (Hom.lin φ))

/-- The base change along a composite is done in two steps. -/
theorem baseChange_comp (f : R →ₐ[k] R') (g : R' →ₐ[k] R'') :
    (baseChange (g.comp f) : Family k U R ⥤ Family k U R'') = baseChange f ⋙ baseChange g :=
  CategoryTheory.Functor.ext
    (fun X ↦ congrArg (fun a ↦ (⟨X.carrier, a⟩ : Family k U R''))
      (AlgHom.ext fun x ↦ push_algHom_comp f g (X.act x)))
    fun _ _ φ ↦ eq_eqToHom_comp _ _ _ _ (push_algHom_comp f g (Hom.lin φ))

end Family

open Family in
/-- The families of `U`-modules over the spectra of the commutative `k`-algebras. -/
def families : CommAlgCat.{u} k ⥤ Cat.{u, u + 1} where
  obj R := Cat.of (Family k U R)
  map f := (baseChange f.hom).toCatHom
  map_id _ := Cat.ext baseChange_id
  map_comp f g := Cat.ext (baseChange_comp f.hom g.hom)

end ComplementaryLemmas.HarishChandraModules
