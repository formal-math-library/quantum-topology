import Canon.Algebra.Homology.MatrixFactorization.Category
import Canon.Algebra.Homology.MatrixFactorization.TensorProduct
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.RingTheory.MvPowerSeries.Rename
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Tensor product of matrix factorizations over shared variables

Let `x`, `y`, `z` be pairwise disjoint sets of variables and `w₁ ∈ K[[x]]`, `w₂ ∈ K[[y]]`,
`w₃ ∈ K[[z]]`.  For a factorization `M` of `w₁(x) - w₂(y)` over `K[[x, y]]` and a factorization
`N` of `w₂(y) - w₃(z)` over `K[[y, z]]`, Khovanov and Rozansky (*Matrix factorizations and link
homology*, section 6, p. 30) form the tensor product `M ⊗_y N`, a factorization of
`w₁(x) - w₃(z)`: its modules are sums of the completed tensor products `Mʲ ⊗̂_{K[[y]]} Nᵏ`, which
are modules over `K[[x, y, z]]`, the completion of `K[[x, y]] ⊗_{K[[y]]} K[[y, z]]`, and the
variables `y` become internal.

## Main definitions

* `MatrixFactorization.HomotopyCategory.tensorShared.CompletedTensor`: for algebras `A`, `B` over
  `C` and an algebra `S` over both, the `S`-module `S ⊗_{A ⊗_C B} (M ⊗_C N)` made from an
  `A`-module `M` and a `B`-module `N`; `CompletedTensor.tmul s m n` is its element
  `s ⊗ (m ⊗ n)`, `CompletedTensor.map f g` the map induced by linear maps `f` and `g`, and
  `CompletedTensor.mulMap` the multiplication map `S ⊗_{A ⊗_C B} (A ⊗_C B) → S`.
* `Duplex.completedTensor`, `Duplex.completedTensorFunctor`: the tensor product of two duplexes
  formed with these modules, and its functoriality.
* `MatrixFactorization.tensorSharedFunctor`: the bifunctor `(M, N) ↦ M ⊗_y N` on factorizations
  over rings of power series.
* `MatrixFactorization.HomotopyCategory.tensorShared`: the bifunctor on homotopy categories.

## Main statements

* `MatrixFactorization.HomotopyCategory.tensorShared.CompletedTensor.hom_ext`: a linear map on a
  completed tensor product is determined by its values on the elements `1 ⊗ (m ⊗ n)`.
* `Duplex.homotopic_completedTensorHom_left`, `Duplex.homotopic_completedTensorHom_right`: the
  tensor product of homomorphisms respects homotopy in each variable.
-/

universe v u

open CategoryTheory TensorProduct

noncomputable section

namespace MatrixFactorization.HomotopyCategory.tensorShared

section Completed

variable (C A B S : Type u) [CommRing C] [CommRing A] [CommRing B] [CommRing S]
  [Algebra C A] [Algebra C B] [Algebra C S] [Algebra A S] [Algebra B S]
  [IsScalarTower C A S] [IsScalarTower C B S]

variable (M N : Type v) [AddCommGroup M] [AddCommGroup N] [Module C M] [Module C N]
  [Module A M] [Module B N] [IsScalarTower C A M] [IsScalarTower C B N]

/-- On `M ⊗_C N` the multiplication by `a ∈ A` on the first factor commutes with the
multiplication by `b ∈ B` on the second. -/
theorem commute_rTensor_lTensor (a : A) (b : B) :
    Commute (((Module.End.rTensorAlgHom C M N).comp (Algebra.lsmul C C M)) a)
      (((Module.End.lTensorAlgHom C N M).comp (Algebra.lsmul C C N)) b) := by
  refine LinearMap.ext fun t => ?_
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul m n =>
    change LinearMap.rTensor N _ (LinearMap.lTensor M _ (m ⊗ₜ[C] n)) =
      LinearMap.lTensor M _ (LinearMap.rTensor N _ (m ⊗ₜ[C] n))
    simp only [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The action of `A ⊗_C B` on the tensor product `M ⊗_C N` of an `A`-module `M` and a
`B`-module `N`: the element `a ⊗ b` acts by `m ⊗ n ↦ a m ⊗ b n`. -/
def tensorAction : A ⊗[C] B →ₐ[C] Module.End C (M ⊗[C] N) :=
  Algebra.TensorProduct.lift
    ((Module.End.rTensorAlgHom C M N).comp (Algebra.lsmul C C M))
    ((Module.End.lTensorAlgHom C N M).comp (Algebra.lsmul C C N))
    (commute_rTensor_lTensor C A B M N)

/-- The tensor product `M ⊗_C N` of an `A`-module and a `B`-module as a module over `A ⊗_C B`,
with `(a ⊗ b) • (m ⊗ n) = a m ⊗ b n`. -/
@[instance_reducible]
def tensorModule : Module (A ⊗[C] B) (M ⊗[C] N) :=
  Module.compHom _ (tensorAction C A B M N).toRingHom

attribute [local instance] tensorModule

/-- The action of `a ⊗ b` sends `m ⊗ n` to `a m ⊗ b n`. -/
theorem tensorAction_tmul (a : A) (b : B) (m : M) (n : N) :
    tensorAction C A B M N (a ⊗ₜ[C] b) (m ⊗ₜ[C] n) = (a • m) ⊗ₜ[C] (b • n) := by
  rw [tensorAction, Algebra.TensorProduct.lift_tmul]
  change LinearMap.rTensor N _ (LinearMap.lTensor M _ (m ⊗ₜ[C] n)) = _
  simp only [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]
  rfl

/-- The element `a ⊗ b` of `A ⊗_C B` sends `m ⊗ n` to `a m ⊗ b n`. -/
theorem tmul_smul_tmul (a : A) (b : B) (m : M) (n : N) :
    (a ⊗ₜ[C] b) • (m ⊗ₜ[C] n) = (a • m) ⊗ₜ[C] (b • n) :=
  tensorAction_tmul C A B M N a b m n

/-- On `A ⊗_C B` itself, the action of `A ⊗_C B` through the two factors is multiplication. -/
theorem tensorAction_apply_eq_mul (x t : A ⊗[C] B) : tensorAction C A B A B x t = x * t := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero, LinearMap.zero_apply, zero_mul]
  | tmul a b =>
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero, mul_zero]
    | tmul a' b' =>
      rw [tensorAction_tmul, Algebra.TensorProduct.tmul_mul_tmul, smul_eq_mul, smul_eq_mul]
    | add t t' ht ht' => rw [map_add, mul_add, ht, ht']
  | add x y hx hy => rw [map_add, LinearMap.add_apply, add_mul, hx, hy]

variable {M N}
variable {M' N' : Type v} [AddCommGroup M'] [AddCommGroup N'] [Module C M'] [Module C N']
  [Module A M'] [Module B N'] [IsScalarTower C A M'] [IsScalarTower C B N']

/-- The tensor product of an `A`-linear map and a `B`-linear map commutes with the action of
`A ⊗_C B`. -/
theorem map_tensor_smul (f : M →ₗ[A] M') (g : N →ₗ[B] N') (x : A ⊗[C] B) (t : M ⊗[C] N) :
    TensorProduct.map (f.restrictScalars C) (g.restrictScalars C) (x • t) =
      x • TensorProduct.map (f.restrictScalars C) (g.restrictScalars C) t := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul m n =>
      simp only [tmul_smul_tmul, TensorProduct.map_tmul, LinearMap.coe_restrictScalars, map_smul]
    | add t t' ht ht' => simp only [smul_add, map_add, ht, ht']
  | add x y hx hy => simp only [add_smul, map_add, hx, hy]

/-- The tensor product `f ⊗ g : M ⊗_C N → M' ⊗_C N'` of an `A`-linear map `f` and a `B`-linear
map `g`, as a linear map over `A ⊗_C B`. -/
def tensorMap (f : M →ₗ[A] M') (g : N →ₗ[B] N') : M ⊗[C] N →ₗ[A ⊗[C] B] M' ⊗[C] N' :=
  { TensorProduct.map (f.restrictScalars C) (g.restrictScalars C) with
    map_smul' := map_tensor_smul C A B f g }

/-- A commutative ring `S` that is an algebra over `A` and over `B`, compatibly over `C`, as an
algebra over `A ⊗_C B`: the structure map sends `a ⊗ b` to the product of the images of `a` and
`b` in `S`. -/
@[instance_reducible]
def tensorAlgebra : Algebra (A ⊗[C] B) S :=
  (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom C A S)
    (IsScalarTower.toAlgHom C B S)).toRingHom.toAlgebra

attribute [local instance] tensorAlgebra

/-- The structure map `A ⊗_C B → S` sends `a ⊗ b` to the product of the images of `a` and `b`. -/
theorem algebraMap_tmul (a : A) (b : B) :
    algebraMap (A ⊗[C] B) S (a ⊗ₜ[C] b) = algebraMap A S a * algebraMap B S b := rfl

variable (M N)

/-- The completed tensor product `M ⊗̂_C N` of an `A`-module `M` and a `B`-module `N` over the
common base ring `C`, formed in an algebra `S` over `A` and `B`: the tensor product `M ⊗_C N`,
which is a module over `A ⊗_C B`, extended to `S` along the ring homomorphism
`A ⊗_C B → S`, `a ⊗ b ↦ a b`; that is, the `S`-module `S ⊗_{A ⊗_C B} (M ⊗_C N)`.
For `A = K[[x, y]]`, `B = K[[y, z]]`, `C = K[[y]]` and `S = K[[x, y, z]]`, the completion of
`K[[x, y]] ⊗_{K[[y]]} K[[y, z]]`, this is the completed tensor product `M ⊗̂_{K[[y]]} N`. -/
def CompletedTensor : Type (max u v) :=
  S ⊗[A ⊗[C] B] (M ⊗[C] N)

instance : AddCommGroup (CompletedTensor C A B S M N) :=
  inferInstanceAs (AddCommGroup (S ⊗[A ⊗[C] B] (M ⊗[C] N)))

instance : Module S (CompletedTensor C A B S M N) :=
  inferInstanceAs (Module S (S ⊗[A ⊗[C] B] (M ⊗[C] N)))

namespace CompletedTensor

variable {C A B S M N}

/-- The element `s ⊗ (m ⊗ n)` of the completed tensor product `S ⊗_{A ⊗_C B} (M ⊗_C N)`. -/
def tmul (s : S) (m : M) (n : N) : CompletedTensor C A B S M N :=
  s ⊗ₜ[A ⊗[C] B] (m ⊗ₜ[C] n)

variable (C A B S)

/-- The map `f ⊗̂ g : M ⊗̂_C N → M' ⊗̂_C N'` of completed tensor products induced by an `A`-linear
map `f : M → M'` and a `B`-linear map `g : N → N'`; it sends `s ⊗ (m ⊗ n)` to
`s ⊗ (f m ⊗ g n)`. -/
def map (f : M →ₗ[A] M') (g : N →ₗ[B] N') :
    CompletedTensor C A B S M N →ₗ[S] CompletedTensor C A B S M' N' :=
  (tensorMap C A B f g).baseChange S

/-- The multiplication map `S ⊗_{A ⊗_C B} (A ⊗_C B) → S` on the completed tensor product of `A`
and `B` themselves; it sends `s ⊗ (a ⊗ b)` to the product of `s` and the images of `a` and `b`
in `S`. -/
def mulMap : CompletedTensor C A B S A B →ₗ[S] S :=
  letI : Module (A ⊗[C] B) (A ⊗[C] B) := tensorModule C A B A B
  LinearMap.liftBaseChange S
    { toFun := algebraMap (A ⊗[C] B) S
      map_add' := map_add _
      map_smul' := fun x t => by
        change algebraMap (A ⊗[C] B) S (tensorAction C A B A B x t) = x • algebraMap (A ⊗[C] B) S t
        rw [tensorAction_apply_eq_mul, map_mul, Algebra.smul_def] }

variable {C A B S}

/-- The map `f ⊗̂ g` sends `s ⊗ (m ⊗ n)` to `s ⊗ (f m ⊗ g n)`. -/
theorem map_tmul (f : M →ₗ[A] M') (g : N →ₗ[B] N') (s : S) (m : M) (n : N) :
    map C A B S f g (tmul s m n) = tmul s (f m) (g n) := rfl

/-- The multiplication map sends `s ⊗ (a ⊗ b)` to `s a b`. -/
theorem mulMap_tmul (s : S) (a : A) (b : B) :
    mulMap C A B S (tmul s a b) = s * (algebraMap A S a * algebraMap B S b) :=
  rfl

end CompletedTensor

variable {C A B S M N}

/-- A linear map on `S ⊗_{A ⊗_C B} (M ⊗_C N)` is determined by its values on the elements
`1 ⊗ (m ⊗ n)`. -/
theorem tensor_hom_ext {P : Type*} [AddCommGroup P] [Module S P]
    {φ ψ : S ⊗[A ⊗[C] B] (M ⊗[C] N) →ₗ[S] P}
    (h : ∀ m n, φ (1 ⊗ₜ[A ⊗[C] B] (m ⊗ₜ[C] n)) = ψ (1 ⊗ₜ[A ⊗[C] B] (m ⊗ₜ[C] n))) : φ = ψ := by
  refine LinearMap.ext fun x => ?_
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul s t =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul m n =>
      have e : s ⊗ₜ[A ⊗[C] B] (m ⊗ₜ[C] n) = s • ((1 : S) ⊗ₜ[A ⊗[C] B] (m ⊗ₜ[C] n)) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [e, map_smul, map_smul, h]
    | add t t' ht ht' =>
      rw [TensorProduct.tmul_add, map_add, map_add, ht, ht']
  | add x y hx hy => rw [map_add, map_add, hx, hy]

namespace CompletedTensor

/-- A linear map on a completed tensor product is determined by its values on the elements
`1 ⊗ (m ⊗ n)`. -/
theorem hom_ext {P : Type*} [AddCommGroup P] [Module S P]
    {φ ψ : CompletedTensor C A B S M N →ₗ[S] P}
    (h : ∀ m n, φ (tmul 1 m n) = ψ (tmul 1 m n)) : φ = ψ :=
  tensor_hom_ext h

/-- The element `s ⊗ (m ⊗ n)` is additive in `s`. -/
theorem tmul_add_left (s s' : S) (m : M) (n : N) :
    (tmul (s + s') m n : CompletedTensor C A B S M N) = tmul s m n + tmul s' m n :=
  TensorProduct.add_tmul _ _ _

/-- The element `s ⊗ (m ⊗ n)` is additive in `m`. -/
theorem tmul_add_mid (s : S) (m m' : M) (n : N) :
    (tmul s (m + m') n : CompletedTensor C A B S M N) = tmul s m n + tmul s m' n := by
  change s ⊗ₜ[A ⊗[C] B] ((m + m') ⊗ₜ[C] n) = _
  rw [TensorProduct.add_tmul, TensorProduct.tmul_add]
  rfl

/-- The element `s ⊗ (m ⊗ n)` is additive in `n`. -/
theorem tmul_add_right (s : S) (m : M) (n n' : N) :
    (tmul s m (n + n') : CompletedTensor C A B S M N) = tmul s m n + tmul s m n' := by
  change s ⊗ₜ[A ⊗[C] B] (m ⊗ₜ[C] (n + n')) = _
  rw [TensorProduct.tmul_add, TensorProduct.tmul_add]
  rfl

/-- A scalar of `S` multiplies the first entry of `s ⊗ (m ⊗ n)`. -/
theorem smul_tmul (s' s : S) (m : M) (n : N) :
    s' • (tmul s m n : CompletedTensor C A B S M N) = tmul (s' * s) m n :=
  TensorProduct.smul_tmul' _ _ _

/-- A scalar of `A` on the first factor acts as its image in `S`. -/
theorem tmul_smul_mid (s : S) (a : A) (m : M) (n : N) :
    (tmul s (a • m) n : CompletedTensor C A B S M N) = algebraMap A S a • tmul s m n := by
  have e : (a • m) ⊗ₜ[C] n = (a ⊗ₜ[C] (1 : B)) • (m ⊗ₜ[C] n) := by
    rw [tmul_smul_tmul, one_smul]
  change s ⊗ₜ[A ⊗[C] B] ((a • m) ⊗ₜ[C] n) = algebraMap A S a • (s ⊗ₜ[A ⊗[C] B] (m ⊗ₜ[C] n))
  rw [e, ← TensorProduct.smul_tmul, TensorProduct.smul_tmul', Algebra.smul_def,
    algebraMap_tmul, map_one, mul_one, smul_eq_mul]

/-- A scalar of `B` on the second factor acts as its image in `S`. -/
theorem tmul_smul_right (s : S) (b : B) (m : M) (n : N) :
    (tmul s m (b • n) : CompletedTensor C A B S M N) = algebraMap B S b • tmul s m n := by
  have e : m ⊗ₜ[C] (b • n) = ((1 : A) ⊗ₜ[C] b) • (m ⊗ₜ[C] n) := by
    rw [tmul_smul_tmul, one_smul]
  change s ⊗ₜ[A ⊗[C] B] (m ⊗ₜ[C] (b • n)) = algebraMap B S b • (s ⊗ₜ[A ⊗[C] B] (m ⊗ₜ[C] n))
  rw [e, ← TensorProduct.smul_tmul, TensorProduct.smul_tmul', Algebra.smul_def,
    algebraMap_tmul, map_one, one_mul, smul_eq_mul]

variable {M'' N'' : Type v} [AddCommGroup M''] [AddCommGroup N''] [Module C M''] [Module C N'']
  [Module A M''] [Module B N''] [IsScalarTower C A M''] [IsScalarTower C B N'']

/-- The map induced by two identity maps is the identity. -/
theorem map_id :
    map C A B S (LinearMap.id : M →ₗ[A] M) (LinearMap.id : N →ₗ[B] N) = LinearMap.id :=
  hom_ext fun _ _ => rfl

/-- The map induced by two composites is the composite of the induced maps. -/
theorem map_comp (f' : M' →ₗ[A] M'') (f : M →ₗ[A] M') (g' : N' →ₗ[B] N'') (g : N →ₗ[B] N') :
    map C A B S (f' ∘ₗ f) (g' ∘ₗ g) = map C A B S f' g' ∘ₗ map C A B S f g :=
  hom_ext fun _ _ => rfl

/-- Applying two induced maps in turn is applying the map induced by the composites. -/
theorem map_map (f' : M' →ₗ[A] M'') (f : M →ₗ[A] M') (g' : N' →ₗ[B] N'') (g : N →ₗ[B] N')
    (t : CompletedTensor C A B S M N) :
    map C A B S f' g' (map C A B S f g t) = map C A B S (f' ∘ₗ f) (g' ∘ₗ g) t := by
  rw [map_comp, LinearMap.comp_apply]

/-- The induced map is additive in the first map. -/
theorem map_add_left (f f' : M →ₗ[A] M') (g : N →ₗ[B] N') :
    map C A B S (f + f') g = map C A B S f g + map C A B S f' g :=
  hom_ext fun m n => by
    rw [LinearMap.add_apply, map_tmul, map_tmul, map_tmul, LinearMap.add_apply, tmul_add_mid]

/-- The induced map is additive in the second map. -/
theorem map_add_right (f : M →ₗ[A] M') (g g' : N →ₗ[B] N') :
    map C A B S f (g + g') = map C A B S f g + map C A B S f g' :=
  hom_ext fun m n => by
    rw [LinearMap.add_apply, map_tmul, map_tmul, map_tmul, LinearMap.add_apply, tmul_add_right]

/-- A scalar of `A` on the first map acts on the induced map as its image in `S`. -/
theorem map_smul_left (a : A) (f : M →ₗ[A] M') (g : N →ₗ[B] N') :
    map C A B S (a • f) g = algebraMap A S a • map C A B S f g :=
  hom_ext fun m n => by
    rw [LinearMap.smul_apply, map_tmul, map_tmul, LinearMap.smul_apply, tmul_smul_mid]

/-- A scalar of `B` on the second map acts on the induced map as its image in `S`. -/
theorem map_smul_right (b : B) (f : M →ₗ[A] M') (g : N →ₗ[B] N') :
    map C A B S f (b • g) = algebraMap B S b • map C A B S f g :=
  hom_ext fun m n => by
    rw [LinearMap.smul_apply, map_tmul, map_tmul, LinearMap.smul_apply, tmul_smul_right]

end CompletedTensor

end Completed

section DuplexLevel

variable {C A B S R : Type u} [CommRing C] [CommRing A] [CommRing B] [CommRing S] [CommRing R]
  [Algebra C A] [Algebra C B] [Algebra C S] [Algebra A S] [Algebra B S]
  [IsScalarTower C A S] [IsScalarTower C B S]

/-- A module `P` over an algebra `A` over `C`, as a module over `C`: the scalar `c` acts as its
image in `A`. -/
@[instance_reducible]
def restrictedModule (C : Type u) {A : Type u} [CommRing C] [CommRing A] [Algebra C A]
    (P : ModuleCat.{v} A) : Module C P :=
  Module.compHom P (algebraMap C A)

attribute [local instance 10] restrictedModule

/-- The actions of `C` and of `A` on an `A`-module restricted to `C` are compatible. -/
theorem restrictedModule_isScalarTower (C : Type u) {A : Type u} [CommRing C] [CommRing A]
    [Algebra C A] (P : ModuleCat.{v} A) : IsScalarTower C A P :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

attribute [local instance] restrictedModule_isScalarTower

variable {a : A} {b : B} (M : Duplex.{v} A a) (N : Duplex.{v} B b)

/-- The differential of the tensor product of two duplexes on its even part
`(M⁰ ⊗̂ N⁰) ⊕ (M¹ ⊗̂ N¹)`, with values in the odd part `(M⁰ ⊗̂ N¹) ⊕ (M¹ ⊗̂ N⁰)`: it sends
`m ⊗ n` to `d m ⊗ n + m ⊗ d n` for `m ∈ M⁰` and to `d m ⊗ n - m ⊗ d n` for `m ∈ M¹`. -/
def tensorD₀ :
    CompletedTensor C A B S M.X₀ N.X₀ × CompletedTensor C A B S M.X₁ N.X₁ →ₗ[S]
      CompletedTensor C A B S M.X₀ N.X₁ × CompletedTensor C A B S M.X₁ N.X₀ :=
  ((CompletedTensor.map C A B S .id N.d₀).prod (CompletedTensor.map C A B S M.d₀ .id)).coprod
    ((CompletedTensor.map C A B S M.d₁ .id).prod (-CompletedTensor.map C A B S .id N.d₁))

/-- The differential of the tensor product of two duplexes on its odd part
`(M⁰ ⊗̂ N¹) ⊕ (M¹ ⊗̂ N⁰)`, with values in the even part `(M⁰ ⊗̂ N⁰) ⊕ (M¹ ⊗̂ N¹)`: it sends
`m ⊗ n` to `d m ⊗ n + m ⊗ d n` for `m ∈ M⁰` and to `d m ⊗ n - m ⊗ d n` for `m ∈ M¹`. -/
def tensorD₁ :
    CompletedTensor C A B S M.X₀ N.X₁ × CompletedTensor C A B S M.X₁ N.X₀ →ₗ[S]
      CompletedTensor C A B S M.X₀ N.X₀ × CompletedTensor C A B S M.X₁ N.X₁ :=
  ((CompletedTensor.map C A B S .id N.d₁).prod (CompletedTensor.map C A B S M.d₀ .id)).coprod
    ((CompletedTensor.map C A B S M.d₁ .id).prod (-CompletedTensor.map C A B S .id N.d₀))

/-- The differential of the tensor product squares, on the even part, to the multiplication by
the sum of the images of the two potentials. -/
theorem tensorD₁_comp_tensorD₀ :
    tensorD₁ (C := C) (S := S) M N ∘ₗ tensorD₀ (C := C) (S := S) M N =
      (algebraMap A S a + algebraMap B S b) • LinearMap.id := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨p, q⟩ := x
  simp only [tensorD₀, tensorD₁, LinearMap.comp_apply, LinearMap.coprod_apply,
    LinearMap.prod_apply, Function.prod_apply, Prod.mk_add_mk, Prod.neg_mk,
    LinearMap.neg_apply, map_add, map_neg,
    CompletedTensor.map_map, LinearMap.comp_id, LinearMap.id_comp, M.d₁_comp_d₀, N.d₁_comp_d₀,
    M.d₀_comp_d₁, N.d₀_comp_d₁,
    CompletedTensor.map_smul_left, CompletedTensor.map_smul_right, CompletedTensor.map_id,
    LinearMap.smul_apply, LinearMap.id_apply, Prod.smul_mk]
  refine Prod.ext ?_ ?_
  · change _ = _
    module
  · change _ = _
    module

/-- The differential of the tensor product squares, on the odd part, to the multiplication by
the sum of the images of the two potentials. -/
theorem tensorD₀_comp_tensorD₁ :
    tensorD₀ (C := C) (S := S) M N ∘ₗ tensorD₁ (C := C) (S := S) M N =
      (algebraMap A S a + algebraMap B S b) • LinearMap.id := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨p, q⟩ := x
  simp only [tensorD₀, tensorD₁, LinearMap.comp_apply, LinearMap.coprod_apply,
    LinearMap.prod_apply, Function.prod_apply, Prod.mk_add_mk, Prod.neg_mk,
    LinearMap.neg_apply, map_add, map_neg,
    CompletedTensor.map_map, LinearMap.comp_id, LinearMap.id_comp, M.d₁_comp_d₀, N.d₁_comp_d₀,
    M.d₀_comp_d₁, N.d₀_comp_d₁,
    CompletedTensor.map_smul_left, CompletedTensor.map_smul_right, CompletedTensor.map_id,
    LinearMap.smul_apply, LinearMap.id_apply, Prod.smul_mk]
  refine Prod.ext ?_ ?_
  · change _ = _
    module
  · change _ = _
    module

variable {M N}
variable {M' : Duplex.{v} A a} {N' : Duplex.{v} B b}

/-- The maps induced by two homomorphisms of duplexes commute with the differential on the even
part of the tensor product. -/
theorem prodMap_comp_tensorD₀ (f : M ⟶ M') (g : N ⟶ N') :
    ((CompletedTensor.map C A B S f.f₀ g.f₁).prodMap (CompletedTensor.map C A B S f.f₁ g.f₀)) ∘ₗ
        tensorD₀ (C := C) (S := S) M N =
      tensorD₀ (C := C) (S := S) M' N' ∘ₗ
        ((CompletedTensor.map C A B S f.f₀ g.f₀).prodMap
          (CompletedTensor.map C A B S f.f₁ g.f₁)) := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨p, q⟩ := x
  simp only [tensorD₀, LinearMap.comp_apply, LinearMap.coprod_apply,
    LinearMap.prod_apply, Function.prod_apply, Prod.mk_add_mk, LinearMap.prodMap_apply,
    LinearMap.neg_apply, map_add, map_neg,
    CompletedTensor.map_map, LinearMap.comp_id, LinearMap.id_comp, f.comm₀, f.comm₁, g.comm₀,
    g.comm₁]

/-- The maps induced by two homomorphisms of duplexes commute with the differential on the odd
part of the tensor product. -/
theorem prodMap_comp_tensorD₁ (f : M ⟶ M') (g : N ⟶ N') :
    ((CompletedTensor.map C A B S f.f₀ g.f₀).prodMap (CompletedTensor.map C A B S f.f₁ g.f₁)) ∘ₗ
        tensorD₁ (C := C) (S := S) M N =
      tensorD₁ (C := C) (S := S) M' N' ∘ₗ
        ((CompletedTensor.map C A B S f.f₀ g.f₁).prodMap
          (CompletedTensor.map C A B S f.f₁ g.f₀)) := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨p, q⟩ := x
  simp only [tensorD₁, LinearMap.comp_apply, LinearMap.coprod_apply,
    LinearMap.prod_apply, Function.prod_apply, Prod.mk_add_mk, LinearMap.prodMap_apply,
    LinearMap.neg_apply, map_add, map_neg,
    CompletedTensor.map_map, LinearMap.comp_id, LinearMap.id_comp, f.comm₀, f.comm₁, g.comm₀,
    g.comm₁]

variable (C) (φ : R →+* S) {w : R}

/-- The tensor product of a duplex `M` over `A` and a duplex `N` over `B`, for algebras `A` and
`B` over `C` and an algebra `S` over both: its even part is `(M⁰ ⊗̂ N⁰) ⊕ (M¹ ⊗̂ N¹)`, its odd
part is `(M⁰ ⊗̂ N¹) ⊕ (M¹ ⊗̂ N⁰)`, where `⊗̂` is the completed tensor product over `C` formed in
`S`, and its differential is `d (m ⊗ n) = d m ⊗ n + (-1)ⁱ m ⊗ d n` for `m ∈ Mⁱ`.  The modules
are restricted to a ring `R` along a homomorphism `φ : R → S`, and the result is a duplex over
`R` for every `w ∈ R` whose image in `S` is the sum of the images of the two potentials. -/
def _root_.Duplex.completedTensor (M : Duplex.{v} A a) (N : Duplex.{v} B b)
    (hw : algebraMap A S a + algebraMap B S b = φ w) : Duplex.{max u v} R w where
  X₀ := (ModuleCat.restrictScalars φ).obj
    (ModuleCat.of S (CompletedTensor C A B S M.X₀ N.X₀ × CompletedTensor C A B S M.X₁ N.X₁))
  X₁ := (ModuleCat.restrictScalars φ).obj
    (ModuleCat.of S (CompletedTensor C A B S M.X₀ N.X₁ × CompletedTensor C A B S M.X₁ N.X₀))
  d₀ := ((ModuleCat.restrictScalars φ).map (ModuleCat.ofHom (tensorD₀ M N))).hom
  d₁ := ((ModuleCat.restrictScalars φ).map (ModuleCat.ofHom (tensorD₁ M N))).hom
  d₁_comp_d₀ := LinearMap.ext fun x =>
    (LinearMap.congr_fun (tensorD₁_comp_tensorD₀ (C := C) (S := S) M N) x).trans
      (by rw [hw]; rfl)
  d₀_comp_d₁ := LinearMap.ext fun x =>
    (LinearMap.congr_fun (tensorD₀_comp_tensorD₁ (C := C) (S := S) M N) x).trans
      (by rw [hw]; rfl)

/-- The homomorphism `f ⊗ g` between tensor products of duplexes induced by homomorphisms
`f : M ⟶ M'` and `g : N ⟶ N'`; on each summand `Mʲ ⊗̂ Nᵏ` it is `fʲ ⊗̂ gᵏ`. -/
def _root_.Duplex.completedTensorHom (f : M ⟶ M') (g : N ⟶ N')
    (hw : algebraMap A S a + algebraMap B S b = φ w) :
    Duplex.completedTensor C φ M N hw ⟶ Duplex.completedTensor C φ M' N' hw where
  f₀ := ((ModuleCat.restrictScalars φ).map (ModuleCat.ofHom
    ((CompletedTensor.map C A B S f.f₀ g.f₀).prodMap
      (CompletedTensor.map C A B S f.f₁ g.f₁)))).hom
  f₁ := ((ModuleCat.restrictScalars φ).map (ModuleCat.ofHom
    ((CompletedTensor.map C A B S f.f₀ g.f₁).prodMap
      (CompletedTensor.map C A B S f.f₁ g.f₀)))).hom
  comm₀ := LinearMap.ext fun x =>
    LinearMap.congr_fun (prodMap_comp_tensorD₀ (C := C) (S := S) f g) x
  comm₁ := LinearMap.ext fun x =>
    LinearMap.congr_fun (prodMap_comp_tensorD₁ (C := C) (S := S) f g) x

/-- The tensor product of duplexes as a functor of the pair `(M, N)`. -/
def _root_.Duplex.completedTensorFunctor (hw : algebraMap A S a + algebraMap B S b = φ w) :
    Duplex.{v} A a × Duplex.{v} B b ⥤ Duplex.{max u v} R w where
  obj P := Duplex.completedTensor C φ P.1 P.2 hw
  map f := Duplex.completedTensorHom C φ f.1 f.2 hw
  map_id P := by
    refine Duplex.Hom.ext ?_ ?_
    · refine LinearMap.ext fun x => ?_
      change ((CompletedTensor.map C A B S LinearMap.id LinearMap.id).prodMap
        (CompletedTensor.map C A B S LinearMap.id LinearMap.id)) x = x
      rw [CompletedTensor.map_id, CompletedTensor.map_id, LinearMap.prodMap_id]
      rfl
    · refine LinearMap.ext fun x => ?_
      change ((CompletedTensor.map C A B S LinearMap.id LinearMap.id).prodMap
        (CompletedTensor.map C A B S LinearMap.id LinearMap.id)) x = x
      rw [CompletedTensor.map_id, CompletedTensor.map_id, LinearMap.prodMap_id]
      rfl
  map_comp f g := by
    refine Duplex.Hom.ext ?_ ?_
    · refine LinearMap.ext fun x => ?_
      change ((CompletedTensor.map C A B S (g.1.f₀ ∘ₗ f.1.f₀) (g.2.f₀ ∘ₗ f.2.f₀)).prodMap
        (CompletedTensor.map C A B S (g.1.f₁ ∘ₗ f.1.f₁) (g.2.f₁ ∘ₗ f.2.f₁))) x = _
      rw [CompletedTensor.map_comp, CompletedTensor.map_comp, ← LinearMap.prodMap_comp]
      rfl
    · refine LinearMap.ext fun x => ?_
      change ((CompletedTensor.map C A B S (g.1.f₀ ∘ₗ f.1.f₀) (g.2.f₁ ∘ₗ f.2.f₁)).prodMap
        (CompletedTensor.map C A B S (g.1.f₁ ∘ₗ f.1.f₁) (g.2.f₀ ∘ₗ f.2.f₀))) x = _
      rw [CompletedTensor.map_comp, CompletedTensor.map_comp, ← LinearMap.prodMap_comp]
      rfl

variable {C}

/-- A homotopy `h` between `f` and `f'` gives the homotopy `h ⊗ 1` between `f ⊗ 1` and
`f' ⊗ 1`: the identity on the even part of the tensor product. -/
theorem prodMap_sub_prodMap_left {f f' : M ⟶ M'} (h : Duplex.Homotopy f f')
    (N : Duplex.{v} B b) :
    (CompletedTensor.map C A B S f.f₀ (LinearMap.id : N.X₀ →ₗ[B] N.X₀)).prodMap
          (CompletedTensor.map C A B S f.f₁ (LinearMap.id : N.X₁ →ₗ[B] N.X₁)) -
        (CompletedTensor.map C A B S f'.f₀ LinearMap.id).prodMap
          (CompletedTensor.map C A B S f'.f₁ LinearMap.id) =
      ((CompletedTensor.map C A B S h.h₁ LinearMap.id ∘ₗ LinearMap.snd S _ _).prod
          (CompletedTensor.map C A B S h.h₀ LinearMap.id ∘ₗ LinearMap.fst S _ _)) ∘ₗ
          tensorD₀ (C := C) (S := S) M N +
        tensorD₁ (C := C) (S := S) M' N ∘ₗ
          ((CompletedTensor.map C A B S h.h₁ LinearMap.id ∘ₗ LinearMap.snd S _ _).prod
            (CompletedTensor.map C A B S h.h₀ LinearMap.id ∘ₗ LinearMap.fst S _ _)) := by
  have e₀ : f.f₀ = f'.f₀ + (h.h₁ ∘ₗ M.d₀ + M'.d₁ ∘ₗ h.h₀) := by rw [← h.eq₀]; abel
  have e₁ : f.f₁ = f'.f₁ + (h.h₀ ∘ₗ M.d₁ + M'.d₀ ∘ₗ h.h₁) := by rw [← h.eq₁]; abel
  refine LinearMap.ext fun x => ?_
  obtain ⟨p, q⟩ := x
  simp only [tensorD₀, tensorD₁, e₀, e₁, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.comp_apply, LinearMap.coprod_apply, LinearMap.prod_apply, Function.prod_apply,
    Prod.mk_add_mk, Prod.mk_sub_mk, LinearMap.prodMap_apply, LinearMap.neg_apply, map_add,
    map_neg, LinearMap.fst_apply, LinearMap.snd_apply, CompletedTensor.map_add_left,
    CompletedTensor.map_map, LinearMap.comp_id, LinearMap.id_comp]
  refine Prod.ext ?_ ?_
  · change _ = _
    module
  · change _ = _
    module

/-- A homotopy `h` between `f` and `f'` gives the homotopy `h ⊗ 1` between `f ⊗ 1` and
`f' ⊗ 1`: the identity on the odd part of the tensor product. -/
theorem prodMap_sub_prodMap_left' {f f' : M ⟶ M'} (h : Duplex.Homotopy f f')
    (N : Duplex.{v} B b) :
    (CompletedTensor.map C A B S f.f₀ (LinearMap.id : N.X₁ →ₗ[B] N.X₁)).prodMap
          (CompletedTensor.map C A B S f.f₁ (LinearMap.id : N.X₀ →ₗ[B] N.X₀)) -
        (CompletedTensor.map C A B S f'.f₀ LinearMap.id).prodMap
          (CompletedTensor.map C A B S f'.f₁ LinearMap.id) =
      ((CompletedTensor.map C A B S h.h₁ LinearMap.id ∘ₗ LinearMap.snd S _ _).prod
          (CompletedTensor.map C A B S h.h₀ LinearMap.id ∘ₗ LinearMap.fst S _ _)) ∘ₗ
          tensorD₁ (C := C) (S := S) M N +
        tensorD₀ (C := C) (S := S) M' N ∘ₗ
          ((CompletedTensor.map C A B S h.h₁ LinearMap.id ∘ₗ LinearMap.snd S _ _).prod
            (CompletedTensor.map C A B S h.h₀ LinearMap.id ∘ₗ LinearMap.fst S _ _)) := by
  have e₀ : f.f₀ = f'.f₀ + (h.h₁ ∘ₗ M.d₀ + M'.d₁ ∘ₗ h.h₀) := by rw [← h.eq₀]; abel
  have e₁ : f.f₁ = f'.f₁ + (h.h₀ ∘ₗ M.d₁ + M'.d₀ ∘ₗ h.h₁) := by rw [← h.eq₁]; abel
  refine LinearMap.ext fun x => ?_
  obtain ⟨p, q⟩ := x
  simp only [tensorD₀, tensorD₁, e₀, e₁, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.comp_apply, LinearMap.coprod_apply, LinearMap.prod_apply, Function.prod_apply,
    Prod.mk_add_mk, Prod.mk_sub_mk, LinearMap.prodMap_apply, LinearMap.neg_apply, map_add,
    map_neg, LinearMap.fst_apply, LinearMap.snd_apply, CompletedTensor.map_add_left,
    CompletedTensor.map_map, LinearMap.comp_id, LinearMap.id_comp]
  refine Prod.ext ?_ ?_
  · change _ = _
    module
  · change _ = _
    module

/-- A homotopy `k` between `g` and `g'` gives the homotopy `1 ⊗ k`, with the sign `(-1)ⁱ` on
`Mⁱ ⊗̂ N`, between `1 ⊗ g` and `1 ⊗ g'`: the identity on the even part of the tensor product. -/
theorem prodMap_sub_prodMap_right (M : Duplex.{v} A a) {g g' : N ⟶ N'}
    (k : Duplex.Homotopy g g') :
    (CompletedTensor.map C A B S (LinearMap.id : M.X₀ →ₗ[A] M.X₀) g.f₀).prodMap
          (CompletedTensor.map C A B S (LinearMap.id : M.X₁ →ₗ[A] M.X₁) g.f₁) -
        (CompletedTensor.map C A B S LinearMap.id g'.f₀).prodMap
          (CompletedTensor.map C A B S LinearMap.id g'.f₁) =
      ((CompletedTensor.map C A B S LinearMap.id k.h₁ ∘ₗ LinearMap.fst S _ _).prod
          (-(CompletedTensor.map C A B S LinearMap.id k.h₀ ∘ₗ LinearMap.snd S _ _))) ∘ₗ
          tensorD₀ (C := C) (S := S) M N +
        tensorD₁ (C := C) (S := S) M N' ∘ₗ
          ((CompletedTensor.map C A B S LinearMap.id k.h₀ ∘ₗ LinearMap.fst S _ _).prod
            (-(CompletedTensor.map C A B S LinearMap.id k.h₁ ∘ₗ LinearMap.snd S _ _))) := by
  have e₀ : g.f₀ = g'.f₀ + (k.h₁ ∘ₗ N.d₀ + N'.d₁ ∘ₗ k.h₀) := by rw [← k.eq₀]; abel
  have e₁ : g.f₁ = g'.f₁ + (k.h₀ ∘ₗ N.d₁ + N'.d₀ ∘ₗ k.h₁) := by rw [← k.eq₁]; abel
  refine LinearMap.ext fun x => ?_
  obtain ⟨p, q⟩ := x
  simp only [tensorD₀, tensorD₁, e₀, e₁, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.comp_apply, LinearMap.coprod_apply, LinearMap.prod_apply, Function.prod_apply,
    Prod.mk_add_mk, Prod.mk_sub_mk, Prod.neg_mk, LinearMap.prodMap_apply, LinearMap.neg_apply,
    map_add, map_neg, LinearMap.fst_apply, LinearMap.snd_apply, CompletedTensor.map_add_right,
    CompletedTensor.map_map, LinearMap.comp_id, LinearMap.id_comp]
  refine Prod.ext ?_ ?_
  · change _ = _
    module
  · change _ = _
    module

/-- A homotopy `k` between `g` and `g'` gives the homotopy `1 ⊗ k`, with the sign `(-1)ⁱ` on
`Mⁱ ⊗̂ N`, between `1 ⊗ g` and `1 ⊗ g'`: the identity on the odd part of the tensor product. -/
theorem prodMap_sub_prodMap_right' (M : Duplex.{v} A a) {g g' : N ⟶ N'}
    (k : Duplex.Homotopy g g') :
    (CompletedTensor.map C A B S (LinearMap.id : M.X₀ →ₗ[A] M.X₀) g.f₁).prodMap
          (CompletedTensor.map C A B S (LinearMap.id : M.X₁ →ₗ[A] M.X₁) g.f₀) -
        (CompletedTensor.map C A B S LinearMap.id g'.f₁).prodMap
          (CompletedTensor.map C A B S LinearMap.id g'.f₀) =
      ((CompletedTensor.map C A B S LinearMap.id k.h₀ ∘ₗ LinearMap.fst S _ _).prod
          (-(CompletedTensor.map C A B S LinearMap.id k.h₁ ∘ₗ LinearMap.snd S _ _))) ∘ₗ
          tensorD₁ (C := C) (S := S) M N +
        tensorD₀ (C := C) (S := S) M N' ∘ₗ
          ((CompletedTensor.map C A B S LinearMap.id k.h₁ ∘ₗ LinearMap.fst S _ _).prod
            (-(CompletedTensor.map C A B S LinearMap.id k.h₀ ∘ₗ LinearMap.snd S _ _))) := by
  have e₀ : g.f₀ = g'.f₀ + (k.h₁ ∘ₗ N.d₀ + N'.d₁ ∘ₗ k.h₀) := by rw [← k.eq₀]; abel
  have e₁ : g.f₁ = g'.f₁ + (k.h₀ ∘ₗ N.d₁ + N'.d₀ ∘ₗ k.h₁) := by rw [← k.eq₁]; abel
  refine LinearMap.ext fun x => ?_
  obtain ⟨p, q⟩ := x
  simp only [tensorD₀, tensorD₁, e₀, e₁, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.comp_apply, LinearMap.coprod_apply, LinearMap.prod_apply, Function.prod_apply,
    Prod.mk_add_mk, Prod.mk_sub_mk, Prod.neg_mk, LinearMap.prodMap_apply, LinearMap.neg_apply,
    map_add, map_neg, LinearMap.fst_apply, LinearMap.snd_apply, CompletedTensor.map_add_right,
    CompletedTensor.map_map, LinearMap.comp_id, LinearMap.id_comp]
  refine Prod.ext ?_ ?_
  · change _ = _
    module
  · change _ = _
    module

variable (C) in
/-- Homotopic homomorphisms `f`, `f'` give homotopic homomorphisms `f ⊗ 1`, `f' ⊗ 1` of tensor
products of duplexes. -/
theorem _root_.Duplex.homotopic_completedTensorHom_left {f f' : M ⟶ M'}
    (h : Duplex.homotopic f f') (N : Duplex.{v} B b)
    (hw : algebraMap A S a + algebraMap B S b = φ w) :
    Duplex.homotopic (Duplex.completedTensorHom C φ f (𝟙 N) hw)
      (Duplex.completedTensorHom C φ f' (𝟙 N) hw) := by
  obtain ⟨h⟩ := h
  exact ⟨⟨((ModuleCat.restrictScalars φ).map (ModuleCat.ofHom
      ((CompletedTensor.map C A B S h.h₁ LinearMap.id ∘ₗ LinearMap.snd S _ _).prod
        (CompletedTensor.map C A B S h.h₀ LinearMap.id ∘ₗ LinearMap.fst S _ _)))).hom,
    ((ModuleCat.restrictScalars φ).map (ModuleCat.ofHom
      ((CompletedTensor.map C A B S h.h₁ LinearMap.id ∘ₗ LinearMap.snd S _ _).prod
        (CompletedTensor.map C A B S h.h₀ LinearMap.id ∘ₗ LinearMap.fst S _ _)))).hom,
    LinearMap.ext fun x =>
      LinearMap.congr_fun (prodMap_sub_prodMap_left (C := C) (S := S) h N) x,
    LinearMap.ext fun x =>
      LinearMap.congr_fun (prodMap_sub_prodMap_left' (C := C) (S := S) h N) x⟩⟩

variable (C) in
/-- Homotopic homomorphisms `g`, `g'` give homotopic homomorphisms `1 ⊗ g`, `1 ⊗ g'` of tensor
products of duplexes. -/
theorem _root_.Duplex.homotopic_completedTensorHom_right (M : Duplex.{v} A a) {g g' : N ⟶ N'}
    (k : Duplex.homotopic g g') (hw : algebraMap A S a + algebraMap B S b = φ w) :
    Duplex.homotopic (Duplex.completedTensorHom C φ (𝟙 M) g hw)
      (Duplex.completedTensorHom C φ (𝟙 M) g' hw) := by
  obtain ⟨k⟩ := k
  exact ⟨⟨((ModuleCat.restrictScalars φ).map (ModuleCat.ofHom
      ((CompletedTensor.map C A B S LinearMap.id k.h₀ ∘ₗ LinearMap.fst S _ _).prod
        (-(CompletedTensor.map C A B S LinearMap.id k.h₁ ∘ₗ LinearMap.snd S _ _))))).hom,
    ((ModuleCat.restrictScalars φ).map (ModuleCat.ofHom
      ((CompletedTensor.map C A B S LinearMap.id k.h₁ ∘ₗ LinearMap.fst S _ _).prod
        (-(CompletedTensor.map C A B S LinearMap.id k.h₀ ∘ₗ LinearMap.snd S _ _))))).hom,
    LinearMap.ext fun x =>
      LinearMap.congr_fun (prodMap_sub_prodMap_right (C := C) (S := S) M k) x,
    LinearMap.ext fun x =>
      LinearMap.congr_fun (prodMap_sub_prodMap_right' (C := C) (S := S) M k) x⟩⟩

end DuplexLevel

section PowerSeries

variable (K : Type u) [CommRing K] (X Y Z : Type u)

/-- The ring `K[[x, y]]` as an algebra over `K[[y]]`, by the inclusion of the variables `y`. -/
@[instance_reducible]
def algebraSharedLeft : Algebra (MvPowerSeries Y K) (MvPowerSeries (X ⊕ Y) K) :=
  (MvPowerSeries.rename (Function.Embedding.inr : Y ↪ X ⊕ Y)).toRingHom.toAlgebra

/-- The ring `K[[y, z]]` as an algebra over `K[[y]]`, by the inclusion of the variables `y`. -/
@[instance_reducible]
def algebraSharedRight : Algebra (MvPowerSeries Y K) (MvPowerSeries (Y ⊕ Z) K) :=
  (MvPowerSeries.rename (Function.Embedding.inl : Y ↪ Y ⊕ Z)).toRingHom.toAlgebra

/-- The ring `K[[x, y, z]]` as an algebra over `K[[y]]`, by the inclusion of the variables
`y`. -/
@[instance_reducible]
def algebraSharedTotal : Algebra (MvPowerSeries Y K) (MvPowerSeries (X ⊕ Y ⊕ Z) K) :=
  (MvPowerSeries.rename
    ((Function.Embedding.inl : Y ↪ Y ⊕ Z).trans (Function.Embedding.inr : Y ⊕ Z ↪ X ⊕ Y ⊕ Z))
    ).toRingHom.toAlgebra

/-- The ring `K[[x, y, z]]` as an algebra over `K[[x, y]]`, by the inclusion of the variables
`x` and `y`. -/
@[instance_reducible]
def algebraLeftTotal : Algebra (MvPowerSeries (X ⊕ Y) K) (MvPowerSeries (X ⊕ Y ⊕ Z) K) :=
  (MvPowerSeries.rename
    (Function.Embedding.sumMap (Function.Embedding.refl X) (Function.Embedding.inl : Y ↪ Y ⊕ Z))
    ).toRingHom.toAlgebra

/-- The ring `K[[x, y, z]]` as an algebra over `K[[y, z]]`, by the inclusion of the variables
`y` and `z`. -/
@[instance_reducible]
def algebraRightTotal : Algebra (MvPowerSeries (Y ⊕ Z) K) (MvPowerSeries (X ⊕ Y ⊕ Z) K) :=
  (MvPowerSeries.rename (Function.Embedding.inr : Y ⊕ Z ↪ X ⊕ Y ⊕ Z)).toRingHom.toAlgebra

attribute [local instance] algebraSharedLeft algebraSharedRight algebraSharedTotal
  algebraLeftTotal algebraRightTotal

/-- The inclusion of `K[[y]]` in `K[[x, y, z]]` factors through `K[[x, y]]`. -/
theorem isScalarTower_sharedLeft :
    IsScalarTower (MvPowerSeries Y K) (MvPowerSeries (X ⊕ Y) K) (MvPowerSeries (X ⊕ Y ⊕ Z) K) :=
  IsScalarTower.of_algebraMap_eq fun c => by
    change MvPowerSeries.rename _ c = MvPowerSeries.rename _ (MvPowerSeries.rename _ c)
    rw [MvPowerSeries.rename_rename]
    rfl

/-- The inclusion of `K[[y]]` in `K[[x, y, z]]` factors through `K[[y, z]]`. -/
theorem isScalarTower_sharedRight :
    IsScalarTower (MvPowerSeries Y K) (MvPowerSeries (Y ⊕ Z) K) (MvPowerSeries (X ⊕ Y ⊕ Z) K) :=
  IsScalarTower.of_algebraMap_eq fun c => by
    change MvPowerSeries.rename _ c = MvPowerSeries.rename _ (MvPowerSeries.rename _ c)
    rw [MvPowerSeries.rename_rename]
    rfl

attribute [local instance] isScalarTower_sharedLeft isScalarTower_sharedRight

/-- The inclusion of `K[[x, z]]` in `K[[x, y, z]]`, along which the modules of the tensor
product over the shared variables `y` are restricted. -/
def outerInclusion : MvPowerSeries (X ⊕ Z) K →+* MvPowerSeries (X ⊕ Y ⊕ Z) K :=
  (MvPowerSeries.rename
    (Function.Embedding.sumMap (Function.Embedding.refl X) (Function.Embedding.inr : Z ↪ Y ⊕ Z))
    ).toRingHom

variable {K X Y Z}

/-- In `K[[x, y, z]]` the potentials `w₁(x) - w₂(y)` and `w₂(y) - w₃(z)` add up to
`w₁(x) - w₃(z)`. -/
theorem algebraMap_add_algebraMap_eq_outerInclusion (w₁ : MvPowerSeries X K)
    (w₂ : MvPowerSeries Y K) (w₃ : MvPowerSeries Z K) :
    algebraMap (MvPowerSeries (X ⊕ Y) K) (MvPowerSeries (X ⊕ Y ⊕ Z) K)
        (MvPowerSeries.rename (Function.Embedding.inl : X ↪ X ⊕ Y) w₁ -
          MvPowerSeries.rename (Function.Embedding.inr : Y ↪ X ⊕ Y) w₂) +
      algebraMap (MvPowerSeries (Y ⊕ Z) K) (MvPowerSeries (X ⊕ Y ⊕ Z) K)
        (MvPowerSeries.rename (Function.Embedding.inl : Y ↪ Y ⊕ Z) w₂ -
          MvPowerSeries.rename (Function.Embedding.inr : Z ↪ Y ⊕ Z) w₃) =
      outerInclusion K X Y Z
        (MvPowerSeries.rename (Function.Embedding.inl : X ↪ X ⊕ Z) w₁ -
          MvPowerSeries.rename (Function.Embedding.inr : Z ↪ X ⊕ Z) w₃) := by
  change MvPowerSeries.rename _ _ + MvPowerSeries.rename _ _ = MvPowerSeries.rename _ _
  simp only [map_sub, MvPowerSeries.rename_rename]
  exact sub_add_sub_cancel _ _ _

end PowerSeries

end MatrixFactorization.HomotopyCategory.tensorShared

namespace MatrixFactorization

open HomotopyCategory.tensorShared

attribute [local instance] algebraSharedLeft algebraSharedRight algebraSharedTotal
  algebraLeftTotal algebraRightTotal isScalarTower_sharedLeft isScalarTower_sharedRight

variable {K : Type u} [CommRing K] {X Y Z : Type u}

/-- The tensor product over the shared variables `y` as a bifunctor on matrix factorizations:
a factorization `M` of `w₁(x) - w₂(y)` over `K[[x, y]]` and a factorization `N` of
`w₂(y) - w₃(z)` over `K[[y, z]]` are sent to `M ⊗_y N`, whose even part is
`(M⁰ ⊗̂ N⁰) ⊕ (M¹ ⊗̂ N¹)` and whose odd part is `(M⁰ ⊗̂ N¹) ⊕ (M¹ ⊗̂ N⁰)`, with the completed
tensor products over `K[[y]]` formed in `K[[x, y, z]]`, with differential
`d (m ⊗ n) = d m ⊗ n + (-1)ⁱ m ⊗ d n` for `m ∈ Mⁱ`, regarded over `K[[x, z]]` with potential
`w₁(x) - w₃(z)`; a pair of homomorphisms `(f, g)` is sent to `f ⊗ g`. -/
def tensorSharedFunctor (w₁ : MvPowerSeries X K) (w₂ : MvPowerSeries Y K)
    (w₃ : MvPowerSeries Z K) :
    MatrixFactorization.{v} (MvPowerSeries (X ⊕ Y) K)
        (MvPowerSeries.rename (Function.Embedding.inl : X ↪ X ⊕ Y) w₁ -
          MvPowerSeries.rename (Function.Embedding.inr : Y ↪ X ⊕ Y) w₂) ×
      MatrixFactorization.{v} (MvPowerSeries (Y ⊕ Z) K)
        (MvPowerSeries.rename (Function.Embedding.inl : Y ↪ Y ⊕ Z) w₂ -
          MvPowerSeries.rename (Function.Embedding.inr : Z ↪ Y ⊕ Z) w₃) ⥤
      Duplex.{max u v} (MvPowerSeries (X ⊕ Z) K)
        (MvPowerSeries.rename (Function.Embedding.inl : X ↪ X ⊕ Z) w₁ -
          MvPowerSeries.rename (Function.Embedding.inr : Z ↪ X ⊕ Z) w₃) :=
  (ObjectProperty.ι _).prod (ObjectProperty.ι _) ⋙
    Duplex.completedTensorFunctor (MvPowerSeries Y K) (outerInclusion K X Y Z)
      (algebraMap_add_algebraMap_eq_outerInclusion w₁ w₂ w₃)

/-- The tensor product of matrix factorizations over shared variables, as a bifunctor on
homotopy categories.  For sets of variables `x`, `y`, `z` and `w₁ ∈ K[[x]]`, `w₂ ∈ K[[y]]`,
`w₃ ∈ K[[z]]`, it sends a factorization `M` of `w₁(x) - w₂(y)` over `K[[x, y]]` and a
factorization `N` of `w₂(y) - w₃(z)` over `K[[y, z]]` to `M ⊗_y N`, a duplex with potential
`w₁(x) - w₃(z)` over `K[[x, z]]`: its component of degree `i` is the sum over `j` of the
completed tensor products `Mʲ ⊗̂_{K[[y]]} Nⁱ⁻ʲ`, modules over `K[[x, y, z]]`, and
`d (m ⊗ n) = d m ⊗ n + (-1)ⁱ m ⊗ d n` for `m ∈ Mⁱ`.  Homotopy classes of homomorphisms `f`,
`g` are sent to the class of `f ⊗ g`.  The modules of `M ⊗_y N` are free over `K[[x, y, z]]`
and are restricted to `K[[x, z]]`, over which they are in general not free: the value is taken
in the homotopy category of all duplexes over `K[[x, z]]`.  Here `K` is any commutative ring and
`x`, `y`, `z` are any sets of variables.

See more: khovanov-rozansky-matrix-factorizations-i p.30
See more: khovanov-rozansky-matrix-factorizations-i p.30
Convention: `Mʲ ⊗̂ Nᵏ` is completed in the source's sense: `Mʲ ⊗_{K⟦y⟧} Nᵏ` with scalars extended to `K⟦x, y, z⟧`, the completion of `K⟦x, y⟧ ⊗_{K⟦y⟧} K⟦y, z⟧`; it stays free. The target `MF^all` over `Q⟦x, z⟧` cannot be met literally, as `Q⟦x, y, z⟧` is not free over it: the value is a duplex over `K⟦x, z⟧`. -/
def HomotopyCategory.tensorShared (w₁ : MvPowerSeries X K) (w₂ : MvPowerSeries Y K)
    (w₃ : MvPowerSeries Z K) :
    HomotopyCategory.{v} (MvPowerSeries (X ⊕ Y) K)
        (MvPowerSeries.rename (Function.Embedding.inl : X ↪ X ⊕ Y) w₁ -
          MvPowerSeries.rename (Function.Embedding.inr : Y ↪ X ⊕ Y) w₂) ×
      HomotopyCategory.{v} (MvPowerSeries (Y ⊕ Z) K)
        (MvPowerSeries.rename (Function.Embedding.inl : Y ↪ Y ⊕ Z) w₂ -
          MvPowerSeries.rename (Function.Embedding.inr : Z ↪ Y ⊕ Z) w₃) ⥤
      Duplex.HomotopyCategory.{max u v} (MvPowerSeries (X ⊕ Z) K)
        (MvPowerSeries.rename (Function.Embedding.inl : X ↪ X ⊕ Z) w₁ -
          MvPowerSeries.rename (Function.Embedding.inr : Z ↪ X ⊕ Z) w₃) :=
  CategoryTheory.Quotient.lift₂ _ _
    (tensorSharedFunctor w₁ w₂ w₃ ⋙ CategoryTheory.Quotient.functor _)
    (fun _ _ _ _ N h => CategoryTheory.Quotient.sound _
      (Duplex.homotopic_completedTensorHom_left (MvPowerSeries Y K) (outerInclusion K X Y Z) h
        N.obj (algebraMap_add_algebraMap_eq_outerInclusion w₁ w₂ w₃)))
    (fun M _ _ _ _ k => CategoryTheory.Quotient.sound _
      (Duplex.homotopic_completedTensorHom_right (MvPowerSeries Y K) (outerInclusion K X Y Z)
        M.obj k (algebraMap_add_algebraMap_eq_outerInclusion w₁ w₂ w₃)))

end MatrixFactorization
