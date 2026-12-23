import Canon.GradedModule.Basic
import Canon.Lemmas.GradedModule.Basic
import Canon.Lemmas.GradedModule.Restriction
import Mathlib.Algebra.Algebra.RestrictScalars

/-!
# Restriction and induction of graded modules

Let `φ : A → B` be a homomorphism of graded rings that preserves degrees. It need not send `1`
to `1`, so that `e = φ 1` is an idempotent of degree zero of `B`.

## Main definitions

* `GradedModuleCatB.restrict φ hφ`: restriction along `φ`, the functor `N ↦ e N` from graded
  `B`-modules to graded `A`-modules.
* `GradedModuleCatB.induce φ hφ`: induction along `φ`, the functor `M ↦ B e ⊗_A M` from graded
  `A`-modules to graded `B`-modules.
* `GradedModuleCatB.isFiniteDimensional k 𝒜`: the property of a graded module over a graded
  algebra over a field `k` of having finite dimension over `k`.

When `φ 1 = 1`, restriction and induction are the restriction and the extension of scalars.
-/

universe u v w w'

open CategoryTheory TensorProduct

namespace GradedModuleCatB

variable {A B : Type u} [Ring A] [Ring B] {σ : Type w} [SetLike σ A] [AddSubgroupClass σ A]
  {τ : Type w'} [SetLike τ B] [AddSubgroupClass τ B] {𝒜 : ℤ → σ} [GradedRing 𝒜]
  {ℬ : ℤ → τ} [GradedRing ℬ]

section Restrict

/-- The additive subgroup `e N` of a `B`-module `N`, where `e = φ 1`: the elements `x` of `N`
with `e • x = x`. -/
def restrictCarrier (φ : A →ₙ+* B) (N : GradedModuleCatB ℬ) : AddSubgroup N where
  carrier := {x | φ 1 • x = x}
  add_mem' {x y} hx hy := by
    show φ 1 • (x + y) = x + y
    rw [smul_add, hx, hy]
  zero_mem' := smul_zero _
  neg_mem' {x} hx := by
    show φ 1 • (-x) = -x
    rw [smul_neg, hx]

/-- The elements of `e N` are fixed by `e = φ 1`. -/
theorem smul_eq_self_of_mem_restrictCarrier {φ : A →ₙ+* B} {N : GradedModuleCatB ℬ} {x : N}
    (hx : x ∈ restrictCarrier φ N) : φ 1 • x = x :=
  hx

/-- The elements `φ a` take `e N` into itself. -/
theorem smul_mem_restrictCarrier (φ : A →ₙ+* B) {N : GradedModuleCatB ℬ} (a : A)
    (x : restrictCarrier φ N) : φ a • (x : N) ∈ restrictCarrier φ N := by
  show φ 1 • φ a • (x : N) = φ a • (x : N)
  rw [← mul_smul, ← map_mul, one_mul]

/-- A linear map takes `e N` into `e N'`. -/
theorem map_mem_restrictCarrier {φ : A →ₙ+* B} {N N' : GradedModuleCatB ℬ} (f : N →ₗ[B] N')
    {x : N} (hx : x ∈ restrictCarrier φ N) : f x ∈ restrictCarrier φ N' := by
  show φ 1 • f x = f x
  rw [← map_smul, hx]

/-- The subgroup `e N` is the internal direct sum of its parts in the components of `N`. -/
theorem isInternal_restrictCarrier (φ : A →ₙ+* B) (hφ : ∀ n, ∀ a ∈ 𝒜 n, φ a ∈ ℬ n)
    (N : GradedModuleCatB ℬ) :
    DirectSum.IsInternal fun n => (N.deg n).comap (restrictCarrier φ N).subtype :=
  GradedModule.isInternal_comap_fixed N.isInternal
    (DistribSMul.toAddMonoidHom N (φ 1))
    (fun n x hx => by
      have h := N.smul_mem (hφ 0 1 SetLike.GradedOne.one_mem) hx
      rwa [zero_add] at h)
    (restrictCarrier φ N) (fun _ => Iff.rfl)

/-- The action of `A` on `e N` through `φ`: the element `a` acts as `φ a`. -/
@[reducible]
def restrictModule (φ : A →ₙ+* B) (N : GradedModuleCatB ℬ) : Module A (restrictCarrier φ N) where
  smul a x := ⟨φ a • (x : N), smul_mem_restrictCarrier φ a x⟩
  one_smul x := Subtype.ext (smul_eq_self_of_mem_restrictCarrier x.2)
  mul_smul a b x := Subtype.ext (by
    show φ (a * b) • (x : N) = φ a • φ b • (x : N)
    rw [map_mul, mul_smul])
  smul_zero a := Subtype.ext (smul_zero _)
  smul_add a x y := Subtype.ext (smul_add _ _ _)
  add_smul a b x := Subtype.ext (by
    show φ (a + b) • (x : N) = φ a • (x : N) + φ b • (x : N)
    rw [map_add, add_smul])
  zero_smul x := Subtype.ext (by
    show φ 0 • (x : N) = 0
    rw [map_zero, zero_smul])

/-- The graded `A`-module `e N` obtained from a graded `B`-module `N` by restriction along
`φ : A → B`, where `e = φ 1`: the element `a` acts as `φ a`, and the component of degree `n`
consists of the elements of `e N` that have degree `n` in `N`. -/
def restrictObj (φ : A →ₙ+* B) (hφ : ∀ n, ∀ a ∈ 𝒜 n, φ a ∈ ℬ n) (N : GradedModuleCatB ℬ) :
    GradedModuleCatB 𝒜 where
  carrier := restrictCarrier φ N
  isModule := restrictModule φ N
  deg n := (N.deg n).comap (restrictCarrier φ N).subtype
  isInternal := isInternal_restrictCarrier φ hφ N
  smul_mem {i _ a _} ha hm := N.smul_mem (hφ i a ha) hm

/-- Restriction of graded modules along a non-unital ring homomorphism `φ : A → B` that
preserves degrees, as a functor from graded `B`-modules to graded `A`-modules. With `e = φ 1`,
a graded `B`-module `N` goes to `e N`, the additive subgroup of the elements `x` with
`e • x = x`, on which `a` acts as `φ a` and whose component of degree `n` consists of its
elements of degree `n` in `N`; a morphism goes to its restriction to these subgroups.

Convention: modules are left modules; `φ` need not preserve `1`, and then `N` goes to `e N` with `e = φ 1`, which is all of `N` when `φ 1 = 1`, the case of the usual restriction of scalars; the degrees of `N` are kept, so that no grading shift is part of this functor.

See more: khovanov-lauda-i p.31 -/
def restrict (φ : A →ₙ+* B) (hφ : ∀ n, ∀ a ∈ 𝒜 n, φ a ∈ ℬ n) :
    GradedModuleCatB ℬ ⥤ GradedModuleCatB 𝒜 where
  obj N := restrictObj φ hφ N
  map {N N'} f :=
    ⟨{ toFun := fun x : restrictCarrier φ N =>
          (⟨f.1 (x : N), map_mem_restrictCarrier f.1 x.2⟩ : restrictCarrier φ N')
       map_add' := fun x y => Subtype.ext (map_add f.1 _ _)
       map_smul' := fun a x => Subtype.ext (map_smul f.1 (φ a) _) },
      fun n x hx => f.2 n _ hx⟩
  map_id N := hom_ext_apply fun x => rfl
  map_comp f g := hom_ext_apply fun x => rfl

end Restrict

section Induce

/-- The `B`-submodule of `B ⊗ M` spanned by the elements `b φ(a) ⊗ m - b ⊗ a m`. -/
def induceRel (φ : A →ₙ+* B) (M : GradedModuleCatB 𝒜) : Submodule B (B ⊗[ℤ] M) :=
  Submodule.span B {t | ∃ (b : B) (a : A) (m : M), t = (b * φ a) ⊗ₜ[ℤ] m - b ⊗ₜ[ℤ] (a • m)}

/-- The class of `b ⊗ m` in `B e ⊗_A M`, the quotient of `B ⊗ M` by the relations
`b φ(a) ⊗ m = b ⊗ a m`. -/
def induceMk (φ : A →ₙ+* B) (M : GradedModuleCatB 𝒜) (b : B) (m : M) :
    (B ⊗[ℤ] M) ⧸ induceRel φ M :=
  Submodule.Quotient.mk (b ⊗ₜ[ℤ] m)

/-- The submodule `induceRel φ M` is stable under the components of total degree of
`B ⊗ M`. -/
theorem tensorComponent_mem_induceRel (φ : A →ₙ+* B) (hφ : ∀ n, ∀ a ∈ 𝒜 n, φ a ∈ ℬ n)
    (M : GradedModuleCatB 𝒜) (n : ℤ) (t : B ⊗[ℤ] M) (ht : t ∈ induceRel φ M) :
    GradedModule.tensorComponent ℬ M.isInternal n t ∈ induceRel φ M :=
  tensorComponent_mem_span_tmul_sub φ hφ M n t ht

/-- For an `A`-linear map `f : M → M'`, the map `b ⊗ m ↦ b ⊗ f m` sends `induceRel φ M` into
`induceRel φ M'`. -/
theorem induceRel_le_comap_map (φ : A →ₙ+* B) {M M' : GradedModuleCatB 𝒜} (f : M →ₗ[A] M') :
    induceRel φ M ≤ (induceRel φ M').comap
      (TensorProduct.AlgebraTensorModule.map (LinearMap.id : B →ₗ[B] B)
        f.toAddMonoidHom.toIntLinearMap) :=
  span_tmul_sub_le_comap_map φ f

/-- The graded `B`-module `B e ⊗_A M` induced from a graded `A`-module `M` along
`φ : A → B`, where `e = φ 1`: the quotient of `B ⊗ M` by the `B`-submodule spanned by the
elements `b φ(a) ⊗ m - b ⊗ a m`; its component of degree `n` is generated by the classes of
the tensors `b ⊗ m` of homogeneous elements whose degrees add up to `n`. -/
noncomputable def induceObj (φ : A →ₙ+* B) (hφ : ∀ n, ∀ a ∈ 𝒜 n, φ a ∈ ℬ n)
    (M : GradedModuleCatB 𝒜) : GradedModuleCatB ℬ where
  carrier := (B ⊗[ℤ] M) ⧸ induceRel φ M
  deg := GradedModule.quotientTensorDeg ℬ (induceRel φ M) M.deg
  isInternal := GradedModule.isInternal_quotientTensorDeg ℬ M.isInternal (induceRel φ M)
    (tensorComponent_mem_induceRel φ hφ M)
  smul_mem hb hy := GradedModule.smul_mem_quotientTensorDeg ℬ (induceRel φ M) hb hy

/-- The `B`-linear map `B e ⊗_A M → B e ⊗_A M'` induced by an `A`-linear map `f : M → M'`:
the class of `b ⊗ m` goes to the class of `b ⊗ f m`. -/
noncomputable def induceMap (φ : A →ₙ+* B) {M M' : GradedModuleCatB 𝒜} (f : M →ₗ[A] M') :
    (B ⊗[ℤ] M) ⧸ induceRel φ M →ₗ[B] (B ⊗[ℤ] M') ⧸ induceRel φ M' :=
  Submodule.mapQ (induceRel φ M) (induceRel φ M')
    (TensorProduct.AlgebraTensorModule.map (LinearMap.id : B →ₗ[B] B)
      f.toAddMonoidHom.toIntLinearMap)
    (induceRel_le_comap_map φ f)

/-- Induction of graded modules along a non-unital ring homomorphism `φ : A → B` that
preserves degrees, as a functor from graded `A`-modules to graded `B`-modules. With `e = φ 1`,
a graded `A`-module `M` goes to `B e ⊗_A M`: the quotient of `B ⊗ M` by the relations
`b φ(a) ⊗ m = b ⊗ a m`, on which `B` acts on the left factor and in which the class of
`b ⊗ m` has degree `i + j` when `b` has degree `i` and `m` has degree `j`. A morphism `f`
goes to the map `b ⊗ m ↦ b ⊗ f m`.

Convention: modules are left modules; `φ` need not preserve `1`, and as `b φ(1) ⊗ m = b ⊗ m` the tensor product of `B` with `M` over `A` is that of `B e` with `M`, `e = φ 1`; when `φ 1 = 1` it is the usual extension of scalars.

See more: khovanov-lauda-i p.31 -/
noncomputable def induce (φ : A →ₙ+* B) (hφ : ∀ n, ∀ a ∈ 𝒜 n, φ a ∈ ℬ n) :
    GradedModuleCatB 𝒜 ⥤ GradedModuleCatB ℬ where
  obj M := induceObj φ hφ M
  map {M M'} f :=
    ⟨induceMap φ f.1, fun _ _ hy =>
      GradedModule.mapQ_mem_quotientTensorDeg ℬ (induceRel φ M) (induceRel φ M')
        f.1.toAddMonoidHom f.2 (induceRel_le_comap_map φ f.1) hy⟩
  map_id M := hom_ext (GradedModule.quotient_tensor_hom_ext (induceRel φ M) fun _ _ => rfl)
  map_comp {M _ _} _ _ :=
    hom_ext (GradedModule.quotient_tensor_hom_ext (induceRel φ M) fun _ _ => rfl)

end Induce

section FiniteDimensional

/-- The property of a graded module over a graded algebra `A` over a field `k` of having
finite dimension as a vector space over `k`. The full subcategory of `GradedModuleCatB 𝒜` on
these objects is the category of finite-dimensional graded modules, with the
degree-preserving linear maps as morphisms.

See more: standard textbooks -/
def isFiniteDimensional (k : Type v) [Field k] [Algebra k A] (𝒜 : ℤ → σ) [GradedRing 𝒜] :
    ObjectProperty (GradedModuleCatB 𝒜) :=
  fun M => Module.Finite k (RestrictScalars k A M)

end FiniteDimensional

end GradedModuleCatB
