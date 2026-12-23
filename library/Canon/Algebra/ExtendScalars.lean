/-
Extension of scalars along a homomorphism of rings, neither of which need be commutative.
-/
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Homology.Additive

/-!
# Extension of scalars along a homomorphism of rings

Let `φ : S → F` be a homomorphism of rings, neither of which need be commutative, and let `M` be
a left `S`-module.  The ring `F` is a right `S`-module through `φ`, and the tensor product
`F ⊗_S M`, written `F ⊗_φ M`, is a left `F`-module.  Mathlib's tensor product and its functor
`ModuleCat.extendScalars` ask for a commutative ring `S`; the cases needed here are the integral
group ring `S = ℤ[π]` of a fundamental group, for twisted chain complexes of spaces, and
homomorphisms between algebras of diagrams, for induction functors.  Here `F ⊗_φ M` is the
quotient of `F ⊗_ℤ M` by the relations `(a φ(s)) ⊗ m = a ⊗ (s m)`.  For a commutative ring `S`
and an `S`-algebra `F` it is Mathlib's `F ⊗[S] M`
(`ExtendScalars.equivTensorProduct` in `Canon/Lemmas/Algebra/ExtendScalars.lean`).

The homomorphism `φ` is an element of any type of maps that preserve sums and products.  It need
not send `1` to `1`: for the idempotent `e = φ(1)` the relations give `a ⊗ m = (a e) ⊗ m`, and
`F ⊗_φ M` is the tensor product over `S` of the right module `F e` with `M`.

## Main definitions

* `ExtendScalars φ M`: the `F`-module `F ⊗_φ M`.
* `ExtendScalars.tmul φ a m`, `ExtendScalars.mk φ`: the pure tensor `a ⊗ m`, and the additive
  map `m ↦ 1 ⊗ m`.
* `ExtendScalars.map`, `ExtendScalars.functor`: functoriality in `M`.
* `ExtendScalars.complex φ C`: the chain complex `F ⊗_φ C` of a chain complex `C` of `S`-modules.

The relation `1 ⊗ (s m) = φ(s) (1 ⊗ m)` and the universal property `ExtendScalars.lift` are in
`Canon/Lemmas/Algebra/ExtendScalars.lean`.
-/

open TensorProduct

universe u v w

/-- The submodule of `F ⊗_ℤ M` spanned over `F`, acting on the left factor, by the differences
`(a φ(s)) ⊗ m - a ⊗ (s m)`, for `a` in `F`, `s` in `S` and `m` in `M`. -/
def ExtendScalars.relations {S : Type w} [Ring S] {F : Type u} [Ring F] {H : Type (max u w)}
    [FunLike H S F] [NonUnitalRingHomClass H S F] (φ : H)
    (M : Type v) [AddCommGroup M] [Module S M] : Submodule F (F ⊗[ℤ] M) :=
  Submodule.span F
    (Set.range fun x : F × S × M => (x.1 * φ x.2.1) ⊗ₜ[ℤ] x.2.2 - x.1 ⊗ₜ[ℤ] (x.2.1 • x.2.2))

variable {S : Type w} [Ring S] {F : Type u} [Ring F] {H : Type (max u w)} [FunLike H S F]
  [NonUnitalRingHomClass H S F] (φ : H)
variable (M : Type v) [AddCommGroup M] [Module S M]

/-- The extension of scalars `F ⊗_φ M` of a left module `M` over a ring `S` along a
homomorphism `φ : S → F` of rings: the tensor product over `S` of `F`, a right `S`-module
through `φ`, with `M`.  It is the quotient of `F ⊗_ℤ M` by the relations
`(a φ(s)) ⊗ m = a ⊗ (s m)`, and it is a left `F`-module: `F` acts on the left factor.  Neither
`S` nor `F` need be commutative, and `φ` is a map that preserves sums and products.  When `φ`
does not send `1` to `1`, the relations identify `a ⊗ m` with `(a φ(1)) ⊗ m`, and the quotient is
the tensor product over `S` of the right module `F φ(1)` with `M`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.110.
See more: Wikipedia, Change of rings, Extension of scalars, Definition; Conrad, Tensor products II;
Sharifi, Abstract Algebra, Definition 13.2.24
See more: turaev-surgery-formula-torsions-sw p.15
Convention: Definition 5.2 with right module the ring F, on which S acts by a·s = a φ(s) (Turaev's F ⊗ C; Davis and Kirk write C ⊗_S R), built as a quotient of F ⊗_ℤ M with F acting on the left factor. Outside the sources' domain, for φ with φ(1) ≠ 1, it is F φ(1) ⊗_S M. -/
def ExtendScalars : Type (max u v) := (F ⊗[ℤ] M) ⧸ ExtendScalars.relations φ M

namespace ExtendScalars

noncomputable instance instAddCommGroup : AddCommGroup (ExtendScalars φ M) :=
  Submodule.Quotient.addCommGroup _

noncomputable instance instModule : Module F (ExtendScalars φ M) :=
  Submodule.Quotient.module _

variable {M}

/-- The class `a ⊗ m` in `F ⊗_φ M` of a pure tensor. -/
noncomputable def tmul (a : F) (m : M) : ExtendScalars φ M :=
  Submodule.Quotient.mk (a ⊗ₜ[ℤ] m)

/-- The scalars act on the left factor: `a (b ⊗ m) = (a b) ⊗ m`. -/
theorem smul_tmul (a b : F) (m : M) : a • tmul φ b m = tmul φ (a * b) m := by
  change (Submodule.Quotient.mk (a • (b ⊗ₜ[ℤ] m)) : (F ⊗[ℤ] M) ⧸ relations φ M) = _
  rw [TensorProduct.smul_tmul']
  rfl

/-- Pure tensors are additive in the right factor. -/
theorem tmul_add (a : F) (m n : M) : tmul φ a (m + n) = tmul φ a m + tmul φ a n := by
  change (Submodule.Quotient.mk (a ⊗ₜ[ℤ] (m + n)) : (F ⊗[ℤ] M) ⧸ relations φ M) = _
  rw [TensorProduct.tmul_add]
  rfl

/-- The map `m ↦ 1 ⊗ m` from `M` to `F ⊗_φ M`, a homomorphism of additive groups. -/
noncomputable def mk : M →+ ExtendScalars φ M where
  toFun m := tmul φ 1 m
  map_zero' := by
    change (Submodule.Quotient.mk ((1 : F) ⊗ₜ[ℤ] (0 : M)) : (F ⊗[ℤ] M) ⧸ relations φ M) = 0
    rw [TensorProduct.tmul_zero]
    rfl
  map_add' m n := tmul_add φ 1 m n

/-- A pure tensor `a ⊗ m` is the multiple `a (1 ⊗ m)`. -/
theorem tmul_eq_smul_mk (a : F) (m : M) : tmul φ a m = a • mk φ m := by
  change _ = a • tmul φ 1 m
  rw [smul_tmul, mul_one]

/-- Induction principle for `F ⊗_φ M`: a property that holds for `0`, for the multiples
`a (1 ⊗ m)` and for sums holds for every element. -/
theorem induction_on {p : ExtendScalars φ M → Prop} (x : ExtendScalars φ M)
    (h0 : p 0) (hmk : ∀ (a : F) (m : M), p (a • mk φ m)) (hadd : ∀ x y, p x → p y → p (x + y)) :
    p x := by
  induction x using Submodule.Quotient.induction_on with | H t => ?_
  induction t using TensorProduct.induction_on with
  | zero => exact h0
  | tmul a m =>
    have h := hmk a m
    rwa [← tmul_eq_smul_mk] at h
  | add x y hx hy => exact hadd _ _ hx hy

/-- Two `F`-linear maps out of `F ⊗_φ M` that agree on the elements `1 ⊗ m` are equal. -/
theorem hom_ext {N : Type*} [AddCommGroup N] [Module F N] {f g : ExtendScalars φ M →ₗ[F] N}
    (h : ∀ m, f (mk φ m) = g (mk φ m)) : f = g := by
  ext x
  induction x using induction_on φ with
  | h0 => simp
  | hmk a m => simp [h]
  | hadd x y hx hy => simp [hx, hy]

variable {M' : Type*} [AddCommGroup M'] [Module S M'] {M'' : Type*} [AddCommGroup M'']
  [Module S M'']

/-- The map `a ⊗ m ↦ a ⊗ f(m)` from `F ⊗_ℤ M` to `F ⊗_ℤ M'` given by an `S`-linear map
`f : M → M'` sends the relations of `F ⊗_φ M` into those of `F ⊗_φ M'`. -/
theorem relations_le_comap (f : M →ₗ[S] M') :
    relations φ M ≤ (relations φ M').comap
      (TensorProduct.AlgebraTensorModule.map (LinearMap.id : F →ₗ[F] F)
        f.toAddMonoidHom.toIntLinearMap) := by
  rw [relations, Submodule.span_le]
  rintro _ ⟨⟨a, s, m⟩, rfl⟩
  refine Submodule.subset_span ⟨(a, s, f m), ?_⟩
  simp

/-- The `F`-linear map `F ⊗_φ M → F ⊗_φ M'` induced by an `S`-linear map `f : M → M'`, with
`a ⊗ m ↦ a ⊗ f(m)`. -/
noncomputable def map (f : M →ₗ[S] M') : ExtendScalars φ M →ₗ[F] ExtendScalars φ M' :=
  Submodule.mapQ (relations φ M) (relations φ M')
    (TensorProduct.AlgebraTensorModule.map (LinearMap.id : F →ₗ[F] F)
      f.toAddMonoidHom.toIntLinearMap)
    (relations_le_comap φ f)

/-- The induced map sends `1 ⊗ m` to `1 ⊗ f(m)`. -/
@[simp] theorem map_mk (f : M →ₗ[S] M') (m : M) : map φ f (mk φ m) = mk φ (f m) :=
  rfl

/-- The identity induces the identity. -/
theorem map_id : map φ (LinearMap.id : M →ₗ[S] M) = LinearMap.id :=
  hom_ext φ fun m => by simp

/-- The map induced by a composition is the composition of the induced maps. -/
theorem map_comp (g : M' →ₗ[S] M'') (f : M →ₗ[S] M') :
    map φ (g.comp f) = (map φ g).comp (map φ f) :=
  hom_ext φ fun m => by simp

/-- The map induced by a sum is the sum of the induced maps. -/
theorem map_add (f g : M →ₗ[S] M') : map φ (f + g) = map φ f + map φ g :=
  hom_ext φ fun m => by simp

open CategoryTheory

/-- Extension of scalars `M ↦ F ⊗_φ M` along `φ : S → F` as a functor from `S`-modules to
`F`-modules. -/
noncomputable def functor : ModuleCat.{v} S ⥤ ModuleCat.{max u v} F where
  obj M := ModuleCat.of F (ExtendScalars φ M)
  map f := ModuleCat.ofHom (map φ f.hom)
  map_id M := by
    ext1
    exact map_id φ
  map_comp f g := by
    ext1
    exact map_comp φ g.hom f.hom

instance functor_additive : (functor.{u, v} φ).Additive where
  map_add {M N f g} := by
    ext1
    exact map_add φ f.hom g.hom

/-- The chain complex `F ⊗_φ C` of `F`-modules obtained from a chain complex `C` of left
`S`-modules by extension of scalars along `φ : S → F` in every degree; its differentials are
`a ⊗ c ↦ a ⊗ ∂c`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.361.
See more: Mnev, Lecture notes on torsions, arXiv:1406.3705, §5.1; Wikipedia, Change of rings
See more: turaev-surgery-formula-torsions-sw p.15
Convention: chain modules are left modules and F stands on the left, as in Turaev's F ⊗ C with the group ring acting on F through φ; Davis and Kirk write C ⊗_S R, for right modules. F is any ring; it is commutative in their Definition 11.33 and a field in Turaev. The complex need not be finite or based. -/
noncomputable def complex (C : ChainComplex (ModuleCat.{v} S) ℕ) :
    ChainComplex (ModuleCat.{max u v} F) ℕ :=
  ((functor.{u, v} φ).mapHomologicalComplex (ComplexShape.down ℕ)).obj C

end ExtendScalars
