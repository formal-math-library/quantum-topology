/-
The universal property of the extension of scalars along a homomorphism of rings that need not be
commutative, its bases, and its comparison with Mathlib's tensor product over a commutative ring.
-/
import Canon.Algebra.ExtendScalars
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Lemmas on extension of scalars from a noncommutative ring

`ExtendScalars φ M` is the left `F`-module `F ⊗_φ M` for a ring homomorphism `φ : S → F` between
rings, neither of which need be commutative, and a left `S`-module `M`.

* `ExtendScalars.tmul_smul`, `ExtendScalars.mk_smul`: the relation `a ⊗ (s m) = (a φ(s)) ⊗ m`,
  and the semilinearity `1 ⊗ (s m) = φ(s) (1 ⊗ m)` of `m ↦ 1 ⊗ m`.
* `ExtendScalars.lift`, `ExtendScalars.lift_mk`: the universal property.
* `ExtendScalars.basis`: a basis `b` of `M` over `S` gives the basis `1 ⊗ b i` of `F ⊗_φ M`.
* `ExtendScalars.equivTensorProduct`: for a commutative ring `S` and `F` an `S`-algebra,
  `F ⊗_φ M` is Mathlib's tensor product `F ⊗[S] M`.
-/

open TensorProduct

namespace ExtendScalars

universe u v w

section General

variable {S : Type w} [Ring S] {F : Type u} [Ring F] {H : Type (max u w)} [FunLike H S F]
  [NonUnitalRingHomClass H S F] (φ : H)
variable {M : Type v} [AddCommGroup M] [Module S M]

section Lift

/-- The defining relation `a ⊗ (s m) = (a φ(s)) ⊗ m`. -/
theorem tmul_smul (a : F) (s : S) (m : M) : tmul φ a (s • m) = tmul φ (a * φ s) m := by
  refine ((Submodule.Quotient.eq _).2 ?_).symm
  exact Submodule.subset_span ⟨(a, s, m), rfl⟩

/-- The map `m ↦ 1 ⊗ m` is semilinear along `φ`: `1 ⊗ (s m) = φ(s) (1 ⊗ m)`. -/
theorem mk_smul (s : S) (m : M) : mk φ (s • m) = φ s • mk φ m := by
  change tmul φ 1 (s • m) = φ s • tmul φ 1 m
  rw [tmul_smul, smul_tmul, one_mul, mul_one]

variable {N : Type*} [AddCommGroup N] [Module F N]

/-- The `F`-linear map `F → Hom_ℤ(M, N)` that sends `a` to `m ↦ a f(m)`, for an additive map
`f` from `M` to an `F`-module `N`. -/
noncomputable def liftAux (f : M →+ N) : F →ₗ[F] M →ₗ[ℤ] N where
  toFun a := a • f.toIntLinearMap
  map_add' a b := add_smul a b _
  map_smul' a b := mul_smul a b _

/-- The universal property of `F ⊗_φ M`: an additive map `f` from `M` to an `F`-module `N` that
is semilinear along `φ`, that is `f (s m) = φ(s) f(m)`, induces the `F`-linear map
`F ⊗_φ M → N` with `a ⊗ m ↦ a f(m)`. -/
noncomputable def lift (f : M →+ N) (hf : ∀ (s : S) (m : M), f (s • m) = φ s • f m) :
    ExtendScalars φ M →ₗ[F] N :=
  (relations φ M).liftQ (TensorProduct.AlgebraTensorModule.lift (liftAux f))
    (by
      rw [relations, Submodule.span_le]
      rintro _ ⟨⟨a, s, m⟩, rfl⟩
      simp [liftAux, hf, mul_smul])

/-- The induced map sends `1 ⊗ m` to `f(m)`. -/
@[simp] theorem lift_mk (f : M →+ N) (hf : ∀ (s : S) (m : M), f (s • m) = φ s • f m) (m : M) :
    lift φ f hf (mk φ m) = f m := by
  change (TensorProduct.AlgebraTensorModule.lift (liftAux f)) ((1 : F) ⊗ₜ[ℤ] m) = _
  simp [liftAux]

end Lift

section Basis

variable {ι : Type*} (b : Module.Basis ι S M)

/-- The coordinates of `F ⊗_φ M` with respect to a basis of `M` over `S`: the `F`-linear map to
finitely supported functions with `1 ⊗ m ↦ φ ∘ (coordinates of m)`. -/
noncomputable def coord : ExtendScalars φ M →ₗ[F] (ι →₀ F) :=
  lift φ ((Finsupp.mapRange.addMonoidHom (φ : S →+ F)).comp b.repr.toLinearMap.toAddMonoidHom)
    fun s m => by
      ext i
      simp

/-- The `i`-th coordinate of `1 ⊗ m` is the image under `φ` of the `i`-th coordinate of `m`. -/
theorem coord_mk (m : M) (i : ι) : coord φ b (mk φ m) i = φ (b.repr m i) := by
  simp [coord]

end Basis

end General

section UnitalBasis

variable {S : Type w} [Ring S] {F : Type u} [Ring F] {H : Type (max u w)} [FunLike H S F]
  [RingHomClass H S F] (φ : H)
variable {M : Type v} [AddCommGroup M] [Module S M] {ι : Type*} (b : Module.Basis ι S M)

/-- For a homomorphism `φ` that sends `1` to `1`, a basis `b` of the `S`-module `M` gives a basis
of the `F`-module `F ⊗_φ M`, with the vectors `1 ⊗ b i`. -/
noncomputable def basis : Module.Basis ι F (ExtendScalars φ M) :=
  Module.Basis.ofRepr
    (LinearEquiv.ofLinearMap (coord φ b) (Finsupp.linearCombination F fun i => mk φ (b i))
      (by
        classical
        ext i j
        simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Finsupp.linearCombination_single,
          one_smul, coord_mk, Module.Basis.repr_self, LinearMap.id_apply]
        rw [Finsupp.single_apply, Finsupp.single_apply]
        split_ifs <;> simp)
      (hom_ext φ fun m => by
        simp only [LinearMap.comp_apply, LinearMap.id_apply]
        conv_rhs => rw [← b.linearCombination_repr m]
        rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum,
          Finsupp.sum, map_sum]
        have hs : (coord φ b (mk φ m)).support ⊆ (b.repr m).support := by
          intro i hi
          rw [Finsupp.mem_support_iff, coord_mk] at hi
          rw [Finsupp.mem_support_iff]
          intro h0
          exact hi (by rw [h0, map_zero])
        rw [Finset.sum_subset hs]
        · refine Finset.sum_congr rfl fun i _ => ?_
          rw [coord_mk, mk_smul]
        · intro i _ hi
          rw [Finsupp.notMem_support_iff] at hi
          rw [hi, zero_smul]))

/-- The vectors of the basis of `F ⊗_φ M` given by a basis `b` of `M` are the `1 ⊗ b i`. -/
@[simp] theorem basis_apply (i : ι) : basis φ b i = mk φ (b i) := by
  simp [basis]

end UnitalBasis

section Commutative

variable {S : Type w} [CommRing S] {F : Type u} [Ring F] [Algebra S F]
variable (M : Type v) [AddCommGroup M] [Module S M]

/-- For a commutative ring `S` and an `S`-algebra `F`, the `F`-linear map from
`F ⊗_φ M`, with `φ` the structure map of the algebra, to Mathlib's tensor product `F ⊗[S] M`
that sends `1 ⊗ m` to `1 ⊗ₜ m`. -/
noncomputable def toTensorProduct : ExtendScalars (algebraMap S F) M →ₗ[F] F ⊗[S] M :=
  lift (algebraMap S F) ((TensorProduct.mk S F M 1).toAddMonoidHom) fun s m => by
    change (1 : F) ⊗ₜ[S] (s • m) = algebraMap S F s • ((1 : F) ⊗ₜ[S] m)
    rw [TensorProduct.tmul_smul, algebraMap_smul]

/-- The comparison map sends `1 ⊗ m` to `1 ⊗ₜ m`. -/
theorem toTensorProduct_mk (m : M) :
    toTensorProduct M (mk (algebraMap S F) m) = (1 : F) ⊗ₜ[S] m := by
  rw [toTensorProduct, lift_mk]
  rfl

/-- For a commutative ring `S` and an `S`-algebra `F`, the `F`-linear map from Mathlib's tensor
product `F ⊗[S] M` to `F ⊗_φ M` that sends `a ⊗ₜ m` to `a ⊗ m`. -/
noncomputable def ofTensorProduct : F ⊗[S] M →ₗ[F] ExtendScalars (algebraMap S F) M :=
  letI : Module S (ExtendScalars (algebraMap S F) M) := Module.compHom _ (algebraMap S F)
  haveI : IsScalarTower S F (ExtendScalars (algebraMap S F) M) :=
    ⟨fun s a x => by
      change (s • a) • x = algebraMap S F s • a • x
      rw [Algebra.smul_def, mul_smul]⟩
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun a =>
        { toFun := fun m => tmul (algebraMap S F) a m
          map_add' := fun m n => tmul_add _ a m n
          map_smul' := fun s m => by
            change tmul (algebraMap S F) a (s • m) = algebraMap S F s • tmul (algebraMap S F) a m
            rw [tmul_smul, smul_tmul, Algebra.commutes] }
      map_add' := fun a b => by
        ext m
        change tmul (algebraMap S F) (a + b) m = tmul _ a m + tmul _ b m
        rw [tmul_eq_smul_mk, tmul_eq_smul_mk, tmul_eq_smul_mk, add_smul]
      map_smul' := fun a b => by
        ext m
        change tmul (algebraMap S F) (a • b) m = a • tmul _ b m
        rw [smul_tmul, smul_eq_mul] }

/-- The inverse comparison map sends `a ⊗ₜ m` to `a (1 ⊗ m)`. -/
theorem ofTensorProduct_tmul (a : F) (m : M) :
    ofTensorProduct M (a ⊗ₜ[S] m) = a • mk (algebraMap S F) m := by
  rw [← tmul_eq_smul_mk]
  rfl

/-- Over a commutative ring `S`, extension of scalars along the structure map of an `S`-algebra
`F` is Mathlib's tensor product: `F ⊗_φ M ≃ F ⊗[S] M`, with `1 ⊗ m ↦ 1 ⊗ₜ m`. -/
noncomputable def equivTensorProduct : ExtendScalars (algebraMap S F) M ≃ₗ[F] F ⊗[S] M :=
  LinearEquiv.ofLinearMap (toTensorProduct M) (ofTensorProduct M)
    (by
      ext m
      simp [ofTensorProduct_tmul, toTensorProduct_mk])
    (hom_ext _ fun m => by
      simp [ofTensorProduct_tmul, toTensorProduct_mk])

/-- The equivalence with Mathlib's tensor product sends `1 ⊗ m` to `1 ⊗ₜ m`. -/
theorem equivTensorProduct_mk (m : M) :
    equivTensorProduct M (mk (algebraMap S F) m) = (1 : F) ⊗ₜ[S] m :=
  toTensorProduct_mk M m

end Commutative

end ExtendScalars
