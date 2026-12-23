import Canon.CategoryTheory.Linear.FiniteAbelian
import Canon.Lemmas.CategoryTheory.ChainConditionModuleCat
import Canon.Lemmas.TensorCat.FiniteLength
import Canon.Lemmas.CategoryTheory.FiniteAbelianFGModuleCat
import Canon.Lemmas.RingTheory.SimpleModuleBaseChange
import Canon.Lemmas.TensorCat.Equivalence.Linear
import Canon.Lemmas.TensorCat.Finite.Morita
import Canon.Lemmas.TensorCat.FiniteModules.Semisimple
import Canon.Lemmas.TensorCat.SignRep
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
import Mathlib.CategoryTheory.Preadditive.Mat
import Mathlib.CategoryTheory.Preadditive.SingleObj
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.CategoryTheory.Abelian.Opposite
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.RingTheory.FiniteLength
import Mathlib.Order.Atoms.Finite
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.Preadditive.Schur
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.RingTheory.SimpleModule.Rank
import Mathlib.RingTheory.TensorProduct.Maps

namespace CategoryTheory

universe v u

open Limits Opposite

/-- For a module over a ring, seen as an object of the category of modules, finite length
means that the module has a finite composition series: a finite chain of submodules from `0`
to the whole module whose successive quotients are simple. -/
theorem isFiniteLengthObject_moduleCat_iff_exists_compositionSeries {R : Type u} [Ring R]
    (M : ModuleCat.{v} R) :
    IsFiniteLengthObject M ↔
      ∃ s : CompositionSeries (Submodule R M), s.head = ⊥ ∧ s.last = ⊤ := by
  rw [← isFiniteLength_iff_exists_compositionSeries, isFiniteLength_iff_isNoetherian_isArtinian]
  exact ⟨fun h => ⟨(ModuleCat.isNoetherianObject_iff_isNoetherian M).1 h.isNoetherianObject,
      (ModuleCat.isArtinianObject_iff_isArtinian M).1 h.isArtinianObject⟩,
    fun h => ⟨(ModuleCat.isArtinianObject_iff_isArtinian M).2 h.2,
      (ModuleCat.isNoetherianObject_iff_isNoetherian M).2 h.1⟩⟩

/-- In the linear category of vector spaces over a field, the objects of finite length are
exactly the finite-dimensional spaces. -/
theorem isFiniteLengthObject_vectorSpace_iff (k : Type u) [Field k] (V : Type v)
    [AddCommGroup V] [Module k V] :
    IsFiniteLengthObject (ModuleCat.of k V) ↔ FiniteDimensional k V := by
  rw [isFiniteLengthObject_moduleCat_iff_exists_compositionSeries,
    ← isFiniteLength_iff_exists_compositionSeries]
  exact (IsSemisimpleModule.finite_tfae.out 3 0 :
    IsFiniteLength k V ↔ Module.Finite k V)

/-- The plane `ℚ²` has finite length in the category of rational vector spaces. -/
theorem isFiniteLengthObject_rat_prod : IsFiniteLengthObject (ModuleCat.of ℚ (ℚ × ℚ)) :=
  (isFiniteLengthObject_vectorSpace_iff ℚ (ℚ × ℚ)).2 inferInstance

/-- The space of finitely supported rational sequences, of countably infinite dimension, does
not have finite length. -/
theorem not_isFiniteLengthObject_finsupp : ¬ IsFiniteLengthObject (ModuleCat.of ℚ (ℕ →₀ ℚ)) := by
  rw [isFiniteLengthObject_vectorSpace_iff]
  intro h
  have h2 := Module.rank_lt_aleph0 ℚ (ℕ →₀ ℚ)
  simp at h2

/-- The abelian group `ℤ` does not have finite length: its ascending chains of subgroups stop,
but `ℤ ⊋ 2ℤ ⊋ 4ℤ ⊋ ⋯` does not. -/
theorem not_isFiniteLengthObject_int : ¬ IsFiniteLengthObject (ModuleCat.of ℤ ℤ) := fun h =>
  ModuleCat.not_isArtinianObject_int h.isArtinianObject

/-- In the opposite of the category of abelian groups, the object `ℤ` does not have finite
length: there its descending chains of subobjects stop, but its ascending chains do not. -/
theorem not_isFiniteLengthObject_op_int :
    ¬ IsFiniteLengthObject (op (ModuleCat.of ℤ ℤ)) := fun h =>
  ModuleCat.not_isArtinianObject_int ((isNoetherianObject_op_iff _).1 h.isNoetherianObject)

/-- A simple object of an abelian category has finite length: its only subobjects are zero
and itself. -/
theorem isFiniteLengthObject_of_simple {C : Type u} [Category.{v} C] [Abelian C] (X : C)
    [Simple X] : IsFiniteLengthObject X := by
  have : Finite (Subobject X) := IsSimpleOrder.instFinite
  exact ⟨by rw [IsArtinianObject, ObjectProperty.is_iff, isArtinianObject]; infer_instance,
    by rw [IsNoetherianObject, ObjectProperty.is_iff, isNoetherianObject]; infer_instance⟩

/-- A zero object has finite length. -/
theorem isFiniteLengthObject_of_isZero {C : Type u} [Category.{v} C] {X : C} (hX : IsZero X) :
    IsFiniteLengthObject X :=
  ⟨isArtinianObject_of_isZero hX, isNoetherianObject_of_isZero hX⟩

/-- A subobject of an object of finite length has finite length. -/
theorem isFiniteLengthObject_of_mono {C : Type u} [Category.{v} C] {X Y : C} (i : X ⟶ Y)
    [Mono i] (hY : IsFiniteLengthObject Y) : IsFiniteLengthObject X :=
  have := hY.isArtinianObject
  have := hY.isNoetherianObject
  ⟨isArtinianObject_of_mono i, isNoetherianObject_of_mono i⟩

/-- Finite length is invariant under isomorphism. -/
theorem isFiniteLengthObject_iff_of_iso {C : Type u} [Category.{v} C] {X Y : C} (e : X ≅ Y) :
    IsFiniteLengthObject X ↔ IsFiniteLengthObject Y :=
  ⟨isFiniteLengthObject_of_mono e.inv, isFiniteLengthObject_of_mono e.hom⟩

section CauchyComplete

open ZeroObject

/-- Example: the category of finite-dimensional vector spaces over a field is Cauchy complete. -/
theorem isCauchyComplete_fgModuleCat (k : Type u) [Field k] :
    IsCauchyComplete (FGModuleCat.{u} k) :=
  { toHasFiniteBiproducts := Abelian.hasFiniteBiproducts
    toIsIdempotentComplete := inferInstance }

/-- The explicit form of the definition: a preadditive category is Cauchy complete exactly when
it has a zero object (the empty direct sum) and binary direct sums, and every idempotent
endomorphism `p` factors as `p = e ≫ i` with `i ≫ e` an identity. -/
theorem isCauchyComplete_iff (C : Type u) [Category.{v} C] [Preadditive C] :
    IsCauchyComplete C ↔ (HasZeroObject C ∧ HasBinaryBiproducts C) ∧
      ∀ (X : C) (p : X ⟶ X), p ≫ p = p →
        ∃ (Y : C) (i : Y ⟶ X) (e : X ⟶ Y), i ≫ e = 𝟙 Y ∧ e ≫ i = p := by
  constructor
  · intro h
    exact ⟨⟨hasZeroObject_of_hasFiniteBiproducts C, hasBinaryBiproducts_of_finite_biproducts C⟩,
      h.toIsIdempotentComplete.idempotents_split⟩
  · rintro ⟨⟨h0, h2⟩, hs⟩
    have : HasFiniteProducts C := hasFiniteProducts_of_has_binary_and_terminal
    exact { toHasFiniteBiproducts := HasFiniteBiproducts.of_hasFiniteProducts
            toIsIdempotentComplete := ⟨hs⟩ }

/-- Non-example: a field `k`, seen as a linear category with one object, is not Cauchy
complete. It has no zero object, because the identity of its object is `1 ≠ 0`. -/
theorem not_isCauchyComplete_singleObj (k : Type u) [Field k] :
    ¬ IsCauchyComplete (SingleObj k) := fun h => by
  have : HasZeroObject (SingleObj k) := hasZeroObject_of_hasFiniteBiproducts _
  have h0 : (𝟙 (0 : SingleObj k) : (0 : SingleObj k) ⟶ 0) = 0 :=
    (IsZero.iff_id_eq_zero _).1 (isZero_zero _)
  exact one_ne_zero (α := k) h0

/-- Degenerate case: a category without objects is not Cauchy complete, since the empty direct
sum, a zero object, is missing. -/
theorem not_isCauchyComplete_of_isEmpty (C : Type u) [Category.{v} C] [Preadditive C]
    [IsEmpty C] : ¬ IsCauchyComplete C := fun h => by
  have : HasZeroObject C := hasZeroObject_of_hasFiniteBiproducts _
  exact isEmptyElim (0 : C)

/-- Non-example with all finite direct sums: the category of matrices over `ℤ/6ℤ` (finite free
modules) is not Cauchy complete, because the idempotent `3` of the free module of rank one does
not split; its image `ℤ/2ℤ` is not free. -/
theorem hasFiniteBiproducts_and_not_isCauchyComplete_mat_zmod_six :
    HasFiniteBiproducts (Mat_ (SingleObj (ZMod 6))) ∧
      ¬ IsCauchyComplete (Mat_ (SingleObj (ZMod 6))) := by
  refine ⟨inferInstance, fun h => ?_⟩
  let X : Mat_ (SingleObj (ZMod 6)) := ⟨PUnit, fun _ => SingleObj.star _⟩
  let p : X ⟶ X := fun _ _ => (3 : ZMod 6)
  have hp : p ≫ p = p := by
    apply Mat_.hom_ext
    intro a b
    rw [Mat_.comp_apply]
    change ∑ _j : PUnit, (3 : ZMod 6) * 3 = 3
    rw [Fintype.sum_unique]
    decide
  obtain ⟨Y, i, e, hie, hei⟩ := h.toIsIdempotentComplete.idempotents_split X p hp
  classical
  let u : Y.ι → ZMod 6 := fun a => i a PUnit.unit
  let w : Y.ι → ZMod 6 := fun a => e PUnit.unit a
  have h1 : ∀ a b : Y.ι, w b * u a = if a = b then 1 else 0 := by
    intro a b
    have hab := congrFun (congrFun hie a) b
    rw [Mat_.comp_apply, Fintype.sum_unique, Mat_.id_apply] at hab
    by_cases hab' : a = b
    · subst hab'
      rw [if_pos rfl]
      rw [dif_pos rfl] at hab
      exact hab
    · rw [if_neg hab']
      rw [dif_neg hab'] at hab
      exact hab
  have h2 : ∑ a : Y.ι, u a * w a = 3 := by
    have h := congrFun (congrFun hei PUnit.unit) PUnit.unit
    rw [Mat_.comp_apply] at h
    exact h
  by_cases hY : ∃ a b : Y.ι, a ≠ b
  · obtain ⟨a, b, hab⟩ := hY
    have haa := h1 a a
    have hbb := h1 b b
    have hab' := h1 a b
    rw [if_pos rfl] at haa hbb
    rw [if_neg hab] at hab'
    have h10 : (1 : ZMod 6) = 0 := by
      calc (1 : ZMod 6) = (w a * u a) * (w b * u b) := by rw [haa, hbb, mul_one]
        _ = (w b * u a) * (w a * u b) := by ring
        _ = 0 := by rw [hab', zero_mul]
    exact absurd h10 (by decide)
  · have hsub : Subsingleton Y.ι := ⟨fun a b => by_contra fun hab => hY ⟨a, b, hab⟩⟩
    rcases isEmpty_or_nonempty Y.ι with hE | ⟨⟨a⟩⟩
    · rw [Fintype.sum_empty] at h2
      exact absurd h2 (by decide)
    · rw [Fintype.sum_subsingleton _ a, mul_comm, h1 a a, if_pos rfl] at h2
      exact absurd h2 (by decide)

end CauchyComplete

section AbsolutelySimple

universe w

open MonoidalCategory

open scoped TensorProduct in
/-- The one-dimensional vector space `k` is absolutely simple: it is simple and its endomorphisms
are the scalars. In the source's terms, with `A = k` and `M = k`: for every field extension `K`
of `k` the module `K ⊗ M` over `K ⊗ A` is simple. -/
theorem isAbsolutelySimple_moduleCat_self (k : Type u) [Field k] :
    IsAbsolutelySimple k (ModuleCat.of k k) ∧
      ∀ (K : Type u) [Field K] [Algebra k K], IsSimpleModule (K ⊗[k] k) (K ⊗[k] k) := by
  refine ⟨{ surjective_algebraMap := fun f => ⟨f.hom (1 : k), ?_⟩ }, fun K _ _ => ?_⟩
  · apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    rw [Algebra.algebraMap_eq_smul_one]
    change (f.hom (1 : k) • (1 : End (ModuleCat.of k k))).hom (1 : k) = _
    rw [ModuleCat.hom_smul]
    exact mul_one _
  · rw [isSimpleModule_self_iff_isUnit]
    let e : K ⊗[k] k ≃ₐ[K] K := Algebra.TensorProduct.rid k K K
    refine ⟨e.toEquiv.nontrivial, fun x hx => ?_⟩
    have hx' : IsUnit (e x) := (e.map_ne_zero_iff.mpr hx).isUnit
    exact (MulEquiv.isUnit_map e).mp hx'

/-- The source's case of interest: the monoidal unit of the category of vector spaces over a
field `k` is absolutely simple. -/
theorem isAbsolutelySimple_tensorUnit_moduleCat (k : Type u) [Field k] :
    IsAbsolutelySimple k (𝟙_ (ModuleCat.{u} k)) :=
  (isAbsolutelySimple_moduleCat_self k).1

open scoped TensorProduct in
/-- Non-instance: in the category of complex vector spaces, taken as a linear category over the
real numbers, the one-dimensional space `ℂ` is simple but not absolutely simple: multiplication
by `i` is an endomorphism that is not a real scalar. In the source's terms, with `k = ℝ`,
`A = ℂ`, `M = ℂ` and `K = ℂ`: the module `ℂ ⊗ M` over `ℂ ⊗ A` is not simple. -/
theorem simple_and_not_isAbsolutelySimple_real_complex :
    Simple (ModuleCat.of ℂ ℂ) ∧ ¬ IsAbsolutelySimple ℝ (ModuleCat.of ℂ ℂ) ∧
      ¬ IsSimpleModule (ℂ ⊗[ℝ] ℂ) (ℂ ⊗[ℝ] ℂ) := by
  refine ⟨inferInstance, fun h => ?_, ?_⟩
  · obtain ⟨c, hc⟩ := h.surjective_algebraMap (Complex.I • (1 : End (ModuleCat.of ℂ ℂ)))
    rw [Algebra.algebraMap_eq_smul_one] at hc
    have h1 := congrArg (fun f : End (ModuleCat.of ℂ ℂ) => (f.hom (1 : ℂ)).im) hc
    change ((c • (1 : End (ModuleCat.of ℂ ℂ))).hom (1 : ℂ)).im =
      ((Complex.I • (1 : End (ModuleCat.of ℂ ℂ))).hom (1 : ℂ)).im at h1
    rw [ModuleCat.hom_smul, ModuleCat.hom_smul] at h1
    simp at h1
  · rw [isSimpleModule_self_iff_isUnit]
    rintro ⟨-, h⟩
    have hab : (Complex.I ⊗ₜ[ℝ] (1 : ℂ) - (1 : ℂ) ⊗ₜ[ℝ] Complex.I) *
        (Complex.I ⊗ₜ[ℝ] (1 : ℂ) + (1 : ℂ) ⊗ₜ[ℝ] Complex.I) = 0 := by
      simp only [sub_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, Complex.I_mul_I, mul_one,
        one_mul, TensorProduct.neg_tmul, TensorProduct.tmul_neg]
      abel
    have hb : Complex.I ⊗ₜ[ℝ] (1 : ℂ) + (1 : ℂ) ⊗ₜ[ℝ] Complex.I ≠ 0 := fun hb => by
      have := congrArg (Algebra.TensorProduct.lmul' (S := ℂ) ℝ) hb
      simp at this
    have ha : Complex.I ⊗ₜ[ℝ] (1 : ℂ) - (1 : ℂ) ⊗ₜ[ℝ] Complex.I ≠ 0 := fun ha => by
      have := congrArg (Algebra.TensorProduct.productMap (AlgHom.id ℝ ℂ)
        (Complex.conjAe : ℂ →ₐ[ℝ] ℂ)) ha
      simp at this
    exact hb ((h _ ha).mul_right_eq_zero.mp hab)

/-- Non-instance: a zero object is not absolutely simple, although its only endomorphism is a
scalar. -/
theorem not_isAbsolutelySimple_of_isZero (k : Type w) [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] {X : C} (hX : IsZero X) : ¬ IsAbsolutelySimple k X := fun h =>
  have := h.toSimple
  id_nonzero X (hX.eq_of_src _ _)

/-- Non-instance: the zero vector space over `ℚ` is not absolutely simple. -/
theorem not_isAbsolutelySimple_punit : ¬ IsAbsolutelySimple ℚ (ModuleCat.of ℚ PUnit.{1}) :=
  not_isAbsolutelySimple_of_isZero ℚ
    (ModuleCat.isZero_of_subsingleton (ModuleCat.of ℚ PUnit.{1}))

/-- Non-instance: the plane `ℚ × ℚ` is not absolutely simple. -/
theorem not_isAbsolutelySimple_rat_prod : ¬ IsAbsolutelySimple ℚ (ModuleCat.of ℚ (ℚ × ℚ)) := by
  intro h
  have := h.toSimple
  have h1 : IsSimpleModule ℚ (ℚ × ℚ) := isSimpleModule_of_simple (ModuleCat.of ℚ (ℚ × ℚ))
  have h2 := isSimpleModule_iff_finrank_eq_one.mp h1
  simp at h2

/-- Absolute simplicity is invariant under isomorphism. -/
theorem isAbsolutelySimple_of_iso (k : Type w) [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] {X Y : C} (e : X ≅ Y) [IsAbsolutelySimple k X] :
    IsAbsolutelySimple k Y where
  toSimple := Simple.of_iso e.symm
  surjective_algebraMap f := by
    obtain ⟨c, hc⟩ := IsAbsolutelySimple.surjective_algebraMap (k := k) (e.hom ≫ f ≫ e.inv)
    refine ⟨c, ?_⟩
    rw [Algebra.algebraMap_eq_smul_one] at hc ⊢
    have h1 : e.inv ≫ (c • (1 : End X)) ≫ e.hom = f := by
      rw [hc]
      simp
    rw [← h1]
    change c • 𝟙 Y = e.inv ≫ (c • 𝟙 X) ≫ e.hom
    simp

/-- Over an algebraically closed field every simple object with a finite-dimensional space of
endomorphisms is absolutely simple (Schur's lemma). -/
theorem isAbsolutelySimple_of_isAlgClosed (k : Type w) [Field k] [IsAlgClosed k] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [HasKernels C] (X : C) [Simple X]
    [FiniteDimensional k (X ⟶ X)] : IsAbsolutelySimple k X where
  surjective_algebraMap f := by
    obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id k f
    exact ⟨c, by rw [← hc, Algebra.algebraMap_eq_smul_one]; rfl⟩

/-- The endomorphisms of an absolutely simple object are the scalars: they form a space of
dimension one. -/
theorem finrank_end_of_isAbsolutelySimple (k : Type w) [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] (X : C) [IsAbsolutelySimple k X] :
    Module.finrank k (End X) = 1 := by
  refine finrank_eq_one (𝟙 X) (id_nonzero X) fun f => ?_
  obtain ⟨c, hc⟩ := IsAbsolutelySimple.surjective_algebraMap (k := k) f
  exact ⟨c, by rw [← hc, Algebra.algebraMap_eq_smul_one]; rfl⟩

end AbsolutelySimple

section BaseChange

open scoped TensorProduct

variable {k A M : Type u} [Field k] [Ring A] [Algebra k A] [AddCommGroup M] [Module k M]
  [Module A M] [IsScalarTower k A M]

/-- Extension of scalars from `k` to a field extension `K`: the module `K ⊗ M` over `K ⊗ A`
has the action `(c ⊗ a) • (d ⊗ m) = c d ⊗ a m`. -/
theorem baseChangeModule_smul_tmul (K : Type u) [Field K] [Algebra k K] (c d : K) (a : A)
    (m : M) :
    letI := Tilting.baseChangeModule k K A M
    (c ⊗ₜ[k] a : K ⊗[k] A) • (d ⊗ₜ[k] m : K ⊗[k] M) = (c * d) ⊗ₜ[k] (a • m) :=
  Tilting.baseChangeAction_tmul c d a m

/-- In the category of modules over an algebra `A` over a field `k`, a module `M` is absolutely
simple exactly when it is a simple module all of whose `A`-linear endomorphisms are
multiplications by scalars of `k`. -/
theorem isAbsolutelySimple_moduleCat_iff :
    IsAbsolutelySimple k (ModuleCat.of A M) ↔
      IsSimpleModule A M ∧ ∀ φ : M →ₗ[A] M, ∃ c : k, ∀ m, φ m = c • m := by
  constructor
  · refine fun h => ⟨simple_iff_isSimpleModule.mp h.toSimple, fun φ => ?_⟩
    obtain ⟨c, hc⟩ := h.surjective_algebraMap (ModuleCat.ofHom φ)
    refine ⟨c, fun m => ?_⟩
    rw [Algebra.algebraMap_eq_smul_one] at hc
    have h1 := congrArg (fun f : End (ModuleCat.of A M) => f.hom m) hc
    change algebraMap k A c • m = φ m at h1
    rw [← h1, algebraMap_smul]
  · rintro ⟨hs, hend⟩
    have : Simple (ModuleCat.of A M) := simple_iff_isSimpleModule.mpr hs
    refine { surjective_algebraMap := fun f => ?_ }
    obtain ⟨c, hc⟩ := hend f.hom
    refine ⟨c, ?_⟩
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro m
    rw [hc, Algebra.algebraMap_eq_smul_one]
    exact algebraMap_smul A c m

/-- The source's notion recovered on modules: for a finite-dimensional module `M` over an
algebra `A` over a field `k`, the object `M` of the category of `A`-modules is absolutely simple
exactly when it is simple and, for every field extension `K` of `k`, the module `K ⊗ M` over
`K ⊗ A` obtained by extending scalars is still simple. -/
theorem isAbsolutelySimple_moduleCat_iff_forall_isSimpleModule_baseChange
    [FiniteDimensional k M] :
    IsAbsolutelySimple k (ModuleCat.of A M) ↔
      Simple (ModuleCat.of A M) ∧ ∀ (K : Type u) [Field K] [Algebra k K],
        @IsSimpleModule (K ⊗[k] A) _ (K ⊗[k] M) _ (Tilting.baseChangeModule k K A M) := by
  rw [isAbsolutelySimple_moduleCat_iff, simple_iff_isSimpleModule]
  constructor
  · rintro ⟨hs, hend⟩
    exact ⟨hs, fun K _ _ => IsSimpleModule.baseChange_of_end_eq_smul hend K⟩
  · rintro ⟨hs, h⟩
    exact ⟨hs, IsSimpleModule.exists_end_eq_smul_of_baseChange_algebraicClosure
      (h (AlgebraicClosure k))⟩

/-- Simplicity over the base field is itself a case of the condition on extensions: extension
of scalars to `K = k` gives back `M`. -/
theorem isSimpleModule_of_forall_isSimpleModule_baseChange
    (h : ∀ (K : Type u) [Field K] [Algebra k K],
      @IsSimpleModule (K ⊗[k] A) _ (K ⊗[k] M) _ (Tilting.baseChangeModule k K A M)) :
    IsSimpleModule A M :=
  IsSimpleModule.of_baseChange_self (h k)

end BaseChange

section FiniteLengthLink

/-- Link: in an abelian category an object is Artinian and Noetherian exactly when it has a
Jordan–Hölder series, a finite chain from a zero object up to it by extensions by simple objects,
which is the finite length `TensorCat.HasFiniteLength` of the library of tensor categories. -/
theorem isFiniteLengthObject_iff_hasFiniteLength {C : Type u} [Category.{v} C] [Abelian C]
    (X : C) : IsFiniteLengthObject X ↔ TensorCat.HasFiniteLength X :=
  ⟨fun h => (TensorCat.hasFiniteLength_iff_isArtinianObject_and_isNoetherianObject X).2
      ⟨h.isArtinianObject, h.isNoetherianObject⟩,
    fun h => ⟨((TensorCat.hasFiniteLength_iff_isArtinianObject_and_isNoetherianObject X).1 h).1,
      ((TensorCat.hasFiniteLength_iff_isArtinianObject_and_isNoetherianObject X).1 h).2⟩⟩

end FiniteLengthLink

section FiniteAbelian

universe w

/-- Example of the source. The finite-dimensional vector spaces over a field form a finite
linear category: the spaces of linear maps are finite dimensional, every space has finite length,
every space is projective, and the line is the only simple object up to isomorphism. -/
theorem isFiniteAbelian_fgModuleCat (k : Type) [Field k] : IsFiniteAbelian k (FGModuleCat.{0} k) :=
  FGModuleCat.isFiniteAbelian k

/-- Link: for a linear abelian category, `IsFiniteAbelian` is the finite linear abelian category
`TensorCat.IsFiniteAbelian` of the library of tensor categories, in which finite length is read on
Jordan–Hölder series and the simple objects are listed by a finite family. -/
theorem isFiniteAbelian_iff_tensorCat (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [Abelian C] [Linear k C] : IsFiniteAbelian k C ↔ TensorCat.IsFiniteAbelian k C := by
  classical
  constructor
  · intro h
    obtain ⟨S, hS⟩ := h.exists_finset_simple
    refine
      { abelian := ⟨inferInstance, rfl⟩
        finite_hom := h.finiteDimensional_hom
        hasFiniteLength := fun X =>
          (isFiniteLengthObject_iff_hasFiniteLength X).1 (h.isFiniteLengthObject X)
        enoughProjectives := h.enoughProjectives
        finite_simples := ?_ }
    refine ⟨(S.filter fun Y => Simple Y).card,
      fun i => (((S.filter fun Y => Simple Y).equivFin).symm i : C), fun i => ?_, fun X hX => ?_⟩
    · exact (Finset.mem_filter.1 (((S.filter fun Y => Simple Y).equivFin).symm i).2).2
    · obtain ⟨Y, hY, ⟨e⟩⟩ := hS X hX
      have hYs : Simple Y := Simple.of_iso e.symm
      have hmem : Y ∈ S.filter fun Y => Simple Y := Finset.mem_filter.2 ⟨hY, hYs⟩
      refine ⟨(S.filter fun Y => Simple Y).equivFin ⟨Y, hmem⟩, ⟨e ≪≫ eqToIso ?_⟩⟩
      show Y = (((S.filter fun Y => Simple Y).equivFin).symm
        ((S.filter fun Y => Simple Y).equivFin ⟨Y, hmem⟩) : C)
      rw [Equiv.symm_apply_apply]
  · intro h
    obtain ⟨n, S, -, hS⟩ := h.finite_simples
    exact
      { finiteDimensional_hom := h.finite_hom
        isFiniteLengthObject := fun X =>
          (isFiniteLengthObject_iff_hasFiniteLength X).2 (h.hasFiniteLength X)
        enoughProjectives := h.enoughProjectives
        exists_finset_simple := ⟨Finset.univ.image S, fun X hX => by
          obtain ⟨i, hi⟩ := hS X hX
          exact ⟨S i, Finset.mem_image_of_mem S (Finset.mem_univ i), hi⟩⟩ }

/-- Examples. The finitely generated modules over a finite-dimensional algebra form a finite
linear category. -/
theorem isFiniteAbelian_fgModuleCat_of_finite (k : Type w) [Field k] (A : Type u) [Ring A]
    [Algebra k A] [Module.Finite k A] [IsNoetherianRing A] [Small.{v} A] :
    IsFiniteAbelian k (FGModuleCat.{v} A) :=
  (isFiniteAbelian_iff_tensorCat k _).2 (TensorCat.FiniteModules.isFiniteAbelian k A)

/-- Example. The finitely generated modules over the dual numbers form a finite linear category
which is not semisimple: a finite linear category has enough projective objects, but not every
object has to be projective. -/
theorem isFiniteAbelian_dualNumber_and_not_isSemisimple (k : Type u) [Field k] :
    haveI : Module.Finite k (DualNumber k) := TensorCat.FiniteModules.finite_dualNumber k
    haveI : IsNoetherianRing (DualNumber k) := IsNoetherianRing.of_finite k (DualNumber k)
    IsFiniteAbelian k (FGModuleCat.{u} (DualNumber k)) ∧
      ¬ TensorCat.IsSemisimple (FGModuleCat.{u} (DualNumber k)) :=
  haveI : Module.Finite k (DualNumber k) := TensorCat.FiniteModules.finite_dualNumber k
  haveI : IsNoetherianRing (DualNumber k) := IsNoetherianRing.of_finite k (DualNumber k)
  ⟨isFiniteAbelian_fgModuleCat_of_finite k (DualNumber k),
    TensorCat.FiniteModules.not_isSemisimple_dualNumber k⟩

/-- The finite linear categories are, up to linear equivalence, the categories of finitely
generated modules over finite-dimensional algebras. -/
theorem isFiniteAbelian_iff_exists_equivalence_fgModuleCat (k : Type w) [Field k] (C : Type u)
    [Category.{v} C] [Abelian C] [Linear k C] :
    IsFiniteAbelian k C ↔
      ∃ (A : Type v) (_ : Ring A) (_ : Algebra k A) (_ : Module.Finite k A)
        (e : C ≌ FGModuleCat.{v} A), e.functor.Additive ∧ e.functor.Linear k := by
  constructor
  · intro h
    have := (isFiniteAbelian_iff_tensorCat k C).1 h
    exact TensorCat.IsFiniteAbelian.exists_equivalence_fgModuleCat k C
  · rintro ⟨A, hR, hA, hfin, e, hadd, hlin⟩
    have := TensorCat.FiniteModules.isFiniteAbelian.{v, v, w} k A
    have : e.symm.functor.Additive := e.inverse_additive
    have : e.symm.functor.Linear k := Equivalence.inverseLinear (R := k) e
    exact (isFiniteAbelian_iff_tensorCat k C).2 (TensorCat.IsFiniteAbelian.of_equivalence k e.symm)

/-- Not an example. All the rational vector spaces do not form a finite linear category: the
space of finitely supported rational sequences has infinite length. -/
theorem not_isFiniteAbelian_moduleCat_rat : ¬ IsFiniteAbelian ℚ (ModuleCat.{0} ℚ) := fun h =>
  not_isFiniteLengthObject_finsupp (h.isFiniteLengthObject _)

/-- The finite-dimensional rational representations of the group of sequences of signs satisfy
the first three conditions of a finite linear category: the spaces of morphisms are finite
dimensional, every object has finite length and there are enough projective objects. -/
theorem fdRep_signs_three_conditions :
    (∀ X Y : FDRep ℚ (ℕ → ℤˣ), FiniteDimensional ℚ (X ⟶ Y)) ∧
      (∀ X : FDRep ℚ (ℕ → ℤˣ), IsFiniteLengthObject X) ∧ EnoughProjectives (FDRep ℚ (ℕ → ℤˣ)) :=
  ⟨fun _ _ => inferInstance,
    fun X => (isFiniteLengthObject_iff_hasFiniteLength X).2
      (TensorCat.fdRep_induction_simple_extension ℚ (ℕ → ℤˣ) TensorCat.HasFiniteLength.zero
        TensorCat.HasFiniteLength.step X),
    TensorCat.fdRep_enoughProjectives_of_mul_self TensorCat.signs_mul_self two_ne_zero⟩

/-- Not an example: the fourth condition is needed. The finite-dimensional rational
representations of the group of sequences of signs do not form a finite linear category: the
lines on which a sequence acts by its `n`-th sign are infinitely many pairwise non-isomorphic
simple objects. -/
theorem not_isFiniteAbelian_fdRep_signs : ¬ IsFiniteAbelian ℚ (FDRep ℚ (ℕ → ℤˣ)) := fun h =>
  TensorCat.fdRep_signs_not_finite_simples ℚ two_ne_zero
    ((isFiniteAbelian_iff_tensorCat ℚ _).1 h).finite_simples

/-- In a finite linear category a family of pairwise non-isomorphic simple objects is finite. -/
theorem finite_of_simple_of_isFiniteAbelian (k : Type w) [Field k] {C : Type u} [Category.{v} C]
    [Abelian C] [Linear k C] [IsFiniteAbelian k C] {ι : Type*} (L : ι → C)
    (hL : ∀ a, Simple (L a)) (hinj : ∀ a b, Nonempty (L a ≅ L b) → a = b) : Finite ι :=
  TensorCat.finite_of_finite_simples
    ((isFiniteAbelian_iff_tensorCat k C).1 ‹IsFiniteAbelian k C›).finite_simples L hL hinj

end FiniteAbelian

end CategoryTheory
