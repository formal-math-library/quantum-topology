/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/RingTheory/Unramified/Field.lean
  Copyright (c) 2024 Andrew Yang. Authors: Andrew Yang
-/
import Canon.FieldTheory.Separable.Perfect
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Nilpotent.GeometricallyReduced
import Mathlib.RingTheory.PolynomialAlgebra
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.Unramified.Field

open scoped TensorProduct

universe u

namespace Field.Sanity

/-- Test, in Milne's form: over a field of characteristic zero every finite extension is
separable. -/
theorem isSeparable_of_charZero (K L : Type*) [Field K] [CharZero K] [Field L] [Algebra K L]
    [FiniteDimensional K L] : Algebra.IsSeparable K L :=
  inferInstance

/-- Every field of characteristic zero is perfect. -/
theorem perfectField_of_charZero (k : Type*) [Field k] [CharZero k] : PerfectField k :=
  inferInstance

open IntermediateField in
/-- Milne's form of the definition: `K` is perfect iff every finite extension of `K` is
separable. -/
theorem perfectField_iff_forall_isSeparable (K : Type u) [Field K] :
    PerfectField K ↔ ∀ (L : Type u) [Field L] [Algebra K L] [FiniteDimensional K L],
      Algebra.IsSeparable K L := by
  refine ⟨fun _ L _ _ _ ↦ inferInstance, fun h ↦ ?_⟩
  rw [perfectField_iff_isSeparable_algebraicClosure K (AlgebraicClosure K)]
  refine ⟨fun x ↦ ?_⟩
  have hx : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  have := IntermediateField.adjoin.finiteDimensional hx
  have hs := (h K⟮x⟯).isSeparable' (AdjoinSimple.gen K x)
  rwa [IsSeparable, IntermediateField.minpoly_gen] at hs

/-- `2` is a nonzero nilpotent element of `ℤ/4ℤ`, so `ℤ/4ℤ` is not reduced. -/
theorem not_isReduced_zmod_four : ¬ IsReduced (ZMod 4) := by
  intro h
  have h2 : (2 : ZMod 4) = 0 := h.eq_zero 2 ⟨2, by decide⟩
  exact absurd h2 (by decide)

/-- Degenerate case: the zero ring `ℤ/1ℤ` is reduced. -/
theorem isReduced_zmod_one : IsReduced (ZMod 1) :=
  ⟨fun _ _ ↦ Subsingleton.elim _ _⟩

/-- Agreement with Milne's form: `x` is nilpotent iff `x ^ m = 0` for some `m > 1`. -/
theorem isNilpotent_iff_exists_gt_one {R : Type*} [CommRing R] (x : R) :
    IsNilpotent x ↔ ∃ m > 1, x ^ m = 0 := by
  refine ⟨fun ⟨n, hn⟩ ↦ ⟨n + 2, by omega, ?_⟩, fun ⟨m, _, hm⟩ ↦ ⟨m, hm⟩⟩
  rw [pow_add, hn, zero_mul]

/-- Degenerate case: the trivial extension `k/k` is separable, since `k ⊗_k k' ≅ k'` is a field. -/
theorem isSeparableExtension_self (k : Type*) [Field k] : IsSeparableExtension k k := by
  intro k' _ _
  exact isReduced_of_injective (Algebra.TensorProduct.lid k k').toAlgHom
    (Algebra.TensorProduct.lid k k').injective

/-- Agreement with the algebraic notion: a finite separable extension is separable in the sense of
the tensor-product definition. -/
theorem isSeparableExtension_of_isSeparable (k L : Type*) [Field k] [Field L] [Algebra k L]
    [FiniteDimensional k L] [Algebra.IsSeparable k L] : IsSeparableExtension k L := by
  intro k' _ _
  have := Algebra.FormallyUnramified.of_isSeparable k L
  have : Algebra.FiniteType k L := inferInstance
  have := Algebra.FormallyUnramified.isReduced_of_field k' (k' ⊗[k] L)
  exact isReduced_of_injective (Algebra.TensorProduct.comm k L k').toAlgHom
    (Algebra.TensorProduct.comm k L k').injective

/-- Agreement with Mathlib: a separable extension is geometrically reduced in Mathlib's sense
(`AlgebraicClosure k ⊗_k L` is reduced). -/
theorem isGeometricallyReduced_of_isSeparableExtension (k L : Type*) [Field k] [Field L]
    [Algebra k L] (h : IsSeparableExtension k L) : Algebra.IsGeometricallyReduced k L := by
  rw [Algebra.isGeometricallyReduced_field_iff]
  have := h (AlgebraicClosure k)
  exact isReduced_of_injective (Algebra.TensorProduct.comm k (AlgebraicClosure k) L).toAlgHom
    (Algebra.TensorProduct.comm k (AlgebraicClosure k) L).injective

/-- Non-instance: a purely inseparable extension `L/k` that is separable is trivial, `L = k`
(the element `1 ⊗ x - x ⊗ 1` of `L ⊗_k L` is nilpotent). The argument is Mathlib's
`Algebra.FormallyUnramified.range_eq_top_of_isPurelyInseparable`, run from the reducedness of
`L ⊗_k L` alone. -/
theorem range_eq_top_of_isSeparableExtension_of_isPurelyInseparable (k L : Type u) [Field k]
    [Field L] [Algebra k L] [IsPurelyInseparable k L] (hL : IsSeparableExtension k L) :
    (algebraMap k L).range = ⊤ := by
  classical
  have : Nontrivial (L ⊗[k] L) := by
    rw [← not_subsingleton_iff_nontrivial, ← rank_zero_iff (R := k), rank_tensorProduct',
      mul_eq_zero, or_self, rank_zero_iff, not_subsingleton_iff_nontrivial]
    infer_instance
  rw [← top_le_iff]
  intro x _
  obtain ⟨n, hn⟩ := IsPurelyInseparable.pow_mem k (ringExpChar k) x
  have : ExpChar (L ⊗[k] L) (ringExpChar k) := by
    refine expChar_of_injective_ringHom (algebraMap k _).injective (ringExpChar k)
  have : (1 ⊗ₜ x - x ⊗ₜ 1 : L ⊗[k] L) ^ (ringExpChar k) ^ n = 0 := by
    rw [sub_pow_expChar_pow, Algebra.TensorProduct.tmul_pow, one_pow,
      Algebra.TensorProduct.tmul_pow, one_pow]
    obtain ⟨r, hr⟩ := hn
    rw [← hr, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, sub_self]
  have H : (1 ⊗ₜ x : L ⊗[k] L) = x ⊗ₜ 1 := by
    have inst : IsReduced (L ⊗[k] L) := hL L
    exact sub_eq_zero.mp (IsNilpotent.eq_zero ⟨_, this⟩)
  by_cases h' : LinearIndependent k ![1, x]
  · have h := h'.linearIndepOn_id
    let S := h.extend (Set.subset_univ _)
    let a : S := ⟨1, h.subset_extend _ (by
      simp only [Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.union_singleton,
        Set.mem_insert_iff, Set.mem_singleton_iff, or_true])⟩
    have ha : Module.Basis.extend h a = 1 := by simp only [Module.Basis.coe_extend, a]
    let b : S := ⟨x, h.subset_extend _ (by
      simp only [Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.union_singleton,
        Set.mem_insert_iff, Set.mem_singleton_iff, true_or])⟩
    have hb : Module.Basis.extend h b = x := by simp only [Module.Basis.coe_extend, b]
    by_cases e : a = b
    · obtain rfl : 1 = x := congr_arg Subtype.val e
      exact ⟨1, map_one _⟩
    have := DFunLike.congr_fun
      (DFunLike.congr_arg
        ((Module.Basis.extend h).tensorProduct (Module.Basis.extend h)).repr H) (a, b)
    simp only [Module.Basis.tensorProduct_repr_tmul_apply, ← ha, ← hb, Module.Basis.repr_self,
      smul_eq_mul, Finsupp.single_apply, e, Ne.symm e, ↓reduceIte, mul_one, mul_zero,
      one_ne_zero] at this
  · rw [LinearIndependent.pair_iff] at h'
    simp only [not_forall, not_and, exists_prop] at h'
    obtain ⟨a, b, e, hab⟩ := h'
    have : IsUnit b := by
      rw [isUnit_iff_ne_zero]
      rintro rfl
      rw [zero_smul, ← Algebra.algebraMap_eq_smul_one, add_zero,
        (injective_iff_map_eq_zero' _).mp (algebraMap k L).injective] at e
      cases hab e rfl
    use (-this.unit⁻¹ * a)
    rw [map_mul, ← Algebra.smul_def, Algebra.algebraMap_eq_smul_one, eq_neg_iff_add_eq_zero.mpr e,
      smul_neg, neg_smul, neg_neg, smul_smul, this.val_inv_mul, one_smul]

/-- Degenerate case: the trivial extension `k/k` is primary. -/
theorem isPrimaryExtension_self (k : Type*) [Field k] : IsPrimaryExtension k k :=
  Subsingleton.elim _ _

/-- A purely inseparable algebraic extension is primary. -/
theorem isPrimaryExtension_of_isPurelyInseparable (k L : Type*) [Field k] [Field L] [Algebra k L]
    [IsPurelyInseparable k L] : IsPrimaryExtension k L :=
  separableClosure.eq_bot_of_isPurelyInseparable k L

/-- Non-instance: `ℂ/ℝ` is a nontrivial separable algebraic extension, so it is not primary. -/
theorem not_isPrimaryExtension_real_complex : ¬ IsPrimaryExtension ℝ ℂ := by
  intro h
  have htop : separableClosure ℝ ℂ = ⊤ :=
    (separableClosure.eq_top_iff (F := ℝ) (E := ℂ)).mpr inferInstance
  have hbt : (⊥ : IntermediateField ℝ ℂ) = ⊤ := h.symm.trans htop
  have := IntermediateField.bot_eq_top_iff_finrank_eq_one.mp hbt
  rw [Complex.finrank_real_complex] at this
  exact absurd this (by decide)

/-- Test, second half, on the purely transcendental extension `k(t)/k`: it is primary, since
every non-constant rational function is transcendental over `k`. -/
theorem isPrimaryExtension_ratFunc (k : Type*) [Field k] :
    IsPrimaryExtension k (RatFunc k) := by
  rw [IsPrimaryExtension, eq_bot_iff]
  intro f hf
  rw [mem_separableClosure_iff] at hf
  by_contra hne
  refine RatFunc.transcendental_of_ne_C f ?_ hf.isIntegral.isAlgebraic
  rintro ⟨c, rfl⟩
  exact hne (IntermediateField.algebraMap_mem _ c)

/-- Test, second half, on the purely transcendental extension `k(t)/k`: it is separable, since
`k(t) ⊗_k k'` is a localization of `k[t] ⊗_k k' ≅ k'[t]`, which is reduced. -/
theorem isSeparableExtension_ratFunc (k : Type*) [Field k] :
    IsSeparableExtension k (RatFunc k) := by
  intro k' _ _
  let S := Polynomial k ⊗[k] k'
  have hS : IsReduced S := isReduced_of_injective
    ((polyEquivTensor k k').symm.toAlgHom.comp
      (Algebra.TensorProduct.comm k (Polynomial k) k').toAlgHom)
    ((polyEquivTensor k k').symm.injective.comp (Algebra.TensorProduct.comm k _ _).injective)
  have hloc := IsLocalization.tensorRight (R := Polynomial k) (S := S) (RatFunc k)
    (nonZeroDivisors (Polynomial k))
  have : IsReduced (RatFunc k ⊗[Polynomial k] S) := by
    let := Algebra.TensorProduct.rightAlgebra (R := Polynomial k) (A := RatFunc k) (B := S)
    exact isReduced_localizationPreserves
      (Algebra.algebraMapSubmonoid S (nonZeroDivisors (Polynomial k)))
      (RatFunc k ⊗[Polynomial k] S) hS
  exact isReduced_of_injective
    (Algebra.TensorProduct.cancelBaseChange k (Polynomial k) (Polynomial k) (RatFunc k)
      k').symm.toAlgHom
    (Algebra.TensorProduct.cancelBaseChange k (Polynomial k) (Polynomial k) (RatFunc k)
      k').symm.injective

/-- Degenerate case, as in the source: in characteristic zero the perfect closure
`k^perf = perfectClosure k k̄` is `k`. -/
theorem perfectClosure_algebraicClosure_eq_bot (k : Type*) [Field k] [CharZero k] :
    perfectClosure k (AlgebraicClosure k) = ⊥ :=
  perfectClosure.eq_bot_of_isSeparable k (AlgebraicClosure k)

/-- Over a perfect field the separable closure `k_s = separableClosure k k̄` is all of `k̄`. -/
theorem separableClosure_algebraicClosure_eq_top (k : Type*) [Field k] [PerfectField k] :
    separableClosure k (AlgebraicClosure k) = ⊤ :=
  (separableClosure.eq_top_iff k (AlgebraicClosure k)).mpr inferInstance

/-- If `char k ∤ n` and `Ks` is a separable closure of `k`, then `μ_n ⊆ Ksˣ` has `n` elements. -/
theorem natCard_rootsOfUnity_of_isSepClosure (k Ks : Type*) [Field k] [Field Ks] [Algebra k Ks]
    [IsSepClosure k Ks] (n : ℕ) (hn : (n : k) ≠ 0) : Nat.card (rootsOfUnity n Ks) = n := by
  have : NeZero (n : k) := ⟨hn⟩
  have : NeZero n := .of_neZero_natCast k
  have : NeZero (n : Ks) := by
    rw [← map_natCast (algebraMap k Ks)]
    exact NeZero.of_injective (algebraMap k Ks).injective
  have : IsSepClosed Ks := IsSepClosure.sep_closed k
  exact HasEnoughRootsOfUnity.natCard_rootsOfUnity Ks n

/-- Degenerate case: `μ_1` is trivial. -/
theorem rootsOfUnity_one_eq_bot (k Ks : Type*) [Field k] [Field Ks] [Algebra k Ks]
    [IsSepClosure k Ks] : rootsOfUnity 1 Ks = ⊥ :=
  rootsOfUnity_one Ks

end Field.Sanity
