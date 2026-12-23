import Canon.Computability.Encoding.NumberField
import Mathlib.Analysis.Real.Cardinality
import Mathlib.LinearAlgebra.Countable
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.AdjoinRoot

open Computability Module NumberField

noncomputable section

namespace Computability.Encoding.NumberField.Sanity

/-- `ℚ` is a number field (of degree one over itself) and `ℝ` is not (`[ℝ : ℚ]` is
infinite: a finite-dimensional `ℚ`-vector space is countable).
Catalogue: nt-def-number-field. -/
theorem numberField_oracle : NumberField ℚ ∧ ¬ NumberField ℝ := by
  refine ⟨inferInstance, fun h => ?_⟩
  have := h
  exact not_countable_iff.2 inferInstance (Finsupp.Countable.of_moduleFinite (R := ℚ) (M := ℝ))

/-- The bottom subring `ℤ ⊆ F` of a field of characteristic zero is `ℤ`-linearly
equivalent to `ℤ`. -/
def botSubringEquivInt (F : Type*) [Field F] [CharZero F] : ℤ ≃ₗ[ℤ] (⊥ : Subring F) :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℤ (⊥ : Subring F) 1)
    ⟨fun a b hab => by
      have := congrArg (fun y : (⊥ : Subring F) => (y : F)) hab
      simpa using this,
     fun x => by
      obtain ⟨n, hn⟩ := Subring.mem_bot.1 x.2
      exact ⟨n, Subtype.ext (by simpa using hn)⟩⟩

/-- The `ℤ`-basis `(1)` of `ℤ ⊆ F`. -/
def botBasis (F : Type*) [Field F] [CharZero F] : Basis (Fin 1) ℤ (⊥ : Subring F) :=
  (Basis.singleton (Fin 1) ℤ).map (botSubringEquivInt F)

theorem botBasis_apply (F : Type*) [Field F] [CharZero F] (i : Fin 1) : botBasis F i = 1 := by
  rw [botBasis, Basis.map_apply, Basis.singleton_apply]
  exact one_smul ℤ _

/-- The code of `ℚ`, degree one with `e₁e₁ = e₁`. -/
abbrev ratCode : NumberFieldCode := ⟨1, fun _ _ _ => 1⟩

/-- A one-element `ℚ`-basis `(e₁)` of a number field with `e₁e₁ = e₁` is `(1)`. -/
theorem basis_zero_eq_one {K : Type*} [Field K] [NumberField K] (b : Basis (Fin 1) ℚ K)
    (hb : ∀ i j l, b.structureConstants i j l = 1) : b 0 = 1 := by
  have h1 : b.repr (b 0 * b 0) = b.repr (b 0) := by
    refine Finsupp.ext fun l => ?_
    rw [Basis.repr_self, Subsingleton.elim l 0, Finsupp.single_eq_same]
    exact hb 0 0 0
  exact mul_right_cancel₀ (b.ne_zero 0) ((b.repr.injective h1).trans (one_mul _).symm)

/-- `↥(integralClosure ℤ K).toSubring` and `𝓞 K` are the same group. -/
def ringOfIntegersEquiv (K : Type*) [Field K] [NumberField K] :
    (integralClosure ℤ K).toSubring ≃+ 𝓞 K where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- Characterisation: the code `(n = 1, a₁₁₁ = 1)` presents `ℚ`.
Catalogue: nt-con-encoding-of-a-number-field. -/
theorem numberFieldCode_presents_rat : NumberFieldCode.Presents ratCode ℚ :=
  ⟨Basis.singleton (Fin 1) ℚ, fun i j l => by simp [Basis.structureConstants]⟩

/-- Non-instance: no number field is presented by the code `(n = 1, a₁₁₁ = 0)`, although every
field of degree one has a one-element basis.
Catalogue: nt-con-encoding-of-a-number-field. -/
theorem not_numberFieldCode_presents_zero (K : Type*) [Field K] [NumberField K] :
    ¬ NumberFieldCode.Presents ⟨1, fun _ _ _ => 0⟩ K := by
  rintro ⟨b, h⟩
  have h0 : b.repr (b 0 * b 0) = 0 := by
    refine Finsupp.ext fun l => ?_
    simpa [Basis.structureConstants] using h 0 0 l
  exact b.ne_zero 0 (mul_self_eq_zero.1 (b.repr.map_eq_zero_iff.1 h0))

/-- Characterisation: the length `n` of a code presenting `K` is the degree `[K : ℚ]`.
Catalogue: nt-con-encoding-of-a-number-field. -/
theorem finrank_eq_of_numberFieldCode_presents {K : Type*} [Field K] [NumberField K]
    {c : NumberFieldCode} (h : NumberFieldCode.Presents c K) : finrank ℚ K = c.n := by
  obtain ⟨b, -⟩ := h
  rw [finrank_eq_card_basis b, Fintype.card_fin]

/-- Agreement with Lenstra's definition: a subring `A` of a number field `K` is an order exactly
when its additive group is isomorphic to `ℤⁿ`, `n = [K : ℚ]`.
Catalogue: nt-def-order-in-a-number-field. -/
theorem isOrder_iff_nonempty_addEquiv {K : Type*} [Field K] [NumberField K] (A : Subring K) :
    A.IsOrder ↔ Nonempty (A ≃+ (Fin (finrank ℚ K) → ℤ)) := by
  constructor
  · intro h
    have := h.finite
    exact ⟨(finBasisOfFinrankEq ℤ A h.finrank_eq).equivFun.toAddEquiv⟩
  · rintro ⟨e⟩
    refine ⟨Module.Finite.equiv e.toIntLinearEquiv.symm, ?_⟩
    rw [e.toIntLinearEquiv.finrank_eq]
    simp

/-- Degenerate case `K = ℚ`: `ℤ` is an order of `ℚ`.
Catalogue: nt-def-order-in-a-number-field. -/
theorem isOrder_bot_rat : (⊥ : Subring ℚ).IsOrder :=
  ⟨Module.Finite.equiv (botSubringEquivInt ℚ),
    by rw [← (botSubringEquivInt ℚ).finrank_eq, finrank_self, finrank_self]⟩

/-- Characterisation: the ring code `(n = 1, a₁₁₁ = 1)` presents the order `ℤ` of `ℚ`.
Catalogue: nt-con-encoding-of-an-order-in-a-number-field. -/
theorem orderCode_presents_bot_rat :
    OrderCode.Presents ⟨1, fun _ _ _ => 1⟩ (⊥ : Subring ℚ) := by
  refine ⟨(finrank_self ℚ).symm, botBasis ℚ, fun i j l => ?_⟩
  rw [Basis.structureConstants, botBasis_apply, botBasis_apply, mul_one, ← botBasis_apply ℚ i,
    Basis.repr_self, Subsingleton.elim i l, Finsupp.single_eq_same]

/-- Characterisation: a subring presented by a ring code is an order.
Catalogue: nt-con-encoding-of-an-order-in-a-number-field. -/
theorem isOrder_of_orderCode_presents {K : Type*} [Field K] [NumberField K] {c : OrderCode}
    {A : Subring K} (h : OrderCode.Presents c A) : A.IsOrder := by
  obtain ⟨hn, b, -⟩ := h
  exact ⟨Module.Finite.of_basis b, by rw [finrank_eq_card_basis b, Fintype.card_fin, hn]⟩

/-- Non-instance: in a number field of degree `≠ 1` the ring code of `ℤ`, `(n = 1, a₁₁₁ = 1)`,
presents no subring (in particular not `ℤ`, which is not an order there).
Catalogue: nt-con-encoding-of-an-order-in-a-number-field. -/
theorem not_orderCode_presents_int {K : Type*} [Field K] [NumberField K]
    (hK : finrank ℚ K ≠ 1) (A : Subring K) : ¬ OrderCode.Presents ⟨1, fun _ _ _ => 1⟩ A :=
  fun h => hK h.1.symm

/-- Characterisation: `ℤ ⊆ ℚ` is presented by the code of `ℚ` with no generators, as a ring.
Catalogue: nt-con-encoding-of-an-order-in-a-number-field. -/
theorem orderGeneratorsCode_presents_bot_ring :
    OrderGeneratorsCode.Presents ⟨ratCode, [], true⟩ (⊥ : Subring ℚ) :=
  ⟨isOrder_bot_rat, Basis.singleton (Fin 1) ℚ,
    fun i j l => by simp [Basis.structureConstants], by simp⟩

/-- Characterisation: `ℤ ⊆ ℚ` is presented by the code of `ℚ` with the generator `1`, as an
abelian group.
Catalogue: nt-con-encoding-of-an-order-in-a-number-field. -/
theorem orderGeneratorsCode_presents_bot_group :
    OrderGeneratorsCode.Presents ⟨ratCode, [fun _ => 1], false⟩ (⊥ : Subring ℚ) := by
  refine ⟨isOrder_bot_rat, Basis.singleton (Fin 1) ℚ,
    fun i j l => by simp [Basis.structureConstants], ?_⟩
  rw [if_neg Bool.false_ne_true]
  ext x
  simp [AddSubgroup.mem_closure_singleton, Subring.mem_bot, Basis.equivFun_symm_apply]

/-- Non-instance: the empty list of generators, read as generators of an abelian group,
presents no subring of any number field (the zero group contains no `1`).
Catalogue: nt-con-encoding-of-an-order-in-a-number-field. -/
theorem not_orderGeneratorsCode_presents_nil_group {K : Type*} [Field K] [NumberField K]
    (c : NumberFieldCode) (A : Subring K) : ¬ OrderGeneratorsCode.Presents ⟨c, [], false⟩ A := by
  rintro ⟨-, b, -, h⟩
  rw [if_neg Bool.false_ne_true] at h
  have h1 := (SetLike.ext_iff.1 h 1).2 A.one_mem
  simp at h1

/-- Non-instance: the generator `1/2` of `ℚ`, read as a ring generator, presents no subring of
`ℚ`: the subring `ℤ[1/2]` it generates is not an order.
Catalogue: nt-con-encoding-of-an-order-in-a-number-field. -/
theorem not_orderGeneratorsCode_presents_half (A : Subring ℚ) :
    ¬ OrderGeneratorsCode.Presents ⟨ratCode, [fun _ => 1 / 2], true⟩ A := by
  rintro ⟨hA, b, hb, h⟩
  rw [if_pos rfl] at h
  have hb0 : b 0 = 1 := basis_zero_eq_one b hb
  have hs : (1 / 2 : ℚ) ∈ b.equivFun.symm '' {v | v ∈ [fun _ : Fin 1 => (1 / 2 : ℚ)]} :=
    ⟨fun _ => 1 / 2, by simp, by simp [Basis.equivFun_symm_apply, hb0]⟩
  have hmem : (1 / 2 : ℚ) ∈ A := (SetLike.ext_iff.1 h _).1 (Subring.subset_closure hs)
  have := hA.finite
  have hi : IsIntegral ℤ (A.subtype ⟨1 / 2, hmem⟩) :=
    (IsIntegral.of_finite ℤ (⟨1 / 2, hmem⟩ : A)).map A.subtype.toIntAlgHom
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.1 hi
  have hn' : (n : ℚ) = 1 / 2 := by simpa using hn
  have h2 : ((n * 2 : ℤ) : ℚ) = 1 := by push_cast; rw [hn']; norm_num
  have h2' : n * 2 = 1 := by exact_mod_cast h2
  omega

/-- Agreement: the discriminant of the order `𝒪_K` is Mathlib's discriminant `NumberField.discr K`
of the number field `K` (the discriminant of a `ℤ`-basis of `𝓞 K`, over the trace of `𝓞 K/ℤ`).
Catalogue: nt-def-discriminant-2. -/
theorem discr_ringOfIntegers (K : Type*) [Field K] [NumberField K]
    (h : (integralClosure ℤ K).toSubring.IsOrder) : h.discr = NumberField.discr K := by
  have := h.finite
  let b := (finBasis ℤ (integralClosure ℤ K).toSubring).map
    (ringOfIntegersEquiv K).toIntLinearEquiv
  rw [← NumberField.discr_eq_discr K b]
  change _ = algebraMap ℤ ℚ _
  rw [← Algebra.discr_localizationLocalization ℤ (nonZeroDivisors ℤ) K]
  unfold Subring.IsOrder.discr
  congr 1
  ext i
  simp only [b, Basis.localizationLocalization_apply, Basis.map_apply]
  rfl

/-- The discriminant of the order `ℤ` of `ℚ` is `1` (not `-1`, not `0`).
Catalogue: nt-def-discriminant-2. -/
theorem discr_bot_rat (h : (⊥ : Subring ℚ).IsOrder) : h.discr = 1 := by
  have e : (⊥ : Subring ℚ) = (integralClosure ℤ ℚ).toSubring := by
    ext x
    simp [Subring.mem_bot, Algebra.mem_bot]
  have key : ∀ (A : Subring ℚ) (hA : A.IsOrder), A = (integralClosure ℤ ℚ).toSubring →
      hA.discr = 1 := by
    rintro A hA rfl
    rw [discr_ringOfIntegers ℚ hA, Rat.numberField_discr, Int.cast_one]
  exact key ⊥ h e

/-- Agreement with the source's definition: a field `K` is a number field exactly when it is a
field extension of `ℚ` (characteristic zero, which gives its unique `ℚ`-algebra structure) of
finite degree.
Catalogue: nt-def-number-field. -/
theorem numberField_iff_finiteDimensional (K : Type*) [Field K] :
    NumberField K ↔ ∃ _ : CharZero K, FiniteDimensional ℚ K :=
  ⟨fun h => ⟨h.to_charZero, h.to_finiteDimensional⟩,
    fun ⟨h1, h2⟩ => @NumberField.mk K _ h1 h2⟩

/-- Agreement with the source's definition of a primitive element: `ℚ⟮α⟯ = ⊤`
(`IntermediateField.adjoin ℚ {α} = ⊤`) says exactly that the smallest subfield of `K`
containing `ℚ` and `α`, i.e. `ℚ(α)`, is all of `K`.
Catalogue: nt-def-primitive-element-2. -/
theorem adjoin_simple_eq_top_iff {K : Type*} [Field K] [NumberField K] (α : K) :
    IntermediateField.adjoin ℚ {α} = ⊤ ↔ ∀ L : IntermediateField ℚ K, α ∈ L → L = ⊤ := by
  constructor
  · intro h L hL
    rw [eq_top_iff, ← h]
    exact IntermediateField.adjoin_simple_le_iff.2 hL
  · intro h
    exact h _ (IntermediateField.mem_adjoin_simple_self ℚ α)

/-- Non-instance: no subring of a number field is presented by the ring code
`(n = 1, a₁₁₁ = 0)`, although `ℤ ⊆ ℚ` has a one-element `ℤ`-basis and `1 = [ℚ : ℚ]`. Catches an
order code whose `Presents` ignores the structure constants `a_{ijk}`.
Catalogue: nt-con-encoding-of-an-order-in-a-number-field. -/
theorem not_orderCode_presents_zero {K : Type*} [Field K] [NumberField K] (A : Subring K) :
    ¬ OrderCode.Presents ⟨1, fun _ _ _ => 0⟩ A := by
  rintro ⟨-, b, h⟩
  have h0 : b.repr (b 0 * b 0) = 0 := by
    refine Finsupp.ext fun l => ?_
    simpa [Basis.structureConstants] using h 0 0 l
  exact b.ne_zero 0 (mul_self_eq_zero.1 (b.repr.map_eq_zero_iff.1 h0))

namespace GaussPrep

open Polynomial

/-- The polynomial `X² + 1` over `ℚ`. -/
def gaussPoly : ℚ[X] := X ^ 2 + 1

/-- `X² + 1` is monic. -/
theorem gaussPoly_monic : gaussPoly.Monic := by
  unfold gaussPoly; monicity!

/-- `X² + 1` has degree `2`. -/
theorem gaussPoly_natDegree : gaussPoly.natDegree = 2 := by
  unfold gaussPoly; compute_degree!

/-- `X² + 1` is irreducible over `ℚ`: it has no rational root. -/
theorem gaussPoly_irreducible : Irreducible gaussPoly := by
  refine irreducible_of_degree_le_three_of_not_isRoot (by simp [gaussPoly_natDegree]) ?_
  intro x hx
  rw [IsRoot.def] at hx
  simp only [gaussPoly, eval_add, eval_pow, eval_X, eval_one] at hx
  nlinarith [sq_nonneg x]

/-- Irreducibility of `X² + 1`, so that `AdjoinRoot gaussPoly` is a field. -/
instance fact_gaussPoly_irreducible : Fact (Irreducible gaussPoly) := ⟨gaussPoly_irreducible⟩

/-- `ℚ(i) = ℚ[X]/(X² + 1)`. -/
abbrev QI : Type := AdjoinRoot gaussPoly

/-- The power basis `(1, i)` of `ℚ(i)` over `ℚ`. -/
def qiPowerBasis : PowerBasis ℚ QI := AdjoinRoot.powerBasis' gaussPoly_monic

/-- `ℚ(i)` is a number field. -/
instance numberField_qi : NumberField QI where
  to_charZero := charZero_of_injective_algebraMap (algebraMap ℚ QI).injective
  to_finiteDimensional := qiPowerBasis.finite

/-- `[ℚ(i) : ℚ] = 2`. -/
theorem finrank_qi : Module.finrank ℚ QI = 2 := by
  rw [qiPowerBasis.finrank]
  exact gaussPoly_natDegree

/-- The basis `(1, i)` of `ℚ(i)` over `ℚ`. -/
def qiBasis : Module.Basis (Fin 2) ℚ QI :=
  qiPowerBasis.basis.reindex (finCongr gaussPoly_natDegree)

/-- The `j`-th basis vector of `qiBasis` is `i ^ j`. -/
theorem qiBasis_apply (j : Fin 2) : qiBasis j = AdjoinRoot.root gaussPoly ^ (j : ℕ) := by
  simp [qiBasis, qiPowerBasis]
  rfl

/-- `i · i = -1` in `ℚ(i)`. -/
theorem root_mul_self : AdjoinRoot.root gaussPoly * AdjoinRoot.root gaussPoly = -1 := by
  generalize hr : AdjoinRoot.root gaussPoly = r
  have h : aeval r (X ^ 2 + 1 : ℚ[X]) = 0 := by
    rw [← hr]
    exact (AdjoinRoot.aeval_eq gaussPoly).trans AdjoinRoot.mk_self
  simp only [map_add, map_pow, aeval_X, map_one] at h
  linear_combination h

/-- `i` is integral over `ℤ`: a root of the monic `X² + 1`. -/
theorem isIntegral_root : IsIntegral ℤ (AdjoinRoot.root gaussPoly) := by
  refine ⟨X ^ 2 + 1, by monicity!, ?_⟩
  rw [← aeval_def]
  simp only [map_add, map_pow, aeval_X, map_one]
  rw [sq, root_mul_self, neg_add_cancel]

/-- The Gaussian order `ℤ[i]`, the subring of `ℚ(i)` generated by `i`. -/
def gaussOrder : Subring QI := Subring.closure {AdjoinRoot.root gaussPoly}

/-- `ℤ[i]` as a subring and as the `ℤ`-subalgebra `ℤ[i]` are the same group. -/
def gaussOrderEquiv :
    (Algebra.adjoin ℤ {AdjoinRoot.root gaussPoly} : Subalgebra ℤ QI) ≃+ gaussOrder where
  toFun x := ⟨x, (SetLike.ext_iff.1 (Algebra.adjoin_int _) _).1 x.2⟩
  invFun x := ⟨x, (SetLike.ext_iff.1 (Algebra.adjoin_int _) _).2 x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- `ℤ[i]` is an order of `ℚ(i)`: the power basis `(1, i)` of `ℤ[i]` has `2 = [ℚ(i) : ℚ]`
elements. -/
theorem gaussOrder_isOrder : gaussOrder.IsOrder := by
  let pb := Algebra.adjoin.powerBasis' isIntegral_root
  have := pb.finite
  refine ⟨Module.Finite.equiv gaussOrderEquiv.toIntLinearEquiv, ?_⟩
  rw [← gaussOrderEquiv.toIntLinearEquiv.finrank_eq, pb.finrank,
    Algebra.adjoin.powerBasis'_dim, finrank_qi]
  have hq := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ isIntegral_root
  have h2 : minpoly ℚ (AdjoinRoot.root gaussPoly) = gaussPoly :=
    (minpoly.eq_of_irreducible_of_monic gaussPoly_irreducible
      ((AdjoinRoot.aeval_eq gaussPoly).trans AdjoinRoot.mk_self) gaussPoly_monic).symm
  have hd := congrArg natDegree hq
  rw [h2, gaussPoly_natDegree, natDegree_map_eq_of_injective (RingHom.injective_int _)] at hd
  exact hd.symm

end GaussPrep

open GaussPrep

/-- The code of `ℚ(i)` on the basis `(1, i)`: `n = 2`, `1 · 1 = 1`, `1 · i = i · 1 = i`,
`i · i = -1`.
Catalogue: nt-con-encoding-of-a-number-field. -/
@[reducible] def qiCode_prep : NumberFieldCode :=
  ⟨2, ![![![1, 0], ![0, 1]], ![![0, 1], ![-1, 0]]]⟩

/-- `qiBasis` has the structure constants of `qiCode_prep`. -/
theorem qiBasis_structureConstants_prep (j k l : Fin 2) :
    qiBasis.structureConstants j k l = qiCode_prep.table j k l := by
  have key : ∀ j k, qiBasis j * qiBasis k = ∑ l, qiCode_prep.table j k l • qiBasis l := by
    intro j k
    fin_cases j <;> fin_cases k <;> simp [qiBasis_apply, Fin.sum_univ_two, root_mul_self]
  rw [Module.Basis.structureConstants, key, Module.Basis.repr_sum_self]

/-- Characterisation: `qiCode_prep` presents `ℚ(i)`, a number field of degree `2`.
Catalogue: nt-con-encoding-of-a-number-field. -/
theorem qiCode_prep_presents : NumberFieldCode.Presents qiCode_prep QI :=
  ⟨qiBasis, qiBasis_structureConstants_prep⟩

/-- The generators code of the Gaussian order `ℤ[i]` (Lenstra §2.10, second encoding): the code
of `ℚ(i)` on the basis `(1, i)` and the ring generator `i = (0, 1)`; it presents the order
`ℤ[i]` of the quadratic field `ℚ(i)` (`zi_prep_presents`).
Catalogue: nt-con-encoding-of-an-order-in-a-number-field. -/
def zi_prep : OrderGeneratorsCode :=
  ⟨qiCode_prep, [![0, 1]], true⟩

/-- Characterisation: `zi_prep` presents the order `ℤ[i]` of `ℚ(i)`.
Catalogue: nt-con-encoding-of-an-order-in-a-number-field. -/
theorem zi_prep_presents : zi_prep.Presents gaussOrder := by
  refine ⟨gaussOrder_isOrder, qiBasis, qiBasis_structureConstants_prep, ?_⟩
  show Subring.closure (qiBasis.equivFun.symm '' {v | v ∈ zi_prep.gens}) = gaussOrder
  have himg : qiBasis.equivFun.symm '' {v | v ∈ zi_prep.gens} =
      {AdjoinRoot.root gaussPoly} := by
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      obtain rfl : v = ![0, 1] := List.mem_singleton.1 hv
      simp [Module.Basis.equivFun_symm_apply, Fin.sum_univ_two, qiBasis_apply]
    · rintro rfl
      exact ⟨![0, 1], List.mem_singleton_self _,
        by simp [Module.Basis.equivFun_symm_apply, Fin.sum_univ_two, qiBasis_apply]⟩
  rw [himg]
  rfl

/-- Instance of a primitive element: `i` generates `ℚ(i)`, `ℚ⟮i⟯ = ⊤`.
Catalogue: nt-def-primitive-element-2. -/
theorem adjoin_gaussRoot_eq_top :
    IntermediateField.adjoin ℚ {AdjoinRoot.root gaussPoly} = (⊤ : IntermediateField ℚ QI) :=
  IntermediateField.adjoin_root_eq_top _

end Computability.Encoding.NumberField.Sanity

end
