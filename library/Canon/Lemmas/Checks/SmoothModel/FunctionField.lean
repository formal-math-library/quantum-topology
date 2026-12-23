/-
The coordinate ring of a curve has transcendence degree one.
-/
import Canon.Lemmas.AlgebraicSet.CurvePrimes
import Canon.Lemmas.ClassicalLanglands.CurveField.Place
import Canon.Lemmas.RingTheory.AffineDimension.Basic

/-!
# The transcendence degree of a curve

An irreducible curve in an algebraic set is an affine variety by itself. So its coordinate ring has
dimension one and transcendence degree one, for every algebra of regular functions on the ambient
set, and its field of rational functions is a function field of one variable.

## Main results

* `Checks.SmoothModel.trdeg_quotient`: the coordinate ring has transcendence degree one.
* `Checks.SmoothModel.isCurveField_of_isFractionRing`: the field of fractions.
-/

open Topology AlgebraicSet CurveField

universe u

namespace Checks.SmoothModel

/-- The field of fractions of a finitely generated domain of transcendence degree one is a function
field of one variable. -/
theorem isCurveField_of_isFractionRing {k : Type*} {R K : Type u} [Field k] [CommRing R]
    [IsDomain R] [Field K] [Algebra k R] [Algebra.FiniteType k R] [Algebra k K] [Algebra R K]
    [IsScalarTower k R K] [IsFractionRing R K] (h : Algebra.trdeg k R = 1) : IsCurveField k K := by
  have : Algebra.EssFiniteType R K := .of_isLocalization _ (nonZeroDivisors R)
  have := Algebra.EssFiniteType.comp k R K
  have : Algebra.IsAlgebraic R K := IsLocalization.isAlgebraic _ (nonZeroDivisors R)
  have : FaithfulSMul k R :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap k R).injective
  have : FaithfulSMul R K :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (IsFractionRing.injective R K)
  have hK := trdeg_add_eq k R (A := K)
  rw [trdeg_eq_zero (R := R), add_zero, h] at hK
  exact ⟨hK.symm⟩

variable {k : Type*} [Field k] [IsAlgClosed k] {V : Type*} {A : Subalgebra k (V → k)} (C : Curve A)

/-- The coordinate ring of a curve has Krull dimension at most one. -/
theorem ringKrullDim_quotient_le_one : ringKrullDim (A ⧸ vanishingIdeal A C.carrier) ≤ 1 := by
  let _ := zariskiTopology A
  have hsub (p : PrimeSpectrum.zeroLocus (vanishingIdeal A C.carrier : Set A)) :
      zeroLocus A (p.1.asIdeal : Set A) ⊆ C.carrier :=
    (zeroLocus_anti A p.2).trans (zeroLocus_vanishingIdeal_of_isClosed A C.isClosed).subset
  rw [ringKrullDim, Order.krullDim_eq_of_orderIso
    (vanishingIdeal A C.carrier).primeSpectrumQuotientOrderIsoZeroLocus, ← Order.krullDim_orderDual]
  refine (Order.krullDim_le_of_strictMono (β := TopologicalSpace.IrreducibleCloseds C.carrier)
    (fun p => ⟨Subtype.val ⁻¹' zeroLocus A (p.ofDual.1.asIdeal : Set A), ?_,
      (isClosed_zeroLocus A _).preimage continuous_subtype_val⟩) fun p q hpq => ?_).trans
        C.dim_eq_one.le
  · obtain ⟨⟨x, hx⟩, hZ⟩ := C.isIrreducible_zeroLocus_of_le A p.ofDual.1.asIdeal p.ofDual.2
    refine ⟨⟨⟨x, hsub _ hx⟩, hx⟩, ?_⟩
    rintro _ _ ⟨U, hU, rfl⟩ ⟨W, hW, rfl⟩ ⟨a, ha, haU⟩ ⟨b, hb, hbW⟩
    obtain ⟨z, hz, hzU⟩ := hZ U W hU hW ⟨a, ha, haU⟩ ⟨b, hb, hbW⟩
    exact ⟨⟨z, hsub _ hz⟩, hz, hzU⟩
  · refine lt_of_le_not_ge (fun x hx => zeroLocus_anti A (OrderDual.ofDual_lt_ofDual.2 hpq).le hx)
      fun h => (OrderDual.ofDual_lt_ofDual.2 hpq).not_ge ?_
    change p.ofDual.1.asIdeal ≤ q.ofDual.1.asIdeal
    rw [← C.vanishingIdeal_zeroLocus_of_le A p.ofDual.1.isPrime.isRadical p.ofDual.2,
      ← C.vanishingIdeal_zeroLocus_of_le A q.ofDual.1.isPrime.isRadical q.ofDual.2]
    exact vanishingIdeal_anti A fun x hx => @h ⟨x, hsub _ hx⟩ hx

/-- The ideal of a curve is not maximal. -/
theorem not_isMaximal_vanishingIdeal : ¬ (vanishingIdeal A C.carrier).IsMaximal := fun hmax => by
  let _ := zariskiTopology A
  obtain ⟨Z, W, hZW⟩ := Order.one_le_krullDim_iff.1 C.dim_eq_one.ge
  obtain ⟨x, hx⟩ := Z.isIrreducible.1
  have hZ := C.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _ Z.isClosed
  have heq := hmax.eq_of_le (J := vanishingIdeal A (Subtype.val '' (Z : Set C.carrier)))
    (fun h => by simpa using (Ideal.eq_top_iff_one _).1 h x.1 ⟨x, hx, rfl⟩)
    (vanishingIdeal_anti A (by rintro _ ⟨y, -, rfl⟩; exact y.2))
  refine hZW.not_ge fun y _ => ?_
  have hy : y.1 ∈ Subtype.val '' (Z : Set C.carrier) := by
    rw [← zeroLocus_vanishingIdeal_of_isClosed A hZ, ← heq,
      zeroLocus_vanishingIdeal_of_isClosed A C.isClosed]
    exact y.2
  obtain ⟨z, hz, hzy⟩ := hy
  exact Subtype.ext hzy ▸ hz

/-- The coordinate ring of a curve has transcendence degree one. -/
theorem trdeg_quotient : Algebra.trdeg k (A ⧸ vanishingIdeal A C.carrier) = 1 := by
  have := C.finiteType
  obtain ⟨n, h1, h2⟩ := Algebra.FiniteType.exists_natCast_eq_trdeg_and_ringKrullDim k
    (A := A ⧸ vanishingIdeal A C.carrier)
  have hle : n ≤ 1 := by exact_mod_cast h2 ▸ ringKrullDim_quotient_le_one C
  have hne : n ≠ 0 := fun h => by
    have : Ring.KrullDimLE 0 (A ⧸ vanishingIdeal A C.carrier) :=
      Ring.krullDimLE_iff.2 (by rw [h2, h])
    exact not_isMaximal_vanishingIdeal C (Ideal.Quotient.maximal_of_isField _
      (Ring.KrullDimLE.isField_of_isDomain (R := A ⧸ vanishingIdeal A C.carrier)))
  rw [h1, hle.antisymm (Nat.one_le_iff_ne_zero.2 hne), Nat.cast_one]

end Checks.SmoothModel
