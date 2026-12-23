import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Kaehler.Polynomial

/-!
# The constants of the universal derivation in characteristic zero

In an extension `L/k` of fields of characteristic zero an element whose differential vanishes is
algebraic over `k`: it is constant when `k` is algebraically closed in `L`. This is what makes a
homomorphism of abelian varieties with zero differential trivial, hence a line bundle with
vanishing Atiyah class algebraically equivalent to zero.

## Main results

* `KaehlerDifferential.isAlgebraic_of_D_eq_zero`: `dx = 0` makes `x` algebraic.
* `KaehlerDifferential.exists_algebraMap_eq_of_D_eq_zero`: over an algebraically closed field it
  makes `x` constant.
-/

universe u v

namespace KaehlerDifferential

variable {k : Type u} {L : Type v} [Field k] [Field L] [Algebra k L] [CharZero k]

/-- In characteristic zero an element with zero differential is algebraic. -/
theorem isAlgebraic_of_D_eq_zero {x : L} (hx : D k L x = 0) : IsAlgebraic k x := by
  by_contra htr
  have hind : AlgebraicIndepOn k id ({x} : Set L) :=
    algebraicIndependent_unique_type_iff.2 htr
  obtain ⟨s, hxs, hs⟩ := exists_isTranscendenceBasis_superset hind
  let P := MvPolynomial s k
  let φ : P →ₐ[k] L := MvPolynomial.aeval Subtype.val
  let : Algebra P L := φ.toRingHom.toAlgebra
  have : IsScalarTower k P L := IsScalarTower.of_algHom φ
  have : FaithfulSMul P L := (faithfulSMul_iff_algebraMap_injective P L).2 hs.1
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  have : Algebra.IsAlgebraic P L := by
    have := hs.isAlgebraic
    refine ⟨fun y => ?_⟩
    exact (this.isAlgebraic y).of_ringHom_of_comp_eq hs.1.aevalEquiv.toRingEquiv.toRingHom
      (RingHom.id L) hs.1.aevalEquiv.surjective Function.injective_id rfl
  let K := FractionRing P
  let : Algebra K L := FractionRing.liftAlgebra P L
  have : IsScalarTower k K L := IsScalarTower.to₁₃₄ k P K L
  have : Algebra.IsAlgebraic K L := (IsFractionRing.comap_isAlgebraic_iff
    (A := P) (K := K) (C := L)).1 inferInstance
  have : CharZero K := charZero_of_injective_algebraMap
    (algebraMap k K).injective
  have : Algebra.FormallyEtale P K := .of_isLocalization (nonZeroDivisors P)
  have : Algebra.FormallyEtale K L := .of_isSeparable K L
  have : Algebra.FormallyEtale P L := .comp P K L
  have haev : algebraMap P L (MvPolynomial.X ⟨x, hxs rfl⟩) = x :=
    MvPolynomial.aeval_X _ _
  have h : (1 : L) ⊗ₜ[P] D k P (MvPolynomial.X ⟨x, hxs rfl⟩) = 0 := by
    rw [← tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap k P L, haev, hx, map_zero]
  rw [← mvPolynomialBasis_apply, ← Module.Basis.baseChange_apply] at h
  exact ((mvPolynomialBasis k s).baseChange L).ne_zero _ h

/-- Over an algebraically closed field of characteristic zero an element with zero differential
is constant. -/
theorem exists_algebraMap_eq_of_D_eq_zero [IsAlgClosed k] {x : L} (hx : D k L x = 0) :
    ∃ c : k, algebraMap k L c = x :=
  haveI := IntermediateField.isAlgebraic_adjoin_simple (isAlgebraic_of_D_eq_zero hx).isIntegral
  let ⟨c, hc⟩ := (IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic
    (IntermediateField.adjoin k {x})).le (IntermediateField.mem_adjoin_simple_self k x)
  ⟨c, hc⟩

end KaehlerDifferential
