import Canon.Algebra.Central.DivisionRing.Trace
import Canon.RingTheory.RankOverCenter
import Mathlib.Algebra.Central.Basic
import Mathlib.Algebra.Central.Matrix
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.RingTheory.Localization.BaseChange

namespace Ring.RankOverCenterSanity

open TensorProduct Cardinal Polynomial

/-- The dimension over the centre is the rank of the ring as a module over its centre: passing to
the fraction field of the centre does not change the rank. -/
theorem rankOverCenter_eq_rank (A : Type*) [Ring A] [IsDomain (Subring.center A)] :
    Ring.rankOverCenter A = Module.rank (Subring.center A) A := by
  unfold Ring.rankOverCenter
  rw [IsFractionRing.rank_right_eq (Subring.center A) (FractionRing (Subring.center A))]
  exact IsLocalizedModule.rank_eq (nonZeroDivisors (Subring.center A)) le_rfl
    (TensorProduct.mk (Subring.center A) (FractionRing (Subring.center A)) A 1)

/-- Where the centre is a domain, the dimension over the centre is the rank over the centre that
is defined for every ring through the total ring of fractions of the centre. -/
theorem rankOverCenter_eq_rankOverCenterB (A : Type*) [Ring A] [IsDomain (Subring.center A)] :
    Ring.rankOverCenter A = Ring.rankOverCenterB A :=
  rfl

/-- A commutative domain has dimension `1` over its centre, whatever its size. -/
theorem rankOverCenter_of_commRing (A : Type*) [CommRing A] [IsDomain A] :
    Ring.rankOverCenter A = 1 := by
  rw [rankOverCenter_eq_rank]
  let f : Subring.center A →ₗ[Subring.center A] A :=
    { toFun := fun z => (z : A)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have e : Subring.center A ≃ₗ[Subring.center A] A :=
    LinearEquiv.ofBijective f
      ⟨fun _ _ h => Subtype.ext h,
        fun a => ⟨⟨a, Subring.mem_center_iff.2 fun g => mul_comm g a⟩, rfl⟩⟩
  rw [← e.rank_eq, Module.rank_self]

/-- Degenerate case: the polynomial ring `ℂ[X]` has dimension `1` over its centre, although it is
infinite-dimensional over `ℂ`. -/
theorem rankOverCenter_polynomial :
    Ring.rankOverCenter ℂ[X] = 1 ∧ Module.rank ℂ ℂ[X] = ℵ₀ :=
  ⟨rankOverCenter_of_commRing _, by
    rw [← (Polynomial.basisMonomials ℂ).mk_eq_rank'', Cardinal.mk_nat]⟩

/-- The centre of a faithful central algebra over a commutative ring is a copy of that ring. -/
noncomputable def centerEquiv (R A : Type*) [CommRing R] [Ring A] [Algebra R A]
    [Algebra.IsCentral R A] [FaithfulSMul R A] : R ≃+* Subring.center A :=
  RingEquiv.ofBijective
    ((algebraMap R A).codRestrict (Subring.center A) fun r =>
      Subring.mem_center_iff.2 fun g => (Algebra.commutes r g).symm)
    ⟨fun r s h => FaithfulSMul.algebraMap_injective R A (congrArg Subtype.val h), fun z => by
      obtain ⟨r, hr⟩ := (Algebra.IsCentral.mem_center_iff R).1
        (show (z : A) ∈ Subalgebra.center R A from z.2)
      exact ⟨r, Subtype.ext hr.symm⟩⟩

/-- A faithful central algebra over a commutative ring that is free with a finite basis has
dimension over its centre equal to the size of the basis. -/
theorem rankOverCenter_of_isCentral {R A ι : Type*} [CommRing R] [Ring A] [Algebra R A]
    [Algebra.IsCentral R A] [FaithfulSMul R A] [IsDomain (Subring.center A)] [Fintype ι]
    (b : Module.Basis ι R A) : Ring.rankOverCenter A = Fintype.card ι := by
  rw [rankOverCenter_eq_rank]
  have h : ∀ (c : R) (x : A), centerEquiv R A c • x = c • x := fun c x => by
    rw [Algebra.smul_def, Algebra.smul_def]
    rfl
  exact rank_eq_card_basis (b.mapCoeffs (centerEquiv R A) h)

/-- The centre of a matrix algebra of positive size over a commutative domain is a domain: it is
the ring of scalar matrices. -/
instance isDomain_center_matrix (n : ℕ) [NeZero n] (R : Type*) [CommRing R] [IsDomain R] :
    IsDomain (Subring.center (Matrix (Fin n) (Fin n) R)) :=
  (centerEquiv R (Matrix (Fin n) (Fin n) R)).symm.toMulEquiv.isDomain _

/-- Value: the algebra of `n × n` matrices over a commutative domain has dimension `n ^ 2` over
its centre. -/
theorem rankOverCenter_matrix (n : ℕ) [NeZero n] (R : Type*) [CommRing R] [IsDomain R] :
    Ring.rankOverCenter (Matrix (Fin n) (Fin n) R) = (n ^ 2 : ℕ) := by
  rw [rankOverCenter_of_isCentral (Matrix.stdBasis R (Fin n) (Fin n))]
  simp [sq]

/-- Value: `2 × 2` complex matrices have dimension `4` over their centre `ℂ`. -/
theorem rankOverCenter_matrix_two_complex :
    Ring.rankOverCenter (Matrix (Fin 2) (Fin 2) ℂ) = 4 := by
  rw [rankOverCenter_matrix 2 ℂ]
  norm_num

/-- Value: `2 × 2` matrices over `ℂ[X]` have dimension `4` over their centre `ℂ[X]`, which is not
a field, so that the passage to its fraction field is used. -/
theorem rankOverCenter_matrix_two_polynomial :
    Ring.rankOverCenter (Matrix (Fin 2) (Fin 2) ℂ[X]) = 4 := by
  rw [rankOverCenter_matrix 2 ℂ[X]]
  norm_num

end Ring.RankOverCenterSanity
