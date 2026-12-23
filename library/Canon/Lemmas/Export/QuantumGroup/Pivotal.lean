/-
Group-like elements of a quantum group of finite type whose conjugation is the square of the
antipode.
-/
import Canon.Hopf.QuantumTrace
import Canon.Lemmas.QuantumGroup.IntegralHopfValues
import Canon.Lemmas.QuantumInvariant.WeightForm
import Canon.Lemmas.RootSystem.WordPositivity
import Canon.QuantumGroup.RootLattice

/-!
# `K_μ` as a pivotal element

If the pairing of `μ` with every simple root `α_i` is `2 d_i`, then conjugation by `K_μ` is the
square of the antipode of the quantum group (`Export.Uq.antipode_antipode_eq_conj`), hence of its
integral form and of its base change to any commutative ring
(`Export.RestrictedUq.isPivotalElem_K`).  The sum `2ρ` of the positive roots is such a `μ`
(`Export.pairing_twoRho`).
-/

noncomputable section

open scoped TensorProduct
open QuantumGroup

namespace Export

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ]

namespace Uq

variable {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I} {R : LatticeDatum C Λ}

open QuantumGroup.Uq

/-- If `⟨μ, α_i⟩ = 2 d_i` for every `i`, the square of the antipode of the quantum group is
conjugation by `K_μ`. -/
theorem antipode_antipode_eq_conj {μ : Λ} (hμ : ∀ i, R.pairing i μ = 2 * (C.d i : ℤ))
    (x : QuantumGroup.Uq k q R) :
    HopfAlgebra.antipode k (HopfAlgebra.antipode k x) = K k q R μ * x * K k q R (-μ) := by
  have hE : ∀ i, HopfAlgebra.antipode k (E k q R i) = -(E k q R i * K k q R (-R.root i)) :=
    fun i => congrArg MulOpposite.unop (antipode_E i)
  have hF : ∀ i, HopfAlgebra.antipode k (F k q R i) = -(K k q R (R.root i) * F k q R i) :=
    fun i => congrArg MulOpposite.unop (antipode_F i)
  have hK : ∀ ν, HopfAlgebra.antipode k (K k q R ν) = K k q R (-ν) :=
    fun ν => congrArg MulOpposite.unop (antipode_K ν)
  obtain ⟨y, rfl⟩ := mk_surjective (k := k) (q := q) (R := R) x
  induction y using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul, map_smul,
      HopfAlgebra.antipode_one, HopfAlgebra.antipode_one, mul_smul_comm, mul_one,
      smul_mul_assoc, K_mul_K_neg]
  | grade1 g =>
    rcases g with i | i | ν
    · rw [mk_ι_inl, hE, map_neg, HopfAlgebra.antipode_mul_antidistrib, hK, hE, neg_neg, mul_neg,
        neg_neg, ← mul_assoc, K_mul_E, K_mul_E, pairing_root_self, hμ, smul_mul_assoc,
        smul_mul_assoc, mul_assoc, K_mul_K_neg, mul_assoc, K_mul_K_neg]
    · rw [mk_ι_inr_inl, hF, map_neg, HopfAlgebra.antipode_mul_antidistrib, hK, hF, neg_mul,
        neg_neg, mul_assoc, ← mul_assoc (K k q R _), K_mul_F, K_mul_F, pairing_root_self, hμ,
        smul_mul_assoc, smul_mul_assoc, mul_assoc, K_mul_K_neg, mul_assoc, K_mul_K_neg]
    · rw [mk_ι_inr_inr, hK, hK, neg_neg, K_comm μ ν, mul_assoc, K_mul_K_neg, mul_one]
  | mul a b ha hb =>
    rw [map_mul, HopfAlgebra.antipode_mul_antidistrib, HopfAlgebra.antipode_mul_antidistrib, ha,
      hb]
    simp only [mul_assoc]
    rw [← mul_assoc (K k q R (-μ)), K_neg_mul_K, one_mul]
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb, mul_add, add_mul]

end Uq

namespace RestrictedUq

open QuantumGroup.RestrictedUq

variable [Fintype I] {C : CartanDatum I}

/-- If `⟨μ, α_i⟩ = 2 d_i` for every `i`, then `K_μ` is a pivotal element of the restricted
quantum group of finite type at any unit of any commutative ring. -/
theorem isPivotalElem_K (R : LatticeDatum C Λ) (hC : C.IsFiniteType) (B : Type*) [CommRing B]
    (ζ : Bˣ) {μ : Λ} (hμ : ∀ i, R.pairing i μ = 2 * (C.d i : ℤ)) :
    letI := hopfAlgebraOfIsFiniteType R B ζ hC
    Hopf.IsPivotalElem B (K R B ζ μ) := by
  let _ := hopfAlgebraOfIsFiniteType R B ζ hC
  refine ⟨⟨counit_K_ofIsFiniteType R hC B ζ μ, comul_K_ofIsFiniteType R hC B ζ μ⟩, fun z => ?_⟩
  rw [antipode_K_ofIsFiniteType R hC B ζ μ]
  let _ := specializationAlgebra B ζ
  have hS := QuantumGroup.Uq.antipode_mem_lusztigForm (R := R)
    (val_mem_range_algebraMap_laurentSubalgebra ℤ ℚ)
    (val_inv_mem_range_algebraMap_laurentSubalgebra ℤ ℚ)
  have hmul : ∀ (x : QuantumGroup.Uq.lusztigForm ℤ ℚ R) (b : B) (ν ν' : Λ),
      K R B ζ ν * (id (b ⊗ₜ[laurentSubalgebra ℤ ℚ] x) : RestrictedUq R B ζ) * K R B ζ ν' =
        b ⊗ₜ[laurentSubalgebra ℤ ℚ]
          (⟨_, QuantumGroup.Uq.K_mem_lusztigForm ν⟩ * x *
            ⟨_, QuantumGroup.Uq.K_mem_lusztigForm ν'⟩) := fun x b ν ν' => by
    refine (congrArg (fun t : RestrictedUq R B ζ => t * K R B ζ ν')
      (Algebra.TensorProduct.tmul_mul_tmul (R := laurentSubalgebra ℤ ℚ) (1 : B) b _ x)).trans ?_
    refine (Algebra.TensorProduct.tmul_mul_tmul (R := laurentSubalgebra ℤ ℚ) _ (1 : B) _ _).trans
      ?_
    rw [one_mul, mul_one]
  induction z using TensorProduct.induction_on with
  | zero =>
    change HopfAlgebra.antipode B (HopfAlgebra.antipode B (0 : RestrictedUq R B ζ)) =
      K R B ζ μ * (0 : RestrictedUq R B ζ) * K R B ζ (-μ)
    rw [map_zero, map_zero, mul_zero, zero_mul]
  | tmul b x =>
    refine Eq.trans ?_ (hmul x b μ (-μ)).symm
    refine (congrArg _ (antipode_tmul_ofIsFiniteType R hC B ζ b x ⟨_, hS x⟩ rfl)).trans ?_
    refine (antipode_tmul_ofIsFiniteType R hC B ζ b ⟨_, hS x⟩ ⟨_, hS ⟨_, hS x⟩⟩ rfl).trans ?_
    congr 1
    exact Subtype.ext (Uq.antipode_antipode_eq_conj hμ x.1)
  | add z w hz hw =>
    have key : ∀ z w : RestrictedUq R B ζ,
        HopfAlgebra.antipode B (HopfAlgebra.antipode B z) = K R B ζ μ * z * K R B ζ (-μ) →
        HopfAlgebra.antipode B (HopfAlgebra.antipode B w) = K R B ζ μ * w * K R B ζ (-μ) →
        HopfAlgebra.antipode B (HopfAlgebra.antipode B (z + w)) =
          K R B ζ μ * (z + w) * K R B ζ (-μ) :=
      fun z w hz hw => by rw [map_add, map_add, hz, hw, mul_add, add_mul]
    exact key z w hz hw

end RestrictedUq

/-- In the root lattice the sum `2ρ` of the positive roots of a datum of finite type pairs to
`2 d_i` with the simple root `α_i`. -/
theorem pairing_twoRho [Fintype I] {C : CartanDatum I} (hC : C.IsFiniteType) (i : I) :
    (RootDatum.rootLattice C).pairing i C.twoRho = 2 * (C.d i : ℤ) := by
  have h := hC.toWeight_twoRho_apply i
  rw [CartanDatum.toWeight_apply] at h
  change (Finsupp.liftAddHom fun j => (zmultiplesHom ℤ) ((C.d j : ℤ) * C.cartan j i)) C.twoRho = _
  rw [Finsupp.liftAddHom_apply, Finsupp.sum_fintype _ _ (fun _ => map_zero _)]
  calc ∑ j, (zmultiplesHom ℤ) ((C.d j : ℤ) * C.cartan j i) (C.twoRho j)
      = ∑ j, (C.d i : ℤ) * (C.twoRho j * C.cartan i j) := Finset.sum_congr rfl fun j _ => by
        rw [zmultiplesHom_apply, smul_eq_mul, C.symm j i]; ring
    _ = 2 * (C.d i : ℤ) := by rw [← Finset.mul_sum, h]; ring

end Export
