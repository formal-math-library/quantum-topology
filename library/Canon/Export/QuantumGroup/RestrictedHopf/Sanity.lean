/-
Tests of the Hopf algebra structure of the restricted quantum group over any commutative ring.
-/
import Canon.Export.QuantumGroup.RestrictedHopf
import Canon.Lemmas.QuantumGroup.IntegralHopfValues
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.RootSystem.TypeAFinite
import Canon.Lemmas.QuantumGroup.RestrictedParameterOne
import Canon.Lemmas.QuantumGroup.RestrictedWeyl
import Canon.Lemmas.QuantumGroup.RestrictedRelations
import Mathlib.RingTheory.HopfAlgebra.Convolution
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# The restricted Hopf algebra, tested

Over an algebra over the rational numbers the structure is the one of the library; over every
commutative ring it has the values of the source on the generators.  For `sl₂` over the field with
three elements at `ζ = 1` the generator `E` is not primitive in the classical sense: `K` is
group-like and the antipode of `E` is `-E K⁻¹`, and `S E ≠ E`.  At a root of unity the powers of `E`
vanish and the divided powers do not.
-/

namespace Export.RestrictedHopfSanity

open QuantumGroup
open scoped TensorProduct

section Values

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}
  (R : LatticeDatum C Λ) (B : Type*) [CommRing B] (ζ : Bˣ) (hC : C.IsFiniteType)

/-- Over an algebra over the rational numbers this is the library's Hopf algebra structure. -/
theorem eq_hopfAlgebra [Algebra ℚ B] :
    restrictedHopfAlgebra R B ζ hC = RestrictedUq.hopfAlgebra R B ζ :=
  RestrictedUq.hopfAlgebraOfIsFiniteType_eq R hC B ζ

/-- Every `K_μ` is group-like, with counit one. -/
theorem isGroupLikeElem_K (μ : Λ) :
    letI := restrictedHopfAlgebra R B ζ hC
    IsGroupLikeElem B (RestrictedUq.K R B ζ μ) :=
  letI := restrictedHopfAlgebra R B ζ hC
  ⟨RestrictedUq.counit_K_ofIsFiniteType R hC B ζ μ, RestrictedUq.comul_K_ofIsFiniteType R hC B ζ μ⟩

/-- The antipode sends `K_μ` to `K_(-μ)`. -/
theorem antipode_K (μ : Λ) :
    letI := restrictedHopfAlgebra R B ζ hC
    HopfAlgebra.antipode B (RestrictedUq.K R B ζ μ) = RestrictedUq.K R B ζ (-μ) :=
  RestrictedUq.antipode_K_ofIsFiniteType R hC B ζ μ

/-- `Δ E_i = E_i ⊗ K_i + 1 ⊗ E_i`. -/
theorem comul_E (i : I) :
    letI := restrictedHopfAlgebra R B ζ hC
    Coalgebra.comul (R := B) (RestrictedUq.E R B ζ i 1) =
      RestrictedUq.E R B ζ i 1 ⊗ₜ[B] RestrictedUq.K R B ζ (R.root i) +
        1 ⊗ₜ[B] RestrictedUq.E R B ζ i 1 :=
  RestrictedUq.comul_E_one_ofIsFiniteType R hC B ζ i

/-- `Δ F_i = F_i ⊗ 1 + K_i⁻¹ ⊗ F_i`. -/
theorem comul_F (i : I) :
    letI := restrictedHopfAlgebra R B ζ hC
    Coalgebra.comul (R := B) (RestrictedUq.F R B ζ i 1) =
      RestrictedUq.F R B ζ i 1 ⊗ₜ[B] 1 +
        RestrictedUq.K R B ζ (-R.root i) ⊗ₜ[B] RestrictedUq.F R B ζ i 1 :=
  RestrictedUq.comul_F_one_ofIsFiniteType R hC B ζ i

/-- The counit kills the divided powers of positive degree. -/
theorem counit_E_F (i : I) (n : ℕ) :
    letI := restrictedHopfAlgebra R B ζ hC
    Coalgebra.counit (R := B) (RestrictedUq.E R B ζ i (n + 1)) = 0 ∧
      Coalgebra.counit (R := B) (RestrictedUq.F R B ζ i (n + 1)) = 0 :=
  ⟨(RestrictedUq.counit_E_ofIsFiniteType R hC B ζ i (n + 1)).trans (if_neg (Nat.succ_ne_zero n)),
    (RestrictedUq.counit_F_ofIsFiniteType R hC B ζ i (n + 1)).trans (if_neg (Nat.succ_ne_zero n))⟩

/-- `S E_i = -E_i K_i⁻¹` and `S F_i = -K_i F_i`. -/
theorem antipode_E_F (i : I) :
    letI := restrictedHopfAlgebra R B ζ hC
    HopfAlgebra.antipode B (RestrictedUq.E R B ζ i 1) =
        -(RestrictedUq.E R B ζ i 1 * RestrictedUq.K R B ζ (-R.root i)) ∧
      HopfAlgebra.antipode B (RestrictedUq.F R B ζ i 1) =
        -(RestrictedUq.K R B ζ (R.root i) * RestrictedUq.F R B ζ i 1) :=
  ⟨RestrictedUq.antipode_E_one_ofIsFiniteType R hC B ζ i,
    RestrictedUq.antipode_F_one_ofIsFiniteType R hC B ζ i⟩

/-- The coproduct of a divided power, at every value of the parameter. -/
theorem comul_E_divided (i : I) (n : ℕ) :
    letI := restrictedHopfAlgebra R B ζ hC
    Coalgebra.comul (R := B) (RestrictedUq.E R B ζ i n) =
      ∑ s ∈ Finset.range (n + 1), ((((ζ ^ C.d i)⁻¹ : Bˣ) : B) ^ (s * (n - s))) •
        (RestrictedUq.E R B ζ i s ⊗ₜ[B]
          (RestrictedUq.K R B ζ (R.root i) ^ s * RestrictedUq.E R B ζ i (n - s))) :=
  RestrictedUq.comul_E_ofIsFiniteType R hC B ζ i n

/-- The square of the antipode multiplies `E_i` by `ζ ^ (2 d_i)`. -/
theorem antipode_antipode_E (i : I) :
    letI := restrictedHopfAlgebra R B ζ hC
    HopfAlgebra.antipode B (HopfAlgebra.antipode B (RestrictedUq.E R B ζ i 1)) =
      (((ζ ^ (2 * (C.d i : ℤ))) : Bˣ) : B) • RestrictedUq.E R B ζ i 1 := by
  let _ := restrictedHopfAlgebra R B ζ hC
  rw [(antipode_E_F R B ζ hC i).1, map_neg, HopfAlgebra.antipode_mul_antidistrib, antipode_K,
    neg_neg, (antipode_E_F R B ζ hC i).1, mul_neg, neg_neg, ← mul_assoc, RestrictedUq.K_mul_E,
    pow_one, R.pairing_root, C.cartan_diag]
  rw [smul_mul_assoc, mul_assoc, RestrictedUq.K_mul_K, add_neg_cancel, RestrictedUq.K_zero,
    mul_one, mul_comm (C.d i : ℤ) 2]

/-- **The value one.** At `ζ = 1` every `K_μ` is central, `K_i ^ 2 = 1`, and the square of the
antipode fixes the generators. -/
theorem hopfAlgebra_of_eq_one (μ : Λ) (i : I) (x : RestrictedUq R B 1) :
    letI := restrictedHopfAlgebra R B 1 hC
    Commute (RestrictedUq.K R B 1 μ) x ∧ RestrictedUq.K R B 1 (R.root i) ^ 2 = 1 ∧
      HopfAlgebra.antipode B (HopfAlgebra.antipode B (RestrictedUq.E R B 1 i 1)) =
        RestrictedUq.E R B 1 i 1 :=
  ⟨RestrictedUq.commute_K_one R B μ x, (pow_two _).trans (RestrictedUq.K_root_mul_self_one R B i),
    (antipode_antipode_E R B 1 hC i).trans (by rw [one_zpow, Units.val_one, one_smul])⟩

end Values

/-- A real example in positive characteristic: quantum `sl₂` over the field with three elements
at `ζ = 1`.  Its coproduct is not the trivial one `x ↦ x ⊗ 1`, whose counit would be `E ↦ E`:
the counit of `E` is zero although `E` is not. -/
theorem sl2_zmod_three :
    letI := restrictedHopfAlgebra (RootDatum.rootLattice (CartanDatum.typeA 1)) (ZMod 3) 1
      (CartanDatum.isFiniteType_typeA 1)
    Coalgebra.counit (R := ZMod 3)
        (RestrictedUq.E (RootDatum.rootLattice (CartanDatum.typeA 1)) (ZMod 3) 1 0 1) = 0 ∧
      RestrictedUq.E (RootDatum.rootLattice (CartanDatum.typeA 1)) (ZMod 3) 1 0 1 ≠ 0 ∧
      HopfAlgebra.antipode (ZMod 3)
        (RestrictedUq.E (RootDatum.rootLattice (CartanDatum.typeA 1)) (ZMod 3) 1 0 1) =
        -(RestrictedUq.E (RootDatum.rootLattice (CartanDatum.typeA 1)) (ZMod 3) 1 0 1 *
          RestrictedUq.K (RootDatum.rootLattice (CartanDatum.typeA 1)) (ZMod 3) 1
            (-(RootDatum.rootLattice (CartanDatum.typeA 1)).root 0)) :=
  ⟨(counit_E_F _ (ZMod 3) 1 (CartanDatum.isFiniteType_typeA 1) 0 0).1,
    RestrictedUq.E_ne_zero (ZMod 3) 1 1,
    (antipode_E_F _ (ZMod 3) 1 (CartanDatum.isFiniteType_typeA 1) 0).1⟩

/-- The structure is not involutory: for quantum `sl₂` over the rationals at the parameter `2` the
square of the antipode sends `E` to `4 E`, and `E ≠ 0`. -/
theorem sl2_antipode_not_involutive :
    letI := restrictedHopfAlgebra (RootDatum.rootLattice (CartanDatum.typeA 1)) ℚ
      (Units.mk0 2 two_ne_zero) (CartanDatum.isFiniteType_typeA 1)
    ∃ x : RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA 1)) ℚ (Units.mk0 2 two_ne_zero),
      HopfAlgebra.antipode ℚ (HopfAlgebra.antipode ℚ x) ≠ x := by
  refine ⟨RestrictedUq.E _ _ _ 0 1, fun h => ?_⟩
  rw [antipode_antipode_E] at h
  have h3 := congrArg (fun M => M 0 (Fin.last 1))
    (congrArg (RestrictedUq.weylRep ℚ (Units.mk0 2 two_ne_zero) 1) h)
  simp only [map_smul, Matrix.smul_apply] at h3
  rw [show RestrictedUq.weylRep ℚ (Units.mk0 2 two_ne_zero) 1
      (RestrictedUq.E _ ℚ _ 0 1) 0 (Fin.last 1) = 1 by
    rw [RestrictedUq.weylRep_E, Sl2Weyl.EDiv_self_apply]] at h3
  have hd : (CartanDatum.typeA 1).d 0 = 1 := rfl
  rw [hd] at h3
  norm_num at h3

/-- Where `ζ ^ 2` is a primitive root of unity of order `l > 1`, the quantum factorial of `l`
vanishes. -/
theorem qFactorial_eq_zero {B : Type*} [Field B] {ζ : Bˣ} {l : ℕ} (hl : 1 < l)
    (h : IsPrimitiveRoot ((ζ : B) ^ 2) l) : qFactorial ζ l = 0 := by
  refine Finset.prod_eq_zero (Finset.mem_range.2 (Nat.sub_lt (by omega) one_pos)) ?_
  have hs : ∀ k : ℕ, ((ζ ^ ((l : ℤ) - 1 - 2 * (k : ℤ)) : Bˣ) : B) =
      (ζ ^ ((l : ℤ) - 1) : Bˣ) * (((ζ : B) ^ 2)⁻¹) ^ k := fun k => by
    rw [zpow_sub, Units.val_mul, zpow_mul, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
    norm_cast
  have h1 : ((l - 1 : ℕ) : ℤ) + 1 = l := by omega
  rw [h1, qInt, Int.natAbs_natCast, Finset.sum_congr rfl fun k _ => hs k, ← Finset.mul_sum,
    h.inv.geom_sum_eq_zero hl, mul_zero, mul_zero]

/-- **A root of unity.** For quantum `sl₂` let `ζ ^ 2` be a primitive root of unity of order
`l > 1`. Then `E ^ l = 0`, while the divided power `E^(l)` is not zero, and its coproduct is not
`E^(l) ⊗ K ^ l + 1 ⊗ E^(l)`. -/
theorem sl2_root_of_unity {B : Type*} [Field B] {ζ : Bˣ} {l : ℕ} (hl : 1 < l)
    (h : IsPrimitiveRoot ((ζ : B) ^ 2) l) :
    let R := RootDatum.rootLattice (CartanDatum.typeA 1)
    letI := restrictedHopfAlgebra R B ζ (CartanDatum.isFiniteType_typeA 1)
    RestrictedUq.E R B ζ 0 1 ^ l = 0 ∧ RestrictedUq.E R B ζ 0 l ≠ 0 ∧
      Coalgebra.comul (R := B) (RestrictedUq.E R B ζ 0 l) ≠
        RestrictedUq.E R B ζ 0 l ⊗ₜ[B] (RestrictedUq.K R B ζ (R.root 0) ^ l) +
          1 ⊗ₜ[B] RestrictedUq.E R B ζ 0 l := by
  refine ⟨RestrictedUq.E_one_pow_eq_zero _ _ _ _ _ (by
    rw [show (CartanDatum.typeA 1).d 0 = 1 from rfl, pow_one]; exact qFactorial_eq_zero hl h),
    RestrictedUq.E_ne_zero B ζ l, fun e => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, l = n + 1 := ⟨l - 1, by omega⟩
  have hn : 0 < n := by omega
  rw [comul_E_divided] at e
  let f : RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA 1)) B ζ →ₗ[B] B :=
    Matrix.entryLinearMap B B (0 : Fin 2) (1 : Fin 2) ∘ₗ (RestrictedUq.weylRep B ζ 1).toLinearMap
  let g : RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA 1)) B ζ →ₗ[B] B :=
    Matrix.entryLinearMap B B (0 : Fin (n + 1)) (Fin.last n) ∘ₗ
      (RestrictedUq.weylRep B ζ n).toLinearMap
  have hf : ∀ s, f (RestrictedUq.E _ B ζ 0 s) = if s = 1 then 1 else 0 := fun s => by
    change RestrictedUq.weylRep B ζ 1 (RestrictedUq.E _ B ζ 0 s) 0 1 = _
    rw [RestrictedUq.weylRep_E, Sl2Weyl.EDiv_apply]
    by_cases hs : s = 1
    · subst hs
      simp [qBinomial_self]
    · simp [hs]
  have h1 : f 1 = 0 := by
    change RestrictedUq.weylRep B ζ 1 1 0 1 = 0
    rw [map_one]
    rfl
  have hg : g (RestrictedUq.K _ B ζ ((RootDatum.rootLattice (CartanDatum.typeA 1)).root 0) *
      RestrictedUq.E _ B ζ 0 n) = (ζ ^ n : Bˣ) := by
    change RestrictedUq.weylRep B ζ n _ 0 (Fin.last n) = _
    rw [map_mul, RestrictedUq.weylRep_K_root, RestrictedUq.weylRep_E, Sl2Weyl.K,
      Matrix.diagonal_mul, Sl2Weyl.EDiv_self_apply, mul_one]
    simp
  have e1 := congrArg (LinearMap.mul' B B ∘ₗ TensorProduct.map f g) e
  simp only [map_sum, map_smul, map_add, LinearMap.comp_apply, TensorProduct.map_tmul,
    LinearMap.mul'_apply, hf, h1] at e1
  rw [Finset.sum_eq_single 1 (fun s _ hs => by rw [if_neg hs, zero_mul, smul_zero])
    (fun h => absurd (Finset.mem_range.2 (by omega)) h), if_pos rfl, pow_one,
    Nat.add_sub_cancel, hg, if_neg (by omega), zero_mul, zero_mul, add_zero, one_mul, smul_eq_mul,
    one_mul, ← Units.val_pow_eq_pow_val, ← Units.val_mul] at e1
  exact Units.ne_zero _ e1

end Export.RestrictedHopfSanity
