/-
An infinite unramified extension of the p-adic numbers and its upper ramification groups.
-/
import Canon.Lemmas.ComplementaryLemmas.UpperNumbering.PadicCyclotomic
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.RingTheory.Ideal.Quotient.Index

/-!
# An infinite unramified extension

Let `q` be a prime number other than `p`. The extension `ℚ_p(μ_{q^∞})` of `ℚ_p` is infinite and
Galois, and its groups `G^v`, `v > 0`, are trivial, so they are not open: the extension is not
arithmetically profinite.
-/

open Ideal IsLocalRing

namespace ComplementaryLemmas.UpperNumbering

/-- The groups `G^v`, `v > 0`, lie in the inertia group. -/
theorem smul_sub_mem_of_upperRamificationGroup {B G : Type*} [CommRing B] [Group G]
    [MulSemiringAction G B] {P : Ideal B} {v : ℝ} (hv : 0 < v) {σ : G}
    (hσ : σ ∈ upperRamificationGroup G P v) (x : B) : σ • x - x ∈ P := by
  have h1 : 0 ≤ herbrandInv G P v := by
    refine Real.sInf_nonneg fun u hu => ?_
    by_contra! h
    refine (hv.trans_le hu.2).not_ge ?_
    rw [herbrandFun, intervalIntegral.integral_symm, neg_nonpos]
    exact intervalIntegral.integral_nonneg h.le fun _ _ => by positivity
  have h2 := Ideal.pow_le_pow_right (I := P) (m := 1) (n := (⌈herbrandInv G P v⌉ + 1).toNat) (by
    have := Int.ceil_nonneg h1
    omega)
  rw [pow_one] at h2
  exact h2 (hσ x)

/-- Roots of unity of an order prime to the residue characteristic are told apart by reduction. -/
theorem eq_of_sub_mem {B : Type*} [CommRing B] [IsDomain B] {P : Ideal B} {m : ℕ} (hm : (m : B) ∉ P)
    {x y : B} (hx : x ^ m = 1) (hy : y ^ m = 1) (h : x - y ∈ P) : x = y := by
  by_contra hne
  have h1 := geom_sum₂_mul x y m
  rw [hx, hy, sub_self] at h1
  have h2 := congrArg (Ideal.Quotient.mk P) ((mul_eq_zero_iff_right (sub_ne_zero.2 hne)).1 h1)
  simp only [map_sum, map_mul, map_pow, Ideal.Quotient.mk_eq_mk_iff_sub_mem x y |>.2 h,
    geom_sum₂_self, map_zero] at h2
  rw [← map_pow, ← map_natCast (Ideal.Quotient.mk P), ← map_mul,
    Ideal.Quotient.eq_zero_iff_mem] at h2
  have h3 := P.mul_mem_right y h2
  rw [mul_assoc, pow_sub_one_mul, hy, mul_one] at h3
  · exact hm h3
  · rintro rfl
    exact hm (Nat.cast_zero (R := B) ▸ P.zero_mem)

/-- The groups `G^v`, `v > 0`, fix the roots of unity of an order prime to the residue
characteristic. -/
theorem apply_eq_of_mem {A K N : Type*} [CommRing A] [IsLocalRing A] [Field K] [Algebra A K]
    [IsFractionRing A K] [Field N] [Algebra K N] [Algebra A N] [IsScalarTower A K N] {m : ℕ}
    (hm : IsUnit (m : A)) {v : ℝ} (hv : 0 < v) {σ : Gal(N/K)}
    (hσ : σ ∈ Ideal.upperRamificationGroup Gal(N/K)
      ((maximalIdeal A).map (algebraMap A (integralClosure A N))).radical v) {b : N}
    (hb : b ^ m = 1) : σ b = b := by
  have := faithfulSMul_integralClosure A K N
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h => by simp [h] at hm
  set z : integralClosure A N := ⟨b, IsIntegral.of_pow hm0 (hb ▸ isIntegral_one)⟩ with hz
  have hz1 : z ^ m = 1 := Subtype.ext hb
  refine congrArg Subtype.val (eq_of_sub_mem (m := m) (fun h => ?_)
    (by rw [← smul_pow', hz1, smul_one]) hz1 (smul_sub_mem_of_upperRamificationGroup hv hσ z))
  have h3 := Ideal.eq_top_of_isUnit_mem _ h (by
    rw [← map_natCast (algebraMap A _)]
    exact hm.map _)
  rw [Ideal.radical_eq_top, Ideal.map_eq_top_iff _ (FaithfulSMul.algebraMap_injective _ _)
    (algebraMap_isIntegral_iff.2 inferInstance)] at h3
  exact (maximalIdeal.isMaximal A).ne_top h3

/-- **An unramified extension.** If the prime number `q` is a unit of the local ring `A`, the groups
`G^v`, `v > 0`, of the extension by all roots of unity of `q`-power order are trivial. -/
theorem upperRamificationGroup_eq_bot {q : ℕ} [hq : Fact q.Prime] {A K E : Type*} [CommRing A]
    [IsLocalRing A] [Field K] [Algebra A K] [IsFractionRing A K] [Field E] [Algebra K E]
    [Algebra A E] [IsScalarTower A K E] (hqA : IsUnit (q : A))
    [IsCyclotomicExtension (Set.range fun n : ℕ => q ^ n) K E] {v : ℝ} (hv : 0 < v) :
    InfiniteGalois.upperRamificationGroup A K E v = ⊥ := by
  have : Algebra.IsIntegral K E :=
    IsCyclotomicExtension.integral (Set.range fun n : ℕ => q ^ n) K E
  have hroot (n : ℕ) : ∃ r : E, IsPrimitiveRoot r (q ^ (n + 1)) :=
    IsCyclotomicExtension.exists_isPrimitiveRoot (S := Set.range fun n : ℕ => q ^ n) K E
      ⟨n + 1, rfl⟩ (pow_pos hq.out.pos _).ne'
  choose ζ hζ using hroot
  refine (Subgroup.eq_bot_iff_forall _).2 fun σ hσ => AlgEquiv.ext fun x => ?_
  obtain ⟨n, hn⟩ := exists_mem_adjoin (K := K) hζ x
  suffices h : σ ∈ MulAction.stabilizer Gal(E/K) (ζ n) from
    IntermediateField.mem_fixedField_iff _ _ |>.1 (IntermediateField.adjoin_simple_le_iff.2
      ((IntermediateField.mem_fixedField_iff (Subgroup.zpowers σ) _).2 fun τ hτ =>
        Subgroup.zpowers_le.2 h hτ) hn) σ (Subgroup.mem_zpowers σ)
  have : NeZero (q ^ (n + 1)) := ⟨(pow_pos hq.out.pos _).ne'⟩
  have := (hζ n).intermediateField_adjoin_isCyclotomicExtension K
  have : FiniteDimensional K (IntermediateField.adjoin K {ζ n}) :=
    IsCyclotomicExtension.finiteDimensional {q ^ (n + 1)} K _
  have : IsGalois K (IntermediateField.adjoin K {ζ n}) :=
    IsCyclotomicExtension.isGalois {q ^ (n + 1)} K _
  rw [InfiniteGalois.upperRamificationGroup] at hσ
  simp only [Subgroup.mem_iInf] at hσ
  have h1 := apply_eq_of_mem (m := q ^ (n + 1)) (by rw [Nat.cast_pow]; exact hqA.pow _) hv
    (hσ (IntermediateField.adjoin K {ζ n}) inferInstance inferInstance)
    (b := IntermediateField.AdjoinSimple.gen K (ζ n)) (Subtype.ext (hζ n).pow_eq_one)
  exact (AlgEquiv.restrictNormal_commutes σ (IntermediateField.adjoin K {ζ n}) _).symm.trans
    (congrArg Subtype.val h1)

/-- A finite algebra over a local ring with finite residue field has finitely many roots of unity of
an order prime to the residue characteristic. -/
theorem not_forall_isPrimitiveRoot {q : ℕ} [hq : Fact q.Prime] {A B : Type*} [CommRing A]
    [IsLocalRing A] [Finite (ResidueField A)] [CommRing B] [IsDomain B] [Algebra A B]
    [FaithfulSMul A B] [Module.Finite A B] (hqA : IsUnit (q : A)) (z : ℕ → B) :
    ¬∀ n, IsPrimitiveRoot (z n) (q ^ (n + 1)) := by
  intro hz
  have h1 : Finite (A ⧸ maximalIdeal A) := ‹Finite (ResidueField A)›
  have h2 : Finite (B ⧸ maximalIdeal A • (⊤ : Submodule A B)) :=
    Submodule.finite_quotient_smul _ Module.Finite.fg_top
  refine not_injective_infinite_finite (fun n => Submodule.Quotient.mk
    (p := maximalIdeal A • (⊤ : Submodule A B)) (z n)) fun m n h => ?_
  rw [Submodule.Quotient.eq, Ideal.smul_top_eq_map] at h
  have hpow {i j : ℕ} (h : i ≤ j) : z i ^ q ^ (j + 1) = 1 :=
    ((hz i).pow_eq_one_iff_dvd _).2 (pow_dvd_pow q (Nat.succ_le_succ h))
  have h3 := eq_of_sub_mem (m := q ^ (max m n + 1)) (fun h => ?_) (hpow (le_max_left m n))
    (hpow (le_max_right m n)) h
  · have h4 := (hz m).unique (h3 ▸ hz n)
    exact Nat.succ_injective (Nat.pow_right_injective hq.out.two_le h4)
  · have h4 := Ideal.eq_top_of_isUnit_mem _ h (by
      rw [Nat.cast_pow, ← map_natCast (algebraMap A _)]
      exact (hqA.map _).pow _)
    rw [Ideal.map_eq_top_iff _ (FaithfulSMul.algebraMap_injective _ _)
      (algebraMap_isIntegral_iff.2 inferInstance)] at h4
    exact (maximalIdeal.isMaximal A).ne_top h4

/-- Over a discrete valuation ring with finite residue field in which the prime number `q` is a
unit, the extension by all roots of unity of `q`-power order is infinite. -/
theorem not_finiteDimensional_of_isUnit {q : ℕ} [hq : Fact q.Prime] {A K E : Type*} [CommRing A]
    [IsDomain A] [IsDiscreteValuationRing A] [Finite (ResidueField A)] [Field K] [Algebra A K]
    [IsFractionRing A K] [Field E] [Algebra K E] [Algebra A E] [IsScalarTower A K E]
    (hqA : IsUnit (q : A)) [IsCyclotomicExtension (Set.range fun n : ℕ => q ^ n) K E] :
    ¬FiniteDimensional K E := by
  intro hfin
  have : IsGalois K E := IsCyclotomicExtension.isGalois (Set.range fun n : ℕ => q ^ n) K E
  have := faithfulSMul_integralClosure A K E
  have : Module.Finite A (integralClosure A E) := IsIntegralClosure.finite A K E _
  have hroot (n : ℕ) : ∃ r : integralClosure A E, IsPrimitiveRoot r (q ^ (n + 1)) := by
    obtain ⟨r, hr⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot
      (S := Set.range fun n : ℕ => q ^ n) K E ⟨n + 1, rfl⟩ (pow_pos hq.out.pos _).ne'
    exact ⟨⟨r, IsIntegral.of_pow (pow_pos hq.out.pos (n + 1)) (hr.pow_eq_one ▸ isIntegral_one)⟩,
      IsPrimitiveRoot.of_map_of_injective (f := (integralClosure A E).val) hr
        Subtype.val_injective⟩
  choose z hz using hroot
  exact not_forall_isPrimitiveRoot hqA z hz

section Padic

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] (hpq : p ≠ q)

include hpq

theorem isUnit_natCast : IsUnit (q : ℤ_[p]) :=
  PadicInt.isUnit_iff.2
    (PadicInt.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes hp.out hq.out).2 hpq))

/-- `ℚ_p(μ_{q^∞})` is an infinite extension of `ℚ_p`. -/
theorem not_finiteDimensional_padicCyclotomic_of_ne :
    ¬FiniteDimensional ℚ_[p] (padicCyclotomic p q) :=
  have : Finite (ResidueField ℤ_[p]) := .of_equiv _ (PadicInt.residueField (p := p)).symm.toEquiv
  not_finiteDimensional_of_isUnit (isUnit_natCast hpq)

/-- **The upper ramification groups of `ℚ_p(μ_{q^∞})`, `q ≠ p`, are not open.** -/
theorem not_isOpen_upperRamificationGroup_padicCyclotomic {v : ℝ} (hv : 0 < v) : ¬IsOpen
    (InfiniteGalois.upperRamificationGroup ℤ_[p] ℚ_[p] (padicCyclotomic p q) v :
      Set Gal(padicCyclotomic p q/ℚ_[p])) := by
  rw [upperRamificationGroup_eq_bot (isUnit_natCast hpq) hv, ← IntermediateField.fixingSubgroup_top]
  intro h
  have := (InfiniteGalois.isOpen_iff_finite _).1 h
  exact not_finiteDimensional_padicCyclotomic_of_ne hpq
    IntermediateField.topEquiv.toLinearEquiv.finiteDimensional

end Padic

end ComplementaryLemmas.UpperNumbering
