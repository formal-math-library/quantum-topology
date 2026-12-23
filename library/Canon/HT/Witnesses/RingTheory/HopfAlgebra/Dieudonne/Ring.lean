import Canon.RingTheory.HopfAlgebra.Dieudonne.Ring
import Canon.RingTheory.HopfAlgebra.Dieudonne.Ring.Sanity
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

noncomputable section

universe u

open CategoryTheory DieudonneRing

namespace HT.Witnesses.RingTheory.HopfAlgebra.Dieudonne.Ring

/-- The unit pairing of `D_{𝔽₂}`: multiplication `W(𝔽₂) × W(𝔽₂) → W(𝔽₂)` on the unit object
`W(𝔽₂) = ℤ₂` (`F = 2φ`, `V = φ⁻¹`), a pairing in the sense of Definition 1.3.24.
See more: hopkins-lurie-ambidexterity, Definition 1.3.24, p. 23; Remark 1.3.29, p. 26. -/
def unitPairing_zmod_two :
    Pairing 2 (ZMod 2) (UnitModule 2 (ZMod 2)) (UnitModule 2 (ZMod 2)) (UnitModule 2 (ZMod 2)) :=
  unitPairing 2 (ZMod 2) (UnitModule 2 (ZMod 2))

/-- The dual `κ_F* = Mod_A(κ_F, K/A)` of the `D_{𝔽₂}`-module `κ_F = 𝔽₂` (`F` the Frobenius,
`V = 0`), over `k = 𝔽₂`, `A = W(𝔽₂) = ℤ₂`, `K/A = ℚ₂/ℤ₂`.
See more: hazewinkel-formal-groups, (E.4.1)(c), unnumbered, p. 424. -/
def dual_KF_zmod_two : Dual 2 (ZMod 2) (KF 2 (ZMod 2)) :=
  dualOf 2 (ZMod 2) (KF 2 (ZMod 2))

section Tower

open Polynomial TensorProduct

variable (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p]

instance (n : ℕ) : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩

/-- The group `ℤ/pⁿ`, written multiplicatively. -/
abbrev Cyc (n : ℕ) : Type := Multiplicative (ZMod (p ^ n))

/-- `A(μ_{pⁿ}) = k[ℤ/pⁿ]`, the group algebra (group-like comultiplication). -/
abbrev muAlg (n : ℕ) : Type u := MonoidAlgebra k (Cyc p n)

/-- The group scheme `μ_{pⁿ}` over `k`, `A(μ_{pⁿ}) = k[ℤ/pⁿ]`. -/
def muScheme (n : ℕ) : FiniteCommGroupScheme k where
  carrier := muAlg p k n

/-- The reduction `ℤ/p^{n+1} → ℤ/pⁿ`. -/
def reduce (n : ℕ) : Cyc p (n + 1) →* Cyc p n :=
  (ZMod.castHom (pow_dvd_pow p n.le_succ) (ZMod (p ^ n))).toAddMonoidHom.toMultiplicative

/-- The closed immersion `μ_{pⁿ} → μ_{p^{n+1}}`, `k[ℤ/p^{n+1}] → k[ℤ/pⁿ]`. -/
def muIncl (n : ℕ) : muScheme p k n ⟶ muScheme p k (n + 1) :=
  FiniteCommGroupScheme.ofBialgHom (MonoidAlgebra.mapDomainBialgHom k (reduce p n))

/-- The tower `ν ↦ μ_{p^ν}`. -/
def muTower : ℕ ⥤ FiniteCommGroupScheme k := Functor.ofSequence (muIncl p k)

/-- The generator `T ∈ k[ℤ/pⁿ]`. -/
def T (n : ℕ) : muAlg p k n := MonoidAlgebra.of k (Cyc p n) (Multiplicative.ofAdd 1)

omit [Fact p.Prime] [CharP k p] in
theorem T_pow (n : ℕ) : T p k n ^ p ^ n = 1 := by
  rw [T, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_self]
  rfl

theorem T_sub_one_pow (n : ℕ) : (T p k n - 1) ^ p ^ n = 0 := by
  have h := congrArg (Polynomial.aeval (T p k n)) 
    (sub_pow_char_pow (x := (X : k[X])) (y := 1) (p := p) (n := n))
  simp only [map_pow, map_sub, aeval_X, map_one, one_pow] at h
  rw [h, T_pow, sub_self]

/-- `k[X₀]/(X₀^{pⁿ})`, written as `MvPolynomial (Fin 1) k` modulo the `pⁿ`-th powers of the
variables. -/
abbrev TruncAlg (n : ℕ) : Type u :=
  MvPolynomial (Fin 1) k ⧸
    Ideal.span (Set.range fun i : Fin 1 => (MvPolynomial.X i : MvPolynomial (Fin 1) k) ^ p ^ n)

variable {k} in
theorem one_add_X_pow (n : ℕ) (i : Fin 1) :
    (1 + Ideal.Quotient.mk _ (MvPolynomial.X i) : TruncAlg p k n) ^ p ^ n = 1 := by
  rw [← map_one (Ideal.Quotient.mk _), ← map_add, ← map_pow, add_pow_char_pow, one_pow, map_add,
    map_one, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_range_self i)),
    add_zero]

/-- `g ↦ (1 + X₀)^g`, `ℤ/pⁿ → (k[X₀]/(X₀^{pⁿ}))ˣ`. -/
def onePlusX (n : ℕ) : Cyc p n →* TruncAlg p k n where
  toFun g := (1 + Ideal.Quotient.mk _ (MvPolynomial.X 0)) ^ (Multiplicative.toAdd g).val
  map_one' := by simp
  map_mul' a b := by
    rw [toAdd_mul, ZMod.val_add, ← pow_add, ← pow_eq_pow_mod _ (one_add_X_pow p n 0)]

/-- `k[ℤ/pⁿ] → k[X₀]/(X₀^{pⁿ})`, `T ↦ 1 + X₀`. -/
def toTrunc (n : ℕ) : muAlg p k n →ₐ[k] TruncAlg p k n :=
  MonoidAlgebra.lift k _ (Cyc p n) (onePlusX p k n)

/-- `k[X₀]/(X₀^{pⁿ}) → k[ℤ/pⁿ]`, `X₀ ↦ T - 1`. -/
def ofTrunc (n : ℕ) : TruncAlg p k n →ₐ[k] muAlg p k n :=
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval fun _ => T p k n - 1) fun a ha => by
    have hle : Ideal.span (Set.range fun i : Fin 1 =>
        (MvPolynomial.X i : MvPolynomial (Fin 1) k) ^ p ^ n) ≤
        RingHom.ker (MvPolynomial.aeval (R := k) fun _ : Fin 1 => T p k n - 1) := by
      refine Ideal.span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, map_pow, MvPolynomial.aeval_X, T_sub_one_pow]
    exact hle ha

theorem ofTrunc_mk_X (n : ℕ) (i : Fin 1) :
    ofTrunc p k n (Ideal.Quotient.mk _ (MvPolynomial.X i)) = T p k n - 1 :=
  (Ideal.Quotient.lift_mk _ _ _).trans (MvPolynomial.aeval_X _ _)

theorem toTrunc_single (n : ℕ) (g : Cyc p n) :
    toTrunc p k n (MonoidAlgebra.single g 1) =
      (1 + Ideal.Quotient.mk _ (MvPolynomial.X 0)) ^ (Multiplicative.toAdd g).val := by
  rw [toTrunc, MonoidAlgebra.lift_single, one_smul]
  rfl

theorem toTrunc_T (n : ℕ) :
    toTrunc p k n (T p k n) = 1 + Ideal.Quotient.mk _ (MvPolynomial.X 0) := by
  rw [T, MonoidAlgebra.of_apply, toTrunc_single, toAdd_ofAdd, ZMod.val_one_eq_one_mod,
    ← pow_eq_pow_mod _ (one_add_X_pow p n 0), pow_one]

omit [CharP k p] in
theorem T_pow_val (n : ℕ) (g : Cyc p n) :
    T p k n ^ (Multiplicative.toAdd g).val = MonoidAlgebra.single g 1 := by
  rw [T, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  rfl

/-- `k[ℤ/pⁿ] ≅ k[X₀]/(X₀^{pⁿ})`, `T ↦ 1 + X₀`. -/
def truncEquiv (n : ℕ) : muAlg p k n ≃ₐ[k] TruncAlg p k n :=
  AlgEquiv.ofAlgHom (toTrunc p k n) (ofTrunc p k n)
    (by
      refine Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun i => ?_)
      obtain rfl : i = 0 := Subsingleton.elim _ _
      simp only [AlgHom.comp_apply, AlgHom.coe_id, id_eq, Ideal.Quotient.mkₐ_eq_mk, ofTrunc_mk_X,
        map_sub, map_one, toTrunc_T, add_sub_cancel_left])
    (by
      refine MonoidAlgebra.algHom_ext (fun g => ?_) (Subsingleton.elim _ _)
      simp only [AlgHom.comp_apply, AlgHom.coe_id, id_eq, toTrunc_single, map_pow, map_add,
        map_one, ofTrunc_mk_X, add_sub_cancel, T_pow_val])

theorem truncEquiv_symm_X (n : ℕ) (i : Fin 1) :
    (truncEquiv p k n).symm (Ideal.Quotient.mk _ (MvPolynomial.X i)) = T p k n - 1 :=
  ofTrunc_mk_X p k n i

omit [Fact p.Prime] [CharP k p] in
theorem comul_T_sub_one (n : ℕ) :
    Coalgebra.comul (R := k) (T p k n - 1) =
      (T p k n - 1) ⊗ₜ[k] (1 : muAlg p k n) + (1 : muAlg p k n) ⊗ₜ[k] (T p k n - 1) +
        (T p k n - 1) ⊗ₜ[k] (1 : muAlg p k n) * (1 : muAlg p k n) ⊗ₜ[k] (T p k n - 1) := by
  rw [map_sub, Bialgebra.comul_one, T, MonoidAlgebra.of_apply, MonoidAlgebra.comul_single,
    CommSemiring.comul_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  simp only [TensorProduct.map_tmul, MonoidAlgebra.lsingle_apply, sub_tmul, tmul_sub,
    Algebra.TensorProduct.one_def]
  rw [MonoidAlgebra.one_def]
  abel

/-- The multiplicative formal group law `𝔾ₘ(X, Y) = X + Y + XY` as a `1`-dimensional
`MvFormalGroup` (variables `X (0, 0) = X`, `X (1, 0) = Y`).
See more: hazewinkel-formal-groups, §9.1, Definitions; (E.4.1)(d), unnumbered, p. 424. -/
def gmOne : MvFormalGroup k 1 where
  toFun i := MvPowerSeries.X (0, i) + MvPowerSeries.X (1, i) +
    MvPowerSeries.X (0, i) * MvPowerSeries.X (1, i)
  truncTotal_two i := by
    rw [map_add _ (MvPowerSeries.X (0, i) + MvPowerSeries.X (1, i)), add_eq_left]
    ext x
    rw [MvPowerSeries.coeff_truncTotal_eq_ite, MvPolynomial.coeff_zero, MvPowerSeries.X,
      MvPowerSeries.X, MvPowerSeries.monomial_mul_monomial, one_mul, MvPowerSeries.coeff_monomial]
    split_ifs with h1 h2 <;> try rfl
    subst h2
    rw [map_add, Finsupp.degree_single, Finsupp.degree_single] at h1
    exact absurd h1 (lt_irrefl 2)
  assoc := by
    have h {τ : Type} (a b : Fin 1 → MvPowerSeries τ k) :
        MvFormalGroup.subst₂ (fun i ↦ MvPowerSeries.X (0, i) + MvPowerSeries.X (1, i) +
          MvPowerSeries.X (0, i) * MvPowerSeries.X (1, i)) a b = a + b + a * b := by
      funext i
      have e : (MvPowerSeries.X (0, i) + MvPowerSeries.X (1, i) +
          MvPowerSeries.X (0, i) * MvPowerSeries.X (1, i) : MvPowerSeries (Fin 2 × Fin 1) k) =
          ((MvPolynomial.X (0, i) + MvPolynomial.X (1, i) +
            MvPolynomial.X (0, i) * MvPolynomial.X (1, i) : MvPolynomial (Fin 2 × Fin 1) k) :
            MvPowerSeries (Fin 2 × Fin 1) k) := by
        rw [MvPolynomial.coe_add, MvPolynomial.coe_add, MvPolynomial.coe_mul, MvPolynomial.coe_X,
          MvPolynomial.coe_X]
      simp only [MvFormalGroup.subst₂]
      rw [e, MvPowerSeries.subst_coe]
      simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, map_add, map_mul,
        MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Pi.add_apply, Pi.mul_apply]
    simp only [h]
    ring

/-- The bound `(p^ν - 1, p^ν - 1)` of the truncation. -/
abbrev bound (ν : ℕ) : Fin 2 × Fin 1 →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => p ^ ν - 1

theorem gmOne_toFun (i : Fin 1) : (gmOne k).toFun i =
    ((MvPolynomial.X (0, i) + MvPolynomial.X (1, i) +
      MvPolynomial.X (0, i) * MvPolynomial.X (1, i) : MvPolynomial (Fin 2 × Fin 1) k) :
      MvPowerSeries (Fin 2 × Fin 1) k) := by
  rw [MvPolynomial.coe_add, MvPolynomial.coe_add, MvPolynomial.coe_mul, MvPolynomial.coe_X,
    MvPolynomial.coe_X]
  rfl

omit [Fact p.Prime] [CharP k p] in
theorem trunc_Gm_zero (i : Fin 1) :
    MvPowerSeries.trunc' k (bound p 0) ((gmOne k).toFun i) = 0 := by
  ext m
  rw [MvPowerSeries.coeff_trunc', MvPolynomial.coeff_zero]
  split_ifs with h
  · have hm : m = 0 := by
      ext j
      have := h j
      simp only [bound, pow_zero, tsub_self, Finsupp.coe_equivFunOnFinite_symm] at this
      simpa using this
    rw [hm, gmOne_toFun, MvPolynomial.coeff_coe]
    simp [MvPolynomial.X, MvPolynomial.coeff_monomial, MvPolynomial.monomial_mul]
  · rfl

omit [CharP k p] in
theorem trunc_Gm {ν : ℕ} (hν : 1 ≤ ν) (i : Fin 1) :
    MvPowerSeries.trunc' k (bound p ν) ((gmOne k).toFun i) =
      MvPolynomial.X (0, i) + MvPolynomial.X (1, i) +
        MvPolynomial.X (0, i) * MvPolynomial.X (1, i) := by
  obtain rfl : i = 0 := Subsingleton.elim _ _
  have h2 : 2 ≤ p ^ ν :=
    le_trans (Fact.out : p.Prime).two_le (Nat.le_self_pow (by omega) p)
  have hle (s : Fin 2 × Fin 1 →₀ ℕ) (hs : ∀ j, s j ≤ 1) : s ≤ bound p ν := fun j => by
    simp only [bound, Finsupp.coe_equivFunOnFinite_symm]
    have := hs j
    omega
  ext m
  rw [MvPowerSeries.coeff_trunc', gmOne_toFun, MvPolynomial.coeff_coe]
  split_ifs with h
  · rfl
  · simp only [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, MvPolynomial.coeff_add,
      MvPolynomial.coeff_monomial]
    rw [if_neg, if_neg, if_neg, add_zero, add_zero]
    all_goals
      rintro rfl
      refine h (hle _ fun j => ?_)
      obtain ⟨a, b⟩ := j
      obtain rfl : b = 0 := Subsingleton.elim _ _
      fin_cases a <;> simp

/-- The tower `N_ν = μ_{p^ν}` of the `1`-dimensional multiplicative formal group law
`𝔾ₘ(X, Y) = X + Y + XY`: `A(N_ν) = k[ℤ/p^ν] ≅ k[X₀]/(X₀^{p^ν})` with `X₀ = T - 1`,
`μ(X₀) = X₀ ⊗ 1 + 1 ⊗ X₀ + X₀ ⊗ X₀`.
See more: hazewinkel-formal-groups, (E.4.1)(d), unnumbered, p. 424. -/
def muTruncationTower : MvFormalGroup.TruncationTower p k (gmOne k) where
  obj := muTower p k
  equiv := truncEquiv p k
  comul_X ν i := by
    intro x
    change Coalgebra.comul (R := k) ((truncEquiv p k ν).symm
      (Ideal.Quotient.mk _ (MvPolynomial.X i))) = MvPolynomial.aeval (fun q : Fin 2 × Fin 1 =>
        if q.1 = 0 then (truncEquiv p k ν).symm (Ideal.Quotient.mk _ (MvPolynomial.X q.2)) ⊗ₜ[k]
          (1 : muAlg p k ν)
        else (1 : muAlg p k ν) ⊗ₜ[k] (truncEquiv p k ν).symm
          (Ideal.Quotient.mk _ (MvPolynomial.X q.2)))
        (MvPowerSeries.trunc' k (bound p ν) ((gmOne k).toFun i))
    simp only [truncEquiv_symm_X]
    rcases Nat.eq_zero_or_pos ν with rfl | hν
    · have hT : T p k 0 - 1 = 0 := by
        have : T p k 0 ^ 1 = 1 := T_pow p k 0
        rw [pow_one] at this
        rw [this, sub_self]
      rw [hT, trunc_Gm_zero, map_zero, map_zero]
    · rw [trunc_Gm p k hν, comul_T_sub_one]
      simp
  map_X ν i := by
    change FiniteCommGroupScheme.bialgHom ((muTower p k).map (homOfLE (Nat.le_add_right ν 1)))
      ((truncEquiv p k (ν + 1)).symm (Ideal.Quotient.mk _ (MvPolynomial.X i))) =
        (truncEquiv p k ν).symm (Ideal.Quotient.mk _ (MvPolynomial.X i))
    unfold muTower
    rw [Functor.ofSequence_map_homOfLE_succ, truncEquiv_symm_X, truncEquiv_symm_X]
    change MonoidAlgebra.mapDomainBialgHom k (reduce p ν) (T p k (ν + 1) - 1) = T p k ν - 1
    rw [map_sub, map_one, T, MonoidAlgebra.of_apply, MonoidAlgebra.mapDomainBialgHom_single]
    simp only [reduce, T, MonoidAlgebra.of_apply]
    exact congrArg (fun a => MonoidAlgebra.single (Multiplicative.ofAdd a) (1 : k) - 1)
      (map_one (ZMod.castHom (pow_dvd_pow p ν.le_succ) (ZMod (p ^ ν))))

/-- The truncation tower of the `1`-dimensional multiplicative formal group law over `𝔽₂`:
`N_ν = μ_{2^ν}`, `A(N_ν) = 𝔽₂[ℤ/2^ν] ≅ 𝔽₂[X₀]/(X₀^{2^ν})`, `μ(X₀) = X₀ ⊗ 1 + 1 ⊗ X₀ + X₀ ⊗ X₀`.
See more: hazewinkel-formal-groups, (E.4.1)(d), unnumbered, p. 424. -/
def muTruncationTower_zmod_two : MvFormalGroup.TruncationTower 2 (ZMod 2) (gmOne (ZMod 2)) :=
  muTruncationTower 2 (ZMod 2)

end Tower

end HT.Witnesses.RingTheory.HopfAlgebra.Dieudonne.Ring
