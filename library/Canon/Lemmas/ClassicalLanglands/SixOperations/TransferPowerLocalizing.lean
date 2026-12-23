import Canon.Lemmas.ClassicalLanglands.SixOperations.TransferCoordinates
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Differential operators along a map composed with powers of a function

Let `g` be a function on the source of a differential operator `P : A → B`. Up to operators of
lower order, composition with `g` is multiplication by `g`. So a property that multiplication by a
high power of `g` gives to every operator is also given by composition with a high power. For
`A → B → B'` with `B'` the localisation at `g`, an operator to `B'` composed with a high power of
`g` comes from one to `B`, and one to `B` vanishing in `B'` is killed by a high power.

## Main results

* `DerivedGeometry.exists_comp_pow_mem`
* `DerivedGeometry.CoordinateSystem.exists_comp_pow_eq_comp`
* `DerivedGeometry.CoordinateSystem.exists_comp_pow_eq_zero`
-/

noncomputable section

namespace DerivedGeometry

variable {k A M N : Type*} [CommRing k] [CommRing A] [Algebra k A] [AddCommGroup M] [Module k M]
  [Module A M] [IsScalarTower k A M] [AddCommGroup N] [Module k N] [Module A N]
  [IsScalarTower k A N]

/-- Composition with a power is multiplication by it up to composites of the commutator. -/
theorem comp_lsmul_pow_mem {g : A} (S : AddSubgroup (M →ₗ[k] N)) (P : M →ₗ[k] N) (m : ℕ)
    (hP : g ^ m • P ∈ S)
    (hC : ∀ i < m, g ^ (m - 1 - i) • (scalarCommutator P g ∘ₗ Algebra.lsmul k k M (g ^ i)) ∈ S) :
    P ∘ₗ Algebra.lsmul k k M (g ^ m) ∈ S := by
  suffices h : P ∘ₗ Algebra.lsmul k k M (g ^ m) = g ^ m • P + ∑ i ∈ Finset.range m,
      g ^ (m - 1 - i) • (scalarCommutator P g ∘ₗ Algebra.lsmul k k M (g ^ i)) by
    rw [h]
    exact S.add_mem hP (S.sum_mem fun i hi => hC i (Finset.mem_range.1 hi))
  clear hP hC
  induction m with
  | zero => ext; simp
  | succ m ih =>
    ext x
    have h := LinearMap.congr_fun ih x
    simp only [LinearMap.comp_apply, Algebra.lsmul_coe, LinearMap.add_apply, LinearMap.sum_apply,
      LinearMap.smul_apply] at h ⊢
    rw [Finset.sum_range_succ, show m + 1 - 1 - m = 0 by omega, pow_zero, one_smul,
      scalarCommutator_apply, smul_smul, ← pow_succ']
    have hterm : ∀ i ∈ Finset.range m, g ^ (m + 1 - 1 - i) • scalarCommutator P g (g ^ i • x) =
        g • (g ^ (m - 1 - i) • scalarCommutator P g (g ^ i • x)) := fun i hi => by
      rw [smul_smul, ← pow_succ']
      congr 2
      have := Finset.mem_range.1 hi
      omega
    rw [Finset.sum_congr rfl hterm, ← Finset.smul_sum, eq_sub_of_add_eq' h.symm, smul_sub,
      smul_smul, ← pow_succ']
    abel

/-- **From multiplication to composition with powers.** If `K` is stable under composition with
`g` and under commutators with `g`, `S` under multiplication by and composition with `g`, and a
power of `g` multiplies each finite-order element of `K` into `S`, then composition with a power
of `g` also brings it into `S`. -/
theorem exists_comp_pow_mem (g : A) (K S : AddSubgroup (M →ₗ[k] N))
    (hKc : ∀ P ∈ K, scalarCommutator P g ∈ K)
    (hKg : ∀ P ∈ K, P ∘ₗ Algebra.lsmul k k M g ∈ K)
    (hSs : ∀ P ∈ S, g • P ∈ S) (hSg : ∀ P ∈ S, P ∘ₗ Algebra.lsmul k k M g ∈ S)
    (hdiv : ∀ P ∈ K, ∀ n, IsDifferentialOperatorLE A n P → ∃ m : ℕ, g ^ m • P ∈ S)
    {n : ℕ} {P : M →ₗ[k] N} (hPK : P ∈ K) (hP : IsDifferentialOperatorLE A n P) :
    ∃ m : ℕ, P ∘ₗ Algebra.lsmul k k M (g ^ m) ∈ S := by
  classical
  induction n generalizing P with
  | zero =>
    obtain ⟨m, hm⟩ := hdiv P hPK 0 hP
    refine ⟨m, ?_⟩
    rwa [show P ∘ₗ Algebra.lsmul k k M (g ^ m) = g ^ m • P from
      LinearMap.ext fun x => hP (g ^ m) x]
  | succ n ih =>
    have hSpow : ∀ (e : ℕ) (Q : M →ₗ[k] N), Q ∈ S → g ^ e • Q ∈ S := fun e => by
      induction e with
      | zero => intro Q hQ; rwa [pow_zero, one_smul]
      | succ e ihe =>
        intro Q hQ
        rw [pow_succ', mul_smul]
        exact hSs _ (ihe Q hQ)
    have hcomp : ∀ (e : ℕ) (Q : M →ₗ[k] N), Q ∘ₗ Algebra.lsmul k k M (g ^ (e + 1)) =
        (Q ∘ₗ Algebra.lsmul k k M (g ^ e)) ∘ₗ Algebra.lsmul k k M g := fun e Q => by
      rw [LinearMap.comp_assoc, ← Module.End.mul_eq_comp, ← map_mul, ← pow_succ]
    let C := scalarCommutator P g
    have hC : IsDifferentialOperatorLE A n C := hP g
    have hCK : ∀ i, C ∘ₗ Algebra.lsmul k k M (g ^ i) ∈ K := fun i => by
      induction i with
      | zero =>
        rw [show C ∘ₗ Algebra.lsmul k k M (g ^ 0) = C from LinearMap.ext fun x => by simp]
        exact hKc P hPK
      | succ i hi => rw [hcomp]; exact hKg _ hi
    obtain ⟨n₁, hn₁⟩ := ih (hKc P hPK) hC
    have hn₁' : ∀ i, n₁ ≤ i → C ∘ₗ Algebra.lsmul k k M (g ^ i) ∈ S := fun i hi => by
      induction i, hi using Nat.le_induction with
      | base => exact hn₁
      | succ i _ hi => rw [hcomp]; exact hSg _ hi
    have hord : ∀ i, IsDifferentialOperatorLE A (n + 0) (C ∘ₗ Algebra.lsmul k k M (g ^ i)) :=
      fun i => hC.comp fun a x => smul_comm (g ^ i) a x
    choose e he using fun i => hdiv _ (hCK i) _ (hord i)
    obtain ⟨m₀, hm₀⟩ := hdiv P hPK (n + 1) hP
    let E := (Finset.range n₁).sup e
    refine ⟨max m₀ (n₁ + E + 1), comp_lsmul_pow_mem S P _ ?_ fun i _ => ?_⟩
    · rw [← Nat.sub_add_cancel (le_max_left m₀ (n₁ + E + 1)), pow_add, mul_smul]
      exact hSpow _ _ hm₀
    · rcases lt_or_ge i n₁ with hi | hi
      · have hE : e i ≤ max m₀ (n₁ + E + 1) - 1 - i := by
          have : e i ≤ E := Finset.le_sup (Finset.mem_range.2 hi)
          have := le_max_right m₀ (n₁ + E + 1)
          omega
        rw [← Nat.sub_add_cancel hE, pow_add, mul_smul]
        exact hSpow _ _ (he i)
      · exact hSpow _ _ (hn₁' i hi)

section Coordinates

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A] {ι : Type*} [Finite ι]
  (c : CoordinateSystem k A ι) {B B' : Type*} [CommRing B] [Algebra k B]
  [Algebra A B] [IsScalarTower k A B] [CommRing B'] [Algebra k B'] [Algebra A B'] [Algebra B B']
  [IsScalarTower k A B'] [IsScalarTower A B B']
  (g : A) [IsLocalization.Away (algebraMap A B g) B'] [CharZero k]

omit [Finite ι] [CharZero k] [IsLocalization.Away (algebraMap A B g) B'] in
/-- Composition with the map to the localisation, on symbols. -/
theorem CoordinateSystem.comp_transferOperator_localization (q : MvPolynomial ι B) (a : A) :
    c.transferOperator B' (MvPolynomial.map (algebraMap B B') q) a =
      algebraMap B B' (c.transferOperator B q a) := by
  induction q using MvPolynomial.induction_on' with
  | monomial m b =>
    rw [MvPolynomial.map_monomial, transferOperator_monomial, transferOperator_monomial]
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      IsScalarTower.coe_toAlgHom', smul_eq_mul, map_mul]
    rw [← IsScalarTower.algebraMap_apply A B B']
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]

include c in
/-- **An operator to `B` vanishing in the localisation is killed by a power of `g`.** -/
theorem CoordinateSystem.exists_comp_pow_eq_zero {n : ℕ} {P : A →ₗ[k] B}
    (hP : IsDifferentialOperatorLE A n P) (h : ∀ a, algebraMap B B' (P a) = 0) :
    ∃ m : ℕ, ∀ a, P (g ^ m * a) = 0 := by
  classical
  let K : AddSubgroup (A →ₗ[k] B) :=
    { carrier := {Q | ∀ a, algebraMap B B' (Q a) = 0}
      add_mem' := fun {Q Q'} hQ hQ' a => by rw [LinearMap.add_apply, map_add, hQ, hQ', add_zero]
      zero_mem' := fun a => map_zero _
      neg_mem' := fun {Q} hQ a => by rw [LinearMap.neg_apply, map_neg, hQ, neg_zero] }
  obtain ⟨m, hm⟩ := exists_comp_pow_mem g K ⊥ (fun Q hQ a => by
      rw [scalarCommutator_apply, map_sub, hQ, Algebra.smul_def g (Q a), map_mul, hQ, mul_zero,
        sub_zero])
    (fun Q hQ a => hQ _)
    (fun Q hQ => by rw [AddSubgroup.mem_bot.1 hQ, smul_zero]; exact zero_mem _)
    (fun Q hQ => by rw [AddSubgroup.mem_bot.1 hQ, LinearMap.zero_comp]; exact zero_mem _)
    (fun Q hQ j hj => by
      obtain ⟨q, hq⟩ := c.exists_transferOperator_eq B hj
      have hq0 : MvPolynomial.map (algebraMap B B') q = 0 := c.transferOperator_injective B' <| by
        refine LinearMap.ext fun a => ?_
        rw [comp_transferOperator_localization, hq, hQ, map_zero, LinearMap.zero_apply]
      have hm : ∀ d : ι →₀ ℕ, ∃ e, algebraMap A B g ^ e * q.coeff d = 0 := fun d => by
        have h0 : algebraMap B B' (q.coeff d) = 0 := by
          rw [← MvPolynomial.coeff_map, hq0, MvPolynomial.coeff_zero]
        obtain ⟨⟨_, e, rfl⟩, he⟩ :=
          (IsLocalization.map_eq_zero_iff (Submonoid.powers (algebraMap A B g)) B' _).1 h0
        exact ⟨e, he⟩
      choose e he using hm
      refine ⟨q.support.sup e, AddSubgroup.mem_bot.2 ?_⟩
      rw [← hq, ← LinearMap.map_smul_of_tower]
      refine (congrArg (c.transferOperator B) (MvPolynomial.ext _ _ fun d => ?_)).trans
        (map_zero _)
      rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_zero, Algebra.smul_def, map_pow]
      by_cases hd : d ∈ q.support
      · rw [← Nat.sub_add_cancel (Finset.le_sup hd : e d ≤ q.support.sup e), pow_add, mul_assoc,
          he, mul_zero]
      · rw [MvPolynomial.notMem_support_iff.1 hd, mul_zero])
    (P := P) h hP
  exact ⟨m, fun a => LinearMap.congr_fun (AddSubgroup.mem_bot.1 hm) a⟩

include c in
/-- **An operator to the localisation composed with a power of `g` comes from one to `B`.** -/
theorem CoordinateSystem.exists_comp_pow_eq_comp {n : ℕ} {P : A →ₗ[k] B'}
    (hP : IsDifferentialOperatorLE A n P) :
    ∃ (m : ℕ) (q : MvPolynomial ι B),
      ∀ a, algebraMap B B' (c.transferOperator B q a) = P (g ^ m * a) := by
  classical
  let S : AddSubgroup (A →ₗ[k] B') :=
    { carrier := {Q | ∃ (q : MvPolynomial ι B),
        ∀ a, algebraMap B B' (c.transferOperator B q a) = Q a}
      add_mem' := fun {Q Q'} ⟨q, hq⟩ ⟨q', hq'⟩ => ⟨q + q', fun a => by
        simp only [map_add, LinearMap.add_apply, hq, hq']⟩
      zero_mem' := ⟨0, fun a => by simp⟩
      neg_mem' := fun {Q} ⟨q, hq⟩ => ⟨-q, fun a => by
        simp only [map_neg, LinearMap.neg_apply, hq]⟩ }
  obtain ⟨m, q, hq⟩ := exists_comp_pow_mem g ⊤ S (fun _ _ => trivial) (fun _ _ => trivial)
    (fun Q ⟨q, hq⟩ => ⟨g • q, fun a => by
      rw [LinearMap.map_smul_of_tower, LinearMap.smul_apply, LinearMap.smul_apply, Algebra.smul_def,
        map_mul, hq, ← IsScalarTower.algebraMap_apply A B B', Algebra.smul_def]⟩)
    (fun Q ⟨q, hq⟩ => by
      have hord : IsDifferentialOperatorLE A (q.totalDegree + 0)
          (c.transferOperator B q ∘ₗ Algebra.lsmul k k A g) :=
        (c.isDifferentialOperatorLE_transferOperator B le_rfl).comp
          fun a x => smul_comm g a x
      obtain ⟨q', hq'⟩ := c.exists_transferOperator_eq B hord
      exact ⟨q', fun a => (congrArg _ (LinearMap.congr_fun hq' a)).trans (hq _)⟩)
    (fun Q _ j hQ => by
      obtain ⟨q', hq'⟩ := c.exists_transferOperator_eq B' hQ
      obtain ⟨⟨_, m, rfl⟩, hm⟩ := IsLocalization.exist_integer_multiples
        (Submonoid.powers (algebraMap A B g)) q'.support fun d => q'.coeff d
      choose b hb using hm
      refine ⟨m, ∑ d ∈ q'.support.attach, MvPolynomial.monomial d.1 (b d.1 d.2), fun a => ?_⟩
      rw [← comp_transferOperator_localization (B' := B'), ← hq', LinearMap.smul_apply,
        ← LinearMap.smul_apply, ← LinearMap.map_smul_of_tower]
      refine congrArg (fun p => c.transferOperator B' p a) ?_
      rw [map_sum]
      conv_rhs => rw [q'.as_sum, Finset.smul_sum, ← Finset.sum_attach]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [MvPolynomial.map_monomial, MvPolynomial.smul_monomial, hb d.1 d.2]
      refine congrArg (MvPolynomial.monomial d.1) ?_
      simp [Algebra.smul_def, ← IsScalarTower.algebraMap_apply A B B'])
    (P := P) trivial hP
  exact ⟨m, q, hq⟩

end Coordinates

end DerivedGeometry
