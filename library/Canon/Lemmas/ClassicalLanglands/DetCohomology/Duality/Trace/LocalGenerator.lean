import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Finiteness.Nakayama
import Mathlib.RingTheory.Ideal.GoingUp

/-!
# A generator at a point of a finite cover of the affine line

Let `A` be a Dedekind domain finite and torsion-free over `k[X]`, `k` algebraically closed. At a
maximal ideal `P` there is a `θ` with `r A ⊆ k[X][θ]` for some `r ∉ P` and, `f` being the minimal
polynomial of `θ`, with a value `u ∉ P` of the derivative of `f` in `X`: the plane curve `f = 0`
is smooth at the image of `P`, so every derivation `D` satisfies `f'(θ) Dθ + u Dt = 0` there.

## Main statements

* `ClassicalLanglands.DetCohomology.Trace.exists_localGenerator`.
-/

open Polynomial

namespace ClassicalLanglands.DetCohomology.Trace

variable {k A : Type*} [CommRing A]

section Derivation

variable [CommRing k]

/-- The polynomial with the derivatives of the coefficients. -/
noncomputable def coeffDerivative (h : k[X][X]) : k[X][X] :=
  h.sum fun n c => monomial n (derivative c)

/-- The coefficients of the coefficientwise derivative. -/
theorem coeff_coeffDerivative (h : k[X][X]) (n : ℕ) :
    (coeffDerivative h).coeff n = derivative (h.coeff n) := by
  rw [coeffDerivative, Polynomial.sum, finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split
  · rfl
  · next hn => rw [notMem_support_iff.1 hn, map_zero]

variable [Algebra k A] [Algebra k[X] A] [IsScalarTower k k[X] A]

/-- The differential of the value at `θ` of a polynomial with polynomial coefficients. -/
theorem derivation_aeval {M : Type*} [AddCommGroup M] [Module A M] [Module k M]
    (D : Derivation k A M) (θ : A) (h : k[X][X]) :
    D (aeval θ h) = aeval θ (derivative h) • D θ +
      aeval θ (coeffDerivative h) • D (algebraMap k[X] A X) := by
  induction h using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [show coeffDerivative (p + q) = coeffDerivative p + coeffDerivative q from
      Polynomial.ext fun n => by simp [coeff_coeffDerivative]]
    simp only [map_add, hp, hq, add_smul]
    abel
  | monomial n c =>
    rw [show coeffDerivative (monomial n c) = monomial n (derivative c) from
      Polynomial.ext fun m => by simp [coeff_coeffDerivative, coeff_monomial, apply_ite derivative]]
    have hc : D (algebraMap k[X] A c) =
        algebraMap k[X] A (derivative c) • D (algebraMap k[X] A X) := by
      induction c using Polynomial.induction_on' with
      | add p q hp hq => simp only [map_add, hp, hq, add_smul]
      | monomial m a =>
        rw [← C_mul_X_pow_eq_monomial, derivative_C_mul_X_pow, (algebraMap k[X] A).map_mul,
          (algebraMap k[X] A).map_pow, (algebraMap k[X] A).map_mul, (algebraMap k[X] A).map_pow,
          Derivation.leibniz, Derivation.leibniz_pow, ← Polynomial.algebraMap_eq,
          ← IsScalarTower.algebraMap_apply, Derivation.map_algebraMap, smul_zero, add_zero,
          ← IsScalarTower.algebraMap_apply, map_mul, map_natCast, ← Nat.cast_smul_eq_nsmul A,
          smul_smul, smul_smul]
    rw [derivative_monomial, aeval_monomial, aeval_monomial, aeval_monomial, Derivation.leibniz,
      Derivation.leibniz_pow, hc, map_mul, map_natCast, smul_smul, ← Nat.cast_smul_eq_nsmul A,
      smul_smul, smul_smul]
    congr 1
    congr 1
    ring

end Derivation

variable [Field k] [IsAlgClosed k] [Algebra k A] [Algebra k[X] A] [IsScalarTower k k[X] A]
  [IsDedekindDomain A] [Module.Finite k[X] A] [Module.IsTorsionFree k[X] A]

omit [IsDedekindDomain A] [Module.IsTorsionFree k[X] A] in
/-- A maximal ideal lies over a point of the line and has residue field `k`. -/
theorem exists_point (P : Ideal A) [P.IsMaximal] :
    ∃ t₀ : k, (∀ c : k[X], algebraMap k[X] A c - algebraMap k A (c.eval t₀) ∈ P) ∧
      ∀ a : A, ∃ c : k, a - algebraMap k A c ∈ P := by
  have : Algebra.IsIntegral k[X] A := Algebra.IsIntegral.of_finite _ _
  have hp : (P.comap (algebraMap k[X] A)).IsMaximal :=
    Ideal.isMaximal_comap_of_isIntegral_of_isMaximal P
  obtain ⟨g, hg⟩ := IsPrincipalIdealRing.principal (P.comap (algebraMap k[X] A))
  have hroot : ∃ t₀, g.IsRoot t₀ := IsAlgClosed.exists_root g fun hdeg => by
    by_cases hg0 : g = 0
    · simp [hg0] at hdeg
    · refine hp.ne_top ?_
      rw [hg, Ideal.submodule_span_eq, Ideal.span_singleton_eq_top]
      exact isUnit_iff_degree_eq_zero.2 hdeg
  obtain ⟨t₀, ht₀⟩ := hroot
  have hle : P.comap (algebraMap k[X] A) ≤ Ideal.span {X - C t₀} := by
    rw [hg, Ideal.submodule_span_eq, Ideal.span_singleton_le_span_singleton]
    exact dvd_iff_isRoot.2 ht₀
  have hne : Ideal.span {X - C t₀} ≠ (⊤ : Ideal k[X]) := by
    rw [Ne, Ideal.span_singleton_eq_top]
    exact not_isUnit_X_sub_C t₀
  have heq := hp.eq_of_le hne hle
  have hmem : ∀ c : k[X], algebraMap k[X] A c - algebraMap k A (c.eval t₀) ∈ P := fun c => by
    rw [IsScalarTower.algebraMap_apply k k[X] A, ← map_sub, Polynomial.algebraMap_eq,
      ← Ideal.mem_comap, heq, Ideal.mem_span_singleton]
    exact X_sub_C_dvd_sub_C_eval
  refine ⟨t₀, hmem, fun a => ?_⟩
  obtain ⟨q, hq, hqa⟩ := Algebra.IsIntegral.isIntegral (R := k[X]) a
  let q₀ : k[X] := q.map (evalRingHom t₀)
  have hq₀ : q₀.Monic := hq.map _
  let π := Ideal.Quotient.mk P
  have hπ : (π.comp (algebraMap k[X] A)) = (π.comp (algebraMap k A)).comp (evalRingHom t₀) :=
    RingHom.ext fun c => Ideal.Quotient.eq.2 (hmem c)
  have h0 : eval₂ (π.comp (algebraMap k A)) (π a) q₀ = 0 := by
    rw [eval₂_map, ← hπ, ← hom_eval₂, hqa, map_zero]
  have := Ideal.Quotient.isDomain P
  have hsplit := IsAlgClosed.splits q₀
  rw [← eval_map, (hsplit.map (π.comp (algebraMap k A))).eq_prod_roots_of_monic (hq₀.map _),
    eval_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at h0
  obtain ⟨_, hm, hroot⟩ := h0
  rw [Multiset.mem_map] at hm
  obtain ⟨r, hr, rfl⟩ := hm
  rw [hsplit.roots_map_of_injective (π.comp (algebraMap k A)).injective, Multiset.mem_map] at hr
  obtain ⟨c, -, rfl⟩ := hr
  rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hroot
  exact ⟨c, Ideal.Quotient.eq.1 hroot⟩

/-- At every maximal ideal there is an element generating the cover there, at which the plane
curve of its minimal polynomial is smooth. -/
theorem exists_localGenerator (P : Ideal A) [P.IsMaximal] :
    ∃ θ r : A, r ∉ P ∧ (∀ a, r * a ∈ Algebra.adjoin k[X] {θ}) ∧
      aeval θ (coeffDerivative (minpoly k[X] θ)) ∉ P := by
  classical
  have : Algebra.IsIntegral k[X] A := Algebra.IsIntegral.of_finite _ _
  obtain ⟨t₀, hmem, hres⟩ := exists_point (k := k) P
  set τ : A := algebraMap k[X] A (X - C t₀)
  have hτP : τ ∈ P := by
    have := hmem (X - C t₀)
    rwa [eval_sub, eval_X, eval_C, sub_self, map_zero, sub_zero] at this
  have hτ : τ ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective k[X] A)]
    exact X_sub_C_ne_zero t₀
  have hP : P ≠ ⊥ := fun h => hτ (by simpa [h] using hτP)
  have hPp : Prime P := Ideal.prime_of_isPrime hP inferInstance
  -- an element with a simple zero at `P` that is `1` at the other points over `t₀`
  obtain ⟨θ, hθP, hθP2, hθQ⟩ : ∃ θ : A, θ ∈ P ∧ θ ∉ P ^ 2 ∧
      ∀ Q : Ideal A, Q.IsMaximal → τ ∈ Q → Q ≠ P → θ - 1 ∈ Q := by
    obtain ⟨π, hπ, hπ'⟩ : ∃ π ∈ P, π ∉ P ^ 2 :=
      SetLike.exists_of_lt (by
        simpa using Ideal.pow_right_strictAnti P hP Ideal.IsPrime.ne_top' one_lt_two)
    have hI : Ideal.span {τ} ≠ ⊥ := by simpa using hτ
    have hfin := Ideal.finite_factors hI
    let s : Finset (Ideal A) := (insert P (hfin.toFinset.image fun v => v.asIdeal))
    obtain ⟨θ, hθ⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := s) (fun Q => Q)
      (fun Q => if Q = P then 2 else 1) (fun Q hQ => by
        rcases Finset.mem_insert.1 hQ with rfl | hQ
        · exact hPp
        · obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hQ
          exact v.prime)
      (fun _ _ _ _ h => h) (fun Q => if Q.1 = P then π else 1)
    have h := hθ P (Finset.mem_insert_self _ _)
    simp only [if_pos] at h
    refine ⟨θ, ?_, fun h2 => hπ' ?_, fun Q hQ hτQ hne => ?_⟩
    · simpa using P.add_mem (Ideal.pow_le_self two_ne_zero h) hπ
    · simpa using Ideal.sub_mem _ h2 h
    · have hQ0 : Q ≠ ⊥ := fun e => hτ (by simpa [e] using hτQ)
      have hQs : Q ∈ s := Finset.mem_insert_of_mem (Finset.mem_image.2
        ⟨⟨Q, hQ.isPrime, hQ0⟩, hfin.mem_toFinset.2
          (Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hτQ)), rfl⟩)
      simpa [hne] using hθ Q hQs
  -- the ideal of `θ` and `τ` is `P`, and `P` is `(θ)` up to `P²`
  have hgenP : Ideal.span {θ, τ} = P := by
    refine le_antisymm (Ideal.span_le.2 (by simp [Set.insert_subset_iff, hθP, hτP])) ?_
    obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.2
      (show Ideal.span {θ, τ} ≤ P from Ideal.span_le.2 (by simp [Set.insert_subset_iff, hθP, hτP]))
    suffices hJ1 : J = ⊤ by rw [hJ, hJ1, Ideal.mul_top]
    by_contra hJ1
    obtain ⟨Q, hQ, hJQ⟩ := Ideal.exists_le_maximal J hJ1
    have hle : Ideal.span {θ, τ} ≤ Q := hJ.le.trans (Ideal.mul_le_right.trans hJQ)
    by_cases hne : Q = P
    · refine hθP2 ?_
      have : θ ∈ P * J := hJ ▸ Ideal.subset_span (by simp)
      rw [pow_two]
      exact Ideal.mul_mono le_rfl (hne ▸ hJQ) this
    · have h1 := hθQ Q hQ (hle (Ideal.subset_span (by simp))) hne
      exact hQ.ne_top ((Ideal.eq_top_iff_one _).2
        (by simpa using Q.sub_mem (hle (Ideal.subset_span (by simp : θ ∈ ({θ, τ} : Set A)))) h1))
  have hP2 : P = Ideal.span {θ} ⊔ P ^ 2 := by
    refine le_antisymm ?_ (sup_le ((Ideal.span_singleton_le_iff_mem _).2 hθP)
      (Ideal.pow_le_self two_ne_zero))
    obtain ⟨i, hi, hH⟩ := (dvd_prime_pow hPp 2).1
      (Ideal.dvd_iff_le.2 (le_sup_right : P ^ 2 ≤ Ideal.span {θ} ⊔ P ^ 2))
    rw [associated_iff_eq] at hH
    rw [hH]
    interval_cases i
    · simp
    · simp
    · exact absurd (hH.le (Ideal.mem_sup_left (Ideal.mem_span_singleton_self θ))) hθP2
  -- Nakayama over `k[X][θ]`
  let B := Algebra.adjoin k[X] {θ}
  have hθB : θ ∈ B := Algebra.self_mem_adjoin_singleton _ _
  let 𝔪 : Ideal B := P.comap B.val
  have : Module.Finite B A := Module.Finite.of_restrictScalars_finite k[X] B A
  let N : Submodule B A := Submodule.span B {(1 : A)}
  have hle : (⊤ : Submodule B (A ⧸ N)) ≤ 𝔪 • ⊤ := by
    intro x _
    induction x using Submodule.Quotient.induction_on with
    | H a =>
    obtain ⟨c, hc⟩ := hres a
    rw [← hgenP, Ideal.mem_span_pair] at hc
    obtain ⟨p, q, hpq⟩ := hc
    have hc' : algebraMap k A c ∈ N := by
      refine Submodule.mem_span_singleton.2 ⟨⟨algebraMap k A c, ?_⟩, mul_one _⟩
      rw [IsScalarTower.algebraMap_apply k k[X] A]
      exact B.algebraMap_mem _
    rw [show Submodule.Quotient.mk a = Submodule.Quotient.mk (p := N)
      ((⟨θ, hθB⟩ : B) • p + (⟨τ, B.algebraMap_mem _⟩ : B) • q) from
        (Submodule.Quotient.eq N).2 (by
          show a - (θ * p + τ * q) ∈ N
          rwa [mul_comm θ, mul_comm τ, hpq, sub_sub_cancel]),
      Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul, Submodule.Quotient.mk_smul]
    exact add_mem (Submodule.smul_mem_smul (by exact hθP) trivial)
      (Submodule.smul_mem_smul (by exact hτP) trivial)
  obtain ⟨r, hr1, hr⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul 𝔪 ⊤ Module.Finite.fg_top hle
  have hrP : (r : A) ∉ P := fun h =>
    Ideal.IsPrime.ne_top' ((Ideal.eq_top_iff_one P).2 (by simpa using P.sub_mem h hr1))
  have hrA : ∀ a, (r : A) * a ∈ B := fun a => by
    have := hr (Submodule.Quotient.mk a) trivial
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_span_singleton] at this
    obtain ⟨b, hb⟩ := this
    change (b : A) * 1 = (r : A) * a at hb
    rw [← hb, mul_one]
    exact b.2
  refine ⟨θ, r, hrP, hrA, fun hu => ?_⟩
  -- evaluation at the point and the derivative in `t` there
  have hint : IsIntegral k[X] θ := Algebra.IsIntegral.isIntegral θ
  have haev : ∀ h : k[X][X],
      aeval θ h - algebraMap k A ((h.coeff 0).eval t₀) ∈ P := fun h => by
    rw [show aeval θ h = aeval θ (X * h.divX + C (h.coeff 0)) by rw [X_mul_divX_add]]
    rw [map_add, map_mul, aeval_X, aeval_C, add_sub_assoc]
    exact P.add_mem (P.mul_mem_right _ hθP) (hmem _)
  have hscal : ∀ c : k, algebraMap k A c ∈ P → c = 0 := fun c hc => by
    by_contra h
    exact Ideal.IsPrime.ne_top' (P.eq_top_of_isUnit_mem hc ((Ne.isUnit h).map _))
  have hev : ∀ h : k[X][X], aeval θ h ∈ P ↔ (h.coeff 0).eval t₀ = 0 := fun h => by
    refine ⟨fun hh => hscal _ (by simpa using P.sub_mem hh (haev h)), fun h0 => ?_⟩
    simpa [h0] using haev h
  have hwd : ∀ h : k[X][X], aeval θ h = 0 → (derivative (h.coeff 0)).eval t₀ = 0 := by
    intro h hh
    obtain ⟨g, rfl⟩ := minpoly.isIntegrallyClosed_dvd hint hh
    have hf : ((minpoly k[X] θ).coeff 0).eval t₀ = 0 :=
      (hev _).1 (by rw [minpoly.aeval]; exact P.zero_mem)
    have hf' : (derivative ((minpoly k[X] θ).coeff 0)).eval t₀ = 0 := by
      rw [← coeff_coeffDerivative]
      exact (hev _).1 hu
    rw [mul_coeff_zero, derivative_mul, eval_add, eval_mul, eval_mul, hf, hf', zero_mul, zero_mul,
      add_zero]
  have hB : ∀ b ∈ B, ∃ h : k[X][X], aeval θ h = b := fun b hb =>
    (AlgHom.mem_range _).1 ((Algebra.adjoin_singleton_eq_range_aeval k[X] θ).le hb)
  have hsq : ∀ z ∈ P ^ 2, ∃ h : k[X][X], aeval θ h = (r : A) ^ 2 * z ∧
      (derivative (h.coeff 0)).eval t₀ = 0 := by
    intro z hz
    rw [pow_two] at hz
    refine Submodule.mul_induction_on (C := fun z => ∃ h : k[X][X], aeval θ h = (r : A) ^ 2 * z ∧
      (derivative (h.coeff 0)).eval t₀ = 0) hz (fun a ha b hb => ?_) fun x y hx hy => ?_
    ·
      obtain ⟨g, hg⟩ := hB _ (hrA a)
      obtain ⟨g', hg'⟩ := hB _ (hrA b)
      refine ⟨g * g', by rw [map_mul, hg, hg']; ring, ?_⟩
      rw [mul_coeff_zero, derivative_mul, eval_add, eval_mul, eval_mul,
        (hev g).1 (hg ▸ P.mul_mem_left _ ha), (hev g').1 (hg' ▸ P.mul_mem_left _ hb)]
      ring
    · obtain ⟨g, hg, hg0⟩ := hx
      obtain ⟨g', hg', hg0'⟩ := hy
      exact ⟨g + g', by rw [map_add, hg, hg', mul_add], by simp [hg0, hg0']⟩
  obtain ⟨_, hl, z, hz, hτz⟩ := Submodule.mem_sup.1 (hP2.le hτP)
  obtain ⟨l, rfl⟩ := Ideal.mem_span_singleton'.1 hl
  obtain ⟨c, hc⟩ := hres l
  have hz' : τ - algebraMap k A c * θ ∈ P ^ 2 := by
    rw [show τ - algebraMap k A c * θ = z + (l - algebraMap k A c) * θ by rw [← hτz]; ring]
    exact add_mem hz (pow_two P ▸ Ideal.mul_mem_mul hc hθP)
  obtain ⟨h, hh, hh0⟩ := hsq _ hz'
  obtain ⟨ρ, hρ⟩ := hB _ r.2
  let h' : k[X][X] := ρ ^ 2 * (C (X - C t₀) - C (C c) * X)
  have hh' : aeval θ (h' - h) = 0 := by
    rw [map_sub, hh, map_mul, map_pow, hρ, map_sub, map_mul, aeval_C, aeval_C, aeval_X,
      ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    exact sub_self _
  have h0 := hwd _ hh'
  rw [coeff_sub, derivative_sub, eval_sub, hh0, sub_zero] at h0
  have hρ0 : (ρ.coeff 0).eval t₀ ≠ 0 := fun e => hrP (hρ ▸ (hev ρ).2 e)
  simp only [h', mul_coeff_zero, pow_two, coeff_sub, coeff_C_zero, coeff_X_zero, mul_zero,
    sub_zero, derivative_mul, derivative_sub, derivative_X, derivative_C, eval_add, eval_mul,
    eval_sub, eval_X, eval_C, sub_self, mul_one, zero_add] at h0
  exact hρ0 (mul_self_eq_zero.1 h0)

end ClassicalLanglands.DetCohomology.Trace
