import Mathlib.RingTheory.Frobenius
import Mathlib.RingTheory.Invariant.Galois
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients

/-!
# Decomposition groups at primes with trivial inertia

Let a finite group `G` act on a ring `B` with invariants `A`, and let `P` be a prime of `B` with
finite residue field and trivial inertia. Its decomposition group consists of the powers of the
Frobenius element. A subgroup `H` of `G` with invariants `C` contains that group if and only if the
residue fields of `C` and `A` below `P` have the same size.
-/

open IsDedekindDomain
open scoped Pointwise

namespace ComplementaryLemmas.FrobeniusDensity

variable {A B G : Type*} [CommRing A] [CommRing B] [Algebra A B] [Group G] [MulSemiringAction G B]
  [SMulCommClass G A B] {P : Ideal B}

omit [SMulCommClass G A B] in
/-- Two elements that act alike modulo a prime with trivial inertia are equal. -/
theorem eq_of_forall_sub_mem (hP : P.inertia G = ⊥) {σ τ : G} (h : ∀ x : B, σ • x - τ • x ∈ P) :
    σ = τ := by
  rw [← mul_inv_eq_one, ← Subgroup.mem_bot, ← hP]
  intro x
  simpa [mul_smul] using h (τ⁻¹ • x)

/-- Powers of a Frobenius element are powers of the residue size modulo the prime. -/
theorem pow_smul_sub_mem {φ : G} (hφ : IsArithFrobAt A φ P) (n : ℕ) (x : B) :
    φ ^ n • x - x ^ Nat.card (A ⧸ P.under A) ^ n ∈ P := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have h1 := ih (φ • x)
    have h2 : (φ • x) ^ Nat.card (A ⧸ P.under A) ^ n -
        (x ^ Nat.card (A ⧸ P.under A)) ^ Nat.card (A ⧸ P.under A) ^ n ∈ P :=
      P.mem_of_dvd (sub_dvd_pow_sub_pow _ _ _) (hφ x)
    rw [← pow_mul, ← pow_succ'] at h2
    rw [pow_succ, mul_smul]
    simpa using add_mem h1 h2

/-- At a prime with trivial inertia the decomposition group consists of the powers of the
Frobenius element. -/
theorem exists_pow_eq [P.IsPrime] [Finite (B ⧸ P)] (hP : P.inertia G = ⊥) {φ : G}
    (hφ : IsArithFrobAt A φ P) {τ : G} (hτ : τ ∈ MulAction.stabilizer G P) :
    ∃ n : ℕ, φ ^ n = τ := by
  classical
  have : Finite (A ⧸ P.under A) := hφ.finite_quotient
  have : P.IsMaximal := Ideal.Quotient.maximal_of_isField _ (Finite.isField_of_domain (B ⧸ P))
  have : (P.under A).IsMaximal :=
    Ideal.Quotient.maximal_of_isField _ (Finite.isField_of_domain (A ⧸ P.under A))
  let _fB := Ideal.Quotient.field P
  let _fA := Ideal.Quotient.field (P.under A)
  let _ := Fintype.ofFinite (A ⧸ P.under A)
  obtain ⟨n, hn⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow (A ⧸ P.under A)
    (B ⧸ P)).2 (Ideal.Quotient.stabilizerHom P (P.under A) G ⟨τ, hτ⟩)
  refine ⟨n, eq_of_forall_sub_mem hP fun x => ?_⟩
  have h1 : Ideal.Quotient.mk P x ^ Fintype.card (A ⧸ P.under A) ^ (n : ℕ) =
      Ideal.Quotient.mk P (τ • x) := by
    have := DFunLike.congr_fun hn (Ideal.Quotient.mk P x)
    rwa [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate] at this
  rw [← map_pow, ← Nat.card_eq_fintype_card, Ideal.Quotient.eq] at h1
  simpa using add_mem (pow_smul_sub_mem hφ n x) h1

section Tower

variable {C : Type*} [CommRing C] [Algebra C B] {H : Subgroup G} [Finite G]
  [Algebra.IsInvariant A B G] [SMulCommClass H C B] [Algebra.IsInvariant C B H]

/-- If the residue fields of the invariants of `H` and `G` below a prime with trivial inertia have
the same size, then `H` contains the decomposition group. -/
theorem stabilizer_le_of_card_eq [P.IsPrime] [Finite (B ⧸ P)] (hP : P.inertia G = ⊥)
    (h : Nat.card (C ⧸ P.under C) = Nat.card (A ⧸ P.under A)) :
    MulAction.stabilizer G P ≤ H := by
  obtain ⟨φ, hφ⟩ := IsArithFrobAt.exists_of_isInvariant A G P
  obtain ⟨ψ, hψ⟩ := IsArithFrobAt.exists_of_isInvariant C H P
  have hφψ : φ = ψ := eq_of_forall_sub_mem hP fun x => by
    have h1 := sub_mem (hφ x) (hψ x)
    rw [h] at h1
    simpa [Subgroup.smul_def] using h1
  intro τ hτ
  obtain ⟨n, rfl⟩ := exists_pow_eq hP hφ hτ
  rw [hφψ]
  exact pow_mem ψ.2 n

omit [Algebra.IsInvariant C B H] in
/-- If `H` contains the decomposition group of a prime, then the residue fields of the invariants
of `H` and `G` below it have the same size. -/
theorem card_eq_of_stabilizer_le [Algebra A C] [IsScalarTower A C B] [P.IsPrime] [Finite (B ⧸ P)]
    (h : MulAction.stabilizer G P ≤ H) :
    Nat.card (C ⧸ P.under C) = Nat.card (A ⧸ P.under A) := by
  classical
  obtain ⟨φ, hφ⟩ := IsArithFrobAt.exists_of_isInvariant A G P
  have : Finite (A ⧸ P.under A) := hφ.finite_quotient
  have : Finite (C ⧸ P.under C) := .of_injective _ Ideal.algebraMap_quotient_injective
  have hunder : (P.under C).under A = P.under A := Ideal.under_under P
  refine le_antisymm ?_ ?_
  · have : (P.under C).IsMaximal :=
      Ideal.Quotient.maximal_of_isField _ (Finite.isField_of_domain (C ⧸ P.under C))
    let _ := Ideal.Quotient.field (P.under C)
    let _ := Fintype.ofFinite (C ⧸ P.under C)
    have hq : 1 < Nat.card (A ⧸ P.under A) := Finite.one_lt_card
    have hdeg := FiniteField.X_pow_card_sub_X_natDegree_eq (C ⧸ P.under C) hq
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    refine (Polynomial.card_le_degree_of_subset_roots fun x _ => ?_).trans hdeg.le
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hc : c ^ Nat.card (A ⧸ P.under A) - c ∈ P.under C := by
      have h1 := hφ (algebraMap C B c)
      have h2 : φ • algebraMap C B c = algebraMap C B c :=
        smul_algebraMap (⟨φ, h hφ.mem_stabilizer⟩ : H) c
      rw [MulSemiringAction.toAlgHom_apply, h2] at h1
      rw [Ideal.mem_comap, map_sub, map_pow, ← neg_mem_iff, neg_sub]
      exact h1
    rw [Polynomial.mem_roots (Polynomial.ne_zero_of_natDegree_gt (hdeg.symm ▸ hq)),
      Polynomial.IsRoot.def]
    simpa [← map_pow, ← map_sub, Ideal.Quotient.eq_zero_iff_mem] using hc
  · refine Nat.card_le_card_of_injective
      (Ideal.quotientMap (P.under C) (algebraMap A C) (hunder.symm.le)) ?_
    exact Ideal.quotientMap_injective' hunder.le

omit [SMulCommClass G A B] [Algebra A B] [Algebra C B] [MulSemiringAction G B] [Group G] in
/-- If the residue field grows, then its size is at least the square of the size below. -/
theorem sq_card_le [Algebra A C] (w : Ideal C) [w.IsPrime] [Finite (C ⧸ w)]
    (h : Nat.card (C ⧸ w) ≠ Nat.card (A ⧸ w.under A)) :
    Nat.card (A ⧸ w.under A) ^ 2 ≤ Nat.card (C ⧸ w) := by
  have : Finite (A ⧸ w.under A) := .of_injective _ Ideal.algebraMap_quotient_injective
  have : (w.under A).IsMaximal :=
    Ideal.Quotient.maximal_of_isField _ (Finite.isField_of_domain (A ⧸ w.under A))
  let _ := Ideal.Quotient.field (w.under A)
  have hc := Module.natCard_eq_pow_finrank (K := A ⧸ w.under A) (V := C ⧸ w)
  have h0 : Module.finrank (A ⧸ w.under A) (C ⧸ w) ≠ 0 := Module.finrank_pos.ne'
  have h1 : Module.finrank (A ⧸ w.under A) (C ⧸ w) ≠ 1 := fun h1 => h (by rw [hc, h1, pow_one])
  rw [hc]
  exact Nat.pow_le_pow_right Nat.card_pos (by omega)

end Tower

omit [SMulCommClass G A B] in
/-- Translates of a prime with trivial inertia have trivial inertia. -/
theorem inertia_smul_eq_bot (hP : P.inertia G = ⊥) (g : G) : (g • P).inertia G = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun σ hσ => ?_
  have h1 : g⁻¹ * σ * g = 1 := by
    rw [← Subgroup.mem_bot, ← hP]
    intro x
    change (g⁻¹ * σ * g) • x - x ∈ P
    rw [← Ideal.smul_mem_pointwise_smul_iff (a := g)]
    simpa [smul_sub, mul_smul] using hσ (g • x)
  rw [mul_assoc, inv_mul_eq_one] at h1
  simpa using h1.symm

section Count

variable [IsDomain A] [IsDomain B]

/-- The translate of a prime by a group element. -/
def translate (g : G) (P : HeightOneSpectrum B) : HeightOneSpectrum B where
  asIdeal := g • P.asIdeal
  isPrime := inferInstance
  ne_bot h := P.ne_bot (by rw [← inv_smul_smul g P.asIdeal, h, Ideal.smul_bot])

variable {C : Type*} [CommRing C] [IsDomain C] [Algebra A C] [Algebra C B] [IsScalarTower A C B]
  [Algebra.IsIntegral A B] [Algebra.IsIntegral A C] [Algebra.IsIntegral C B] [FaithfulSMul C B]
  {H : Subgroup G} [Finite G] [Algebra.IsInvariant A B G] [SMulCommClass H C B]
  [Algebra.IsInvariant C B H] [Ring.HasFiniteQuotients B]

omit [Ring.HasFiniteQuotients B] [Algebra.IsInvariant C B H] [SMulCommClass H C B] in
/-- Every prime of `C` over the prime below `P` lies below a translate of `P`. -/
theorem exists_translate_under_eq (P : HeightOneSpectrum B)
    {w : HeightOneSpectrum C} (hw : w.under A = P.under A) :
    ∃ g : G, (translate g P).under C = w := by
  obtain ⟨Q, hQ, hQw⟩ := (Ideal.nonempty_primesOver (S := B) w.asIdeal).some
  obtain ⟨g, rfl⟩ := Algebra.IsInvariant.exists_smul_of_under_eq A B G P.asIdeal Q (by
    rw [← Ideal.under_under (B := C) Q, ← hQw.over]
    exact (congrArg HeightOneSpectrum.asIdeal hw).symm)
  exact ⟨g, HeightOneSpectrum.ext hQw.over.symm⟩

/-- Let the prime `P` have trivial inertia. The primes of the invariants of `H` that lie over the
same prime of the invariants of `G` as `P` and have the residue field of that prime correspond to
the cosets `H g` such that `H` contains the decomposition group of the translate of `P` by `g`. -/
theorem card_mul_card_eq (P : HeightOneSpectrum B) (hP : P.asIdeal.inertia G = ⊥) :
    Nat.card H * Nat.card {w : HeightOneSpectrum C // w.under A = P.under A ∧
      Nat.card (C ⧸ w.asIdeal) = Nat.card (A ⧸ (P.under A).asIdeal)} =
    Nat.card {g : G // MulAction.stabilizer G (g • P.asIdeal) ≤ H} := by
  have hfin : ∀ Q : HeightOneSpectrum B, Finite (B ⧸ Q.asIdeal) := fun Q =>
    Ring.HasFiniteQuotients.finiteQuotient Q.ne_bot
  -- the prime of `C` below a translate of `P`
  have hund : ∀ g : G, ((translate g P).under C).under A = P.under A := fun g =>
    HeightOneSpectrum.ext ((Ideal.under_under _).trans (Ideal.under_smul _ P.asIdeal g))
  have hcard : ∀ g : G, MulAction.stabilizer G (g • P.asIdeal) ≤ H →
      Nat.card (C ⧸ ((translate g P).under C).asIdeal) = Nat.card (A ⧸ (P.under A).asIdeal) := by
    intro g hg
    have := hfin (translate g P)
    exact (card_eq_of_stabilizer_le (A := A) (P := (translate g P).asIdeal) hg).trans
      (congrArg (fun I : Ideal A => Nat.card (A ⧸ I)) (Ideal.under_smul _ P.asIdeal g))
  have hsurj : ∀ w : HeightOneSpectrum C, w.under A = P.under A →
      Nat.card (C ⧸ w.asIdeal) = Nat.card (A ⧸ (P.under A).asIdeal) →
      ∃ g : G, MulAction.stabilizer G (g • P.asIdeal) ≤ H ∧ (translate g P).under C = w := by
    intro w hw hwc
    obtain ⟨g, hg⟩ := exists_translate_under_eq (G := G) P hw
    have := hfin (translate g P)
    refine ⟨g, stabilizer_le_of_card_eq (A := A) (C := C) (P := (translate g P).asIdeal)
      (inertia_smul_eq_bot hP g) ?_, hg⟩
    have h1 : (translate g P).asIdeal.under C = w.asIdeal := congrArg HeightOneSpectrum.asIdeal hg
    have h2 : (translate g P).asIdeal.under A = (P.under A).asIdeal :=
      Ideal.under_smul _ P.asIdeal g
    rw [h1, h2, hwc]
  choose s hs hsw using hsurj
  have hH : ∀ (h : H) (Q : HeightOneSpectrum B), (translate (h : G) Q).under C = Q.under C :=
    fun h Q => HeightOneSpectrum.ext (Ideal.under_smul (G := H) _ Q.asIdeal h)
  have hst : ∀ (h : H) (g : G), MulAction.stabilizer G (g • P.asIdeal) ≤ H →
      MulAction.stabilizer G (((h : G) * g) • P.asIdeal) ≤ H := by
    intro h g hg τ hτ
    have h1 : (h : G)⁻¹ * τ * h ∈ H := hg (by
      rw [MulAction.mem_stabilizer_iff, mul_smul] at hτ
      rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, hτ, inv_smul_smul])
    have h2 := H.mul_mem (H.mul_mem h.2 h1) (H.inv_mem h.2)
    simpa [mul_assoc] using h2
  have hΦ : ∀ (h : H) (g : G), (translate ((h : G) * g) P).under C = (translate g P).under C :=
    fun h g => (congrArg (HeightOneSpectrum.under C)
      (HeightOneSpectrum.ext (mul_smul (h : G) g P.asIdeal))).trans (hH h (translate g P))
  rw [← Nat.card_prod]
  refine Nat.card_congr (Equiv.ofBijective (fun x => ⟨x.1 * s x.2.1 x.2.2.1 x.2.2.2,
    hst _ _ (hs _ _ _)⟩) ⟨?_, ?_⟩)
  · rintro ⟨h, w, hw1, hw2⟩ ⟨h', w', hw1', hw2'⟩ heq
    have heq' : (h : G) * s w hw1 hw2 = h' * s w' hw1' hw2' := congrArg Subtype.val heq
    obtain rfl : w = w' := by
      rw [← hsw w hw1 hw2, ← hsw w' hw1' hw2', ← hΦ h, heq', hΦ]
    simpa using heq'
  · rintro ⟨g, hg⟩
    set w := (translate g P).under C
    have hw := hsw w (hund g) (hcard g hg)
    set t := s w (hund g) (hcard g hg) with ht
    obtain ⟨h, hh⟩ := Algebra.IsInvariant.exists_smul_of_under_eq C B H (translate t P).asIdeal
      (translate g P).asIdeal (congrArg HeightOneSpectrum.asIdeal hw)
    have h1 : g * t⁻¹ * (h : G)⁻¹ ∈ H := hst h t (hs _ _ _) (by
      have h2 : g • P.asIdeal = (h : G) • t • P.asIdeal := hh
      rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, mul_smul, inv_smul_smul, inv_smul_smul,
        h2])
    have h2 : g * t⁻¹ ∈ H := by simpa using H.mul_mem h1 h.2
    exact ⟨(⟨g * t⁻¹, h2⟩, ⟨w, hund g, hcard g hg⟩), Subtype.ext (by simp [← ht])⟩

end Count

/-- All but finitely many primes have trivial inertia. -/
theorem finite_inertia_ne_bot [IsDedekindDomain B] [Finite G] [FaithfulSMul G B] :
    {P : HeightOneSpectrum B | P.asIdeal.inertia G ≠ ⊥}.Finite := by
  have h : ∀ σ : G, σ ≠ 1 → ∃ x : B, σ • x - x ≠ 0 := fun σ hσ => by
    by_contra! h
    exact hσ (FaithfulSMul.eq_of_smul_eq_smul fun x : B => by rw [one_smul, sub_eq_zero.1 (h x)])
  choose x hx using h
  refine (Set.finite_iUnion fun σ : {σ : G // σ ≠ 1} => Ideal.finite_factors
    (I := Ideal.span {σ.1 • x σ.1 σ.2 - x σ.1 σ.2})
    (by simpa [Ideal.span_singleton_eq_bot] using hx σ.1 σ.2)).subset fun P hP => ?_
  obtain ⟨⟨σ, hσ⟩, hσ1⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 hP
  have hσ1' : σ ≠ 1 := fun h => hσ1 (Subtype.ext h)
  exact Set.mem_iUnion.2 ⟨⟨σ, hσ1'⟩,
    Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 (hσ (x σ hσ1')))⟩

end ComplementaryLemmas.FrobeniusDensity
