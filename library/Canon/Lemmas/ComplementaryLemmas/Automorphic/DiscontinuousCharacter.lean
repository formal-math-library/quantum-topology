import Canon.Lemmas.ComplementaryLemmas.FrobeniusDensity.GaloisRepresentation
import Canon.Lemmas.ComplementaryLemmas.Automorphic.CyclotomicGaloisRep
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter

/-!
# A discontinuous character of the absolute Galois group

The absolute Galois group of a number field acts on the roots of unity of order `2^n` through a
compact group of `2`-adic units. A homomorphism from the `2`-adic units to the units of an
algebraically closed field may take any value at an element of infinite order, for instance a
primitive cube root of unity. The character so obtained is unramified outside `2`, but its image is
infinite: in a compact group of `2`-adic units every element is a cube.
-/

open IsDedekindDomain NumberField Filter Topology

namespace ComplementaryLemmas.DiscontinuousCharacter

/-- The power of a `2`-adic unit with exponent `2^n` is congruent to `1` modulo `2^(n+1)`. -/
theorem two_pow_dvd (x : ℤ_[2]ˣ) (n : ℕ) : (2 : ℤ_[2]) ^ (n + 1) ∣ (x : ℤ_[2]) ^ 2 ^ n - 1 := by
  induction n with
  | zero =>
    have h1 : PadicInt.toZMod (x : ℤ_[2]) = 1 := by
      have h2 : IsUnit (PadicInt.toZMod (x : ℤ_[2])) := x.isUnit.map _
      generalize PadicInt.toZMod (x : ℤ_[2]) = y at h2
      revert h2 y
      decide
    have h2 : (x : ℤ_[2]) - 1 ∈ RingHom.ker (PadicInt.toZMod (p := 2)) := by
      rw [RingHom.mem_ker, map_sub, h1, map_one, sub_self]
    rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at h2
    simpa using h2
  | succ n ih =>
    have h1 : (x : ℤ_[2]) ^ 2 ^ (n + 1) - 1 = ((x : ℤ_[2]) ^ 2 ^ n - 1) * (x ^ 2 ^ n - 1 + 2) := by
      ring
    rw [h1, pow_succ]
    exact mul_dvd_mul ih (dvd_add ((dvd_pow_self 2 n.succ_ne_zero).trans ih) dvd_rfl)

/-- The powers of a `2`-adic unit with exponents `2, 8, 32, …` tend to `1`. -/
theorem tendsto_pow (x : ℤ_[2]ˣ) : Tendsto (fun k : ℕ => x ^ (2 * 4 ^ k)) atTop (𝓝 1) := by
  rw [Units.isOpenEmbedding_val.tendsto_nhds_iff, Units.val_one, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_)
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)))
  obtain ⟨y, hy⟩ := two_pow_dvd x (2 * k + 1)
  have h1 : (2 : ℕ) ^ (2 * k + 1) = 2 * 4 ^ k := by rw [pow_succ, pow_mul]; ring
  rw [h1] at hy
  have h2 : ‖(2 : ℤ_[2])‖ = 1 / 2 := by simpa using PadicInt.norm_p (p := 2)
  simp only [Function.comp_apply, Units.val_pow_eq_pow_val, hy, norm_mul, norm_pow, h2]
  exact (mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one y)).trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))

/-- Every element of a compact group of `2`-adic units is a cube. -/
theorem exists_pow_three_eq {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {c : G →* ℤ_[2]ˣ} (hc : Continuous c) (σ : G) : ∃ τ, c τ ^ 3 = c σ := by
  have h1 : IsClosed (Set.range fun τ => c τ ^ 3) := (isCompact_range (by fun_prop)).isClosed
  suffices c σ ∈ Set.range fun τ => c τ ^ 3 from this
  refine h1.mem_of_tendsto (f := fun k : ℕ => c σ * c σ ^ (2 * 4 ^ k)) (b := atTop) ?_
    (Eventually.of_forall fun k => ?_)
  · simpa using (tendsto_pow (c σ)).const_mul (c σ)
  · have h3 : 3 ∣ 1 + 2 * 4 ^ k := by
      have : (4 : ℕ) ^ k % 3 = 1 := by simp [Nat.pow_mod]
      omega
    obtain ⟨m, hm⟩ := h3
    refine ⟨σ ^ m, ?_⟩
    simp only [map_pow]
    rw [← pow_mul, mul_comm m 3, ← hm, pow_add, pow_one]

/-- A homomorphism into the group of units of an algebraically closed field may take any value at an
element of infinite order. -/
theorem exists_hom {A k : Type*} [CommGroup A] [Field k] [IsAlgClosed k] {x : A}
    (hx : ¬ IsOfFinOrder x) (u : kˣ) : ∃ ψ : A →* kˣ, ψ x = u := by
  have : DivisibleBy (Additive kˣ) ℕ := divisibleByOfSMulRightSurj _ _ fun {n} hn y => by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (y.toMul : k) (Nat.pos_of_ne_zero hn)
    have hz0 : z ≠ 0 := by
      rintro rfl
      exact y.toMul.ne_zero (by rw [← hz, zero_pow hn])
    exact ⟨Additive.ofMul (Units.mk0 z hz0), Units.ext hz⟩
  have : DivisibleBy (Additive kˣ) ℤ := AddGroup.divisibleByIntOfDivisibleByNat _
  obtain ⟨h, hh⟩ := (Module.Baer.of_divisible (A := Additive kˣ)).extension_property_addMonoidHom
    (zmultiplesHom (Additive A) (Additive.ofMul x)) (fun m n hmn => by
      rw [← injective_zpow_iff_not_isOfFinOrder] at hx
      exact hx hmn) (zmultiplesHom (Additive kˣ) (Additive.ofMul u))
  exact ⟨MonoidHom.toAdditive.symm h,
    congrArg Additive.toMul (show h (Additive.ofMul x) = Additive.ofMul u by
      simpa using DFunLike.congr_fun hh 1)⟩

variable (F : Type*) [Field F] [NumberField F]

/-- The `2`-adic cyclotomic character. -/
noncomputable def chi : Gal(AlgebraicClosure F/F) →* ℤ_[2]ˣ :=
  (cyclotomicCharacter (AlgebraicClosure F) 2).comp
    (MulSemiringAction.toRingAut Gal(AlgebraicClosure F/F) (AlgebraicClosure F))

variable {F}

/-- If `σ` raises the roots of unity of order `2^n` to the power `q`, then `χ(σ) = q`. -/
theorem chi_eq {σ : Gal(AlgebraicClosure F/F)} {q : ℕ}
    (h : ∀ n, ∀ t : AlgebraicClosure F, t ^ 2 ^ n = 1 → σ t = t ^ q) : (chi F σ : ℤ_[2]) = q := by
  refine PadicInt.ext_of_toZModPow.1 fun n => ?_
  refine (cyclotomicCharacter.toZModPow (L := AlgebraicClosure F) 2 _).trans ?_
  rw [map_natCast]
  refine (modularCyclotomicCharacter.unique (AlgebraicClosure F) _ _ fun t ht => ?_).symm
  have ht' : (t : AlgebraicClosure F) ^ 2 ^ n = 1 := by
    rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity _ _).1 ht, Units.val_one]
  rw [ZMod.val_natCast, ← pow_eq_pow_mod q ht']
  exact h n t ht'

/-- If `σ` is the power map with exponent `q` modulo a prime that does not contain `2`, then
`χ(σ) = q`. -/
theorem chi_eq_of_mem {Q : Ideal (𝓞 (AlgebraicClosure F))} [Q.IsPrime]
    (hQ : (2 : 𝓞 (AlgebraicClosure F)) ∉ Q) {σ : Gal(AlgebraicClosure F/F)} {q : ℕ}
    (h : ∀ x : 𝓞 (AlgebraicClosure F), σ • x - x ^ q ∈ Q) : (chi F σ : ℤ_[2]) = q := by
  refine chi_eq fun n t ht => ?_
  let x : 𝓞 (AlgebraicClosure F) :=
    ⟨t, IsIntegral.of_pow (n := 2 ^ n) (by positivity) (by rw [ht]; exact isIntegral_one)⟩
  have hx : x ^ 2 ^ n = 1 := RingOfIntegers.ext ht
  refine congrArg (fun x : 𝓞 (AlgebraicClosure F) => (x : AlgebraicClosure F))
    (CyclotomicGaloisRep.eq_of_pow_eq_one (m := 2 ^ n) ?_ (x := σ • x) (y := x ^ q) ?_ ?_ (h x))
  · rw [Nat.cast_pow]
    exact fun h => hQ (by simpa using ‹Q.IsPrime›.mem_of_pow_mem _ h)
  · rw [← smul_pow', hx, smul_one]
  · rw [← pow_mul, mul_comm, pow_mul, hx, one_pow]

variable (F) in
/-- There is a character of the absolute Galois group with infinite image that is trivial on the
inertia groups of the primes that do not contain `2`. It is not continuous. -/
theorem exists_character {k : Type*} [Field k] [IsAlgClosed k] (h3 : (3 : k) ≠ 0) :
    ∃ χ : Gal(AlgebraicClosure F/F) →* kˣ, Infinite χ.range ∧
      ∀ Q : Ideal (𝓞 (AlgebraicClosure F)), Q.IsPrime → (2 : 𝓞 (AlgebraicClosure F)) ∉ Q →
        ∀ σ ∈ Q.inertia Gal(AlgebraicClosure F/F), χ σ = 1 := by
  obtain ⟨ζ, hζ⟩ : ∃ ζ : k, IsPrimitiveRoot ζ 3 := by
    have : NeZero ((3 : ℕ) : k) := ⟨by simpa using h3⟩
    exact HasEnoughRootsOfUnity.exists_primitiveRoot k 3
  have hmax : (Ideal.span {(3 : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible Int.prime_three.irreducible
  obtain ⟨I, hI, hI3⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 F)
    (Ideal.span {(3 : ℤ)})
  let v : HeightOneSpectrum (𝓞 F) :=
    ⟨I, hI.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hI (RingOfIntegers.not_isField F)⟩
  obtain ⟨Q, hQ, hQv⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral
    (S := 𝓞 (AlgebraicClosure F)) v.asIdeal
  have h2 : (2 : 𝓞 (AlgebraicClosure F)) ∉ Q := fun h => by
    have h3' : (3 : 𝓞 F) ∈ I := by
      have := hI3.over ▸ Ideal.mem_span_singleton_self (3 : ℤ)
      simpa [Ideal.under, Ideal.mem_comap] using this
    have h3Q : (3 : 𝓞 (AlgebraicClosure F)) ∈ Q := by
      have : algebraMap (𝓞 F) (𝓞 (AlgebraicClosure F)) 3 ∈ Q :=
        (hQv.over ▸ h3' : (3 : 𝓞 F) ∈ Q.under (𝓞 F))
      rwa [map_ofNat] at this
    refine hQ.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
    have := Q.sub_mem h3Q h
    norm_num at this
    exact this
  obtain ⟨σ, hσ⟩ := FrobeniusDensity.exists_frobenius v Q hQv.over.symm
  have hc : (chi F σ : ℤ_[2]) = Nat.card (𝓞 F ⧸ v.asIdeal) := chi_eq_of_mem h2 hσ
  have hinf : ¬ IsOfFinOrder (chi F σ) := fun h => by
    obtain ⟨n, hn, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 h
    have h4 : (Nat.card (𝓞 F ⧸ v.asIdeal) : ℤ_[2]) ^ n = 1 := by
      rw [← hc, ← Units.val_pow_eq_pow_val, h1, Units.val_one]
    have hfin : Finite (𝓞 F ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
    have h5 : Nat.card (𝓞 F ⧸ v.asIdeal) ^ n = 1 := by exact_mod_cast h4
    exact (Finite.one_lt_card (α := 𝓞 F ⧸ v.asIdeal)).ne'
      ((pow_eq_one_iff.1 h5).resolve_right hn.ne')
  obtain ⟨ψ, hψ⟩ := exists_hom hinf (hζ.isUnit (by norm_num)).unit
  refine ⟨ψ.comp (chi F), ?_, fun Q _ h2 τ hτ => ?_⟩
  · refine not_finite_iff_infinite.1 fun hfin => ?_
    have hsurj : Function.Surjective fun r : (ψ.comp (chi F)).range => r ^ 3 := by
      rintro ⟨_, τ, rfl⟩
      obtain ⟨τ', h⟩ := exists_pow_three_eq (c := chi F)
        (cyclotomicCharacter.continuous 2 F (AlgebraicClosure F)) τ
      exact ⟨⟨_, τ', rfl⟩, Subtype.ext (by simp [← map_pow, h])⟩
    have h := Finite.injective_iff_surjective.2 hsurj
      (a₁ := ⟨_, σ, rfl⟩) (a₂ := 1) (Subtype.ext (Units.ext ?_))
    · have h4 : (ψ (chi F σ) : k) = 1 := congrArg (fun r => (r.1 : k)) h
      rw [hψ] at h4
      exact hζ.ne_one (by norm_num) h4
    · simp [hψ, hζ.pow_eq_one]
  · have h : chi F τ = 1 := Units.ext ((chi_eq_of_mem (q := 1) h2 fun x => by
      rw [pow_one]
      exact hτ x).trans Nat.cast_one)
    rw [MonoidHom.comp_apply, h, map_one]

end ComplementaryLemmas.DiscontinuousCharacter
