import Canon.Algebra.AbelianGroup.Localization

open AddCommGroup

namespace AddCommGroup.Sanity

/-- `(2)ⁿ · (ℤ/3) = ℤ/3` for every `n`, so the `(2)`-adic completion of `ℤ/3` is trivial. -/
theorem subsingleton_adicCompletion_two_zmod_three :
    Subsingleton (AdicCompletion (Ideal.span {((2 : ℕ) : ℤ)}) (ZMod 3)) := by
  have htop : ∀ n : ℕ, ∀ x : ZMod 3,
      x ∈ (Ideal.span {((2 : ℕ) : ℤ)} ^ n • ⊤ : Submodule ℤ (ZMod 3)) := by
    intro n x
    have h4 : ((4 : ℤ) ^ n) • x = x := by
      rw [zsmul_eq_mul]
      push_cast
      rw [show (4 : ZMod 3) = 1 by decide, one_pow, one_mul]
    have h22 : ((2 : ℤ) ^ n * 2 ^ n) = 4 ^ n := by rw [← mul_pow]; norm_num
    have hx : x = ((2 : ℕ) : ℤ) ^ n • (((2 : ℕ) : ℤ) ^ n • x) := by
      rw [smul_smul, Nat.cast_ofNat, h22, h4]
    rw [hx]
    exact Submodule.smul_mem_smul
      (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) n) Submodule.mem_top
  refine ⟨fun f g => Subtype.ext (funext fun n => ?_)⟩
  induction f.1 n using Submodule.Quotient.induction_on with
  | H a =>
    induction g.1 n using Submodule.Quotient.induction_on with
    | H b =>
      rw [Submodule.Quotient.eq]
      exact htop n _

/-- `3` is prime to `{2}`, `2` is not, and `0` is prime to no set of primes, not even `∅`. -/
theorem primeToSubmonoid_mem_examples :
    (3 : ℤ) ∈ Int.primeToSubmonoid {2} ∧ (2 : ℤ) ∉ Int.primeToSubmonoid {2} ∧
      (0 : ℤ) ∉ Int.primeToSubmonoid ∅ := by
  refine ⟨⟨by norm_num, fun p _ hpT => ?_⟩, fun h => h.2 2 Nat.prime_two rfl (by norm_num),
    fun h => h.1 rfl⟩
  rw [Set.mem_singleton_iff] at hpT
  subst hpT
  norm_num

/-- `ℤ/9` is `{3}`-local (multiplication by a prime `q ≠ 3` is bijective) and is not `{2}`-local
(multiplication by `3` is not injective). -/
theorem isLocalAt_zmod_nine : IsLocalAt {3} (ZMod 9) ∧ ¬ IsLocalAt {2} (ZMod 9) := by
  refine ⟨fun q hq hq3 => ?_, fun h => ?_⟩
  · rw [Set.mem_singleton_iff] at hq3
    have hcop : Nat.Coprime q 9 := by
      simpa using ((Nat.coprime_primes hq Nat.prime_three).mpr hq3).pow_right 2
    have hu : IsUnit (q : ZMod 9) := (ZMod.unitOfCoprime q hcop).isUnit
    rw [← Finite.injective_iff_bijective]
    intro a b hab
    simp only [nsmul_eq_mul] at hab
    exact hu.mul_left_cancel hab
  · have h3 := (h 3 Nat.prime_three (by simp)).1
      (show (3 : ℕ) • (3 : ZMod 9) = (3 : ℕ) • (0 : ZMod 9) by
        rw [smul_zero, nsmul_eq_mul]; decide)
    exact absurd h3 (by decide)

/-- `ℤ` is not `∅`-local, i.e. not a rational vector space (multiplication by `2` is not onto),
and it is local at the set of all primes. -/
theorem isLocalAt_int : ¬ IsLocalAt ∅ ℤ ∧ IsLocalAt {p | p.Prime} ℤ := by
  refine ⟨fun h => ?_, fun q hq hqT => (hqT hq).elim⟩
  obtain ⟨b, hb⟩ := (h 2 Nat.prime_two (Set.notMem_empty 2)).2 1
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at hb
  omega

/-- The localization `A_T` is `T`-local, for every set of primes `T` and abelian group `A`. -/
theorem isLocalAt_localizationAt (T : Set ℕ) (A : Type*) [AddCommGroup A] :
    IsLocalAt T (LocalizationAt T A) := by
  intro q hq hqT
  have hqS : (q : ℤ) ∈ Int.primeToSubmonoid T :=
    Int.mem_primeToSubmonoid.mpr ⟨by exact_mod_cast hq.ne_zero, fun p hp hpT hdvd =>
      hqT ((Nat.prime_dvd_prime_iff_eq hp hq).mp (Int.natCast_dvd_natCast.mp hdvd) ▸ hpT)⟩
  obtain ⟨u, hu⟩ := IsLocalizedModule.map_units
    (LocalizedModule.mkLinearMap (Int.primeToSubmonoid T) A) ⟨q, hqS⟩
  have hl : ∀ b, u.inv (u.val b) = b := fun b => DFunLike.congr_fun u.inv_val b
  have hr : ∀ b, u.val (u.inv b) = b := fun b => DFunLike.congr_fun u.val_inv b
  have hub : ∀ b, u.val b = q • b := fun b => by
    rw [hu, show ((⟨(q : ℤ), hqS⟩ : Int.primeToSubmonoid T) : ℤ) = ((q : ℕ) : ℤ) from rfl,
      map_natCast]
    try rfl
  refine ⟨fun a b hab => ?_, fun b => ⟨u.inv b, ?_⟩⟩
  · have hab' : q • a = q • b := hab
    rw [← hl a, ← hl b, hub, hub, hab']
  · show q • u.inv b = b
    rw [← hub, hr]

/-- The kernel of `φ : A → A_T` consists of the elements killed by an integer prime to `T`. -/
theorem toLocalizationAt_eq_zero_iff (T : Set ℕ) (A : Type*) [AddCommGroup A] (a : A) :
    toLocalizationAt T A a = 0 ↔ ∃ u ∈ Int.primeToSubmonoid T, u • a = 0 := by
  change LocalizedModule.mk a 1 = 0 ↔ _
  rw [← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq]
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨u, u.2, by simpa [Submonoid.smul_def] using hu⟩
  · rintro ⟨u, hu, h⟩
    exact ⟨⟨u, hu⟩, by simpa [Submonoid.smul_def] using h⟩

/-- `φ : A → A_T` is Mathlib's localization map `a ↦ a / 1` of `LocalizedModule`. -/
theorem toLocalizationAt_eq_mkLinearMap (T : Set ℕ) (A : Type*) [AddCommGroup A] :
    toLocalizationAt T A =
      (LocalizedModule.mkLinearMap (Int.primeToSubmonoid T) A).toAddMonoidHom :=
  rfl

/-- `A_(p)` is Mathlib's localization at the prime ideal `(p)`: the integers prime to `{p}` are
the complement of `(p)`. -/
theorem localizationAt_singleton_eq_localizedModule_primeCompl (p : ℕ) (hp : p.Prime)
    [(Ideal.span {(p : ℤ)}).IsPrime] (A : Type*) [AddCommGroup A] :
    LocalizationAt {p} A = LocalizedModule (Ideal.span {(p : ℤ)}).primeCompl A := by
  have h : Int.primeToSubmonoid {p} = (Ideal.span {(p : ℤ)}).primeCompl := by
    ext n
    rw [Int.mem_primeToSubmonoid, Ideal.mem_primeCompl_iff, Ideal.mem_span_singleton]
    constructor
    · exact fun h => h.2 p hp rfl
    · intro h
      refine ⟨fun h0 => h (h0 ▸ dvd_zero _), fun q _ hq => ?_⟩
      rw [Set.mem_singleton_iff] at hq
      exact hq ▸ h
  rw [LocalizationAt, h]

/-- `ℤ/3` localized at `{2}` is `0`, since `3` is inverted. -/
theorem subsingleton_localizationAt_two_zmod_three :
    Subsingleton (LocalizationAt {2} (ZMod 3)) := by
  refine ⟨fun x y => ?_⟩
  have key : ∀ z : LocalizationAt {2} (ZMod 3), z = 0 := by
    intro z
    refine LocalizedModule.induction_on (fun m s => ?_) z
    rw [← LocalizedModule.zero_mk s, LocalizedModule.mk_eq]
    refine ⟨⟨3, primeToSubmonoid_mem_examples.1⟩, ?_⟩
    simp only [Submonoid.smul_def, smul_zero, zsmul_eq_mul, Int.cast_ofNat]
    rw [show (3 : ZMod 3) = 0 by decide, zero_mul]
  rw [key x, key y]

/-- `ℤ/3 → (ℤ/3)_{(3)}` is injective (`ℤ/3` is `{3}`-local). -/
theorem toLocalizationAt_three_zmod_three_injective :
    Function.Injective (toLocalizationAt {3} (ZMod 3)) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨u, hu, h⟩ := (toLocalizationAt_eq_zero_iff _ _ a).mp ha
  rw [Int.mem_primeToSubmonoid] at hu
  have hu3 : (u : ZMod 3) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hu.2 3 Nat.prime_three rfl
  rw [zsmul_eq_mul] at h
  have key : ∀ c b : ZMod 3, c ≠ 0 → c * b = 0 → b = 0 := by decide
  exact key _ _ hu3 h

/-- `ℤ → ℤ_T` is injective for every set of primes `T`; for `T = ∅` this is `ℤ ⊂ ℚ`. -/
theorem toLocalizationAt_int_injective (T : Set ℕ) :
    Function.Injective (toLocalizationAt T ℤ) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨u, hu, h⟩ := (toLocalizationAt_eq_zero_iff _ _ a).mp ha
  rw [smul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (Int.mem_primeToSubmonoid.mp hu).1

/-- For `T` the set of all primes, `ℤ_T = ℤ`: the map `ℤ → ℤ_T` is an isomorphism. -/
theorem toLocalizationAt_allPrimes_int_bijective :
    Function.Bijective (toLocalizationAt {p | p.Prime} ℤ) := by
  refine ⟨toLocalizationAt_int_injective _, fun z => ?_⟩
  refine LocalizedModule.induction_on (fun m s => ?_) z
  have hs : IsUnit (s : ℤ) := by
    rw [Int.isUnit_iff_natAbs_eq]
    by_contra hne
    obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hne
    exact (Int.mem_primeToSubmonoid.mp s.2).2 p hp hp (Int.ofNat_dvd_left.mpr hdvd)
  refine ⟨(s : ℤ) * m, ?_⟩
  change LocalizedModule.mk ((s : ℤ) * m) 1 = LocalizedModule.mk m s
  rw [LocalizedModule.mk_eq]
  refine ⟨1, ?_⟩
  simp only [Submonoid.smul_def, one_smul, smul_eq_mul, ← mul_assoc,
    Int.isUnit_mul_self hs, one_mul]

/-- The `2`-adic completion of `ℤ/3` is `0`, since `2` acts invertibly. -/
theorem subsingleton_pAdicCompletion_two_zmod_three :
    Subsingleton (PAdicCompletion 2 (ZMod 3)) :=
  subsingleton_adicCompletion_two_zmod_three

/-- `ℤ/3` is its own `3`-adic completion; in particular the image of `1` in the
`AdicCompletion` of `ℤ/3` at `(3)`, which is `(ℤ/3)^_3`, is nonzero. -/
theorem pAdicCompletion_three_zmod_three_of_one_ne_zero :
    (AdicCompletion.of (Ideal.span {((3 : ℕ) : ℤ)}) (ZMod 3) 1 : PAdicCompletion 3 (ZMod 3)) ≠
      0 := by
  intro h
  have h1 := congrArg (AdicCompletion.eval (Ideal.span {((3 : ℕ) : ℤ)}) (ZMod 3) 1) h
  rw [AdicCompletion.eval_of, map_zero, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    pow_one] at h1
  have hle : (Ideal.span {((3 : ℕ) : ℤ)} • ⊤ : Submodule ℤ (ZMod 3)) ≤ ⊥ := by
    rw [Submodule.smul_le]
    intro r hr m _
    rw [Submodule.mem_bot, zsmul_eq_mul,
      (ZMod.intCast_zmod_eq_zero_iff_dvd r 3).mpr (Ideal.mem_span_singleton.mp hr), zero_mul]
  exact one_ne_zero ((Submodule.mem_bot ℤ).mp (hle h1))

/-- The `{2}`-adic completion of `ℤ/3` is `0`. -/
theorem subsingleton_tAdicCompletion_two_zmod_three :
    Subsingleton (TAdicCompletion {2} (ZMod 3)) := by
  refine ⟨fun f g => funext fun ⟨p, hp, hpT⟩ => ?_⟩
  rw [Set.mem_singleton_iff] at hpT
  subst hpT
  exact @Subsingleton.elim _ subsingleton_pAdicCompletion_two_zmod_three _ _

/-- The `{3}`-adic completion of `ℤ/3` is nonzero. -/
theorem nontrivial_tAdicCompletion_three_zmod_three :
    Nontrivial (TAdicCompletion {3} (ZMod 3)) :=
  ⟨⟨fun _ => AdicCompletion.of _ _ 1, 0, fun h =>
    pAdicCompletion_three_zmod_three_of_one_ne_zero
      (congrFun h ⟨3, Nat.prime_three, Set.mem_singleton 3⟩)⟩⟩

/-- `Ẑ_∅` is the zero ring, the empty product. -/
theorem subsingleton_prodPrimes_empty : Subsingleton (PadicInt.ProdPrimes ∅) :=
  ⟨fun _ _ => funext fun ⟨p, _, hp⟩ => absurd hp (Set.notMem_empty p)⟩

/-- In `Ẑ_{2} = ℤ_2`, the element `2` is nonzero and not a unit. -/
theorem prodPrimes_two_two_ne_zero_not_isUnit :
    (2 : PadicInt.ProdPrimes {2}) ≠ 0 ∧ ¬ IsUnit (2 : PadicInt.ProdPrimes {2}) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let i : {p : ℕ // p.Prime ∧ p ∈ ({2} : Set ℕ)} := ⟨2, Nat.prime_two, rfl⟩
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h2 : (2 : ℤ_[2]) = 0 := congrFun h i
    exact two_ne_zero h2
  · obtain ⟨u, hu⟩ := h
    have h2 : IsUnit (2 : ℤ_[2]) :=
      ⟨⟨u.val i, u.inv i, congrFun u.val_inv i, congrFun u.inv_val i⟩, congrFun hu i⟩
    exact PadicInt.not_isUnit_iff.mpr ((PadicInt.norm_lt_one_iff_dvd _).mpr ⟨1, by simp⟩) h2

end AddCommGroup.Sanity

