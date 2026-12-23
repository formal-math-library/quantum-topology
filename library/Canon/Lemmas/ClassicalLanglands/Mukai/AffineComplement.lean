import Mathlib.Algebra.BigOperators.Associated
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Ideal

/-!
# The complement of an affine open is a Cartier divisor

Let `Spec C → Spec B` be an open immersion with complement `V(J)`, `B` a Noetherian domain whose
local rings are factorial. Every minimal prime `p` over `J` has height one: otherwise every element
of `C` would be defined at `p`, although `J` generates the unit ideal of `C`. So the radical of `J`
is locally principal. This gives the line bundle with finite `K(L)` on an abelian variety, from
the complement of any affine open.

The open immersion enters only through `φ : B →+* C` being injective, `J C = C` and every element
of `C` being carried into the range of `φ` by a power of every element of `J`.

## Main results

* `Ideal.exists_prime_span_eq_of_mem_minimalPrimes`: purity.
* `Ideal.exists_locally_generator_of_affine_complement`: the local generator.
-/

universe u v

namespace Ideal

variable {O : Type*} [CommRing O] [IsDomain O]

omit [IsDomain O] in
/-- An ideal containing a power of a maximal ideal, in a factorial ring, lies in no proper
principal ideal, unless the maximal ideal is principal. -/
theorem isUnit_of_pow_le_span_singleton [UniqueFactorizationMonoid O] {m : Ideal O} [m.IsMaximal]
    (hm : ∀ π : O, Prime π → m ≠ span {π}) {n : ℕ} {b : O} (hb0 : b ≠ 0)
    (h : m ^ n ≤ span {b}) : IsUnit b := by
  by_contra hb
  obtain ⟨π, hπ, hπb⟩ := WfDvdMonoid.exists_irreducible_factor hb hb0
  have hπ' : Prime π := UniqueFactorizationMonoid.irreducible_iff_prime.1 hπ
  have hP : (span {π}).IsPrime := (span_singleton_prime hπ'.ne_zero).2 hπ'
  exact hm π hπ' (IsMaximal.eq_of_le ‹_› hP.ne_top
    (hP.le_of_pow_le (h.trans (span_singleton_le_span_singleton.2 hπb))))

/-- An intersection of principal primes of a factorial ring is principal. -/
theorem exists_span_eq_finset_inf [UniqueFactorizationMonoid O] {ι : Type*}
    (s : Finset ι) (π : ι → O) (hπ : ∀ i ∈ s, Prime (π i)) :
    ∃ g : O, g ≠ 0 ∧ span {g} = s.inf fun i => span {π i} := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | insert i s hi ih =>
    obtain ⟨g, hg0, hg⟩ := ih fun j hj => hπ j (Finset.mem_insert_of_mem hj)
    rw [Finset.inf_insert, ← hg]
    by_cases hd : π i ∣ g
    · exact ⟨g, hg0, le_antisymm (le_inf (span_singleton_le_span_singleton.2 hd) le_rfl)
        inf_le_right⟩
    · refine ⟨π i * g, mul_ne_zero (hπ i (Finset.mem_insert_self ..)).ne_zero hg0,
        le_antisymm (le_inf (span_singleton_le_span_singleton.2 (dvd_mul_right _ _))
          (span_singleton_le_span_singleton.2 (dvd_mul_left _ _))) ?_⟩
      rintro y ⟨hy₁, hy₂⟩
      obtain ⟨c, rfl⟩ := mem_span_singleton.1 hy₂
      obtain ⟨d, rfl⟩ := ((hπ i (Finset.mem_insert_self ..)).dvd_or_dvd
        (mem_span_singleton.1 hy₁)).resolve_left hd
      exact mem_span_singleton.2 ⟨d, by ring⟩

variable {B : Type u} [CommRing B] [IsDomain B] [IsNoetherianRing B] {C : Type v} [CommRing C]
  [IsDomain C] {φ : B →+* C} (hφ : Function.Injective φ) {J : Ideal B}
  (htop : J.map φ = ⊤) (hdenom : ∀ c : C, ∀ j ∈ J, ∃ n : ℕ, φ j ^ n * c ∈ φ.range)

include hφ htop hdenom in
/-- **Purity**: at a minimal prime over the ideal of the complement of an affine open, a factorial
local ring has principal maximal ideal. -/
theorem exists_prime_span_eq_of_mem_minimalPrimes {p : Ideal B} (hp : p ∈ J.minimalPrimes)
    (O : Type*) [CommRing O] [IsDomain O] [UniqueFactorizationMonoid O] [Algebra B O] [p.IsPrime]
    [IsLocalization.AtPrime O p] :
    ∃ π : O, Prime π ∧ p.map (algebraMap B O) = span {π} := by
  classical
  by_contra! hne
  have : IsLocalRing O := IsLocalization.AtPrime.isLocalRing O p
  set m := p.map (algebraMap B O) with hm
  have : m.IsMaximal := by
    rw [hm, IsLocalization.AtPrime.map_eq_maximalIdeal p O]
    exact IsLocalRing.maximalIdeal.isMaximal O
  have hinj : Function.Injective (algebraMap B O) :=
    IsLocalization.injective O p.primeCompl_le_nonZeroDivisors
  have hJ : J ≠ ⊥ := fun h => by simp [h, bot_ne_top] at htop
  obtain ⟨f, hf, hf0⟩ := J.ne_bot_iff.1 hJ
  -- every element of `C` is defined at `p`
  have hdef : ∀ c : C, ∃ s ∉ p, ∃ b : B, φ s * c = φ b := by
    intro c
    obtain ⟨n, a, ha⟩ := hdenom c f hf
    obtain ⟨a', b', w, hco, ha', hb'⟩ := UniqueFactorizationMonoid.exists_reduced_factors'
      (algebraMap B O a) (algebraMap B O (f ^ n))
      ((map_ne_zero_iff _ hinj).2 (pow_ne_zero n hf0))
    have hw0 : w ≠ 0 := fun h => pow_ne_zero n hf0 (hinj (by rw [← hb', h, zero_mul, map_zero]))
    have hb0 : b' ≠ 0 := fun h => pow_ne_zero n hf0 (hinj (by rw [← hb', h, mul_zero, map_zero]))
    have hJle : J.map (algebraMap B O) ≤ (span {b'}).radical := by
      refine map_le_iff_le_comap.2 fun j hj => ?_
      obtain ⟨k, e, he⟩ := hdenom c j hj
      refine ⟨k, ?_⟩
      have h1 : j ^ k * a = f ^ n * e := hφ (by
        simp only [map_mul, map_pow, ha, he]; ring)
      have h2 := congrArg (algebraMap B O) h1
      rw [map_mul, map_mul, ← ha', ← hb', map_pow] at h2
      have h3 : algebraMap B O j ^ k * a' = b' * algebraMap B O e :=
        mul_left_cancel₀ hw0 (by linear_combination h2)
      exact mem_span_singleton.2
        (hco.symm.dvd_of_dvd_mul_right ⟨_, h3⟩)
    have hmle : m ≤ (span {b'}).radical := by
      rw [hm, ← IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes O p J hp]
      exact (radical_mono hJle).trans (radical_idem _).le
    have : IsNoetherianRing O := IsLocalization.isNoetherianRing p.primeCompl O inferInstance
    obtain ⟨N, hN⟩ := exists_pow_le_of_le_radical_of_fg hmle m.fg_of_isNoetherianRing
    obtain ⟨b'', hb''⟩ := (isUnit_of_pow_le_span_singleton hne hb0 hN).exists_left_inv
    obtain ⟨⟨b, s⟩, hbs⟩ := IsLocalization.surj p.primeCompl (b'' * a')
    refine ⟨s, s.2, b, ?_⟩
    have h1 : (s : B) * a = f ^ n * b := hinj (by
      dsimp only at hbs
      simp only [map_mul, ← ha', ← hb', ← hbs]
      linear_combination (-(w * a' * algebraMap B O s)) * hb'')
    refine mul_left_cancel₀ ((map_ne_zero_iff φ hφ).2 (pow_ne_zero n hf0)) ?_
    have h2 := congrArg φ h1
    rw [map_mul, map_mul, ha] at h2
    simp only [map_pow] at h2 ⊢
    linear_combination h2
  -- so `J` would meet the complement of `p`
  let I : Ideal C :=
    { carrier := {c | ∃ s ∉ p, ∀ d : C, ∃ t ∉ p, ∃ b ∈ J, φ (t * s) * (d * c) = φ b}
      zero_mem' := ⟨1, one_notMem p, fun d => ⟨1, one_notMem p, 0, zero_mem J, by simp⟩⟩
      add_mem' := by
        rintro c c' ⟨s, hs, h⟩ ⟨s', hs', h'⟩
        refine ⟨s * s', p.primeCompl.mul_mem hs hs', fun d => ?_⟩
        obtain ⟨t, ht, b, hb, e⟩ := h d
        obtain ⟨t', ht', b', hb', e'⟩ := h' d
        refine ⟨t * t', p.primeCompl.mul_mem ht ht', t' * s' * b + t * s * b',
          add_mem (J.mul_mem_left _ hb) (J.mul_mem_left _ hb'), ?_⟩
        simp only [map_mul, map_add] at e e' ⊢
        linear_combination (φ t' * φ s') * e + (φ t * φ s) * e'
      smul_mem' := by
        rintro a c ⟨s, hs, h⟩
        refine ⟨s, hs, fun d => ?_⟩
        obtain ⟨t, ht, b, hb, e⟩ := h (d * a)
        exact ⟨t, ht, b, hb, by rw [smul_eq_mul, ← e]; ring⟩ }
  have hI : J.map φ ≤ I := map_le_iff_le_comap.2 fun j hj =>
    ⟨1, one_notMem p, fun d => by
      obtain ⟨t, ht, b, hb⟩ := hdef d
      exact ⟨t, ht, b * j, J.mul_mem_left _ hj, by rw [map_mul, map_mul, ← hb]; simp; ring⟩⟩
  obtain ⟨s, hs, h⟩ := hI (htop ▸ Submodule.mem_top (x := (1 : C)))
  obtain ⟨t, ht, b, hb, e⟩ := h 1
  rw [one_mul, mul_one] at e
  exact (p.primeCompl.mul_mem ht hs) (hp.le (hφ e ▸ hb))

include hφ htop hdenom in
/-- The radical of the ideal of the complement of an affine open is generated by one element near
each prime at which the local ring is factorial, if the same holds at all primes. -/
theorem exists_locally_generator_of_affine_complement
    (hufd : ∀ (q : Ideal B) [q.IsPrime], UniqueFactorizationMonoid (Localization.AtPrime q))
    (q : Ideal B) [q.IsPrime] :
    ∃ g ∉ q, ∃ f ∈ J.radical, f ≠ 0 ∧ ∀ x ∈ J.radical, ∃ c, g * x = c * f := by
  classical
  let O := Localization.AtPrime q
  have := hufd q
  have : IsDomain O := IsLocalization.isDomain_localization q.primeCompl_le_nonZeroDivisors
  have hinj : Function.Injective (algebraMap B O) :=
    IsLocalization.injective O q.primeCompl_le_nonZeroDivisors
  have : IsNoetherianRing O := IsLocalization.isNoetherianRing q.primeCompl O inferInstance
  -- the minimal primes over `J` in the local ring at `q` are principal
  have hprin : ∀ P ∈ (J.radical.map (algebraMap B O)).minimalPrimes,
      ∃ π : O, Prime π ∧ P = span {π} := by
    intro P hP
    rw [IsLocalization.minimalPrimes_map q.primeCompl O, radical_minimalPrimes] at hP
    set p := P.under B with hp
    have hpJ : p ∈ J.minimalPrimes := hP
    have : p.IsPrime := hpJ.isPrime
    have hPp : P = p.map (algebraMap B O) := (IsLocalization.map_under q.primeCompl O P).symm
    have hdisj : Disjoint (q.primeCompl : Set B) (p : Set B) := by
      refine (IsLocalization.disjoint_under_iff q.primeCompl O P).2 fun h => ?_
      exact hpJ.isPrime.ne_top (by rw [hp, h]; exact comap_top)
    have : P.IsPrime := hPp ▸ IsLocalization.isPrime_of_isPrime_disjoint q.primeCompl O p ‹_› hdisj
    have := hufd p
    have : IsDomain (Localization.AtPrime p) :=
      IsLocalization.isDomain_localization p.primeCompl_le_nonZeroDivisors
    obtain ⟨π, hπ, hpπ⟩ := exists_prime_span_eq_of_mem_minimalPrimes hφ htop hdenom hpJ
      (Localization.AtPrime p)
    -- `P` is a non-zero prime; a prime element in it spans it
    have hP0 : P ≠ ⊥ := fun h => hπ.ne_zero <| by
      have : p = ⊥ := by rw [hp, h]; exact comap_bot_of_injective _ hinj
      exact span_singleton_eq_bot.1 (hpπ.symm.trans ((map_eq_bot_iff_of_injective
        (IsLocalization.injective _ p.primeCompl_le_nonZeroDivisors)).2 this))
    obtain ⟨ρ, hρP, hρ⟩ := IsPrime.exists_mem_prime_of_ne_bot ‹P.IsPrime› hP0
    have hρprime : (span {ρ}).IsPrime := (span_singleton_prime hρ.ne_zero).2 hρ
    refine ⟨ρ, hρ, le_antisymm ?_ ((span_singleton_le_iff_mem _).2 hρP)⟩
    -- the contraction of `(ρ)` is a non-zero prime inside `p`, whose only such prime is `p`
    let r := (span {ρ}).comap (algebraMap B O)
    have hrp : r ≤ p := comap_mono ((span_singleton_le_iff_mem _).2 hρP)
    have hr0 : r ≠ ⊥ := fun h => hρ.ne_zero <| span_singleton_eq_bot.1 <| by
      rw [← IsLocalization.map_under q.primeCompl O (span {ρ}), show (span {ρ}).under B = ⊥ from h,
        map_bot]
    have hrdisj : Disjoint (p.primeCompl : Set B) (r : Set B) :=
      Set.disjoint_left.2 fun x hx hxr => hx (hrp hxr)
    have : r.IsPrime := IsPrime.comap _
    have hr' : (r.map (algebraMap B (Localization.AtPrime p))).IsPrime :=
      IsLocalization.isPrime_of_isPrime_disjoint p.primeCompl _ r ‹_› hrdisj
    have hle : r.map (algebraMap B (Localization.AtPrime p)) ≤ span {π} :=
      hpπ ▸ map_mono hrp
    have hne : r.map (algebraMap B (Localization.AtPrime p)) ≠ ⊥ := fun h => hr0 <| by
      rw [← IsLocalization.under_map_of_isPrime_disjoint p.primeCompl (Localization.AtPrime p)
        (show r.IsPrime from inferInstance) hrdisj, h]
      exact comap_bot_of_injective _
        (IsLocalization.injective _ p.primeCompl_le_nonZeroDivisors)
    obtain ⟨σ, hσ, hσ'⟩ := IsPrime.exists_mem_prime_of_ne_bot hr' hne
    have hσπ : span {π} ≤ span {σ} := span_singleton_le_span_singleton.2
      ((hπ.associated_of_dvd hσ' (mem_span_singleton.1 (hle hσ))).symm.dvd)
    have hrp' : p ≤ r := by
      have := comap_mono (f := algebraMap B (Localization.AtPrime p))
        (hpπ.le.trans (hσπ.trans ((span_singleton_le_iff_mem _).2 hσ)))
      rw [← Ideal.under_def, ← Ideal.under_def, IsLocalization.under_map_of_isPrime_disjoint
        p.primeCompl (Localization.AtPrime p) (show r.IsPrime from inferInstance) hrdisj] at this
      exact le_comap_map.trans this
    rw [hPp]
    exact map_le_iff_le_comap.2 hrp'
  have hfin : (J.radical.map (algebraMap B O)).minimalPrimes.Finite :=
    finite_minimalPrimes_of_isNoetherianRing O _
  choose! π hπ hPπ using hprin
  obtain ⟨G, hG0, hG⟩ := exists_span_eq_finset_inf hfin.toFinset π
    fun P hP => hπ P (hfin.mem_toFinset.1 hP)
  have hJG : J.radical.map (algebraMap B O) = span {G} := by
    have hrad : (J.radical.map (algebraMap B O)).radical = J.radical.map (algebraMap B O) := by
      rw [← IsLocalization.map_radical q.primeCompl, radical_idem]
    conv_lhs => rw [← hrad, ← sInf_minimalPrimes, sInf_eq_iInf]
    rw [hG, Finset.inf_eq_iInf]
    simp only [Set.Finite.mem_toFinset]
    exact iInf_congr fun P => iInf_congr fun hP => hPπ P hP
  obtain ⟨⟨⟨f, hf⟩, u⟩, hu⟩ := (IsLocalization.mem_map_algebraMap_iff q.primeCompl O).1
    (hJG ▸ mem_span_singleton_self G : G ∈ J.radical.map (algebraMap B O))
  dsimp only at hu
  have hf0 : f ≠ 0 := fun h => hG0 <| by
    rw [h, map_zero] at hu
    exact ((IsLocalization.map_units O u).mul_left_eq_zero).1 hu
  have hgen : ∀ x ∈ J.radical, ∃ g ∉ q, ∃ c, g * x = c * f := by
    intro x hx
    obtain ⟨e, he⟩ := mem_span_singleton'.1 (hJG ▸ mem_map_of_mem _ hx : algebraMap B O x ∈ span {G})
    obtain ⟨⟨d, v⟩, hv⟩ := IsLocalization.surj q.primeCompl e
    refine ⟨u * v, (u * v).2, d, hinj ?_⟩
    dsimp only at hu hv
    simp only [map_mul, ← he, ← hu, ← hv]
    ring
  obtain ⟨t, ht⟩ := J.radical.fg_of_isNoetherianRing
  choose g hg hgc using fun x : t => hgen x (ht ▸ subset_span x.2)
  refine ⟨∏ x, g x, q.primeCompl.prod_mem fun x _ => hg x, f, hf, hf0, fun x hx => ?_⟩
  suffices J.radical ≤ Submodule.comap (LinearMap.mulLeft B (∏ x, g x)) (span {f}) by
    obtain ⟨c, hc⟩ := mem_span_singleton'.1 (this hx)
    exact ⟨c, hc.symm⟩
  rw [← ht, Submodule.span_le]
  intro y hy
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem g (Finset.mem_univ ⟨y, hy⟩)
  obtain ⟨d, hd⟩ := hgc ⟨y, hy⟩
  exact mem_span_singleton'.2 ⟨c * d, by
    rw [LinearMap.mulLeft_apply, hc, mul_assoc c d, ← hd]; ring⟩

end Ideal
