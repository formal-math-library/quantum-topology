import Canon.Lemmas.ComplementaryLemmas.FermatCubic.EtaleRoot
import Canon.Lemmas.RingTheory.RegularLocal.UniqueFactorization
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Filtration

/-!
# Points of the Fermat cubic over a regular local ring of dimension two

Let `O` be a regular local ring of dimension at most two in which `3` is invertible. If
`x³ + y³ + z³ = 0` in `O` and `x`, `y`, `z` have no common factor, then one of them is a unit. So
a point of the Fermat cubic with values in the field of fractions of `O` has values in `O`.

The proof is Fermat's descent. If `x`, `y`, `z` lie in the maximal ideal, then the three factors of
`y³ + z³` are cubes up to units, and their linear relation is a solution of the same kind. Its
entries lie in the maximal ideal too, so those of the first solution lie in the cube of the maximal
ideal, and by induction in all its powers. The roots that are needed exist in étale extensions.
-/

universe u

open IsLocalRing Polynomial

namespace ComplementaryLemmas

section Factor

variable {R : Type*} [CommRing R] [UniqueFactorizationMonoid R]

/-- In a factorial ring that is not a field, let `a` and `b` have no common prime factor. If `a b`
is a cube up to a unit, then so is `a`. -/
theorem exists_associated_cube {a b c : R} (hR : ∃ p : R, Prime p)
    (hab : ∀ p, Prime p → p ∣ a → ¬p ∣ b) (h : Associated (a * b) (c ^ 3)) :
    ∃ d, Associated (d ^ 3) a := by
  classical
  let _ := UniqueFactorizationMonoid.toGCDMonoid R
  obtain ⟨u, hu⟩ := h
  have hgcd : IsUnit (gcd a (b * u)) := by
    by_contra hn
    obtain ⟨p, hp, hpd⟩ : ∃ p, Prime p ∧ p ∣ gcd a (b * u) := by
      by_cases h0 : gcd a (b * u) = 0
      · obtain ⟨p, hp⟩ := hR
        exact ⟨p, hp, h0 ▸ dvd_zero p⟩
      · obtain ⟨p, hp, hpd⟩ := WfDvdMonoid.exists_irreducible_factor hn h0
        exact ⟨p, hp.prime, hpd⟩
    exact hab p hp (hpd.trans (gcd_dvd_left _ _))
      ((Units.dvd_mul_right).1 (hpd.trans (gcd_dvd_right _ _)))
  exact exists_associated_pow_of_mul_eq_pow hgcd (by rw [← mul_assoc, hu])

end Factor

/-- The entries of every solution of `a x³ + b y³ + c z³ = 0` in the maximal ideal of a regular
local ring of dimension at least two that generate an ideal with the maximal ideal as radical lie in
the `j`-th power of the maximal ideal. Here `a`, `b`, `c` and `3` are units, and the ring contains a
primitive third root of unity. -/
def CubicBound (j : ℕ) : Prop :=
  ∀ (O : Type u) [CommRing O] [IsRegularLocalRing O] (ω a b c x y z : O), IsUnit (3 : O) →
    2 ≤ ringKrullDim O → ω ^ 2 + ω + 1 = 0 → IsUnit a → IsUnit b → IsUnit c →
    a * x ^ 3 + b * y ^ 3 + c * z ^ 3 = 0 → x ∈ maximalIdeal O → y ∈ maximalIdeal O →
    z ∈ maximalIdeal O → maximalIdeal O ≤ (Ideal.span {x, y, z}).radical →
    x ∈ maximalIdeal O ^ j ∧ y ∈ maximalIdeal O ^ j ∧ z ∈ maximalIdeal O ^ j

/-- In a regular local ring of dimension at least two no prime element divides generators of an
ideal whose radical is the maximal ideal. -/
theorem not_le_span_prime {O : Type*} [CommRing O] [IsRegularLocalRing O] (h2 : 2 ≤ ringKrullDim O)
    {p : O} (hp : Prime p) {I : Ideal O} (hI : maximalIdeal O ≤ I.radical) :
    ¬I ≤ Ideal.span {p} := by
  intro h
  have hprime : (Ideal.span {p}).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).2 hp
  have hle : maximalIdeal O ≤ Ideal.span {p} := hI.trans (hprime.radical_le_iff.2 h)
  have h1 : (maximalIdeal O).height ≤ 1 :=
    (Ideal.height_mono hle).trans (Ideal.height_span_singleton_le_one hp.not_isUnit)
  rw [← maximalIdeal_height_eq_ringKrullDim] at h2
  exact absurd ((WithBot.coe_le_coe.1 h2).trans h1) (by decide)

/-- One step of the descent, for two of the three entries. -/
theorem CubicBound.step {j : ℕ} (ih : CubicBound.{u} j) (O : Type u) [CommRing O]
    [IsRegularLocalRing O] (ω a b c x y z : O) (h3 : IsUnit (3 : O)) (hdim : 2 ≤ ringKrullDim O)
    (hω : ω ^ 2 + ω + 1 = 0) (ha : IsUnit a) (hb : IsUnit b) (hc : IsUnit c)
    (h : a * x ^ 3 + b * y ^ 3 + c * z ^ 3 = 0) (hy : y ∈ maximalIdeal O) (hz : z ∈ maximalIdeal O)
    (hrad : maximalIdeal O ≤ (Ideal.span {x, y, z}).radical) :
    y ∈ maximalIdeal O ^ (3 * j) ∧ z ∈ maximalIdeal O ^ (3 * j) := by
  obtain ⟨b, rfl⟩ := hb
  obtain ⟨c, rfl⟩ := hc
  have hsep : (X ^ 3 - C ((c * b⁻¹ : Oˣ) : O)).Separable :=
    separable_X_pow_sub_C_unit (c * b⁻¹) (by exact_mod_cast h3)
  have hmonic : (X ^ 3 - C ((c * b⁻¹ : Oˣ) : O)).Monic := monic_X_pow_sub_C _ three_ne_zero
  obtain ⟨O', _, _, hreg, hff, hmax, hdim', e, he⟩ := exists_regularLocal_root O _ hmonic hsep
    (by rw [degree_X_pow_sub_C three_pos]; decide)
  have : IsRegularRing O' := IsRegularLocalRing.isRegularRing O'
  have : IsDomain O' := IsRegularLocalRing.isDomain O'
  have : UniqueFactorizationMonoid O' := IsRegularLocalRing.uniqueFactorizationMonoid O'
  let A := algebraMap O O'
  let J : Ideal O' := Ideal.span {A x, A y, A z}
  have hrad' : maximalIdeal O' ≤ J.radical := by
    rw [← hmax]
    refine (Ideal.map_mono hrad).trans ((Ideal.map_radical_le _).trans (le_of_eq ?_))
    rw [Ideal.map_span]
    simp [J, A, Set.image_insert_eq]
  have hdim2 : 2 ≤ ringKrullDim O' := hdim.trans hdim'
  have h3' : IsUnit (3 : O') := map_ofNat A 3 ▸ h3.map A
  have he' : e ^ 3 = A c * A (b⁻¹ : Oˣ) := by
    have : e ^ 3 - A ((c * b⁻¹ : Oˣ) : O) = 0 := by simpa using he
    rw [sub_eq_zero.1 this, Units.val_mul, map_mul]
  have hbb : A b * A (b⁻¹ : Oˣ) = 1 := by rw [← map_mul, Units.mul_inv, map_one]
  have heu : IsUnit e := by
    refine (isUnit_pow_iff three_ne_zero).1 (he' ▸ ?_)
    exact (c.isUnit.map A).mul ((b⁻¹).isUnit.map A)
  have hmem : ∀ s ∈ maximalIdeal O, A s ∈ maximalIdeal O' := fun s hs =>
    hmax ▸ Ideal.mem_map_of_mem _ hs
  obtain ⟨w, hwdef⟩ : ∃ w, w = A ω := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = A y := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = e * A z := ⟨_, rfl⟩
  have hw : w ^ 2 + w + 1 = 0 := by simpa [hwdef] using congrArg A hω
  have htm : t ∈ maximalIdeal O' := ht ▸ Ideal.mul_mem_left _ _ (hmem z hz)
  have hYm : Y ∈ maximalIdeal O' := hY ▸ hmem y hy
  have ht3 : t ^ 3 = e ^ 3 * A z ^ 3 := by rw [ht]; ring
  have h' : A a * A x ^ 3 + A b * Y ^ 3 + A c * A z ^ 3 = 0 := by simpa [hY] using congrArg A h
  have hprod : A b * ((Y + 1 * t) * ((Y + w * t) * (Y + w ^ 2 * t))) = -(A a * A x ^ 3) := by
    linear_combination h' + A b * (Y ^ 2 * t + w * Y * t ^ 2 + (w - 1) * t ^ 3) * hw +
      A b * ht3 + A b * A z ^ 3 * he' + A c * A z ^ 3 * hbb
  have hassoc : Associated ((Y + 1 * t) * ((Y + w * t) * (Y + w ^ 2 * t))) (A x ^ 3) := by
    refine (associated_isUnit_mul_left_iff (b.isUnit.map A)).1 (hprod ▸ ?_)
    exact ((associated_isUnit_mul_left_iff (ha.map A)).2 (Associated.refl _)).neg_left
  have hcop : ∀ p, Prime p → p ∣ t → ¬p ∣ Y := by
    intro p hp hpt hpY
    refine not_le_span_prime hdim2 hp hrad' ?_
    have hpx : p ∣ A x := by
      refine hp.dvd_of_dvd_pow (hassoc.dvd_iff_dvd_right.1 (Dvd.dvd.mul_right ?_ _))
      exact dvd_add hpY (Dvd.dvd.mul_left hpt _)
    have hpz : p ∣ A z := heu.dvd_mul_left.1 (ht ▸ hpt)
    rw [Ideal.span_le]
    rintro _ (rfl | rfl | rfl)
    · exact Ideal.mem_span_singleton.2 hpx
    · exact Ideal.mem_span_singleton.2 (hY ▸ hpY)
    · exact Ideal.mem_span_singleton.2 hpz
  have hpair : ∀ r s : O', IsUnit (r - s) → ∀ p, Prime p → p ∣ Y + r * t → ¬p ∣ Y + s * t := by
    intro r s hrs p hp hr hs
    have hpt : p ∣ t := hrs.dvd_mul_left.1 (by
      have := dvd_sub hr hs
      rwa [show Y + r * t - (Y + s * t) = (r - s) * t by ring] at this)
    exact hcop p hp hpt ((dvd_add_left (Dvd.dvd.mul_left hpt r)).1 hr)
  have hR : ∃ p : O', Prime p := by
    have hne : maximalIdeal O' ≠ ⊥ := by
      intro h0
      rw [← maximalIdeal_height_eq_ringKrullDim, h0, Ideal.height_bot] at hdim2
      exact absurd (WithBot.coe_le_coe.1 hdim2) (by decide)
    obtain ⟨p, -, hp⟩ := Ideal.IsPrime.exists_mem_prime_of_ne_bot inferInstance hne
    exact ⟨p, hp⟩
  have hwu : IsUnit w := IsUnit.of_mul_eq_one (-(w + 1)) (by linear_combination -hw)
  have h1w : IsUnit (1 - w) := by
    refine isUnit_of_dvd_unit ⟨2 + w, ?_⟩ h3'
    linear_combination hw
  have hroot : ∀ r s q : O', IsUnit (r - s) → IsUnit (r - q) →
      Associated ((Y + r * t) * ((Y + s * t) * (Y + q * t))) (A x ^ 3) →
      ∃ d ∈ maximalIdeal O', ∃ u : O', IsUnit u ∧ Y + r * t = u * d ^ 3 := by
    intro r s q hs hq hass
    obtain ⟨d, u, hd⟩ := exists_associated_cube hR (fun p hp hr hsq => by
      rcases hp.dvd_or_dvd hsq with h1 | h1
      · exact hpair r s hs p hp hr h1
      · exact hpair r q hq p hp hr h1) hass
    refine ⟨d, ?_, u, u.isUnit, by rw [← hd, mul_comm]⟩
    have : d ^ 3 * u ∈ maximalIdeal O' := by
      rw [hd]
      exact add_mem hYm (Ideal.mul_mem_left _ _ htm)
    exact Ideal.IsPrime.mem_of_pow_mem inferInstance 3
      (((maximalIdeal O').mul_unit_mem_iff_mem u.isUnit).1 this)
  have h1w2 : IsUnit (1 - w ^ 2) := by
    rw [show 1 - w ^ 2 = (1 - w) * -w ^ 2 by linear_combination (1 - w) * hw]
    exact h1w.mul (hwu.pow 2).neg
  have hww2 : IsUnit (w - w ^ 2) := by
    rw [show w - w ^ 2 = w * (1 - w) by ring]
    exact hwu.mul h1w
  obtain ⟨d₀, hd₀, u₀, hu₀, h₀⟩ := hroot 1 w (w ^ 2) h1w h1w2 hassoc
  obtain ⟨d₁, hd₁, u₁, hu₁, h₁⟩ := hroot w 1 (w ^ 2) (by simpa using h1w.neg) hww2
    (by convert hassoc using 1; ring)
  obtain ⟨d₂, hd₂, u₂, hu₂, h₂⟩ := hroot (w ^ 2) 1 w (by simpa using h1w2.neg)
    (by simpa using hww2.neg) (by convert hassoc using 1; ring)
  have hYt : ∀ I : Ideal O', u₀ * d₀ ^ 3 ∈ I → u₁ * d₁ ^ 3 ∈ I → u₂ * d₂ ^ 3 ∈ I →
      Y ∈ I ∧ A z ∈ I := by
    intro I h0 h1 h2
    refine ⟨(I.unit_mul_mem_iff_mem h3').1 ?_, (I.unit_mul_mem_iff_mem heu).1
      ((I.unit_mul_mem_iff_mem h3').1 ?_)⟩
    · rw [show 3 * Y = u₀ * d₀ ^ 3 + u₁ * d₁ ^ 3 + u₂ * d₂ ^ 3 by
        linear_combination -t * hw + h₀ + h₁ + h₂]
      exact add_mem (add_mem h0 h1) h2
    · rw [← ht, show 3 * t = u₀ * d₀ ^ 3 + w ^ 2 * (u₁ * d₁ ^ 3) + w * (u₂ * d₂ ^ 3) by
        linear_combination (-Y - 2 * (w - 1) * t) * hw + h₀ + w ^ 2 * h₁ + w * h₂]
      exact add_mem (add_mem h0 (I.mul_mem_left _ h1)) (I.mul_mem_left _ h2)
  have hrad2 : maximalIdeal O' ≤ (Ideal.span {d₀, d₁, d₂}).radical := by
    refine hrad'.trans (Ideal.radical_le_radical_iff.2 ?_)
    have hmem0 : u₀ * d₀ ^ 3 ∈ Ideal.span {d₀, d₁, d₂} :=
      Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ (Ideal.subset_span (by simp)) 3 three_pos)
    have hmem1 : u₁ * d₁ ^ 3 ∈ Ideal.span {d₀, d₁, d₂} :=
      Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ (Ideal.subset_span (by simp)) 3 three_pos)
    have hmem2 : u₂ * d₂ ^ 3 ∈ Ideal.span {d₀, d₁, d₂} :=
      Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ (Ideal.subset_span (by simp)) 3 three_pos)
    obtain ⟨hYI, hzI⟩ := hYt _ hmem0 hmem1 hmem2
    rw [Ideal.span_le]
    rintro _ (rfl | rfl | rfl)
    · refine ⟨3, Ideal.mem_of_dvd _ hassoc.dvd (Ideal.mul_mem_right _ _ ?_)⟩
      rwa [h₀]
    · exact Ideal.le_radical (hY ▸ hYI)
    · exact Ideal.le_radical hzI
  obtain ⟨g₀, g₁, g₂⟩ := ih O' w u₀ (w * u₁) (w ^ 2 * u₂) d₀ d₁ d₂ h3' hdim2 hw hu₀ (hwu.mul hu₁)
    ((hwu.pow 2).mul hu₂) (by
      linear_combination (Y + (w ^ 2 - w + 1) * t) * hw - h₀ - w * h₁ - w ^ 2 * h₂)
      hd₀ hd₁ hd₂ hrad2
  have hcube : ∀ u d : O', d ∈ maximalIdeal O' ^ j → u * d ^ 3 ∈ maximalIdeal O' ^ (3 * j) := by
    intro u d hd
    rw [mul_comm 3 j, pow_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow hd 3)
  obtain ⟨hY', hz'⟩ := hYt _ (hcube u₀ d₀ g₀) (hcube u₁ d₁ g₁) (hcube u₂ d₂ g₂)
  rw [← hmax, ← Ideal.map_pow] at hY' hz'
  rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := O') (maximalIdeal O ^ (3 * j))]
  exact ⟨Ideal.mem_comap.2 (hY ▸ hY'), hz'⟩

/-- The entries of a solution lie in every power of the maximal ideal. -/
theorem cubicBound (j : ℕ) : CubicBound.{u} j := by
  induction j with
  | zero => exact fun O _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => by simp
  | succ j ih =>
    intro O _ _ ω a b c x y z h3 hdim hω ha hb hc h hx hy hz hrad
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simpa using ⟨hx, hy, hz⟩
    have hle : maximalIdeal O ^ (3 * j) ≤ maximalIdeal O ^ (j + 1) :=
      Ideal.pow_le_pow_right (by lia)
    obtain ⟨h1, h2⟩ := ih.step O ω a b c x y z h3 hdim hω ha hb hc h hy hz hrad
    obtain ⟨h4, -⟩ := ih.step O ω b a c y x z h3 hdim hω hb ha hc (by rw [← h]; ring) hx hz
      (by rwa [Set.insert_comm])
    exact ⟨hle h4, hle h1, hle h2⟩

/-- **Points of the Fermat cubic with values in a regular local ring of dimension at most two.** Let
`x³ + y³ + z³ = 0` in such a ring with `3` invertible. If every common divisor of `x`, `y`, `z` is a
unit, then one of the three is a unit. -/
theorem isUnit_or_of_cubic (O : Type u) [CommRing O] [IsRegularLocalRing O] (h3 : IsUnit (3 : O))
    (hdim : ringKrullDim O ≤ 2) {x y z : O} (h : x ^ 3 + y ^ 3 + z ^ 3 = 0)
    (hxyz : ∀ d, d ∣ x → d ∣ y → d ∣ z → IsUnit d) : IsUnit x ∨ IsUnit y ∨ IsUnit z := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hx, hy, hz⟩ := hcon
  have : IsRegularRing O := IsRegularLocalRing.isRegularRing O
  have : IsDomain O := IsRegularLocalRing.isDomain O
  have : UniqueFactorizationMonoid O := IsRegularLocalRing.uniqueFactorizationMonoid O
  have h000 : ¬(x = 0 ∧ y = 0 ∧ z = 0) := fun ⟨h1, h2, h3⟩ =>
    not_isUnit_zero (hxyz 0 (by rw [h1]) (by rw [h2]) (by rw [h3]))
  have hprime : ∀ P : Ideal O, P.IsPrime → Ideal.span {x, y, z} ≤ P → 2 ≤ P.height := by
    intro P hP hle
    have hx' : x ∈ P := hle (Ideal.subset_span (by simp))
    have hy' : y ∈ P := hle (Ideal.subset_span (by simp))
    have hz' : z ∈ P := hle (Ideal.subset_span (by simp))
    have hne : P ≠ ⊥ := by
      rintro rfl
      exact h000 ⟨hx', hy', hz'⟩
    obtain ⟨p, hpP, hp⟩ := hP.exists_mem_prime_of_ne_bot hne
    have hpp : (Ideal.span {p}).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).2 hp
    have hlt : Ideal.span {p} < P := by
      refine lt_of_le_of_ne (by simpa [Ideal.span_le] using hpP) fun heq => hp.not_isUnit ?_
      rw [← heq] at hx' hy' hz'
      exact hxyz p (Ideal.mem_span_singleton.1 hx') (Ideal.mem_span_singleton.1 hy')
        (Ideal.mem_span_singleton.1 hz')
    have hbot : (⊥ : Ideal O) < Ideal.span {p} := by
      rw [bot_lt_iff_ne_bot, Ne, Ideal.span_singleton_eq_bot]
      exact hp.ne_zero
    have h1 := Ideal.height_add_one_le_of_lt_of_isPrime hbot
    have h2 := Ideal.height_add_one_le_of_lt_of_isPrime hlt
    rw [Ideal.height_bot, zero_add] at h1
    calc (2 : ℕ∞) = 1 + 1 := by norm_num
      _ ≤ (Ideal.span {p}).height + 1 := by gcongr
      _ ≤ P.height := h2
  have hxyzm : Ideal.span {x, y, z} ≤ maximalIdeal O := by
    rw [Ideal.span_le]
    rintro _ (rfl | rfl | rfl)
    exacts [hx, hy, hz]
  have h2 : 2 ≤ ringKrullDim O := by
    rw [← maximalIdeal_height_eq_ringKrullDim]
    exact WithBot.coe_le_coe.2 (hprime _ inferInstance hxyzm)
  have hrad : maximalIdeal O ≤ (Ideal.span {x, y, z}).radical := by
    rw [Ideal.radical_eq_sInf]
    refine le_sInf fun P ⟨hle, hP⟩ => ?_
    have hPm : P ≤ maximalIdeal O := le_maximalIdeal hP.ne_top
    by_contra hcon
    have hlt : P < maximalIdeal O := lt_of_le_of_ne hPm fun heq => hcon heq.ge
    have h3 := Ideal.height_add_one_le_of_lt_of_isPrime hlt
    have h4 : (maximalIdeal O).height ≤ 2 := by
      rw [← maximalIdeal_height_eq_ringKrullDim] at hdim
      exact WithBot.coe_le_coe.1 hdim
    have h5 : (2 : ℕ∞) + 1 ≤ 2 := le_trans (by gcongr; exact hprime P hP hle) (h3.trans h4)
    exact absurd h5 (by decide)
  obtain ⟨v, hv⟩ := h3
  have hder : derivative (X ^ 2 + X + 1 : O[X]) = 2 * X + 1 := by
    simp only [derivative_add, derivative_X_sq, derivative_X, derivative_one, map_ofNat, add_zero]
  have hv1 : C ((v⁻¹ : Oˣ) : O) * 3 = 1 := by
    rw [← map_ofNat C 3, ← hv, ← C_mul, Units.inv_mul, C_1]
  have hsep : (X ^ 2 + X + 1 : O[X]).Separable := by
    refine ⟨C ((v⁻¹ : Oˣ) : O) * 4, C ((v⁻¹ : Oˣ) : O) * -(2 * X + 1), ?_⟩
    rw [hder]
    linear_combination hv1
  have hdeg : (X ^ 2 + X + 1 : O[X]).natDegree = 2 := by compute_degree!
  have hmonic : (X ^ 2 + X + 1 : O[X]).Monic := by monicity!
  obtain ⟨O', _, _, hreg, hff, hmax, hdim', e, he⟩ := exists_regularLocal_root O _ hmonic hsep
    (by rw [degree_eq_natDegree hmonic.ne_zero, hdeg]; decide)
  let A := algebraMap O O'
  have hmem : ∀ s ∈ maximalIdeal O, A s ∈ maximalIdeal O' := fun s hs =>
    hmax ▸ Ideal.mem_map_of_mem _ hs
  have hrad' : maximalIdeal O' ≤ (Ideal.span {A x, A y, A z}).radical := by
    rw [← hmax]
    refine (Ideal.map_mono hrad).trans ((Ideal.map_radical_le _).trans (le_of_eq ?_))
    rw [Ideal.map_span]
    simp [A, Set.image_insert_eq]
  have hpow (j : ℕ) :
      x ∈ maximalIdeal O ^ j ∧ y ∈ maximalIdeal O ^ j ∧ z ∈ maximalIdeal O ^ j := by
    have := cubicBound j O' e 1 1 1 (A x) (A y) (A z)
      (map_ofNat A 3 ▸ (hv ▸ v.isUnit : IsUnit (3 : O)).map A) (h2.trans hdim') (by simpa using he)
      isUnit_one isUnit_one isUnit_one (by simpa using congrArg A h) (hmem x hx) (hmem y hy)
      (hmem z hz) hrad'
    rw [← hmax, ← Ideal.map_pow] at this
    rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := O') (maximalIdeal O ^ j)]
    exact this
  have hbot := Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal O) Ideal.IsPrime.ne_top'
  refine h000 ⟨?_, ?_, ?_⟩
  · rw [← Ideal.mem_bot, ← hbot, Ideal.mem_iInf]
    exact fun j => (hpow j).1
  · rw [← Ideal.mem_bot, ← hbot, Ideal.mem_iInf]
    exact fun j => (hpow j).2.1
  · rw [← Ideal.mem_bot, ← hbot, Ideal.mem_iInf]
    exact fun j => (hpow j).2.2

end ComplementaryLemmas
