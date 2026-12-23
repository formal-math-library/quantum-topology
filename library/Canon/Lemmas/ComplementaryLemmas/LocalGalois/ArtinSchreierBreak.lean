import Canon.Lemmas.ComplementaryLemmas.LocalGalois.FixedRing
import Canon.Lemmas.ComplementaryLemmas.LocalGalois.Herbrand

/-!
# The ramification break of an Artin–Schreier extension

Let a finite group `N` act on a discrete valuation ring `C` of characteristic `p`, with trivial
action on the residue field, and let `t ∈ C` be such that `N` acts on `y = t⁻¹` by `y ↦ y + i`,
`i ∈ 𝔽_p`. If `y` has a pole of order `s` in the field of invariants of the stabiliser `H` of `y`,
with `s` prime to `p`, then `N^s H = N` and `N^w ⊆ H` for `w > s`.
-/

open Set Ideal IsLocalRing

namespace ComplementaryLemmas.LocalGalois

section Break

variable {B N : Type*} [CommRing B] [Group N] [Finite N] [MulSemiringAction N B] (P : Ideal B)

/-- If `N_s` is the whole group, so is `N^s`. -/
theorem upperRamificationGroup_eq_top_of_lower {s : ℕ} (hs : ramificationGroup N P s = ⊤) :
    upperRamificationGroup N P s = ⊤ ∧
      ∀ w : ℝ, s < w → upperRamificationGroup N P w ≤ ramificationGroup N P (s + 1) := by
  have hle : ∀ k : ℤ, k ≤ s → ramificationGroup N P k = ⊤ := fun k hk =>
    top_le_iff.1 (hs ▸ antitone_ramificationGroup P hk)
  have hs1 : (-1 : ℝ) ≤ s := by linarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)]
  have h1 : herbrandFun N P s = s := by
    have h := herbrandFun_sub_eq (G := N) P hs1 (n := Nat.card N) fun t ht => by
      rw [lowerRamificationGroup, hle _ (Int.ceil_le.2 (by simpa using ht.2)), Subgroup.card_top]
    rw [herbrandFun_neg_one, hle 0 (by positivity), Subgroup.card_top,
      div_self (Nat.cast_ne_zero.2 Nat.card_pos.ne'), mul_one] at h
    linarith
  refine ⟨?_, fun w hw => ?_⟩
  · rw [← h1, upperRamificationGroup_herbrandFun P hs1, lowerRamificationGroup,
      hle _ (Int.ceil_le.2 (by simp))]
  · obtain ⟨u, hu, rfl⟩ := exists_herbrandFun_eq (G := N) P (hs1.trans hw.le)
    rw [upperRamificationGroup_herbrandFun P hu]
    refine antitone_ramificationGroup P (Int.add_one_le_iff.2 (Int.lt_ceil.2 ?_))
    rw [← (strictMono_herbrandFun (G := N) P).lt_iff_lt, Int.cast_natCast, h1]
    exact hw

/-- If `N_0 = N` and the subgroup `N'` contains `N_1`, then `N^v = N'^(e v)` for `v > 0`, with `e`
the index of `N'`. -/
theorem map_subtype_upperRamificationGroup (h0 : ramificationGroup N P 0 = ⊤) {N' : Subgroup N}
    (h1 : ramificationGroup N P 1 ≤ N') {v : ℝ} (hv : 0 < v) :
    (upperRamificationGroup N' P (N'.index * v)).map N'.subtype = upperRamificationGroup N P v := by
  have h2 : ∀ k, ramificationGroup N' P k = (ramificationGroup N P k).subgroupOf N' := fun k => rfl
  have hle : ∀ k : ℤ, 0 < k → ramificationGroup N P k ≤ N' := fun k hk =>
    (antitone_ramificationGroup P (by omega)).trans h1
  have h3 : ∀ u : ℝ, 0 ≤ u → herbrandFun N' P u = N'.index * herbrandFun N P u := by
    intro u hu
    rw [herbrandFun, herbrandFun, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_Ioo_of_le hu fun t ht => ?_
    have hc : (N'.index : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N'.index_ne_zero_of_finite
    simp only [lowerRamificationGroup]
    rw [h2, h2, h0, Subgroup.top_subgroupOf, Subgroup.card_top, Subgroup.card_top,
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe (hle _ (Int.ceil_pos.2 ht.1))).toEquiv,
      ← N'.card_mul_index, Nat.cast_mul, mul_comm (Nat.card N' : ℝ), mul_div_assoc',
      mul_div_mul_left _ _ hc]
  obtain ⟨u, hu, rfl⟩ := exists_herbrandFun_eq (G := N) P (by linarith : -1 ≤ v)
  have hu0 : 0 < u := by
    rwa [← (strictMono_herbrandFun (G := N) P).lt_iff_lt, herbrandFun_zero]
  rw [← h3 u hu0.le, upperRamificationGroup_herbrandFun P hu,
    upperRamificationGroup_herbrandFun P hu, lowerRamificationGroup, lowerRamificationGroup, h2,
    Subgroup.subgroupOf_map_subtype, inf_eq_left.2 (hle _ (Int.ceil_pos.2 hu0))]

end Break

section Lower

variable {B N : Type*} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [Group N]
  [MulSemiringAction N B] {ϖ t : B} {s : ℕ}

/-- Let `ϖ` be a uniformiser and `t` an element of order `s`. If `ϖ t` divides `n ϖ - ϖ` for `n ∈ N`
and every residue class contains an element fixed by `N`, then `N_s = N`. -/
theorem ramificationGroup_eq_top_of_dvd (hϖ : Irreducible ϖ)
    (ht : Ideal.span {t} = maximalIdeal B ^ s) (hdvd : ∀ n : N, ϖ * t ∣ n • ϖ - ϖ)
    (hfix : ∀ b : B, ∃ c : B, (∀ n : N, n • c = c) ∧ b - c ∈ maximalIdeal B) :
    ramificationGroup N (maximalIdeal B) s = ⊤ := by
  have h1 : ∀ n : N, n • ϖ - ϖ ∈ maximalIdeal B ^ (s + 1) := fun n => by
    rw [pow_succ', ← ht, hϖ.maximalIdeal_eq, Ideal.span_singleton_mul_span_singleton,
      Ideal.mem_span_singleton]
    exact hdvd n
  have h2 : ∀ j : ℕ, j ≤ s + 1 → ∀ (n : N) (b : B), n • b - b ∈ maximalIdeal B ^ j := by
    intro j
    induction j with
    | zero => exact fun _ n b => by rw [pow_zero, Ideal.one_eq_top]; trivial
    | succ j ih =>
      intro hj n b
      obtain ⟨c, hc, hbc⟩ := hfix b
      rw [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton] at hbc
      obtain ⟨d, hd⟩ := hbc
      have h3 : n • b - b = (n • ϖ - ϖ) * n • d + ϖ * (n • d - d) := by
        rw [eq_add_of_sub_eq hd, smul_add, smul_mul', hc]
        ring
      rw [h3]
      refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right hj (h1 n))) ?_
      rw [pow_succ']
      exact Ideal.mul_mem_mul (hϖ.maximalIdeal_eq ▸ Ideal.mem_span_singleton_self ϖ)
        (ih (by omega) n d)
  exact top_le_iff.1 fun n _ => h2 (s + 1) le_rfl n

/-- Let `ϖ` be a uniformiser and `t` an element of order `s`. If `n ϖ = (1 + i t)^a ϖ` with `i` and
`a` prime to the characteristic `p`, then `n ∉ N_(s+1)`. -/
theorem natCast_eq_zero_of_mem_ramificationGroup {p : ℕ} [hp : Fact p.Prime] [CharP B p]
    (hϖ : Irreducible ϖ) (ht : Ideal.span {t} = maximalIdeal B ^ s) (hs : 0 < s) {a i : ℕ}
    (ha : a.Coprime p) {n : N} (hn : n • ϖ = (1 + i * t) ^ a * ϖ)
    (hn' : n ∈ ramificationGroup N (maximalIdeal B) (s + 1)) : (i : B) = 0 := by
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [Ideal.span_singleton_eq_bot.2 rfl, eq_comm] at ht
    exact pow_ne_zero s (IsDiscreteValuationRing.not_a_field B) ht
  have htϖ : ϖ ∣ t := by
    rw [← Ideal.mem_span_singleton, ← hϖ.maximalIdeal_eq]
    exact Ideal.pow_le_self hs.ne' (ht ▸ Ideal.mem_span_singleton_self t)
  -- `ϖ t ϖ` divides `n ϖ - ϖ = ϖ t (a i + ⋯)`
  have h1 : n • ϖ - ϖ ∈ maximalIdeal B ^ (s + 2) := hn' ϖ
  obtain ⟨c, hc⟩ := Polynomial.powAddExpansion 1 (i * t) a
  rw [pow_succ, pow_succ, ← ht, hϖ.maximalIdeal_eq, Ideal.span_singleton_mul_span_singleton,
    Ideal.span_singleton_mul_span_singleton, Ideal.mem_span_singleton, hn, hc, one_pow, one_pow,
    show (1 + a * 1 * (i * t) + c * (i * t) ^ 2) * ϖ - ϖ = t * ϖ * (a * i + c * i ^ 2 * t) by ring,
    mul_dvd_mul_iff_left (mul_ne_zero ht0 hϖ.ne_zero), dvd_add_left (htϖ.mul_left _)] at h1
  by_contra hi
  have h2 : ((a * i : ℕ) : ZMod p) ≠ 0 := by
    rw [Nat.cast_mul]
    refine mul_ne_zero (fun h => ?_) fun h => hi ?_
    · rw [ZMod.natCast_eq_zero_iff] at h
      exact hp.out.one_lt.ne' (Nat.eq_one_of_dvd_coprimes ha h dvd_rfl)
    · rw [CharP.cast_eq_zero_iff B p]
      exact (ZMod.natCast_eq_zero_iff _ _).1 h
  have h3 := (isUnit_iff_ne_zero.2 h2).map (ZMod.castHom dvd_rfl B)
  rw [map_natCast, Nat.cast_mul] at h3
  exact hϖ.not_isUnit (isUnit_of_dvd_unit h1 h3)

end Lower

/-- If every residue class of a local ring contains an element fixed by `N`, then `N_0 = N`. -/
theorem ramificationGroup_zero_eq_top {A C N : Type*} [CommRing A] [CommRing C] [IsLocalRing C]
    [Algebra A C] [Group N] [MulSemiringAction N C] [SMulCommClass N A C]
    (hA : ∀ c : C, ∃ a : A, c - algebraMap A C a ∈ maximalIdeal C) :
    ramificationGroup N (maximalIdeal C) 0 = ⊤ := top_le_iff.1 fun n _ c => by
  obtain ⟨a, ha⟩ := hA c
  have h1 : n • (c - algebraMap A C a) ∈ maximalIdeal C := by
    rw [mem_maximalIdeal, mem_nonunits_iff] at ha ⊢
    exact fun h => ha (by simpa using h.map (MulSemiringAction.toRingHom N C n⁻¹))
  rw [smul_sub, smul_algebraMap] at h1
  have h2 := Ideal.sub_mem _ h1 ha
  rw [sub_sub_sub_cancel_right] at h2
  rw [zero_add, Int.toNat_one, pow_one]
  exact h2

section Extension

variable {A C N : Type*} [CommRing A] [CommRing C] [IsDomain C] [IsDiscreteValuationRing C]
  [Algebra A C] [Group N] [Finite N] [MulSemiringAction N C] [FaithfulSMul N C]
  [SMulCommClass N A C]

/-- Let `N` act on `C = A[x]`, with `A` fixed and with the same residue field, perfect of
characteristic `p`. Let `ϖ₁` be fixed by `N` and `N` act on `y = t⁻¹` by translations `y ↦ y + i`,
and let `H` be the stabiliser of `t`. If `ϖ₁` has order `p` and `t` has order `s` over the
invariants of `H`, with `s` prime to `p`, then `N^s H = N` and `N^w ⊆ H` for `w > s`. -/
theorem upperRamificationGroup_artinSchreier [PerfectField (ResidueField C)] {p : ℕ} [Fact p.Prime]
    [CharP C p] (hA : ∀ c : C, ∃ a : A, c - algebraMap A C a ∈ maximalIdeal C) {x : C}
    (hx : Algebra.adjoin A {x} = ⊤) (H : Subgroup N) [H.Normal] {s : ℕ} (hs : 0 < s)
    (hsp : s.Coprime p) {t ϖ₁ : C}
    (ht : Ideal.span {t} = maximalIdeal C ^ (Nat.card H * s))
    (hϖ₁ : Ideal.span {ϖ₁} = maximalIdeal C ^ (Nat.card H * p)) (hfix : ∀ n : N, n • ϖ₁ = ϖ₁)
    (hN : ∀ n : N, ∃ i : ℕ, n • t * (1 + i * t) = t) (hH : ∀ n, n ∈ H ↔ n • t = t) :
    upperRamificationGroup N (maximalIdeal C) s ⊔ H = ⊤ ∧
      ∀ w : ℝ, s < w → upperRamificationGroup N (maximalIdeal C) w ≤ H := by
  let B := FixedPoints.subalgebra A C H
  let : MulSemiringAction N B := MulSemiringAction.compHom B (QuotientGroup.mk' H)
  have hNB : ∀ (n : N) (b : B), ((n • b : B) : C) = n • (b : C) := fun n b => rfl
  have : SMulDistribClass N B C := ⟨fun n b c => smul_mul' n (b : C) c⟩
  have hHf : FaithfulSMul H C := ⟨fun h => Subtype.ext (FaithfulSMul.eq_of_smul_eq_smul h)⟩
  have : IsGaloisGroup H B C :=
    { faithful := hHf, commutes := inferInstance, isInvariant := ⟨fun c hc => ⟨⟨c, hc⟩, rfl⟩⟩ }
  have : FaithfulSMul B C := (faithfulSMul_iff_algebraMap_injective B C).2 Subtype.val_injective
  have : IsDiscreteValuationRing B := isDiscreteValuationRing_of_isInvariant B C H
  have : Algebra.IsIntegral B C := Algebra.IsInvariant.isIntegral B C H
  have : Algebra.FiniteType A C := ⟨⟨{x}, by rw [Finset.coe_singleton, hx]⟩⟩
  have : Algebra.FiniteType B C := Algebra.FiniteType.of_restrictScalars_finiteType A B C
  have : Module.Finite B C := Algebra.IsIntegral.finite
  have hres : Function.Surjective (algebraMap (ResidueField B) (ResidueField C)) := fun c => by
    obtain ⟨c, rfl⟩ := residue_surjective c
    obtain ⟨a, ha⟩ := hA c
    refine ⟨residue B (algebraMap A B a), ?_⟩
    rw [← residue_eq_zero_iff, map_sub, sub_eq_zero] at ha
    exact ha.symm
  have : PerfectField (ResidueField B) := PerfectField.of_ringEquiv
    (RingEquiv.ofBijective _ ⟨(algebraMap (ResidueField B) (ResidueField C)).injective, hres⟩).symm
  have hmap : (maximalIdeal B).map (algebraMap B C) = maximalIdeal C ^ Nat.card H := by
    rw [map_maximalIdeal_eq_pow H, ramificationGroup_zero_eq_top (A := A) hA, Subgroup.card_top]
  have hP : Function.Injective fun n : ℕ => maximalIdeal C ^ n :=
    (Ideal.pow_right_strictAnti _ (IsDiscreteValuationRing.not_a_field C)
      (maximalIdeal.isMaximal C).ne_top).injective
  have key : ∀ (b : B) (m : ℕ), Ideal.span {(b : C)} = maximalIdeal C ^ (Nat.card H * m) →
      Ideal.span {b} = maximalIdeal B ^ m := fun b m hb => by
    obtain ⟨k, hk⟩ := exists_maximalIdeal_pow_eq_of_principal B inferInstance (Ideal.span {b})
      fun h => by
        rw [Ideal.span_singleton_eq_bot] at h
        rw [h, Ideal.span_singleton_eq_bot.2 (ZeroMemClass.coe_zero B), eq_comm] at hb
        exact pow_ne_zero _ (IsDiscreteValuationRing.not_a_field C) hb
    have h1 := congrArg (Ideal.map (algebraMap B C)) hk
    rw [Ideal.map_span, image_singleton, Ideal.map_pow, hmap, ← pow_mul] at h1
    rw [hk, Nat.eq_of_mul_eq_mul_left Nat.card_pos (hP (hb.symm.trans h1))]
  -- the uniformiser `ϖ = ϖ₁^b / t^a` of `B`, with `b p = 1 + a s`
  obtain ⟨a, b, hab, hap⟩ : ∃ a b : ℕ, p * b = 1 + s * a ∧ a.Coprime p := by
    have hs' : (s : ZMod p) ≠ 0 := fun h => (Fact.out : p.Prime).one_lt.ne'
      (Nat.eq_one_of_dvd_coprimes hsp ((ZMod.natCast_eq_zero_iff _ _).1 h) dvd_rfl)
    obtain ⟨b, hb⟩ : p ∣ 1 + s * (-(s : ZMod p)⁻¹).val := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, mul_neg,
        mul_inv_cancel₀ hs', Nat.cast_one, add_neg_cancel]
    refine ⟨_, b, hb.symm, (Nat.coprime_comm.1 (((Fact.out : p.Prime).coprime_iff_not_dvd).2 ?_))⟩
    rw [← ZMod.natCast_eq_zero_iff, ZMod.natCast_zmod_val, neg_eq_zero]
    exact inv_ne_zero hs'
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [Ideal.span_singleton_eq_bot.2 rfl, eq_comm] at ht
    exact pow_ne_zero _ (IsDiscreteValuationRing.not_a_field C) ht
  obtain ⟨ϖ, hϖ⟩ : t ^ a ∣ ϖ₁ ^ b := by
    rw [← Ideal.span_singleton_le_span_singleton, ← Ideal.span_singleton_pow,
      ← Ideal.span_singleton_pow, ht, hϖ₁, ← pow_mul, ← pow_mul, maximalIdeal_pow_le_iff, mul_assoc,
      mul_assoc, hab]
    exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
  have hnϖ : ∀ (n : N) (i : ℕ), n • t * (1 + i * t) = t → n • ϖ = (1 + i * t) ^ a * ϖ := by
    intro n i hi
    have h1 : (n • t) ^ a ≠ 0 := pow_ne_zero _ fun h => ht0 (by rw [← hi, h, zero_mul])
    refine mul_left_cancel₀ h1 ?_
    rw [← smul_pow', ← smul_mul', ← hϖ, smul_pow', hfix, ← mul_assoc, smul_pow', ← mul_pow, hi, hϖ]
  have hϖP : Ideal.span {ϖ} = maximalIdeal C ^ (Nat.card H * 1) := by
    have h1 : Ideal.span {t ^ a} * Ideal.span {ϖ} = Ideal.span {ϖ₁ ^ b} := by
      rw [Ideal.span_singleton_mul_span_singleton, hϖ]
    rw [← Ideal.span_singleton_pow, ← Ideal.span_singleton_pow, ht, hϖ₁, ← pow_mul, ← pow_mul,
      mul_assoc _ p, hab, mul_add, pow_add, mul_comm (maximalIdeal C ^ (Nat.card H * 1)),
      mul_assoc _ s] at h1
    exact mul_left_cancel₀ (pow_ne_zero _ (IsDiscreteValuationRing.not_a_field C)) h1
  let tB : B := ⟨t, fun h => (hH h).1 h.2⟩
  let ϖB : B := ⟨ϖ, fun h => by
    have h1 := hnϖ h 0 (by rw [Nat.cast_zero, zero_mul, add_zero, mul_one]; exact (hH h).1 h.2)
    rwa [Nat.cast_zero, zero_mul, add_zero, one_pow, one_mul] at h1⟩
  have htB : Ideal.span {tB} = maximalIdeal B ^ s := key tB s ht
  have hϖB : Irreducible ϖB := (IsDiscreteValuationRing.irreducible_iff_uniformizer _).2 (by
    rw [key ϖB 1 hϖP, pow_one])
  have hNϖ : ∀ (n : N) (i : ℕ), n • t * (1 + i * t) = t → n • ϖB = (1 + i * tB) ^ a * ϖB :=
    fun n i hi => Subtype.ext (hnϖ n i hi)
  have : CharP B p := (algebraMap B C).charP Subtype.val_injective p
  have htop : ramificationGroup N (maximalIdeal B) s = ⊤ := by
    refine ramificationGroup_eq_top_of_dvd hϖB htB (fun n => ?_) fun b => ?_
    · obtain ⟨i, hi⟩ := hN n
      rw [hNϖ n i hi, ← sub_one_mul, mul_comm ϖB]
      refine mul_dvd_mul_right ((Dvd.intro_left (i : B) rfl).trans ?_) ϖB
      simpa using sub_dvd_pow_sub_pow (1 + i * tB) 1 a
    · obtain ⟨c, hc⟩ := hA b
      refine ⟨algebraMap A B c, fun n => Subtype.ext (smul_algebraMap n c), ?_⟩
      rw [mem_maximalIdeal, mem_nonunits_iff] at hc ⊢
      exact fun h => hc (h.map (algebraMap B C))
  obtain ⟨h1, h2⟩ := upperRamificationGroup_eq_top_of_lower _ htop
  have h3 := upperRamificationGroup_eq_sup (B := B) (G := N) H hx
  refine ⟨by rw [← h3, h1], fun w hw n hn => ?_⟩
  obtain ⟨i, hi⟩ := hN n
  have h4 := natCast_eq_zero_of_mem_ramificationGroup (p := p) hϖB htB hs hap (hNϖ n i hi)
    (h2 w hw (by rw [h3]; exact Subgroup.mem_sup_left hn))
  have h5 : (i : C) = 0 := by
    have h6 := congrArg (algebraMap B C) h4
    rwa [map_natCast, map_zero] at h6
  rw [h5, zero_mul, add_zero, mul_one] at hi
  exact (hH n).2 hi

/-- The same for a subgroup `N` of index `r` of a group `G`, where `N` contains `G_1` and not every
element of `N` fixes `t`: then `G^v ⊆ H` for `v > s/r`, and `G^(s/r)` contains an element of `N` not
in `H`. -/
theorem upperRamificationGroup_artinSchreier_of_le {G : Type*} [Group G] [Finite G]
    [MulSemiringAction G C] [FaithfulSMul G C] [SMulCommClass G A C] [PerfectField (ResidueField C)]
    {p : ℕ} [Fact p.Prime] [CharP C p]
    (hA : ∀ c : C, ∃ a : A, c - algebraMap A C a ∈ maximalIdeal C) {x : C}
    (hx : Algebra.adjoin A {x} = ⊤) {N : Subgroup G}
    (h1 : ramificationGroup G (maximalIdeal C) 1 ≤ N) (H : Subgroup N) [H.Normal] {s : ℕ}
    (hs : 0 < s) (hsp : s.Coprime p) {t ϖ₁ : C}
    (ht : Ideal.span {t} = maximalIdeal C ^ (Nat.card H * s))
    (hϖ₁ : Ideal.span {ϖ₁} = maximalIdeal C ^ (Nat.card H * p)) (hfix : ∀ n : N, n • ϖ₁ = ϖ₁)
    (hN : ∀ n : N, ∃ i : ℕ, n • t * (1 + i * t) = t) (hH : ∀ n, n ∈ H ↔ n • t = t) (hH' : H ≠ ⊤) :
    (∀ v : ℝ, (s : ℝ) / N.index < v → ∀ σ ∈ upperRamificationGroup G (maximalIdeal C) v,
      σ ∈ N ∧ σ • t = t) ∧
      ∃ σ ∈ upperRamificationGroup G (maximalIdeal C) (s / N.index), σ ∈ N ∧ σ • t ≠ t := by
  have h0 : ramificationGroup G (maximalIdeal C) 0 = ⊤ := ramificationGroup_zero_eq_top (A := A) hA
  obtain ⟨h2, h3⟩ := upperRamificationGroup_artinSchreier hA hx H hs hsp ht hϖ₁ hfix hN hH
  have hr : (0 : ℝ) < N.index := Nat.cast_pos.2 (Nat.pos_of_ne_zero N.index_ne_zero_of_finite)
  have hs' : (0 : ℝ) < s := Nat.cast_pos.2 hs
  refine ⟨fun v hv σ hσ => ?_, ?_⟩
  · rw [← map_subtype_upperRamificationGroup _ h0 h1 ((div_pos hs' hr).trans hv)] at hσ
    obtain ⟨n, hn, rfl⟩ := hσ
    exact ⟨n.2, (hH n).1 (h3 _ ((div_lt_iff₀' hr).1 hv) hn)⟩
  · by_contra! h4
    refine hH' (top_le_iff.1 (h2 ▸ sup_le (fun n hn => (hH n).2 (h4 n ?_ n.2)) le_rfl))
    rw [← map_subtype_upperRamificationGroup _ h0 h1 (div_pos hs' hr), mul_div_cancel₀ _ hr.ne']
    exact ⟨n, hn, rfl⟩

end Extension

end ComplementaryLemmas.LocalGalois
