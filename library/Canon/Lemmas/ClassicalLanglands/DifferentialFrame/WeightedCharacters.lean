import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.WeightedCohomology
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# The characters of weighted coordinates on a line

If the values of the operators of weighted coordinates do not generate a module for one character,
then its characteristic variety contains the base points of all characters of the coordinates.

For the proof, a functional that vanishes on these values is extended to a functional with values in
power series, which follows the characters on a line. If the characteristic variety does not contain
the base point of a character on this line, then the values in one degree vanish if those in lower
degrees do. In low degrees all values vanish.

## Main result

* `WeightedCoordinates.exists_mem_characteristicPrimes`
-/

noncomputable section

open MvPolynomial

namespace DifferentialFrame.WeightedCoordinates

variable {K R D : Type*} [Field K] [CommRing R] [Ring D] {n : ℕ} {Φ : DifferentialFrame R D n}
  {M : Type*} [AddCommGroup M] [Module D M] {G : Φ.Filtration M}

/-- In the degrees from `q` on, an element of the ring of symbols acts on the values of a functional
on the part of degree `q` as a polynomial. -/
private def ActsAs (τ : G.Gr →+ G.Gr) (ψ : G.Gr →+ PowerSeries K) (s : MvPolynomial (Fin n) R)
    (p : Polynomial K) : Prop :=
  ∀ y, τ y = y → ∃ y', τ y' = y' ∧ (∀ r : MvPolynomial (Fin n) R, ψ (r • (s • y - y')) = 0) ∧
    ψ y' = p * ψ y

section ActsAs

variable {τ : G.Gr →+ G.Gr} {ψ : G.Gr →+ PowerSeries K} {s t : MvPolynomial (Fin n) R}
  {p q : Polynomial K}

private theorem ActsAs.zero (hs : ∀ (r : MvPolynomial (Fin n) R) y, ψ (r • s • y) = 0) :
    ActsAs τ ψ s 0 :=
  fun y _ => ⟨0, map_zero τ, fun r => by rw [sub_zero, hs], by simp⟩

private theorem ActsAs.of_apply_eq (h : ∀ y, τ y = y → τ (s • y) = s • y ∧ ψ (s • y) = p * ψ y) :
    ActsAs τ ψ s p :=
  fun y hy => ⟨s • y, (h y hy).1, fun r => by rw [sub_self, smul_zero, map_zero], (h y hy).2⟩

private theorem ActsAs.add (hs : ActsAs τ ψ s p) (ht : ActsAs τ ψ t q) :
    ActsAs τ ψ (s + t) (p + q) := by
  intro y hy
  obtain ⟨y₁, h₁, h₁', h₁''⟩ := hs y hy
  obtain ⟨y₂, h₂, h₂', h₂''⟩ := ht y hy
  refine ⟨y₁ + y₂, by rw [map_add, h₁, h₂], fun r => ?_, ?_⟩
  · rw [add_smul, add_sub_add_comm, smul_add, map_add, h₁', h₂', add_zero]
  · rw [map_add, h₁'', h₂'', Polynomial.coe_add, add_mul]

private theorem ActsAs.mul (hs : ActsAs τ ψ s p) (ht : ActsAs τ ψ t q) :
    ActsAs τ ψ (s * t) (p * q) := by
  intro y hy
  obtain ⟨y₁, h₁, h₁', h₁''⟩ := ht y hy
  obtain ⟨y₂, h₂, h₂', h₂''⟩ := hs y₁ h₁
  refine ⟨y₂, h₂, fun r => ?_, ?_⟩
  · have h3 : (s * t) • y - y₂ = s • (t • y - y₁) + (s • y₁ - y₂) := by
      rw [smul_sub, mul_smul, sub_add_sub_cancel]
    rw [h3, smul_add, map_add, h₂', ← mul_smul, h₁', add_zero]
  · rw [h₂'', h₁'', Polynomial.coe_mul, mul_assoc]

end ActsAs

variable [Algebra K R] [Algebra K D] {W : Φ.WeightedCoordinates K}

namespace IsWeightProjection

variable {π : Set ℤ → M →+ M} (h : W.IsWeightProjection G π) {σ : ℤ → M → G.Gr}
  (hσ : ∀ m, ∀ v ∈ degreeLE G π m, ∀ p : ℕ,
    ∃ hv : π {m - p} v ∈ G.level (p + 1), G.part p (σ m v) = G.cls p ⟨_, hv⟩)
include hσ

/-- A functional that vanishes in lower degrees gives one on the graded module. -/
private theorem exists_leading {N : Type*} [AddCommGroup N] (L : M →+ N) {q : ℤ}
    (hq : ∀ v ∈ degreeLE G π (q - 1), L v = 0) :
    ∃ ψ : G.Gr →+ N, ∀ v ∈ degreeLE G π q, ∀ y, σ q v = h.gr {q} y → ψ y = L v := by
  choose v hv hvy using h.exists_symbol_eq hσ q
  have h1 {a b : M} (ha : a ∈ degreeLE G π q) (hb : b ∈ degreeLE G π q) (hab : σ q a = σ q b) :
      L a = L b := by
    rw [← sub_eq_zero, ← map_sub]
    refine hq _ (((h.isSymbol hσ).symbol_eq_zero_iff (sub_mem ha hb)).1 ?_)
    have := symbol_add hσ (sub_mem ha hb) hb
    rwa [sub_add_cancel, hab, right_eq_add] at this
  refine ⟨AddMonoidHom.mk' (fun y => L (v y)) fun y z => ?_,
    fun w hw y hy => h1 (hv y) hw ((hvy y).trans hy.symm)⟩
  rw [← map_add]
  exact h1 (hv _) (add_mem (hv _) (hv _)) (by
    rw [hvy, symbol_add hσ (hv _) (hv _), hvy, hvy, map_add])

variable {L : M →+ PowerSeries K} {q : ℤ} {ψ : G.Gr →+ PowerSeries K}
  (hψ : ∀ v ∈ degreeLE G π q, ∀ y, σ q v = h.gr {q} y → ψ y = L v)
include hψ

private theorem actsAs_partnerSymbol (i : Fin n) :
    ActsAs (h.gr (Set.Ici q)) ψ (W.partnerSymbol i) 0 := by
  refine .of_apply_eq fun y hy => ⟨?_, ?_⟩
  · rw [h.gr_partnerSymbol, ← hy, h.gr_inter, Set.inter_eq_right.2]
    intro m hm
    rw [Set.mem_Ici] at hm
    rw [Set.mem_ofPred_eq, Set.mem_Ici]
    omega
  · rw [Polynomial.coe_zero, zero_mul]
    refine (hψ 0 (zero_mem _) _ ?_).trans (map_zero L)
    rw [((h.isSymbol hσ).symbol_eq_zero_iff (zero_mem _)).2 (zero_mem _), h.gr_partnerSymbol, ← hy,
      h.gr_inter, Set.eq_empty_of_forall_notMem (s := _ ∩ _), h.gr_empty, smul_zero]
    rintro m ⟨hm, hm'⟩
    rw [Set.mem_ofPred_eq, Set.mem_singleton_iff] at hm
    rw [Set.mem_Ici] at hm'
    omega

private theorem actsAs_algebraMap (hL : ∀ (a : K) m, L (algebraMap K D a • m) = a • L m) (a : K) :
    ActsAs (h.gr (Set.Ici q)) ψ (algebraMap K _ a) (.C a) := by
  refine .of_apply_eq fun y hy => ⟨(h.gr_algebraMap a _ y).trans (congrArg _ hy), ?_⟩
  obtain ⟨v, hv, hvy⟩ := h.exists_symbol_eq hσ q y
  rw [Polynomial.coe_C, ← PowerSeries.smul_eq_C_mul, hψ v hv y hvy, ← hL]
  refine hψ _ (h.algebraMap_smul_mem a hv) _ ?_
  rw [h.symbol_algebraMap_smul hσ a hv, hvy]
  exact (h.gr_algebraMap a _ y).symm

variable {d : Fin n → K} (hd : ∀ i, d i ≠ 0 → W.weight i = 1)
  (hL : ∀ i m, L (W.operator i • m) = d i • (PowerSeries.X * L m))
include hd hL

private theorem leading_symbol_smul (i : Fin n) (y : G.Gr) :
    ψ (W.symbol i • y) = d i • (PowerSeries.X * ψ y) := by
  obtain ⟨v, hv, hvy⟩ := h.exists_symbol_eq hσ (q + W.drop i) y
  have h1 : {m | m - (W.drop i : ℤ) ∈ ({q} : Set ℤ)} = {q + (W.drop i : ℤ)} := by
    ext m
    simp [sub_eq_iff_eq_add]
  rw [hψ _ (h.operator_smul_mem hv) _ (by rw [h.symbol_operator_smul hσ hv, hvy, h.gr_symbol, h1]),
    hL]
  by_cases hi : d i = 0
  · rw [hi, zero_smul, zero_smul]
  · have h2 := W.drop_of_pos (i := i) (by rw [hd i hi]; exact one_pos)
    rw [hd i hi, sub_self] at h2
    rw [h2, add_zero] at hv hvy
    rw [hψ v hv y hvy]

private theorem actsAs_symbol (i : Fin n) :
    ActsAs (h.gr (Set.Ici q)) ψ (W.symbol i) (.C (d i) * .X) := by
  by_cases hi : d i = 0
  · rw [hi, map_zero, zero_mul]
    exact .zero fun r y => by
      rw [smul_comm, h.leading_symbol_smul hσ hψ hd hL, hi, zero_smul]
  · refine .of_apply_eq fun y hy => ⟨?_, ?_⟩
    · have h2 := W.drop_of_pos (i := i) (by rw [hd i hi]; exact one_pos)
      rw [hd i hi, sub_self] at h2
      simp only [h.gr_symbol, h2, sub_zero]
      exact congrArg _ hy
    · rw [h.leading_symbol_smul hσ hψ hd hL, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X,
        mul_assoc, PowerSeries.smul_eq_C_mul]

private theorem exists_actsAs (hL' : ∀ (a : K) m, L (algebraMap K D a • m) = a • L m)
    (s : MvPolynomial (Fin n) R) : ∃ p, ActsAs (h.gr (Set.Ici q)) ψ s p := by
  induction s using W.symbol_induction with
  | const a => exact ⟨_, h.actsAs_algebraMap hσ hψ hL' a⟩
  | partner i => exact ⟨0, h.actsAs_partnerSymbol hσ hψ i⟩
  | op i hi =>
    have h1 : W.symbol i + algebraMap K _ (W.value i) = X i := by
      rw [symbol, if_pos hi]
      exact sub_add_cancel _ _
    exact ⟨_, h1 ▸ (h.actsAs_symbol hσ hψ hd hL i).add (h.actsAs_algebraMap hσ hψ hL' _)⟩
  | coord i hi s =>
    refine ⟨0, .zero fun r y => ?_⟩
    have h1 : C (W.coord i) = W.symbol i := by rw [symbol, if_neg hi]
    have h2 : d i = 0 := by
      by_contra h2
      exact hi (hd i h2 ▸ one_pos)
    rw [mul_smul, smul_comm, h1, h.leading_symbol_smul hσ hψ hd hL, h2, zero_smul]
  | add s t hs ht =>
    obtain ⟨p, hp⟩ := hs
    obtain ⟨q, hq⟩ := ht
    exact ⟨_, hp.add hq⟩
  | mul s t hs ht =>
    obtain ⟨p, hp⟩ := hs
    obtain ⟨q, hq⟩ := ht
    exact ⟨_, hp.mul hq⟩

/-- Let an element of the ideal of the base point of another character act on the graded module as
the identity. Then a functional vanishes in one more degree. -/
private theorem eq_zero_of_lower_eq_zero (hL' : ∀ (a : K) m, L (algebraMap K D a • m) = a • L m)
    {W' : Φ.WeightedCoordinates K} (hc : W'.coord = W.coord) (hw : W'.weight = W.weight)
    (hd' : ∀ i, W'.value i = W.value i + d i) {a : MvPolynomial (Fin n) R}
    (ha : a ∈ Ideal.span (Set.range W'.symbol ∪ Set.range W'.partnerSymbol))
    (ha' : ∀ y : G.Gr, a • y = y) {v : M} (hv : v ∈ degreeLE G π q) : L v = 0 := by
  have h1 : ∃ p : Polynomial K, p.eval 1 = 0 ∧ ActsAs (h.gr (Set.Ici q)) ψ a p := by
    clear ha'
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := ha
      · refine ⟨.C (d i) * .X + .C (-d i), by simp, ?_⟩
        have h1 : W'.symbol i = W.symbol i + algebraMap K _ (-d i) := by
          rw [symbol, symbol, hc, hw, hd', map_add, map_add, map_neg, algebraMap_apply]
          split_ifs with hi
          · ring
          · rw [show d i = 0 from by_contra fun h2 => hi (hd i h2 ▸ one_pos), map_zero, map_zero,
              neg_zero, add_zero]
        exact h1 ▸ (h.actsAs_symbol hσ hψ hd hL i).add (h.actsAs_algebraMap hσ hψ hL' _)
      · refine ⟨0, by simp, ?_⟩
        have h1 : W'.partnerSymbol i = W.partnerSymbol i := by
          rw [partnerSymbol, partnerSymbol, hc, hw]
        exact h1 ▸ h.actsAs_partnerSymbol hσ hψ i
    | zero => exact ⟨0, by simp, .zero fun r y => by rw [zero_smul, smul_zero, map_zero]⟩
    | add s t _ _ hs ht =>
      obtain ⟨p, hp, hp'⟩ := hs
      obtain ⟨q, hq, hq'⟩ := ht
      exact ⟨_, by rw [Polynomial.eval_add, hp, hq, add_zero], hp'.add hq'⟩
    | smul t s _ hs =>
      obtain ⟨p, hp, hp'⟩ := hs
      obtain ⟨q, hq⟩ := h.exists_actsAs hσ hψ hd hL hL' t
      exact ⟨_, by rw [Polynomial.eval_mul, hp, mul_zero], hq.mul hp'⟩
  obtain ⟨p, hp, hp'⟩ := h1
  have h1 := h.symbol_mem_piece hσ hv
  obtain ⟨y, -, hy, hy'⟩ := hp' (σ q v) ((h.gr_of_mem h1 _).trans (if_pos Set.self_mem_Ici))
  have h2 := hy 1
  rw [one_smul, ha', map_sub, sub_eq_zero] at h2
  rw [← h2, hψ v hv _ (h.mem_piece.1 h1).symm, eq_comm, mul_left_eq_self₀] at hy'
  refine hy'.resolve_left fun h3 => ?_
  rw [Polynomial.coe_eq_one_iff.1 h3, Polynomial.eval_one] at hp
  exact one_ne_zero hp

end IsWeightProjection

variable [Algebra ℚ K] [Module K M] [IsScalarTower K D M]

/-- A functional that vanishes on the values of the operators extends to a functional with values in
power series on which the operators act as multiples of the variable. -/
theorem exists_powerSeries (d : Fin n → K) {l : M →ₗ[K] K}
    (hl : ∀ i m, l (W.operator i • m) = 0) : ∃ L : M →ₗ[K] PowerSeries K,
      (∀ m, PowerSeries.constantCoeff (L m) = l m) ∧
        ∀ i m, L (W.operator i • m) = d i • (PowerSeries.X * L m) := by
  have := algebraRat.charZero K
  let b : D := ∑ j, algebraMap K D (d j) * W.partner j
  have hb (i : Fin n) : W.operator i * b = b * W.operator i + algebraMap K D (d i) := by
    have h1 (j : Fin n) : W.operator i * (algebraMap K D (d j) * W.partner j) =
        algebraMap K D (d j) * W.partner j * W.operator i +
          if i = j then algebraMap K D (d j) else 0 := by
      rw [Algebra.left_comm, W.operator_mul_partner, mul_add, mul_assoc, mul_ite, mul_one, mul_zero]
    rw [Finset.mul_sum, Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_add_distrib,
      Finset.sum_ite_eq, if_pos (Finset.mem_univ i), Finset.sum_mul]
  have hbk (i : Fin n) (k : ℕ) : b ^ (k + 1) * W.operator i =
      W.operator i * b ^ (k + 1) - algebraMap K D ((k + 1) * d i) * b ^ k := by
    induction k with
    | zero => simp [hb]
    | succ k ih =>
      rw [pow_succ b (k + 1), mul_assoc, ← sub_eq_iff_eq_add.2 (hb i), mul_sub, ← mul_assoc, ih,
        ← Algebra.commutes, sub_mul, mul_assoc, ← pow_succ, mul_assoc _ _ b, ← pow_succ, sub_sub,
        ← add_mul, ← map_add]
      congr 4
      push_cast
      ring
  refine ⟨{ toFun m := PowerSeries.mk fun k => (-1) ^ k * (k.factorial : K)⁻¹ * l (b ^ k • m)
            map_add' x y := ?_
            map_smul' r x := ?_ }, fun m => ?_, fun i m => ?_⟩
  · ext k
    simp [mul_add]
  · ext k
    simp [smul_comm _ r, mul_left_comm]
  · simp
  · ext k
    rcases k with _ | k
    · simp [hl]
    · have h1 : b ^ (k + 1) • W.operator i • m = W.operator i • b ^ (k + 1) • m -
          ((k + 1) * d i) • b ^ k • m := by
        rw [← mul_smul, hbk, sub_smul, mul_smul, mul_smul, algebraMap_smul]
      have h2 : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
      have h3 : (k + 1 : K) ≠ 0 := k.cast_add_one_ne_zero
      simp only [LinearMap.coe_mk, AddHom.coe_mk, PowerSeries.coeff_mk, h1, map_sub, hl, map_smul,
        PowerSeries.coeff_succ_X_mul, smul_eq_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
      field_simp
      ring

variable [Module ℚ M] [IsNoetherianRing R] {W' : Φ.WeightedCoordinates K}

private theorem exists_mem_characteristicPrimes_of_finite [Module.Finite D M]
    (hE : ⨆ μ, (W.eulerEnd M).eigenspace μ = ⊤) {l : M →ₗ[K] K}
    (hl : ∀ i m, l (W.operator i • m) = 0) (h0 : l ≠ 0) (hc : W'.coord = W.coord)
    (hw : W'.weight = W.weight) : ∃ P ∈ Φ.characteristicPrimes M,
      ∀ i, W'.symbol i ∈ P.asIdeal ∧ W'.partnerSymbol i ∈ P.asIdeal := by
  obtain ⟨G, π, hG, h⟩ := W.exists_isWeightProjection hE
  by_cases hJ : Ideal.span (Set.range W'.symbol ∪ Set.range W'.partnerSymbol) ⊔
      Module.annihilator _ G.Gr = ⊤
  swap
  · obtain ⟨P, hP, hP'⟩ := Ideal.exists_le_maximal _ hJ
    have h1 := le_sup_left.trans hP'
    refine ⟨⟨P, hP.isPrime⟩, ?_, fun i => ⟨h1 (Ideal.subset_span (.inl ⟨i, rfl⟩)),
      h1 (Ideal.subset_span (.inr ⟨i, rfl⟩))⟩⟩
    rw [hG.characteristicPrimes_eq]
    exact le_sup_right.trans hP'
  obtain ⟨a, ha, f, hf, haf⟩ := Submodule.mem_sup.1 ((Ideal.eq_top_iff_one _).1 hJ)
  have ha' (y : G.Gr) : a • y = y := by
    rw [← add_zero (a • y), ← Module.mem_annihilator.1 hf y, ← add_smul, haf, one_smul]
  obtain ⟨σ, hσ⟩ := h.exists_symbolMap
  obtain ⟨q, hq⟩ := h.exists_lower_mem_range hG
  let d (i : Fin n) := W'.value i - W.value i
  have hd (i : Fin n) (hi : d i ≠ 0) : W.weight i = 1 := by
    contrapose! hi
    rw [sub_eq_zero, W.value_eq_zero i hi, W'.value_eq_zero i (hw ▸ hi)]
  obtain ⟨L, hL0, hL⟩ := exists_powerSeries d hl
  have hbase (k : ℕ) : ∀ v ∈ degreeLE G π q, PowerSeries.X ^ k ∣ L v := by
    induction k with
    | zero => exact fun v _ => by simp
    | succ k ih =>
      intro v hv
      obtain ⟨c, hc, hcv⟩ := h.exists_deriv_eq_of_shift hq (Pi.single Finset.univ v) (fun t => by
        obtain rfl | ht := eq_or_ne t Finset.univ
        · rwa [Pi.single_eq_same, Koszul.shift_univ]
        · rw [Pi.single_eq_of_ne ht]
          exact zero_mem _) (Koszul.deriv_single_univ _ v)
      have h1 := congrFun hcv Finset.univ
      rw [Pi.single_eq_same, Koszul.deriv_apply] at h1
      rw [← h1, map_sum]
      refine Finset.dvd_sum fun i _ => ?_
      have h2 : L (W.toEnd M i (c (Finset.univ.erase i))) = d i • _ := hL i _
      rw [map_zsmul, zsmul_eq_mul, h2, PowerSeries.smul_eq_C_mul]
      by_cases hi : d i = 0
      · rw [hi, map_zero, zero_mul, mul_zero]
        exact dvd_zero _
      · have h3 := hc (Finset.univ.erase i)
        rw [Koszul.shift_erase _ _ (Finset.mem_univ i), Koszul.shift_univ,
          W.drop_of_pos (by rw [hd i hi]; exact one_pos), hd i hi, sub_self, add_zero] at h3
        rw [pow_succ']
        exact ((mul_dvd_mul_left _ (ih _ h3)).mul_left _).mul_left _
  have hall (m : ℤ) (hm : q ≤ m) : ∀ v ∈ degreeLE G π m, L v = 0 := by
    induction m, hm using Int.leInduction with
    | base =>
      intro v hv
      ext k
      exact PowerSeries.X_pow_dvd_iff.1 (hbase (k + 1) v hv) k k.lt_succ_self
    | succ m _ ih =>
      intro v hv
      obtain ⟨ψ, hψ⟩ := h.exists_leading hσ L.toAddMonoidHom (q := m + 1) (by
        rw [add_sub_cancel_right]
        exact ih)
      exact h.eq_zero_of_lower_eq_zero hσ hψ hd hL (fun a m => by
        rw [algebraMap_smul]
        exact map_smul L a m) hc hw (fun i => (add_sub_cancel _ _).symm) ha ha' hv
  refine absurd (LinearMap.ext fun v => ?_) h0
  obtain ⟨m, hm⟩ := h.exists_mem_degreeLE v
  rw [← hL0, hall (max q m) (le_max_left _ _) v (h.monotone_degreeLE (le_max_right _ _) hm)]
  simp

/-- **One character with a functional gives the base points of all characters.** -/
theorem exists_mem_characteristicPrimes (hE : ⨆ μ, (W.eulerEnd M).eigenspace μ = ⊤)
    (h : ⨆ i, LinearMap.range (W.toEnd M i) ≠ ⊤) (hc : W'.coord = W.coord)
    (hw : W'.weight = W.weight) : ∃ P ∈ Φ.characteristicPrimes M,
      ∀ i, W'.symbol i ∈ P.asIdeal ∧ W'.partnerSymbol i ∈ P.asIdeal := by
  obtain ⟨l, h0, hl⟩ := Submodule.exists_le_ker_of_lt_top _ h.lt_top
  obtain ⟨v, hv⟩ : ∃ v, l v ≠ 0 := by
    contrapose! h0
    exact LinearMap.ext h0
  let N := Submodule.span D {v}
  have : Module.Finite D N := inferInstance
  let _ : Module ℚ N := Module.compHom N ((algebraMap K D).comp (algebraMap ℚ K))
  obtain ⟨P, hP, hP'⟩ := exists_mem_characteristicPrimes_of_finite (W := W) (M := N)
    (iSup_eigenspace_submodule N hE) (l := l ∘ₗ N.subtype.restrictScalars K)
    (fun i m => hl (Submodule.mem_iSup_of_mem i ⟨m, rfl⟩))
    (fun h1 => hv (LinearMap.congr_fun h1 ⟨v, Submodule.mem_span_singleton_self v⟩)) hc hw
  exact ⟨P, characteristicPrimes_subset_of_injective N.subtype N.injective_subtype hP, hP'⟩

end DifferentialFrame.WeightedCoordinates

end
