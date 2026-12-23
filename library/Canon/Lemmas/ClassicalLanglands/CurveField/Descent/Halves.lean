/-
Halves of a divisor class as solutions of finite systems of equations.
-/
import Canon.Lemmas.ClassicalLanglands.CurveField.DivisorClass

/-!
# Halves as solutions of equations

Let `G` have degree `2d` with `d ≥ g`, let `O` be a place and `m` large.  A half of the class of
`G` comes from an `f ≠ 0` in `L(G)` all whose zeros and poles relative to `G` are even, and this
parity says that `L(mO)` has a subspace of the right dimension whose products lie in
`f · L(2mO - G)`.  Two such `f` give one class exactly when their product is the square of an
element of `L(G)`.  All these conditions are systems of equations in coordinates.

## Main definitions

* `CurveField.Descent.IsHalvable`.

## Main results

* `CurveField.Descent.isHalvable_iff`, `CurveField.Descent.exists_halvable_of_mem_halves`,
  `CurveField.Descent.divisorClass_eq_iff`, `CurveField.Descent.exists_halves_family_iff`,
  `CurveField.Descent.natCard_halves_add`.
-/

open AlgebraicSet Module

namespace CurveField.Descent

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsAlgClosed k] [IsCurveField k K]

omit [IsAlgClosed k] [IsCurveField k K] in
/-- The sections of a divisor. -/
theorem mem_H0_divisorLattice {D : Place k K →₀ ℤ} {f : K} :
    f ∈ H0 (divisorLattice D) ↔ f = 0 ∨ ∀ x, 0 ≤ ord x f + D x := by
  rw [mem_H0]
  refine ⟨fun h => or_iff_not_imp_left.2 fun hf x => ?_,
    fun h x => h.imp id fun h => by have := h x; omega⟩
  have := (h x).resolve_left hf
  omega

/-- `f` is halvable for `G`: products of a subspace of `L(mO)` of dimension `r` are in
`f · L(2mO - G)`. -/
def IsHalvable (G : Place k K →₀ ℤ) (O : Place k K) (m r : ℕ) (f : K) : Prop :=
  ∃ w : Fin r → K, LinearIndependent k w ∧
    (∀ i, w i ∈ H0 (divisorLattice (Finsupp.single O (m : ℤ)))) ∧
    ∀ i j, ∃ u ∈ H0 (divisorLattice (Finsupp.single O (2 * m : ℤ) - G)), w i * w j = f * u

variable [CharZero k]

/-- **Riemann's equality in large degree.** -/
theorem finrank_H0_of_lt_degree {D : Place k K →₀ ℤ} (hD : 2 * (genus k K : ℤ) - 2 < degree D) :
    (finrank k (H0 (divisorLattice D)) : ℤ) = degree D + 1 - genus k K := by
  obtain ⟨t, ht⟩ := exists_transcendental (k := k) (K := K)
  obtain ⟨x, -⟩ := exists_notMem_ring (K := K) ht
  obtain ⟨π, -, hπ⟩ := exists_ord_eq_one x
  have hη := D_ne_zero_of_ord_eq_one x hπ
  have hlt : degree (formDivisor (KaehlerDifferential.D k K π) - D) < 0 := by
    rw [degree_sub, degree_formDivisor hη]
    omega
  have h := chi_divisorLattice D
  rw [chi, finrank_H1_divisorLattice hη, H0_divisorLattice_eq_bot hlt, finrank_bot] at h
  omega

omit [IsAlgClosed k] [IsCurveField k K] [CharZero k] in
/-- The degree of an effective divisor is non-negative. -/
theorem degree_nonneg {D : Place k K →₀ ℤ} (h : ∀ x, 0 ≤ D x) : 0 ≤ degree D :=
  Finset.sum_nonneg fun x _ => h x

/-- **Halvable means that all coefficients are even.** -/
theorem isHalvable_iff {G : Place k K →₀ ℤ} {d m : ℕ} (hG : degree G = 2 * d) (O : Place k K)
    (hm : 2 * d + 2 * genus k K < m) {f : K} (hf : f ≠ 0) (hfG : f ∈ H0 (divisorLattice G)) :
    IsHalvable G O m (m - d + 1 - genus k K) f ↔ ∀ x, Even (G x + ord x f) := by
  classical
  set E := G + principal f with hE
  have hEx : ∀ x, E x = G x + ord x f := fun x => by simp [hE]
  have hEnn : ∀ x, 0 ≤ E x := fun x => by
    have := (mem_H0_divisorLattice.1 hfG).resolve_left hf x
    rw [hEx]
    omega
  have hdE : degree E = 2 * d := by
    rw [hE, degree, Finsupp.sum_add_index (fun _ _ => rfl) (fun _ _ _ _ => rfl)]
    change degree G + degree (principal f) = _
    rw [degree_principal, hG, add_zero]
  let D : Place k K →₀ ℤ := E.mapRange (fun n => (n + 1) / 2) (by norm_num)
  have hDx : ∀ x, D x = (E x + 1) / 2 := fun x => by simp [D]
  let M := Finsupp.single O (m : ℤ) - D
  have hdM : degree M = m - degree D := by
    rw [degree_sub]
    congr 1
    exact Finsupp.sum_single_index rfl
  have hDE : degree D ≤ degree E := by
    have := degree_nonneg (D := E - D) fun x => by
      have := hEnn x
      rw [Finsupp.sub_apply, hDx]
      omega
    rw [degree_sub] at this
    omega
  have hlarge : 2 * (genus k K : ℤ) - 2 < degree M := by omega
  have hdim := finrank_H0_of_lt_degree hlarge
  have hsub : degree ((2 : ℕ) • D - E) = 2 * degree D - 2 * d := by
    rw [degree_sub, hdE, two_nsmul, degree, Finsupp.sum_add_index (fun _ _ => rfl) fun _ _ _ _ => rfl]
    change degree D + degree D - _ = _
    ring
  have hsubnn : ∀ x, 0 ≤ ((2 : ℕ) • D - E) x := fun x => by
    rw [Finsupp.sub_apply, Finsupp.smul_apply, hDx, nsmul_eq_mul]
    omega
  constructor
  · rintro ⟨w, hw, hwm, hww⟩ x
    have hwM : ∀ i, w i ∈ H0 (divisorLattice M) := fun i => by
      rw [mem_H0_divisorLattice]
      refine or_iff_not_imp_left.2 fun hwi y => ?_
      obtain ⟨u, hu, huw⟩ := hww i i
      have hu0 : u ≠ 0 := fun h => hwi (mul_self_eq_zero.1 (by rw [huw, h, mul_zero]))
      have h1 := congrArg (ord y) huw
      rw [ord_mul y hwi hwi, ord_mul y hf hu0] at h1
      have h2 := (mem_H0_divisorLattice.1 hu).resolve_left hu0 y
      have h3 := (mem_H0_divisorLattice.1 (hwm i)).resolve_left hwi y
      simp only [M, Finsupp.sub_apply, hDx, hEx] at *
      rcases eq_or_ne y O with rfl | hy
      · simp only [Finsupp.single_eq_same] at *
        omega
      · simp only [Finsupp.single_eq_of_ne hy] at *
        omega
    have := (isLatticeFamily_divisorLattice M).isFiniteFamily.1
    have hle := (hw.of_comp (v := fun i => (⟨w i, hwM i⟩ : H0 (divisorLattice M)))
      (H0 (divisorLattice M)).subtype).fintype_card_le_finrank
    rw [Fintype.card_fin] at hle
    have hzero : degree ((2 : ℕ) • D - E) = 0 := le_antisymm (by omega) (degree_nonneg hsubnn)
    have hall : ((2 : ℕ) • D - E) x = 0 := by
      by_contra hne
      rw [degree, Finsupp.sum, Finset.sum_eq_zero_iff_of_nonneg fun y _ => hsubnn y] at hzero
      exact hne (hzero x (Finsupp.mem_support_iff.2 hne))
    rw [Finsupp.sub_apply, Finsupp.smul_apply, hDx, nsmul_eq_mul, hEx] at hall
    exact ⟨(G x + ord x f + 1) / 2, by push_cast at hall; omega⟩
  · intro heven
    have hdD : degree D = d := by
      have : (2 : ℕ) • D - E = 0 := Finsupp.ext fun x => by
        obtain ⟨c, hc⟩ := heven x
        rw [Finsupp.sub_apply, Finsupp.smul_apply, hDx, hEx, hc, Finsupp.coe_zero, Pi.zero_apply,
          nsmul_eq_mul]
        omega
      rw [this] at hsub
      change (0 : ℤ) = _ at hsub
      omega
    have := (isLatticeFamily_divisorLattice M).isFiniteFamily.1
    let b := Module.finBasisOfFinrankEq k (H0 (divisorLattice M))
      (show finrank k (H0 (divisorLattice M)) = m - d + 1 - genus k K by omega)
    refine ⟨fun i => (b i : K), b.linearIndependent.map' (Submodule.subtype _)
      (Submodule.ker_subtype _), fun i => ?_, fun i j => ?_⟩
    · rw [mem_H0_divisorLattice]
      refine (mem_H0_divisorLattice.1 (b i).2).imp id fun h y => ?_
      have := h y
      have := hEnn y
      simp only [M, Finsupp.sub_apply, hDx] at *
      omega
    · refine ⟨(b i : K) * b j / f, ?_, by field_simp⟩
      rw [mem_H0_divisorLattice]
      refine or_iff_not_imp_left.2 fun hne y => ?_
      obtain ⟨hij, -⟩ := div_ne_zero_iff.1 hne
      obtain ⟨hi, hj⟩ := mul_ne_zero_iff.1 hij
      have h1 := (mem_H0_divisorLattice.1 (b i).2).resolve_left hi y
      have h2 := (mem_H0_divisorLattice.1 (b j).2).resolve_left hj y
      obtain ⟨c, hc⟩ := heven y
      rw [div_eq_mul_inv, ord_mul y hij (inv_ne_zero hf), ord_mul y hi hj, ord_inv]
      simp only [M, Finsupp.sub_apply, hDx, hEx] at *
      rcases eq_or_ne y O with rfl | hy
      · simp only [Finsupp.single_eq_same] at *
        omega
      · simp only [Finsupp.single_eq_of_ne hy] at *
        omega

/-- **Every half comes from a halvable section.** -/
theorem exists_halvable_of_mem_halves {G : Place k K →₀ ℤ} {d m : ℕ} (hG : degree G = 2 * d)
    (hd : genus k K ≤ d) (O : Place k K) (hm : 2 * d + 2 * genus k K < m)
    {c : DivisorClass k K} (hc : c ∈ halves (G : DivisorClass k K)) :
    ∃ (f : K) (D : Place k K →₀ ℤ), f ≠ 0 ∧ f ∈ H0 (divisorLattice G) ∧
      IsHalvable G O m (m - d + 1 - genus k K) f ∧ 2 • D = G + principal f ∧ (D : DivisorClass k K) = c := by
  obtain ⟨D₁, rfl⟩ := QuotientAddGroup.mk_surjective c
  classical
  rw [mem_halves, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq] at hc
  obtain ⟨g, hg, hgD⟩ := hc
  have hd₁ : degree D₁ = d := by
    have h := congrArg degree hgD
    rw [degree_principal, neg_add_eq_sub, degree_sub, hG, two_nsmul, degree,
      Finsupp.sum_add_index (fun _ _ => rfl) fun _ _ _ _ => rfl] at h
    change (0 : ℤ) = 2 * (d : ℤ) - (degree D₁ + degree D₁) at h
    omega
  have hchi := chi_divisorLattice D₁
  rw [chi] at hchi
  have hpos : 0 < finrank k (H0 (divisorLattice D₁)) := by omega
  have : Nontrivial (H0 (divisorLattice D₁)) := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨⟨a, ha⟩, ha0⟩ := exists_ne (0 : H0 (divisorLattice D₁))
  have ha0' : a ≠ 0 := fun h => ha0 (Subtype.ext h)
  have hD : 2 • (D₁ + principal (k := k) a) = G + principal (k := k) (a ^ 2 * g⁻¹) :=
    Finsupp.ext fun x => by
      have h := DFunLike.congr_fun hgD x
      simp only [principal_apply, Finsupp.add_apply, Finsupp.neg_apply, Finsupp.smul_apply,
        nsmul_eq_mul] at h
      simp only [Finsupp.add_apply, Finsupp.smul_apply, principal_apply, nsmul_eq_mul,
        ord_mul x (pow_ne_zero 2 ha0') (inv_ne_zero hg), ord_inv, ord_pow]
      omega
  have hf0 : a ^ 2 * g⁻¹ ≠ 0 := mul_ne_zero (pow_ne_zero 2 ha0') (inv_ne_zero hg)
  have hmem : a ^ 2 * g⁻¹ ∈ H0 (divisorLattice G) := mem_H0_divisorLattice.2 <| Or.inr fun x => by
    have h := DFunLike.congr_fun hD x
    simp only [Finsupp.add_apply, Finsupp.smul_apply, principal_apply, nsmul_eq_mul] at h
    have := (mem_H0_divisorLattice.1 ha).resolve_left ha0' x
    omega
  refine ⟨_, D₁ + principal (k := k) a, hf0, hmem, (isHalvable_iff hG O hm hf0 hmem).2 fun x => ?_,
    hD, ?_⟩
  · have h := DFunLike.congr_fun hD x
    simp only [Finsupp.add_apply, Finsupp.smul_apply, principal_apply, nsmul_eq_mul] at h
    exact ⟨D₁ x + ord x a, by omega⟩
  · rw [QuotientAddGroup.mk_add, add_eq_left]
    exact (QuotientAddGroup.eq_zero_iff _).2
      (show principal a ∈ principalDivisors k K from ⟨a, ha0', rfl⟩)

omit [CharZero k] in
/-- **Two sections give one class exactly when their product is a square.** -/
theorem divisorClass_eq_iff {G D D' : Place k K →₀ ℤ} {f f' : K} (hf : f ≠ 0) (hf' : f' ≠ 0)
    (hfG : f ∈ H0 (divisorLattice G)) (hf'G : f' ∈ H0 (divisorLattice G))
    (hD : 2 • D = G + principal f) (hD' : 2 • D' = G + principal f') :
    (D : DivisorClass k K) = D' ↔ ∃ h ∈ H0 (divisorLattice G), h ^ 2 = f * f' := by
  have hx := fun x => DFunLike.congr_fun hD x
  have hx' := fun x => DFunLike.congr_fun hD' x
  simp only [Finsupp.add_apply, Finsupp.smul_apply, principal_apply, nsmul_eq_mul] at hx hx'
  constructor
  · intro h
    rw [QuotientAddGroup.eq] at h
    obtain ⟨g, hg, hgD⟩ := h
    have hgx : ∀ x, ord x g = D' x - D x := fun x => by
      have := DFunLike.congr_fun hgD x
      simp only [principal_apply, Finsupp.add_apply, Finsupp.neg_apply] at this
      omega
    have hu : f' / (f * g ^ 2) ≠ 0 := div_ne_zero hf' (mul_ne_zero hf (pow_ne_zero 2 hg))
    obtain ⟨c, hc⟩ := exists_eq_algebraMap_of_forall_mem (k := k) (f := f' / (f * g ^ 2)) fun x => by
      rw [mem_ring_iff x hu, div_eq_mul_inv,
        ord_mul x hf' (inv_ne_zero (mul_ne_zero hf (pow_ne_zero 2 hg))), ord_inv,
        ord_mul x hf (pow_ne_zero 2 hg), ord_pow, hgx]
      have := hx x
      have := hx' x
      omega
    obtain ⟨e, rfl⟩ := IsAlgClosed.exists_eq_mul_self c
    have he : algebraMap k K e ≠ 0 := fun h0 => hu (by rw [hc, map_mul, h0, mul_zero])
    refine ⟨algebraMap k K e * (f * g), mem_H0_divisorLattice.2 <| Or.inr fun x => ?_, ?_⟩
    · rw [ord_mul x he (mul_ne_zero hf hg), ord_algebraMap, ord_mul x hf hg, hgx]
      have := hx x
      have := hx' x
      have := (mem_H0_divisorLattice.1 hfG).resolve_left hf x
      have := (mem_H0_divisorLattice.1 hf'G).resolve_left hf' x
      omega
    · have : f' = algebraMap k K (e * e) * (f * g ^ 2) := by
        rw [← hc, div_mul_cancel₀ _ (mul_ne_zero hf (pow_ne_zero 2 hg))]
      rw [this, map_mul]
      ring
  · rintro ⟨h, -, hh⟩
    have h0 : h ≠ 0 := fun h0 => mul_ne_zero hf hf' (by rw [← hh, h0]; ring)
    rw [QuotientAddGroup.eq]
    refine ⟨h / f, div_ne_zero h0 hf, Finsupp.ext fun x => ?_⟩
    have h1 := congrArg (ord x) hh
    rw [ord_pow, ord_mul x hf hf'] at h1
    rw [principal_apply, div_eq_mul_inv, ord_mul x h0 (inv_ne_zero hf), ord_inv, Finsupp.add_apply,
      Finsupp.neg_apply]
    have := hx x
    have := hx' x
    omega

/-- **At least `n` halves as a finite system of equations and inequations.** -/
theorem exists_halves_family_iff {G : Place k K →₀ ℤ} {d m : ℕ} (hG : degree G = 2 * d)
    (hd : genus k K ≤ d) (O : Place k K) (hm : 2 * d + 2 * genus k K < m) (ι : Type*) :
    (∃ c : ι → halves (G : DivisorClass k K), Function.Injective c) ↔
      ∃ f : ι → K, (∀ i, f i ≠ 0 ∧ f i ∈ H0 (divisorLattice G) ∧
          IsHalvable G O m (m - d + 1 - genus k K) (f i)) ∧
        ∀ i j, i ≠ j → ∀ h ∈ H0 (divisorLattice G), h ^ 2 ≠ f i * f j := by
  constructor
  · rintro ⟨c, hc⟩
    choose f D hf hfG hfh hD hDc using fun i => exists_halvable_of_mem_halves hG hd O hm (c i).2
    refine ⟨f, fun i => ⟨hf i, hfG i, hfh i⟩, fun i j hij h hh he => hij (hc (Subtype.ext ?_))⟩
    rw [← hDc i, ← hDc j]
    exact (divisorClass_eq_iff (hf i) (hf j) (hfG i) (hfG j) (hD i) (hD j)).2 ⟨h, hh, he⟩
  · rintro ⟨f, hf, hne⟩
    have hev := fun i => (isHalvable_iff hG O hm (hf i).1 (hf i).2.1).1 (hf i).2.2
    have hex : ∀ i, ∃ D : Place k K →₀ ℤ, 2 • D = G + principal (f i) := fun i =>
      ⟨(G + principal (f i)).mapRange (fun n => n / 2) (Int.zero_ediv 2), Finsupp.ext fun x => by
        obtain ⟨c, hc⟩ := hev i x
        rw [Finsupp.smul_apply, Finsupp.mapRange_apply, Finsupp.add_apply, principal_apply, hc,
          nsmul_eq_mul]
        omega⟩
    choose D hD using hex
    refine ⟨fun i => ⟨D i, ?_⟩, fun i j hij => by_contra fun h => ?_⟩
    · rw [mem_halves, ← QuotientAddGroup.mk_nsmul, hD i, QuotientAddGroup.mk_add, add_eq_left]
      exact (QuotientAddGroup.eq_zero_iff _).2
        (show principal (f i) ∈ principalDivisors k K from ⟨f i, (hf i).1, rfl⟩)
    · obtain ⟨u, hu, huf⟩ := (divisorClass_eq_iff (hf i).1 (hf j).1 (hf i).2.1 (hf j).2.1
        (hD i) (hD j)).1 (congrArg Subtype.val hij)
      exact hne i j h u hu huf

omit [CharZero k] in
/-- Adding twice a class does not change the number of halves. -/
theorem natCard_halves_add (c e : DivisorClass k K) :
    Nat.card (halves (c + 2 • e)) = Nat.card (halves c) :=
  Nat.card_congr
    { toFun := fun d => ⟨d.1 - e, by rw [mem_halves, nsmul_sub, d.2, add_sub_cancel_right]⟩
      invFun := fun d => ⟨d.1 + e, by rw [mem_halves, nsmul_add, d.2]⟩
      left_inv := fun d => Subtype.ext (sub_add_cancel d.1 e)
      right_inv := fun d => Subtype.ext (add_sub_cancel_right d.1 e) }

end CurveField.Descent
