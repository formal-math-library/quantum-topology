import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Cut.ZeroBand

/-!
# The choice of the ties

On a top face whose exponents are told apart by the ties, negative offsets of the tie
coefficients make the maximiser of the ties single, whatever large factor the values get. At a
band of value zero this exponent has no positive entry at the first edge, and with a large
multiple of the weight of the face it is the single monomial of largest weight.

## Main results

* `exists_tie_selection`: the offsets and the exponent.
-/

namespace ConjectureProofs.FGDuality.Cut

open FockGoncharov FockGoncharov.TrivalentRibbonGraph

variable {E ι : Type*} [Fintype E]

omit [Fintype E] in
/-- Offsets, at most `-2`, at which finitely many vectors of values have combinations that vanish
only when all the values do. -/
theorem exists_offsets {α : Type*} (p : ι → α → ℤ) (X : Finset α) (s : Finset ι) :
    ∃ η : ι → ℤ, (∀ i, η i ≤ -2) ∧
      ∀ x ∈ X, (∑ i ∈ s, η i * p i x) = 0 → ∀ i ∈ s, p i x = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => -2, fun _ => le_rfl, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨η, hη, hs⟩ := ih
    set S : ℤ := ∑ x ∈ X, |∑ i ∈ s, η i * p i x| with hS
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun x _ => abs_nonneg _
    refine ⟨Function.update η a (-(S + 2)), fun i => ?_, fun x hx h => ?_⟩
    · by_cases hi : i = a
      · rw [hi, Function.update_self]
        omega
      · rw [Function.update_of_ne hi]
        exact hη i
    · rw [Finset.sum_insert ha, Function.update_self,
        Finset.sum_congr rfl fun i hi => by
          rw [Function.update_of_ne (ne_of_mem_of_not_mem hi ha)]] at h
      have hle : |∑ i ∈ s, η i * p i x| ≤ S :=
        Finset.single_le_sum (f := fun x => |∑ i ∈ s, η i * p i x|) (fun x _ => abs_nonneg _) hx
      have hpa : p a x = 0 := by
        by_contra hne
        rw [show (∑ i ∈ s, η i * p i x) = (S + 2) * p a x by linarith,
          abs_mul, abs_of_nonneg (by omega : 0 ≤ S + 2)] at hle
        nlinarith [Int.one_le_abs hne]
      rw [hpa, mul_zero, zero_add] at h
      intro i hi
      rcases Finset.mem_insert.1 hi with rfl | hi
      exacts [hpa, hs x hx h i hi]

/-- A large multiple of the weight of a face makes the single maximiser on the face the single
exponent of largest weight. -/
theorem exists_isUniqueTop_smul_add {v₀ u : E → ℤ} {P : LPoly E} {t : ℤ} {m : E → ℤ}
    (ht : IsTopWeight v₀ P t) (hm : m ∈ P.coeff.support) (hmt : pairing v₀ m = t)
    (hu : ∀ n ∈ P.coeff.support, pairing v₀ n = t → n ≠ m → pairing u n < pairing u m) :
    ∃ M₀ : ℤ, ∀ M, M₀ ≤ M → IsUniqueTop (M • v₀ + u) P m := by
  refine ⟨2 * ∑ n ∈ P.coeff.support, |pairing u n| + 1, fun M hM =>
    ⟨Finsupp.mem_support_iff.1 hm, fun n hn hne => ?_⟩⟩
  simp only [pairing_add_left, pairing_smul_left, hmt]
  rcases lt_or_eq_of_le (ht.1 n hn) with hlt | heq
  · have h1 := Finset.single_le_sum (f := fun n => |pairing u n|) (fun _ _ => abs_nonneg _) hn
    have h2 := Finset.single_le_sum (f := fun n => |pairing u n|) (fun _ _ => abs_nonneg _) hm
    have h3 := le_abs_self (pairing u n)
    have h4 := neg_abs_le (pairing u m)
    have h5 := abs_nonneg (pairing u m)
    nlinarith
  · rw [heq]
    linarith [hu n hn heq hne]

variable [DecidableEq E] {Γ : TrivalentRibbonGraph E}

/-- **The choice of the ties.** When the ties tell the exponents of a top face apart, some offsets
give, for every large factor at the values and every larger multiple of the weight of the face,
one and the same single monomial of largest weight, and at every band of value zero its entry at
the first edge is not positive. -/
theorem exists_tie_selection [Fintype ι] {f : FractionRing (MvPolynomial E ℤ)}
    (hf : f ∈ goodLaurent (aAtlas Γ)) {w : List E} {P : LPoly E}
    (hP : evalLP (aAtlas Γ w) P = f) {v₀ : E → ℤ} {t : ℤ} (ht : IsTopWeight v₀ P t)
    (tie : ι → E → ℤ) (val : ι → ℤ)
    (hsep : ∀ m ∈ P.coeff.support, pairing v₀ m = t → ∀ n ∈ P.coeff.support, pairing v₀ n = t →
      (∀ i, pairing (tie i) m = pairing (tie i) n) → m = n) :
    ∃ (η : ι → ℤ) (m : E → ℤ) (K₀ : ℤ), (∀ i, η i ≤ -2) ∧ m ∈ P.coeff.support ∧
      pairing v₀ m = t ∧
      (∀ (i : ι) (z₀ z₁ : E) (v : E → ℤ) (t' : ℤ), val i = 0 →
        tie i = Pi.single z₀ 1 - Pi.single z₁ 1 → IsBand (flips Γ w) z₀ z₁ →
        shear (flips Γ w) v z₀ = 0 → shear (flips Γ w) v z₁ = 0 → IsTopWeight v P t' →
        (∀ k ∈ P.coeff.support, pairing v k = t' → pairing (bandClass z₀ z₁) k ≤ 0) →
        (∀ k ∈ P.coeff.support,
          pairing v k = t' ∧ pairing (bandClass z₀ z₁) k = 0 ↔ pairing v₀ k = t) →
        (∀ j, tie j = tie i ∧ val j = 0 ∨ tie j z₀ = tie j z₁) → m z₀ ≤ 0) ∧
      ∀ K, K₀ ≤ K → ∃ M₀ : ℤ, ∀ M, M₀ ≤ M →
        IsUniqueTop (M • v₀ + ∑ i, (K * val i + η i) • tie i) P m := by
  classical
  set F := P.coeff.support.filter fun n => pairing v₀ n = t with hF
  have memF : ∀ {n}, n ∈ F ↔ n ∈ P.coeff.support ∧ pairing v₀ n = t := fun {n} => Finset.mem_filter
  obtain ⟨m₀, hm₀, hm₀t⟩ := ht.2
  -- the offsets
  obtain ⟨η, hη, hinj⟩ := exists_offsets (fun i (q : (E → ℤ) × (E → ℤ)) =>
    pairing (tie i) q.1 - pairing (tie i) q.2) (F ×ˢ F) Finset.univ
  set A := fun n => ∑ i, val i * pairing (tie i) n with hA
  set B := fun n => ∑ i, η i * pairing (tie i) n with hB
  -- the maximiser of the values, then of the offsets
  obtain ⟨a, ha, hamax⟩ := F.exists_max_image A ⟨m₀, memF.2 ⟨hm₀, hm₀t⟩⟩
  obtain ⟨m, hm, hmmax⟩ := (F.filter fun n => A n = A a).exists_max_image B
    ⟨a, Finset.mem_filter.2 ⟨ha, rfl⟩⟩
  rw [Finset.mem_filter] at hm
  obtain ⟨hmF, hmA⟩ := hm
  obtain ⟨hms, hmt⟩ := memF.1 hmF
  set K₀ : ℤ := 2 * ∑ n ∈ F, |B n| + 1 with hK₀
  have hu : ∀ K n, pairing (∑ i, (K * val i + η i) • tie i) n = K * A n + B n := fun K n => by
    simp only [pairing_sum_smul, hA, hB, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have huniq : ∀ K, K₀ ≤ K → ∀ n ∈ F, n ≠ m → K * A n + B n < K * A m + B m := by
    intro K hK n hn hne
    rcases lt_or_eq_of_le (hmA.symm ▸ hamax n hn : A n ≤ A m) with hlt | heq
    · have h1 := Finset.single_le_sum (f := fun n => |B n|) (fun _ _ => abs_nonneg _) hn
      have h2 := Finset.single_le_sum (f := fun n => |B n|) (fun _ _ => abs_nonneg _) hmF
      have h3 := le_abs_self (B n)
      have h4 := neg_abs_le (B m)
      have h5 := abs_nonneg (B m)
      nlinarith
    · rw [heq]
      refine (add_lt_add_iff_left _).2 (lt_of_le_of_ne
        (hmmax n (Finset.mem_filter.2 ⟨hn, heq.trans hmA⟩))
        fun hBeq => hne (hsep n (memF.1 hn).1 (memF.1 hn).2 m hms hmt fun i => ?_))
      refine sub_eq_zero.1 (hinj (n, m) (Finset.mk_mem_product hn hmF) ?_ i (Finset.mem_univ i))
      simp only [mul_sub, Finset.sum_sub_distrib, sub_eq_zero]
      exact hBeq
  refine ⟨η, m, K₀, hη, hms, hmt,
    fun i z₀ z₁ v t' hi htie hb hs₀ hs₁ hv hle hiff hrest => ?_,
    fun K hK => exists_isUniqueTop_smul_add ht hms hmt fun n hn hnt hne => by
      rw [hu, hu]
      exact huniq K hK n (memF.2 ⟨hn, hnt⟩) hne⟩
  -- the band of value zero
  set J := Finset.univ.filter fun j => tie j = tie i with hJ
  set T : E → ℤ := ∑ j ∈ Jᶜ, (K₀ * val j + η j) • tie j with hT
  have hiJ : i ∈ J := Finset.mem_filter.2 ⟨Finset.mem_univ i, rfl⟩
  have hne : tie i z₀ ≠ tie i z₁ := by
    simp [htie, hb.ne, hb.ne.symm]
  have hval : ∀ j ∈ J, val j = 0 := fun j hj => by
    rcases hrest j with h | h
    · exact h.2
    · exact absurd h (by rw [(Finset.mem_filter.1 hj).2]; exact hne)
  have hTz : T z₀ = T z₁ := by
    simp only [hT, Finset.sum_apply, Pi.smul_apply]
    refine Finset.sum_congr rfl fun j hj => ?_
    rcases hrest j with h | h
    · exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ j, h.1⟩) (Finset.mem_compl.1 hj)
    · rw [h]
  set σ : ℤ := ∑ j ∈ J, η j with hσ
  have hσ0 : σ < 0 := by
    have h1 : σ ≤ ∑ _j ∈ J, (-2 : ℤ) := Finset.sum_le_sum fun j _ => hη j
    have h2 : 0 < J.card := Finset.card_pos.2 ⟨i, hiJ⟩
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    omega
  have hsplit : (∑ j, (K₀ * val j + η j) • tie j) =
      T + σ • (Pi.single z₀ 1 - Pi.single z₁ 1) := by
    rw [← Finset.sum_compl_add_sum J, hσ, Finset.sum_smul, ← htie]
    refine congrArg (T + ·) (Finset.sum_congr rfl fun j hj => ?_)
    rw [hval j hj, mul_zero, zero_add, (Finset.mem_filter.1 hj).2]
  obtain ⟨hmv, hm0⟩ := (hiff m hms).2 hmt
  refine hb.apply_fst_nonpos_of_tie hf hs₀ hs₁ hP hv hle hTz hσ0 hms hmv hm0
    fun n hn hnv hn0 => ?_
  have hnt := (hiff n hn).1 ⟨hnv, hn0⟩
  rw [← hsplit, hu, hu]
  by_cases h : n = m
  · rw [h]
  · exact (huniq K₀ le_rfl n (memF.2 ⟨hn, hnt⟩) h).le

end ConjectureProofs.FGDuality.Cut
