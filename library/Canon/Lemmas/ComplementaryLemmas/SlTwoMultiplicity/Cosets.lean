import Canon.Lemmas.ComplementaryLemmas.SlTwoMultiplicity.Reduced

/-!
# Products of crossings and cosets of permutations

The element of a permutation in the nil affine Hecke algebra is the product of the element of a
permutation that is increasing on the first letters and of crossings of the first strands.
-/

noncomputable section

open Equiv MvPolynomial QuiverHecke TwoKacMoody

namespace ComplementaryLemmas.SlTwoMultiplicity

universe u

/-- The permutations of the definition are increasing on the first `a` letters. -/
theorem apply_lt_apply {m a : ℕ} {w : Perm (Fin m)} (hw : w ∈ minLeftCosetReps m a) {x y : Fin m}
    (h : x < y) (hy : (y : ℕ) < a) : w x < w y := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨y, hym⟩ := y
  obtain ⟨d, rfl⟩ : ∃ d, y = x + d + 1 := ⟨y - x - 1, by have := Fin.mk_lt_mk.1 h; omega⟩
  induction d with
  | zero => exact hw x hym hy
  | succ d ih =>
    have hy : x + (d + 1) + 1 < a := hy
    exact (ih (by omega) (show x + d + 1 < a by omega) (Fin.mk_lt_mk.2 (by omega))).trans
      (hw (x + (d + 1)) hym hy)

variable {n : ℕ}

/-- The length of the product of a permutation that is increasing on the first letters and of a
permutation of the first letters. -/
theorem coxeterLength_mul_of_mem {a : ℕ} {u v : Perm (Fin (n + 1))}
    (hu : u ∈ minLeftCosetReps (n + 1) a) (hv : ∀ x : Fin (n + 1), a ≤ x → v x = x) :
    Perm.coxeterLength n (u * v) = Perm.coxeterLength n u + Perm.coxeterLength n v := by
  have hva {x : Fin (n + 1)} (hx : (x : ℕ) < a) : (v x : ℕ) < a := by
    by_contra! h
    have := v.injective (hv _ h)
    omega
  have hva' {x : Fin (n + 1)} (hx : (v x : ℕ) < a) : (x : ℕ) < a := by
    by_contra! h
    rw [hv x h] at hx
    omega
  rw [Schubert.hLenInv, Schubert.hLenInv, Schubert.hLenInv, Schubert.inversionCount,
    ← Finset.card_filter_add_card_filter_not (fun p : Fin (n + 1) × Fin (n + 1) => a ≤ (p.2 : ℕ))]
  congr 1
  · refine Finset.card_bij (fun p _ => (v p.1, v p.2)) (fun p hp => ?_) (fun p _ q _ h => ?_)
      fun q hq => ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      refine ⟨?_, hp.1.2⟩
      rw [hv _ hp.2]
      by_cases h : (p.1 : ℕ) < a
      · exact Fin.lt_def.2 ((hva h).trans_le hp.2)
      · rw [hv _ (not_lt.1 h)]
        exact hp.1.1
    · exact Prod.ext (v.injective (congrArg Prod.fst h)) (v.injective (congrArg Prod.snd h))
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      have h₂ : a ≤ (q.2 : ℕ) := by
        by_contra! h
        exact (apply_lt_apply hu hq.1 h).asymm hq.2
      refine ⟨(v⁻¹ q.1, q.2), ⟨⟨?_, ?_⟩, h₂⟩, Prod.ext (by simp) (hv _ h₂)⟩
      · by_cases h : (q.1 : ℕ) < a
        · exact Fin.lt_def.2 ((hva' (by simpa using h)).trans_le h₂)
        · rw [show v⁻¹ q.1 = q.1 from v.injective (by simp [hv _ (not_lt.1 h)])]
          exact hq.1
      · simpa [hv _ h₂] using hq.2
  · rw [Schubert.inversionCount]
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
    constructor
    · rintro ⟨⟨h₁, h₂⟩, h₃⟩
      refine ⟨h₁, ?_⟩
      by_contra! h
      have h₄ : v p.1 < v p.2 := h.lt_of_ne (v.injective.ne h₁.ne)
      exact (apply_lt_apply hu h₄ (hva h₃)).asymm h₂
    · rintro ⟨h₁, h₂⟩
      have h₃ : (p.2 : ℕ) < a := by
        by_contra! h
        rw [hv _ h] at h₂
        have h₄ := v.injective (hv _ (h.trans h₂.le))
        rw [h₄] at h₂
        exact h₁.asymm h₂
      exact ⟨⟨h₁, apply_lt_apply hu h₂ (hva ((Fin.lt_def.1 h₁).trans h₃))⟩, h₃⟩

variable (k : Type u) [CommRing k]

/-- The element of the permutation that exchanges two neighbours is the crossing. -/
theorem permT_coxeterGen (j : Fin n) :
    permT k (n + 1) (Perm.coxeterGen n j) = NilAffineHecke.T k (n + 1) j := by
  have h := prod_eq_permT k [j] (by
    rw [List.map_singleton, List.prod_singleton, Schubert.coxeterLength_coxeterGen]
    rfl)
  rwa [List.map_singleton, List.map_singleton, List.prod_singleton, List.prod_singleton,
    eq_comm] at h

/-- Every permutation comes from one that is increasing on the first letters, by crossings of the
first strands. -/
theorem exists_permT_eq_mul {m : ℕ} (a : ℕ) (v : Perm (Fin m)) :
    ∃ w ∈ minLeftCosetReps m a, ∃ x ∈ finiteNilHecke k m a, permT k m v = permT k m w * x := by
  cases m with
  | zero => exact ⟨v, fun j hj => absurd hj (by omega), 1, one_mem _, (mul_one _).symm⟩
  | succ n =>
    induction hl : Perm.coxeterLength n v using Nat.strong_induction_on generalizing v with
    | _ l ih =>
      by_cases hv : v ∈ minLeftCosetReps (n + 1) a
      · exact ⟨v, hv, 1, one_mem _, (mul_one _).symm⟩
      · obtain ⟨j, hj, hja, hlt⟩ : ∃ (j : ℕ) (h : j + 1 < n + 1), j + 1 < a ∧
            ¬v ⟨j, by omega⟩ < v ⟨j + 1, h⟩ := by simpa [minLeftCosetReps] using hv
        let i : Fin n := ⟨j, by omega⟩
        have hd : v i.succ < v i.castSucc := (not_lt.1 hlt).lt_of_ne fun h => by
          simpa using congrArg Fin.val (v.injective h)
        have hl' := coxeterLength_mul_coxeterGen n hd
        obtain ⟨w, hw, x, hx, h⟩ := ih _ (by omega) (v * Perm.coxeterGen n i) rfl
        refine ⟨w, hw, x * NilAffineHecke.T k (n + 1) j,
          mul_mem hx (Algebra.subset_adjoin ⟨j, show j < a - 1 by omega, rfl⟩), ?_⟩
        have h₁ := permT_mul k (v * Perm.coxeterGen n i) (Perm.coxeterGen n i)
        rw [mul_assoc, Schubert.gen_sq, mul_one, Schubert.coxeterLength_coxeterGen, hl',
          if_pos rfl, permT_coxeterGen, h, mul_assoc] at h₁
        exact h₁.symm

/-- Every permutation comes from one whose inverse is increasing on the first letters, by crossings
of the first strands. -/
theorem exists_permT_eq_mul_right {m : ℕ} (a : ℕ) (v : Perm (Fin m)) :
    ∃ w ∈ minRightCosetReps m a, ∃ x ∈ finiteNilHecke k m a, permT k m v = x * permT k m w := by
  cases m with
  | zero => exact ⟨v, fun j hj => absurd hj (by omega), 1, one_mem _, (one_mul _).symm⟩
  | succ n =>
    induction hl : Perm.coxeterLength n v using Nat.strong_induction_on generalizing v with
    | _ l ih =>
      by_cases hv : v⁻¹ ∈ minLeftCosetReps (n + 1) a
      · exact ⟨v, hv, 1, one_mem _, (one_mul _).symm⟩
      · obtain ⟨j, hj, hja, hlt⟩ : ∃ (j : ℕ) (h : j + 1 < n + 1), j + 1 < a ∧
            ¬v⁻¹ ⟨j, by omega⟩ < v⁻¹ ⟨j + 1, h⟩ := by simpa [minLeftCosetReps] using hv
        let i : Fin n := ⟨j, by omega⟩
        have hd : v⁻¹ i.succ < v⁻¹ i.castSucc := (not_lt.1 hlt).lt_of_ne fun h => by
          simpa using congrArg Fin.val (v⁻¹.injective h)
        have hl' := coxeterLength_mul_coxeterGen n hd
        rw [← Schubert.coxeterLength_inv, mul_inv_rev, inv_inv, Schubert.coxeterLength_inv,
          show (Perm.coxeterGen n i)⁻¹ = Perm.coxeterGen n i from swap_inv _ _] at hl'
        obtain ⟨w, hw, x, hx, h⟩ := ih _ (by omega) (Perm.coxeterGen n i * v) rfl
        refine ⟨w, hw, NilAffineHecke.T k (n + 1) j * x,
          mul_mem (Algebra.subset_adjoin ⟨j, show j < a - 1 by omega, rfl⟩) hx, ?_⟩
        have h₁ := permT_mul k (Perm.coxeterGen n i) (Perm.coxeterGen n i * v)
        rw [← mul_assoc, Schubert.gen_sq, one_mul, Schubert.coxeterLength_coxeterGen,
          if_pos (by omega), permT_coxeterGen, h, ← mul_assoc] at h₁
        exact h₁.symm

/-- The element of the identity. -/
theorem permT_one (m : ℕ) : permT k m 1 = 1 := by
  cases m with
  | zero => rfl
  | succ n => exact (prod_eq_permT k [] (Schubert.coxeterLength_one n)).symm

/-- The elements of the permutations span the nil Hecke algebra. -/
theorem toSubmodule_finiteNilHecke (m : ℕ) :
    Subalgebra.toSubmodule (finiteNilHecke k m m) = Submodule.span k (Set.range (permT k m)) := by
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rw [finiteNilHecke, Algebra.adjoin_eq_span, Submodule.span_le]
    intro x hx
    induction hx using Submonoid.closure_induction_left with
    | one => exact Submodule.subset_span ⟨1, permT_one k m⟩
    | mul_left x hx y hy ih =>
      obtain ⟨j, hj, rfl⟩ := hx
      have hj : j < m - 1 := hj
      cases m with
      | zero => omega
      | succ n =>
        have h : Submodule.span k (Set.range (permT k (n + 1))) ≤
            (Submodule.span k (Set.range (permT k (n + 1)))).comap
              (LinearMap.mulLeft k (NilAffineHecke.T k (n + 1) j)) := by
          rw [Submodule.span_le]
          rintro _ ⟨w, rfl⟩
          change NilAffineHecke.T k (n + 1) j * permT k (n + 1) w ∈ Submodule.span k _
          rw [show NilAffineHecke.T k (n + 1) j = permT k (n + 1) (Perm.coxeterGen n ⟨j, hj⟩) from
            (permT_coxeterGen k ⟨j, hj⟩).symm, permT_mul]
          split_ifs
          · exact Submodule.subset_span ⟨_, rfl⟩
          · exact zero_mem _
        exact h ih
  · rintro _ ⟨w, rfl⟩
    refine list_prod_mem (S := finiteNilHecke k m m) fun x hx => ?_
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
    by_cases hj : j < m - 1
    · exact Algebra.subset_adjoin ⟨j, hj, rfl⟩
    · rw [NilAffineHecke.T, dif_neg hj]
      exact one_mem _

end ComplementaryLemmas.SlTwoMultiplicity
