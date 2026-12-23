/-
Tests for the positive permutation braids.
-/
import Canon.Homfly.AnnulusClosure.PermutationBraid
import Canon.Lemmas.Braid.ExponentSum
import Canon.Lemmas.ComparisonTheorems.AnnulusClosure.PermutationWord
import Canon.Lemmas.ComparisonTheorems.AnnulusClosure.StringCrossings

/-!
# Tests for positive permutation braids

The three properties by which Aiston and Morton single out the braid hold for it and for no other
braid. The braid of a transposition of neighbours is a generator, that of the cycle is the braid
whose closure is `A_m`, and there are as many of these braids as permutations.
-/

namespace ComparisonTheorems.AnnulusClosure.PermutationBraidSanity

noncomputable section

open Braid Garside.Perm

/-- The library builds the same braid in another way, from the permutation that leads from the
bottom to the top. -/
theorem eq_positivePermBraid {n : ℕ} (π : Equiv.Perm (Fin n)) :
    positivePermutationBraid π = Hecke.positivePermBraid π⁻¹ :=
  artinEquiv_permBraid π

/-- A word of positive letters is a product of generators. -/
theorem mk_positiveWord {m : ℕ} (w : List (Fin m)) :
    Braid.BraidGroup.mk (m + 1) (FreeGroup.mk (positiveWord w)) =
      (w.map fun i => Braid.BraidGroup.σ (n := m + 1) i).prod := by
  induction w with
  | nil => exact map_one _
  | cons i w ih =>
    rw [List.map_cons, List.prod_cons, ← ih]
    exact map_mul (Braid.BraidGroup.mk (m + 1)) (FreeGroup.of i) (FreeGroup.mk (positiveWord w))

/-- **The three properties of the source.** The positive permutation braid of `π` is the one braid
that is given by a word of positive letters in which the string from the point `k` of the top ends
at the point `π k` of the bottom and any two strings cross at most once. -/
theorem singled_out : ∀ {n : ℕ} (π : Equiv.Perm (Fin n)) (β : Braid.BraidGroup n),
    β = positivePermutationBraid π ↔ ∃ w : List (Fin (n - 1) × Bool),
      β = Braid.BraidGroup.mk n (FreeGroup.mk w) ∧ (∀ a ∈ w, a.2 = true) ∧
      (∀ k, strand w k w.length = ((π k : ℕ) : ℂ)) ∧
      ∀ k l, k ≠ l → {t : ℝ | (strand w k t).re = (strand w l t).re}.Subsingleton := by
  intro n π β
  rcases n with _ | m
  · have h : ∀ γ : Braid.BraidGroup 0, γ = 1 := fun γ => by
      have := Braid.BraidGroup.subsingleton_of_le_one (n := 0) (Nat.zero_le 1)
      exact Subsingleton.elim _ _
    exact iff_of_true ((h _).trans (h _).symm) ⟨[], (h _).trans (h _).symm, by simp,
      fun k => k.elim0, fun k => k.elim0⟩
  constructor
  · rintro rfl
    obtain ⟨w, hw, hr⟩ := exists_isReduced π⁻¹
    refine ⟨positiveWord w, ?_, ?_, fun k => ?_, fun k l hkl =>
      (isReduced_iff_crossingTimes w).1 hr k l hkl⟩
    · rw [mk_positiveWord, eq_positivePermBraid, Hecke.positivePermBraid, ← hw]
      exact permBraid_wordPerm (braidRel_σ m) hr
    · simp [positiveWord]
    · rw [strand_length, strandPerm_positiveWord, hw, inv_inv]
  · rintro ⟨w, rfl, hpos, hends, hcross⟩
    obtain ⟨u, rfl⟩ : ∃ u : List (Fin m), w = positiveWord u :=
      ⟨w.map Prod.fst, by
        rw [positiveWord, List.map_map]
        exact (List.map_id w).symm.trans (List.map_congr_left fun a ha =>
          Prod.ext rfl (hpos a ha))⟩
    have hr := (isReduced_iff_crossingTimes u).2 hcross
    have hu : wordPerm u = π⁻¹ := by
      rw [← inv_inj, inv_inv, ← strandPerm_positiveWord]
      refine Equiv.ext fun k => Fin.ext ?_
      have h := hends k
      rw [strand_length] at h
      exact_mod_cast h
    rw [mk_positiveWord, eq_positivePermBraid, Hecke.positivePermBraid, ← hu]
    exact (permBraid_wordPerm (braidRel_σ m) hr).symm

/-- The permutation of the braid, in the convention of the library: from the bottom to the top. -/
theorem toPerm_eq : ∀ {n : ℕ} (π : Equiv.Perm (Fin n)),
    Braid.BraidGroup.toPerm n (positivePermutationBraid π) = π⁻¹ := by
  intro n π
  obtain ⟨w, hw, -, hends, -⟩ := (singled_out π _).1 rfl
  rw [hw, ← inv_inj, inv_inv, ← strandPerm_eq_toPerm_inv]
  refine Equiv.ext fun k => Fin.ext ?_
  have h := hends k
  rw [strand_length] at h
  exact_mod_cast h

/-- Different permutations have different braids, so there are `n!` of them on `n` strings. -/
theorem injective (n : ℕ) :
    Function.Injective (positivePermutationBraid : Equiv.Perm (Fin n) → Braid.BraidGroup n) :=
  fun π ρ h => inv_injective (by rw [← toPerm_eq, ← toPerm_eq, h])

/-- The braid has one positive crossing for each inversion of the permutation. -/
theorem exponentSum_eq : ∀ {n : ℕ} (π : Equiv.Perm (Fin n)),
    Multiplicative.toAdd (Braid.BraidGroup.exponentSum n (positivePermutationBraid π)) =
      invCount π := by
  intro n π
  rcases n with _ | m
  · rw [eq_positivePermBraid, Hecke.positivePermBraid, map_one, toAdd_one]
    exact (Nat.cast_eq_zero.2 (Finset.card_eq_zero.2 (Finset.eq_empty_of_isEmpty _))).symm
  obtain ⟨w, hw, hr⟩ := exists_isReduced π⁻¹
  rw [eq_positivePermBraid, Hecke.positivePermBraid, ← invCount_inv π, ← hw,
    permBraid_wordPerm (braidRel_σ m) hr, hr, map_list_prod, List.map_map]
  have h : (⇑(Braid.BraidGroup.exponentSum (m + 1)) ∘
      fun i : Fin m => Braid.BraidGroup.σ (n := m + 1) i) = fun _ => Multiplicative.ofAdd (1 : ℤ) :=
    funext fun i => Braid.BraidGroup.lift_σ (n := m + 1) _ _ _ i
  rw [h, List.map_const', List.prod_replicate, toAdd_pow]
  simp

/-- The braid of the identity is trivial. -/
theorem identity (n : ℕ) : positivePermutationBraid (1 : Equiv.Perm (Fin n)) = 1 :=
  ((singled_out 1 1).2 ⟨[], (map_one _).symm, by simp, fun k => rfl, fun k l hkl t ht =>
    absurd (Fin.ext (by exact_mod_cast (show ((k : ℕ) : ℝ) = (l : ℕ) from ht))) hkl⟩).symm

/-- The braid of the transposition of two neighbours is the elementary braid. -/
theorem transposition {m : ℕ} (i : Fin m) :
    positivePermutationBraid (Equiv.swap i.castSucc i.succ) =
      Braid.BraidGroup.σ (n := m + 1) i := by
  rw [eq_positivePermBraid, Equiv.swap_inv]
  exact permBraid_adjSwap (braidRel_σ m) i

/-- The cycle `0 ↦ 1 ↦ ⋯ ↦ m ↦ 0` in terms of neighbours. -/
theorem wordPerm_finRange (m : ℕ) : wordPerm (List.finRange m) = finRotate (m + 1) := by
  have hs : ∀ {k : ℕ} (w : List (Fin k)), wordPerm (w.map Fin.succ) 0 = 0 ∧
      ∀ j, wordPerm (w.map Fin.succ) j.succ = (wordPerm w j).succ := by
    intro k w
    induction w with
    | nil => simp
    | cons i w ih =>
      simp only [List.map_cons, wordPerm_cons, Equiv.Perm.mul_apply, ih.1, ih.2]
      refine ⟨?_, fun j => ?_⟩ <;> ext <;>
        simp only [Garside.Perm.adjSwap_val, Fin.val_succ, Fin.val_zero] <;> split_ifs <;> omega
  induction m with
  | zero => ext j; omega
  | succ m ih =>
    ext j
    rw [List.finRange_succ, wordPerm_cons, Equiv.Perm.mul_apply]
    refine Fin.cases ?_ (fun j => ?_) j
    · rw [(hs _).1, Garside.Perm.adjSwap_val]
      simp
    · rw [(hs _).2, ih, Garside.Perm.adjSwap_val]
      rcases eq_or_ne j (Fin.last m) with rfl | hj
      · rw [finRotate_last, Fin.succ_last, finRotate_last]
        simp
      · rw [Fin.val_succ, coe_finRotate_of_ne_last hj, coe_finRotate_of_ne_last fun h => hj
          (Fin.succ_injective _ (h.trans (Fin.succ_last m).symm))]
        simp

/-- A word in which the letters increase is reduced. -/
theorem isReduced_of_pairwise {m : ℕ} {w : List (Fin m)} (h : w.Pairwise (· < ·)) :
    Garside.Perm.IsReduced w := by
  have hfix : ∀ {w : List (Fin m)} {j : Fin (m + 1)}, (∀ i ∈ w, (j : ℕ) < i) →
      wordPerm w j = j := by
    intro w j hw
    induction w with
    | nil => rfl
    | cons i w ih =>
      rw [wordPerm_cons, Equiv.Perm.mul_apply, ih fun i hi => hw i (List.mem_cons_of_mem _ hi)]
      have := hw i List.mem_cons_self
      exact adjSwap_apply_of_ne (by omega) (by omega)
  induction w with
  | nil => exact isReduced_nil
  | cons i w ih =>
    obtain ⟨hi, hw⟩ := List.pairwise_cons.1 h
    refine (isReduced_cons_iff i w).2 ⟨ih hw, ?_⟩
    have h1 : ∀ j : Fin (m + 1), (j : ℕ) ≤ i → (wordPerm w)⁻¹ j = j := fun j hj => by
      rw [Equiv.Perm.inv_eq_iff_eq]
      exact (hfix fun k hk => lt_of_le_of_lt hj (hi k hk)).symm
    rw [h1 i.castSucc le_rfl]
    by_contra hc
    have h2 := h1 ((wordPerm w)⁻¹ i.succ) (by simpa [Fin.le_def] using hc)
    have h3 := (wordPerm w)⁻¹.injective h2
    rw [h3] at hc
    exact hc Fin.castSucc_lt_succ

/-- The braid of the cycle `0 ↦ 1 ↦ ⋯ ↦ m ↦ 0`, whose closure is the element `A_(m+1)` of the skein
of the annulus: the last string passes over to the first place. -/
theorem cycle (m : ℕ) : positivePermutationBraid (finRotate (m + 1)) =
    ((List.finRange m).map fun i => Braid.BraidGroup.σ (n := m + 1) i).reverse.prod := by
  have hr : Garside.Perm.IsReduced (List.finRange m).reverse :=
    (isReduced_of_pairwise (List.pairwise_lt_finRange m)).reverse
  rw [eq_positivePermBraid, Hecke.positivePermBraid, ← wordPerm_finRange, ← wordPerm_reverse,
    ← List.map_reverse]
  exact permBraid_wordPerm (braidRel_σ m) hr

/-- The full twist of two strings, in which they cross twice, is no positive permutation braid. -/
theorem fullTwist_ne : ∀ π : Equiv.Perm (Fin 2),
    positivePermutationBraid π ≠ Braid.BraidGroup.σ (0 : Fin (2 - 1)) ^ 2 := by
  intro π h
  have h1 := exponentSum_eq π
  have h2 : ∀ ρ : Equiv.Perm (Fin 2), invCount ρ ≤ 1 := by decide
  have h3 := h2 π
  rw [h, map_pow, toAdd_pow, Braid.BraidGroup.exponentSum, Braid.BraidGroup.lift_σ] at h1
  simp at h1
  omega

/-- Neither is a negative crossing. -/
theorem negative_ne : ∀ π : Equiv.Perm (Fin 2),
    positivePermutationBraid π ≠ (Braid.BraidGroup.σ (0 : Fin (2 - 1)))⁻¹ := by
  intro π h
  have h1 := exponentSum_eq π
  rw [h, map_inv, toAdd_inv, Braid.BraidGroup.exponentSum, Braid.BraidGroup.lift_σ,
    toAdd_ofAdd] at h1
  omega

end

end ComparisonTheorems.AnnulusClosure.PermutationBraidSanity
