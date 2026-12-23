import Canon.Lemmas.Braid.BandOrder
import Canon.Lemmas.Braid.DualGarsideValues
import Canon.Lemmas.Garside.SummitValues
import Canon.Lemmas.Garside.SuperSummitConj

/-!
# Super summit sets of canonical factors

A simple element `A` other than `1` and `Δ` has infimum `0` and supremum `1`, and no conjugate
of it does better: its length lies strictly between `0` and the length of `Δ`. The super summit
set of `A` is therefore the set of simple elements that are conjugate to `A`. For the band
generators this computes the super summit sets of the canonical factors; the file also holds
the values on three and four strands that the tests of the super summit set use.

## Main results

* `Garside.Summit.Hyp.superSummitSet_simple`: the super summit set of a simple element of
  length strictly between `0` and the length of `Δ`.
* `Braid.dual_isGreatest_inf_two_sided`, `Braid.dual_isLeast_sup_two_sided`: infimum and
  supremum for the band generators, in the two-sided form of Birman, Ko and Lee.
* `Braid.dual_superSummitSet_σ_zero_mul_σ_one`: on three strands the super summit set of
  `σ 0 * σ 1` is `{δ}`.
* `Braid.σ_zero_mul_σ_two_mem_simples`, `Braid.not_isConj_σ_zero_mul_σ_one_σ_zero_mul_σ_two`:
  on four strands `σ 0 * σ 2` is a canonical factor, not conjugate to `σ 0 * σ 1`.
-/

namespace Garside.Summit.Hyp

variable {G : Type*} [Group G] {S : Set G} {Δ : G} {ℓ : G → ℤ}

/-- An element that is shorter than `Δ` has infimum at most `0`. -/
theorem inf_le_zero_of_len_lt (h : Hyp S Δ ℓ) {V : G} (hV : ℓ V < ℓ Δ) :
    Garside.inf S Δ V ≤ 0 := by
  have h1 := (h.len_nonneg (h.inf_mem V)).1
  rw [h.len_mul, h.len_inv, h.len_zpow] at h1
  by_contra hlt
  have hpos : 1 ≤ Garside.inf S Δ V := not_le.mp hlt
  have hΔ := h.len_delta_pos
  have h2 : ℓ Δ ≤ Garside.inf S Δ V * ℓ Δ := by nlinarith
  linarith

/-- An element of positive length has supremum at least `1`. -/
theorem one_le_sup_of_len_pos (h : Hyp S Δ ℓ) {V : G} (hV : 0 < ℓ V) :
    1 ≤ Garside.sup S Δ V := by
  have h1 := (h.len_nonneg (h.sup_mem V)).1
  have hΔ := h.len_delta_pos
  rw [h.len_mul, h.len_inv, h.len_zpow] at h1
  by_contra hlt
  have hle : Garside.sup S Δ V ≤ 0 := by omega
  have h2 : Garside.sup S Δ V * ℓ Δ ≤ 0 := by nlinarith
  linarith

/-- The super summit set of a simple element whose length lies strictly between `0` and the
length of `Δ` consists of the simple elements that are conjugate to it. -/
theorem superSummitSet_simple (h : Hyp S Δ ℓ) {A : G} (hA : A ∈ Garside.simples S Δ)
    (h0 : 0 < ℓ A) (h1 : ℓ A < ℓ Δ) :
    Garside.superSummitSet S Δ A = {V : G | V ∈ Garside.simples S Δ ∧ IsConj A V} := by
  have hinfA : 0 ≤ Garside.inf S Δ A := (h.inf_nonneg_iff A).mpr hA.1
  have hsupA : Garside.sup S Δ A ≤ 1 := h.sup_le_iff.mpr (by simpa using hA.2)
  ext V
  constructor
  · rintro ⟨hconj, hinf, hsup⟩
    have hV1 : V ∈ Submonoid.closure S :=
      (h.inf_nonneg_iff V).mp (hinfA.trans (hinf A (IsConj.refl A)))
    have hV2 : V⁻¹ * Δ ∈ Submonoid.closure S := by
      simpa using h.sup_le_iff.mp ((hsup A (IsConj.refl A)).trans hsupA)
    exact ⟨⟨hV1, hV2⟩, hconj⟩
  · rintro ⟨hV, hconj⟩
    refine ⟨hconj, fun Y hY => ?_, fun Y hY => ?_⟩
    · have hlen : ℓ Y < ℓ Δ := by rwa [h.len_eq_of_isConj hY]
      exact (h.inf_le_zero_of_len_lt hlen).trans ((h.inf_nonneg_iff V).mpr hV.1)
    · have hlen : 0 < ℓ Y := by rwa [h.len_eq_of_isConj hY]
      exact (h.sup_le_iff.mpr (by simpa using hV.2)).trans (h.one_le_sup_of_len_pos hlen)

end Garside.Summit.Hyp

namespace Braid

open Garside Garside.Summit BraidGroup DualThree

variable {n : ℕ}

/-- For the band generators the infimum of a braid `W` is the greatest integer `u` such that
`W = P₁ * δ ^ u * P₂` for products `P₁`, `P₂` of band generators. -/
theorem dual_isGreatest_inf_two_sided (hn : 2 ≤ n) (W : BraidGroup n) :
    IsGreatest {u : ℤ | ∃ P₁ ∈ bandSubmonoid n, ∃ P₂ ∈ bandSubmonoid n,
      W = P₁ * dualGarside n ^ u * P₂} (Garside.inf (bandGenerators n) (dualGarside n) W) := by
  have h := dualSummitHyp n hn
  have e : {u : ℤ | ∃ P₁ ∈ bandSubmonoid n, ∃ P₂ ∈ bandSubmonoid n,
      W = P₁ * dualGarside n ^ u * P₂} =
      {u : ℤ | (dualGarside n ^ u)⁻¹ * W ∈ Submonoid.closure (bandGenerators n)} :=
    Set.ext fun u => exists_eq_mul_dualGarside_zpow_mul_iff
  rw [e]
  exact ⟨h.inf_mem W, fun u hu => h.le_inf_iff.mpr hu⟩

/-- For the band generators the supremum of a braid `W` is the least integer `v` such that
`δ ^ v = P₁ * W * P₂` for products `P₁`, `P₂` of band generators. -/
theorem dual_isLeast_sup_two_sided (hn : 2 ≤ n) (W : BraidGroup n) :
    IsLeast {v : ℤ | ∃ P₁ ∈ bandSubmonoid n, ∃ P₂ ∈ bandSubmonoid n,
      dualGarside n ^ v = P₁ * W * P₂} (Garside.sup (bandGenerators n) (dualGarside n) W) := by
  have h := dualSummitHyp n hn
  have e : {v : ℤ | ∃ P₁ ∈ bandSubmonoid n, ∃ P₂ ∈ bandSubmonoid n,
      dualGarside n ^ v = P₁ * W * P₂} =
      {v : ℤ | W⁻¹ * dualGarside n ^ v ∈ Submonoid.closure (bandGenerators n)} :=
    Set.ext fun v => exists_dualGarside_zpow_eq_mul_mul_iff
  rw [e]
  exact ⟨h.sup_mem W, fun v hv => h.sup_le_iff.mpr hv⟩

/-- The super summit set of a canonical factor other than `1` and `δ` consists of the canonical
factors that are conjugate to it. -/
theorem dual_superSummitSet_simple (hn : 2 ≤ n) {A : BraidGroup n}
    (hA : A ∈ simples (bandGenerators n) (dualGarside n)) (h1 : A ≠ 1)
    (hδ : A ≠ dualGarside n) :
    superSummitSet (bandGenerators n) (dualGarside n) A =
      {V | V ∈ simples (bandGenerators n) (dualGarside n) ∧ IsConj A V} := by
  have h := dualSummitHyp n hn
  have hA0 := h.len_nonneg hA.1
  have hA1 := h.len_nonneg hA.2
  rw [h.len_mul, h.len_inv] at hA1
  refine h.superSummitSet_simple hA ?_ ?_
  · exact lt_of_le_of_ne hA0.1 fun e => h1 (hA0.2 e.symm)
  · refine lt_of_le_of_ne (by linarith [hA1.1]) fun e => hδ ?_
    have := hA1.2 (by linarith)
    exact (inv_mul_eq_one.mp this)

/-- On three strands `σ 0 * σ 1` is conjugate to `δ`. -/
theorem isConj_σ_zero_mul_σ_one_dualGarside :
    IsConj ((σ 0 : BraidGroup 3) * σ 1) (dualGarside 3) := by
  rw [dualGarside_three]
  exact isConj_iff.2 ⟨(σ 0)⁻¹, by group⟩

/-- On three strands the super summit set of `σ 0 * σ 1` is `{δ}`. -/
theorem dual_superSummitSet_σ_zero_mul_σ_one :
    superSummitSet (bandGenerators 3) (dualGarside 3) ((σ 0 : BraidGroup 3) * σ 1) =
      {dualGarside 3} := by
  rw [← superSummitSet_eq_of_isConj _ _ isConj_σ_zero_mul_σ_one_dualGarside]
  simpa using dual_superSummitSet_dualGarside_zpow (n := 3) (by norm_num) 1

/-! ### Four strands -/

/-- For four strands `δ` is `σ 2 * σ 1 * σ 0`. -/
theorem dualGarside_four : dualGarside 4 = (σ 2 : BraidGroup 4) * σ 1 * σ 0 := by
  rw [dualGarside_eq_prod]
  simp [List.finRange, mul_assoc]

/-- On four strands the band generator of the strands `2` and `0` is the conjugate of `σ 0` by
`σ 1`. -/
theorem band_two_zero_four : band (2 : Fin 4) 0 = (σ 1 : BraidGroup 4) * σ 0 * (σ 1)⁻¹ := by
  simp [band, descendingSegment, List.finRange]

/-- On four strands `(σ 0 * σ 2)⁻¹ * δ` is the band generator of the strands `2` and `0`. -/
theorem σ_zero_mul_σ_two_inv_mul_dualGarside :
    ((σ 0 : BraidGroup 4) * σ 2)⁻¹ * dualGarside 4 = band (2 : Fin 4) 0 := by
  have hb : (σ 0 : BraidGroup 4) * σ 1 * σ 0 = σ 1 * σ 0 * σ 1 :=
    σ_braid (i := (0 : Fin (4 - 1))) (j := (1 : Fin (4 - 1))) rfl
  have hc : (σ 0 : BraidGroup 4) * σ 2 = σ 2 * σ 0 :=
    σ_comm (i := (0 : Fin (4 - 1))) (j := (2 : Fin (4 - 1))) (by decide)
  have e : (σ 1 : BraidGroup 4) * σ 0 = (σ 0)⁻¹ * (σ 1 * σ 0 * σ 1) := by
    rw [← hb]
    group
  rw [dualGarside_four, band_two_zero_four, hc, e]
  group

/-- On four strands `σ 0 * σ 2` is a canonical factor. -/
theorem σ_zero_mul_σ_two_mem_simples :
    (σ 0 : BraidGroup 4) * σ 2 ∈ simples (bandGenerators 4) (dualGarside 4) := by
  refine ⟨Submonoid.mul_mem _ (Submonoid.subset_closure (σ_mem_bandGenerators _))
    (Submonoid.subset_closure (σ_mem_bandGenerators _)), ?_⟩
  rw [σ_zero_mul_σ_two_inv_mul_dualGarside]
  exact Submonoid.subset_closure ⟨2, 0, by decide, rfl⟩

/-- On four strands `σ 0 * σ 2` is neither `1` nor `δ`. -/
theorem σ_zero_mul_σ_two_ne :
    (σ 0 : BraidGroup 4) * σ 2 ≠ 1 ∧ (σ 0 : BraidGroup 4) * σ 2 ≠ dualGarside 4 := by
  have e : Multiplicative.toAdd (exponentSum 4 ((σ 0 : BraidGroup 4) * σ 2)) = 2 := by
    rw [toAdd_exponentSum_mul, toAdd_exponentSum_σ, toAdd_exponentSum_σ]
    rfl
  constructor
  · intro h
    rw [h] at e
    simp at e
  · intro h
    rw [h, DualGarside.toAdd_exponentSum_dualGarside] at e
    norm_num at e

/-- Conjugate braids have conjugate permutations, so the square of one permutation is trivial
exactly when the square of the other is. -/
theorem toPerm_sq_eq_one_iff_of_isConj {a b : BraidGroup n} (h : IsConj a b) :
    toPerm n a ^ 2 = 1 ↔ toPerm n b ^ 2 = 1 := by
  obtain ⟨c, rfl⟩ := isConj_iff.1 h
  simp only [map_mul, map_inv]
  constructor
  · intro e
    rw [conj_pow, e]
    group
  · intro e
    rw [conj_pow] at e
    have := congrArg (fun x => (toPerm n c)⁻¹ * x * toPerm n c) e
    simpa [mul_assoc] using this

/-- On four strands `σ 0 * σ 1` and `σ 0 * σ 2` are not conjugate: the permutation of the first
is a cycle of length three, that of the second a product of two disjoint transpositions. -/
theorem not_isConj_σ_zero_mul_σ_one_σ_zero_mul_σ_two :
    ¬IsConj ((σ 0 : BraidGroup 4) * σ 1) ((σ 0 : BraidGroup 4) * σ 2) := by
  intro h
  have h2 := (toPerm_sq_eq_one_iff_of_isConj h).2
  simp only [map_mul, toPerm_σ] at h2
  exact absurd (h2 (by decide)) (by decide)

end Braid
