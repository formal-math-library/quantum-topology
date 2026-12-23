import Canon.Braid.Box
import Canon.Lemmas.Braid.Geometric

/-!
# The box of the braids is compact

## Main results

* `Braid.Traversal.isClosed_braidBox`, `Braid.isCompact_braidBox`.
* `Braid.exists_notMem_image_braidBox`: a closed curve that meets the image of the box of the
  braids, under a map that is continuous and injective on the box, only in the image of the
  vertical segments is not contained in the image of the box.
-/

open Set

namespace Braid

namespace Traversal

/-- The coordinates of space are continuous. -/
theorem continuous_coord (i : Fin 3) : Continuous fun p : EuclideanSpace ℝ (Fin 3) => p i :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous

/-- The box of the braids on `n` strands is closed. -/
theorem isClosed_braidBox (n : ℕ) : IsClosed (braidBox n) := by
  have h0 := continuous_coord 0
  have h1 := continuous_coord 1
  have h2 := continuous_coord 2
  have : braidBox n = ((({p | (-1 / 2 : ℝ) ≤ p 0} ∩ {p | p 0 ≤ (n : ℝ) - 1 / 2}) ∩
      ({p | (-1 : ℝ) ≤ p 1} ∩ {p | p 1 ≤ (1 : ℝ)})) ∩
      ({p | (0 : ℝ) ≤ p 2} ∩ {p | p 2 ≤ (1 : ℝ)})) := by
    ext p
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩
      exact ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩
    · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩
      exact ⟨h1, h2, h3, h4, h5, h6⟩
  rw [this]
  exact (((isClosed_le continuous_const h0).inter (isClosed_le h0 continuous_const)).inter
    ((isClosed_le continuous_const h1).inter (isClosed_le h1 continuous_const))).inter
    ((isClosed_le continuous_const h2).inter (isClosed_le h2 continuous_const))

end Traversal

/-- The box of the braids on `n` strands is compact. -/
theorem isCompact_braidBox (n : ℕ) : IsCompact (braidBox n) := by
  refine Metric.isCompact_of_isClosed_isBounded (Traversal.isClosed_braidBox n) ?_
  refine (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 3))).2
    ⟨(n : ℝ) + 2, ?_⟩
  rintro p ⟨h1, h2, h3, h4, h5, h6⟩
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [show (n : ℝ) + 2 = Real.sqrt (((n : ℝ) + 2) ^ 2) from (Real.sqrt_sq (by linarith)).symm]
  apply Real.sqrt_le_sqrt
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ n + 1 / 2 - p 0)
    (by linarith : (0 : ℝ) ≤ n + 1 / 2 + p 0),
    mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - p 1) (by linarith : (0 : ℝ) ≤ 1 + p 1),
    mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - p 2) (by linarith : (0 : ℝ) ≤ 1 + p 2)]

/-- The geometric braid lies in the box of the braids. -/
theorem _root_.Clasper.geometricBraid_subset_braidBox {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    geometricBraid w ⊆ braidBox n := by
  intro p hp
  obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := geometricBraid_subset_box hp
  rw [abs_le] at h3
  exact ⟨by linarith, by linarith, by linarith [h3.1], by linarith [h3.2], h4, h5⟩

/-- A continuous real function with the same value at `0` and at `2π` takes some value at two
points of `[0, 2π)`. -/
theorem not_injOn_Ico_of_apply_zero_eq {h : ℝ → ℝ} (hc : Continuous h)
    (h0 : h 0 = h (2 * Real.pi)) : ¬ InjOn h (Ico 0 (2 * Real.pi)) := by
  intro hinj
  have hpi : 0 < Real.pi := Real.pi_pos
  have hne : h 0 ≠ h Real.pi := fun e => by
    have := hinj ⟨le_rfl, by linarith⟩ ⟨hpi.le, by linarith⟩ e
    linarith
  have h1 : ∃ t ∈ Icc 0 Real.pi, h t = (h 0 + h Real.pi) / 2 := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact intermediate_value_Icc hpi.le hc.continuousOn ⟨by linarith, by linarith⟩
    · exact intermediate_value_Icc' hpi.le hc.continuousOn ⟨by linarith, by linarith⟩
  have h2 : ∃ t ∈ Icc Real.pi (2 * Real.pi), h t = (h 0 + h Real.pi) / 2 := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact intermediate_value_Icc' (by linarith) hc.continuousOn
        ⟨by rw [← h0]; linarith, by linarith⟩
    · exact intermediate_value_Icc (by linarith) hc.continuousOn
        ⟨by linarith, by rw [← h0]; linarith⟩
  obtain ⟨t₁, ht₁, e₁⟩ := h1
  obtain ⟨t₂, ht₂, e₂⟩ := h2
  have hm0 : (h 0 + h Real.pi) / 2 ≠ h 0 := fun e => hne (by linarith)
  have hmπ : (h 0 + h Real.pi) / 2 ≠ h Real.pi := fun e => hne (by linarith)
  have ht₁π : t₁ < Real.pi := lt_of_le_of_ne ht₁.2 fun e => hmπ (by rw [← e₁, e])
  have hπt₂ : Real.pi < t₂ := lt_of_le_of_ne ht₂.1 fun e => hmπ (by rw [← e₂, ← e])
  have ht₂π : t₂ < 2 * Real.pi := lt_of_le_of_ne ht₂.2 fun e => hm0 (by rw [← e₂, e, ← h0])
  have := hinj ⟨ht₁.1, by linarith⟩ ⟨by linarith, ht₂π⟩ (e₁.trans e₂.symm)
  linarith

/-- **A closed curve is not drawn on the vertical segments.** Let `i` be a map of space that is
continuous and injective on the box of the braids on `n` strands, and let `τ` be a closed curve,
continuous, of period `2π` and injective up to the period, that meets the image of the box only
in the image of the trivial braid, the `n` vertical segments. Then some point of `τ` lies
outside the image of the box. -/
theorem exists_notMem_image_braidBox {M : Type*} [TopologicalSpace M] [T2Space M] {n : ℕ}
    {i : EuclideanSpace ℝ (Fin 3) → M} (hi : ContinuousOn i (braidBox n))
    (hinj : InjOn i (braidBox n)) {τ : ℝ → M} (hτ : Continuous τ)
    (hper : Function.Periodic τ (2 * Real.pi))
    (hτinj : ∀ s t, τ s = τ t → ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hbox : ∀ t, τ t ∈ i '' braidBox n →
      τ t ∈ i '' geometricBraid ([] : List (Fin (n - 1) × Bool))) :
    ∃ t, τ t ∉ i '' braidBox n := by
  by_contra hall
  rw [not_exists] at hall
  have hsub : geometricBraid ([] : List (Fin (n - 1) × Bool)) ⊆ braidBox n :=
    Clasper.geometricBraid_subset_braidBox []
  have hS : ∀ t, ∃ q ∈ geometricBraid ([] : List (Fin (n - 1) × Bool)), i q = τ t :=
    fun t => hbox t (not_not.1 (hall t))
  choose q hqS hq using hS
  -- the lift `q` of the curve to the box is continuous
  have : CompactSpace (braidBox n) := isCompact_iff_compactSpace.1 (isCompact_braidBox n)
  have hiB : Continuous fun p : braidBox n => i p := continuousOn_iff_continuous_domRestrict.1 hi
  have hiBinj : Function.Injective fun p : braidBox n => i p :=
    fun p p' e => Subtype.ext (hinj p.2 p'.2 e)
  have hqB : Continuous fun t => (⟨q t, hsub (hqS t)⟩ : braidBox n) := by
    rw [(hiB.isClosedEmbedding hiBinj).isInducing.continuous_iff]
    have : ((fun p : braidBox n => i p) ∘ fun t => (⟨q t, hsub (hqS t)⟩ : braidBox n)) = τ :=
      funext hq
    rw [this]
    exact hτ
  have hqc : Continuous q := continuous_subtype_val.comp hqB
  -- the points of the lift are on vertical segments
  have hform : ∀ t, ∃ k : Fin n, q t 0 = k.val ∧ q t 1 = 0 := by
    intro t
    have h := hqS t
    rw [geometricBraid_nil] at h
    obtain ⟨k, s, -, -, e⟩ := h
    exact ⟨k, by rw [e]; simp, by rw [e]; simp⟩
  -- the lift stays on one segment
  have hconst : ∀ t, q t 0 = q 0 0 := by
    intro t
    by_contra hne
    obtain ⟨k, hk, -⟩ := hform t
    obtain ⟨k₀, hk₀, -⟩ := hform 0
    have hcx : Continuous fun t => q t 0 := (Traversal.continuous_coord 0).comp hqc
    have hkne : (k : ℕ) ≠ k₀ := fun e => hne (by rw [hk, hk₀, e])
    -- a value strictly between two integers is attained
    have hIcc : ((min (k : ℕ) k₀ : ℕ) : ℝ) + 1 / 2 ∈ Set.uIcc (q t 0) (q 0 0) := by
      rw [hk, hk₀, Set.mem_uIcc]
      rcases lt_or_gt_of_ne hkne with hlt | hgt
      · left
        rw [min_eq_left hlt.le]
        have : ((k : ℕ) : ℝ) + 1 ≤ k₀ := by exact_mod_cast hlt
        constructor <;> linarith
      · right
        rw [min_eq_right hgt.le]
        have : ((k₀ : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast hgt
        constructor <;> linarith
    obtain ⟨t', -, ht'⟩ := intermediate_value_uIcc hcx.continuousOn hIcc
    obtain ⟨k', hk', -⟩ := hform t'
    have h2 : (2 * (k' : ℕ) : ℝ) = 2 * (min (k : ℕ) k₀ : ℕ) + 1 := by
      have : q t' 0 = ((min (k : ℕ) k₀ : ℕ) : ℝ) + 1 / 2 := ht'
      rw [hk'] at this
      linarith
    have h3 : 2 * (k' : ℕ) = 2 * min (k : ℕ) k₀ + 1 := by exact_mod_cast h2
    omega
  -- the height of the lift is continuous, closes up and is injective on a period
  have hch : Continuous fun t => q t 2 := (Traversal.continuous_coord 2).comp hqc
  have heq : ∀ s t, q s 2 = q t 2 → q s = q t := by
    intro s t e
    obtain ⟨-, -, hs⟩ := hform s
    obtain ⟨-, -, ht⟩ := hform t
    ext j
    fin_cases j
    · exact (hconst s).trans (hconst t).symm
    · exact hs.trans ht.symm
    · exact e
  have h0 : q 0 2 = q (2 * Real.pi) 2 := by
    have e : i (q 0) = i (q (2 * Real.pi)) := by
      rw [hq, hq]
      have := hper 0
      rw [zero_add] at this
      exact this.symm
    rw [hinj (hsub (hqS 0)) (hsub (hqS (2 * Real.pi))) e]
  refine not_injOn_Ico_of_apply_zero_eq hch h0 fun s hs t ht e => ?_
  have e' : τ s = τ t := by rw [← hq, ← hq, heq s t e]
  obtain ⟨m, hm⟩ := hτinj s t e'
  have hpi : 0 < Real.pi := Real.pi_pos
  have hm1 : m < 1 := by
    by_contra hge
    have : (1 : ℝ) ≤ m := by exact_mod_cast not_lt.1 hge
    nlinarith [hs.1, hs.2, ht.1, ht.2]
  have hm2 : -1 < m := by
    by_contra hge
    have : (m : ℝ) ≤ -1 := by exact_mod_cast not_lt.1 hge
    nlinarith [hs.1, hs.2, ht.1, ht.2]
  have hm0 : m = 0 := by omega
  rw [hm0, Int.cast_zero, zero_mul] at hm
  linarith

end Braid
