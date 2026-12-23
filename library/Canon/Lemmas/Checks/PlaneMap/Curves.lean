import Canon.Lemmas.Checks.PlaneMap.Halving

/-!
# Maps of genus zero are drawn in the plane

Every combinatorial map of genus zero, connected or not, is drawn in the plane: its edges are curves
that meet at the vertices only.

## Main definitions and results

* `Checks.PlaneMap.IsPlaneMap`: drawings of a combinatorial map in the plane.
* `Checks.PlaneMap.exists_isPlaneMap`: a map of genus zero has a drawing.
-/

open Set Metric Equiv CombinatorialMapB

namespace Checks.PlaneMap

variable {D : Type*} {σ α : Perm D}

/-- A drawing in the plane of the map with turn `σ` and flip `α`: the dart `d` is the curve `η d` on
the interval from `0` to `1`.  Two darts begin at the same point when they leave the same vertex,
and the edges do not meet elsewhere. -/
structure IsPlaneMap (α σ : Perm D) (η : D → ℝ → ℂ) : Prop where
  continuousOn : ∀ d, ContinuousOn (η d) (Icc 0 1)
  flip : ∀ d t, η (α d) t = η d (1 - t)
  inj : ∀ d e, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, η d s = η e t →
    e = d ∧ t = s ∨ e = α d ∧ t = 1 - s
  vertex : ∀ d e, η d 0 = η e 0 ↔ σ.SameCycle d e

/-- A connected map of genus zero has a drawing. -/
theorem exists_isPlaneMap_of_rel [Finite D] [DecidableEq D] (hα : ∀ d, α (α d) = d)
    (hne : ∀ d, α d ≠ d) (h : IsGenusZero σ α) {d₀ : D}
    (h₀ : ∀ d, (Perm.SameCycle.setoid σ ⊔ Perm.SameCycle.setoid α) d d₀) :
    ∃ η, IsPlaneMap α σ η := by
  obtain ⟨γ, Φ, hγ⟩ := exists_isCellular (o := Sum.inr true) framedFlip_framedFlip framedFlip_ne
    (by simp [framedTurn_inr_false]) (fun x hx => eq_of_sameCycle_framedFlip hx) (framed_rel h₀)
    (isGenusZero_framedTurn (d₀ := d₀) hα hne h)
  -- the first halves of the edges
  set A : D → ℝ → ℂ := fun d => γ (Sum.inl (d, false)) with hA
  have hA1 : ∀ d, A d 1 = γ (Sum.inl (d, true)) 0 := fun d => by
    have h1 := hγ.flip (Sum.inl (d, false)) (mem_univ _) 0
    rw [sub_zero] at h1
    exact h1.symm
  have hmid : ∀ d, A (α d) 1 = A d 1 := fun d => by
    rw [hA1, hA1, hγ.vertex _ (mem_univ _) _ (mem_univ _)]
    exact Perm.SameCycle.symm ⟨1, by rw [zpow_one, framedTurn_inl_true]⟩
  set η : D → ℝ → ℂ := fun d t => A d (min (2 * t) 1) + A (α d) (min (2 - 2 * t) 1) - A d 1 with hη
  have hη1 : ∀ d t, t ≤ 1 / 2 → η d t = A d (2 * t) := fun d t ht => by
    simp only [hη]
    rw [min_eq_left (by linarith), min_eq_right (by linarith), hmid, add_sub_cancel_right]
  have hflip : ∀ d t, η (α d) t = η d (1 - t) := fun d t => by
    simp only [hη]
    rw [hα, hmid, show 2 * (1 - t) = 2 - 2 * t by ring, sub_sub_cancel, add_comm (A (α d) _)]
  have hin : ∀ d e, ∀ s ∈ Ioc (0 : ℝ) (1 / 2), ∀ t ∈ Icc (0 : ℝ) (1 / 2), η d s = η e t →
      e = d ∧ t = s ∨ e = α d ∧ t = 1 - s := by
    intro d e s hs t ht hst
    rw [hη1 d s hs.2, hη1 e t ht.2] at hst
    rcases hs.2.lt_or_eq with h1 | rfl
    · rcases hγ.inj _ (mem_univ _) _ (mem_univ _) (2 * s) ⟨by linarith [hs.1], by linarith⟩ (2 * t)
        ⟨by linarith [ht.1], by linarith [ht.2]⟩ hst with ⟨h2, h3⟩ | ⟨h2, -⟩
      · exact Or.inl ⟨by simpa using h2, by linarith⟩
      · simp at h2
    rw [mul_one_div_cancel two_ne_zero] at hst
    rcases ht.2.lt_or_eq with h1 | rfl
    · rcases ht.1.lt_or_eq with h2 | rfl
      · rcases hγ.inj _ (mem_univ _) _ (mem_univ _) (2 * t) ⟨by linarith, by linarith⟩ 1
          ⟨zero_le_one, le_rfl⟩ hst.symm with ⟨-, h3⟩ | ⟨h3, -⟩
        · linarith
        · simp at h3
      · rw [hA1, mul_zero, hγ.vertex _ (mem_univ _) _ (mem_univ _)] at hst
        simpa using eq_of_sameCycle_framedTurn hα hst
    · rw [mul_one_div_cancel two_ne_zero, hA1, hA1, hγ.vertex _ (mem_univ _) _ (mem_univ _)] at hst
      have h2 : e = d ∨ e = α d := by simpa using eq_of_sameCycle_framedTurn hα hst
      exact h2.imp (fun h3 => ⟨h3, rfl⟩) fun h3 => ⟨h3, by norm_num⟩
  have hflip' : ∀ d t, η d t = η (α d) (1 - t) := fun d t => by rw [hflip, sub_sub_cancel]
  have hin' : ∀ d e, ∀ s ∈ Ioc (0 : ℝ) (1 / 2), ∀ t ∈ Icc (0 : ℝ) 1, η d s = η e t →
      e = d ∧ t = s ∨ e = α d ∧ t = 1 - s := by
    intro d e s hs t ht hst
    rcases le_total t (1 / 2) with h1 | h1
    · exact hin d e s hs t ⟨ht.1, h1⟩ hst
    · rw [hflip' e] at hst
      rcases hin d _ s hs _ ⟨by linarith [ht.2], by linarith⟩ hst with ⟨h2, h3⟩ | ⟨h2, h3⟩
      · exact Or.inr ⟨by rw [← h2, hα], by linarith⟩
      · exact Or.inl ⟨α.injective h2, by linarith⟩
  refine ⟨η, fun d => ?_, hflip, fun d e s hs t ht hst => ?_, fun d e => ?_⟩
  · have h1 : ∀ d, ContinuousOn (A d) (Icc 0 1) := fun d => hγ.continuousOn _ (mem_univ _)
    refine (((h1 d).comp (f := fun t : ℝ => min (2 * t) 1) (by fun_prop) fun t ht => ?_).add
      ((h1 (α d)).comp (f := fun t : ℝ => min (2 - 2 * t) 1) (by fun_prop) fun t ht => ?_)).sub
      continuousOn_const
    · exact ⟨le_min (by linarith [ht.1]) zero_le_one, min_le_right _ _⟩
    · exact ⟨le_min (by linarith [ht.2]) zero_le_one, min_le_right _ _⟩
  · rcases le_total s (1 / 2) with h1 | h1
    · exact hin' d e s ⟨hs.1, h1⟩ t ht hst
    · rw [hflip' d] at hst
      rcases hin' _ e _ ⟨by linarith [hs.2], by linarith⟩ t ht hst with ⟨h2, h3⟩ | ⟨h2, h3⟩
      · exact Or.inr ⟨h2, h3⟩
      · exact Or.inl ⟨by rw [h2, hα], by linarith⟩
  · rw [hη1 d 0 (by norm_num), hη1 e 0 (by norm_num), mul_zero,
      ← sameCycle_framedTurn (d₀ := d₀) (α := α), ← hγ.vertex _ (mem_univ _) _ (mem_univ _)]

/-- Every piece of a map of genus zero has a drawing. -/
theorem exists_isPlaneMap_piece [Finite D] (hα : ∀ d, α (α d) = d) (hne : ∀ d, α d ≠ d)
    (h : IsGenusZero σ α) (d₀ : D) :
    ∃ η : D → ℝ → ℂ, ∀ d, (Perm.SameCycle.setoid σ ⊔ Perm.SameCycle.setoid α) d d₀ →
      ContinuousOn (η d) (Icc 0 1) ∧ (∀ t, η (α d) t = η d (1 - t)) ∧
      ∀ e, (Perm.SameCycle.setoid σ ⊔ Perm.SameCycle.setoid α) e d₀ →
        (∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, η d s = η e t →
          e = d ∧ t = s ∨ e = α d ∧ t = 1 - s) ∧ (η d 0 = η e 0 ↔ σ.SameCycle d e) := by
  classical
  set R := Perm.SameCycle.setoid σ ⊔ Perm.SameCycle.setoid α with hR
  have hσR : ∀ d, R (σ d) d := fun d =>
    R.symm ((le_sup_left : Perm.SameCycle.setoid σ ≤ R) ⟨1, by simp⟩)
  have hαR : ∀ d, R (α d) d := fun d => R.symm (sup_rel_apply_right σ α d)
  have hσ' : ∀ d, R (σ d) d₀ ↔ R d d₀ := fun d => ⟨R.trans (R.symm (hσR d)), R.trans (hσR d)⟩
  have hα' : ∀ d, R (α d) d₀ ↔ R d d₀ := fun d => ⟨R.trans (R.symm (hαR d)), R.trans (hαR d)⟩
  set σ₀ : Perm {d // R d d₀} := σ.subtypePerm hσ' with hσ₀
  set α₀ : Perm {d // R d d₀} := α.subtypePerm hα' with hα₀
  have h1 : ∀ d, α₀ (α₀ d) = d := fun d => Subtype.ext (hα d)
  have h2 : ∀ d, α₀ d ≠ d := fun d hd => hne d (congrArg Subtype.val hd)
  have h3 : IsGenusZero σ₀ α₀ := h.of_injective hα hne h1 h2 Subtype.val Subtype.val_injective
    (fun _ => rfl) fun _ => rfl
  have h4 : ∀ d, (Perm.SameCycle.setoid σ₀ ⊔ Perm.SameCycle.setoid α₀) d ⟨d₀, R.refl d₀⟩ := by
    set R₀ := Perm.SameCycle.setoid σ₀ ⊔ Perm.SameCycle.setoid α₀
    have h5 : ∀ d, R₀ (σ₀ d) d := fun d =>
      R₀.symm ((le_sup_left : Perm.SameCycle.setoid σ₀ ≤ R₀) ⟨1, by simp⟩)
    have h6 : ∀ d, R₀ (α₀ d) d := fun d => R₀.symm (sup_rel_apply_right σ₀ α₀ d)
    rintro ⟨d, hd⟩
    obtain ⟨_, h7⟩ := (sup_rel_iff_of_closed
      (P := fun x => ∃ hx : R x d₀, R₀ ⟨x, hx⟩ ⟨d₀, R.refl d₀⟩)
      (fun x => ⟨fun ⟨hx, h7⟩ => ⟨(hσ' x).1 hx, R₀.trans (R₀.symm (h5 ⟨x, (hσ' x).1 hx⟩)) h7⟩,
        fun ⟨hx, h7⟩ => ⟨(hσ' x).2 hx, R₀.trans (h5 ⟨x, hx⟩) h7⟩⟩)
      (fun x => ⟨fun ⟨hx, h7⟩ => ⟨(hα' x).1 hx, R₀.trans (R₀.symm (h6 ⟨x, (hα' x).1 hx⟩)) h7⟩,
        fun ⟨hx, h7⟩ => ⟨(hα' x).2 hx, R₀.trans (h6 ⟨x, hx⟩) h7⟩⟩) hd).2 ⟨R.refl d₀, R₀.refl _⟩
    exact h7
  obtain ⟨η, hη⟩ := exists_isPlaneMap_of_rel h1 h2 h3 h4
  refine ⟨fun d => if hd : R d d₀ then η ⟨d, hd⟩ else 0, fun d hd => ?_⟩
  have hd' : R (α d) d₀ := (hα' d).2 hd
  simp only [hd, hd', dif_pos]
  refine ⟨hη.continuousOn _, fun t => hη.flip ⟨d, hd⟩ t, fun e he => ?_⟩
  simp only [he, dif_pos]
  refine ⟨fun s hs t ht hst => ?_, ?_⟩
  · refine (hη.inj ⟨d, hd⟩ ⟨e, he⟩ s hs t ht hst).imp (fun h5 => ⟨?_, h5.2⟩) fun h5 => ⟨?_, h5.2⟩
    · exact congrArg Subtype.val h5.1
    · exact congrArg Subtype.val h5.1
  · rw [hη.vertex, hσ₀, Perm.sameCycle_subtypePerm]

/-- Finitely many curves lie in a bounded part of the plane. -/
theorem exists_norm_lt [Finite D] {η : D → ℝ → ℂ} (h : ∀ d, ContinuousOn (η d) (Icc 0 1)) :
    ∃ r : ℝ, 0 < r ∧ ∀ d, ∀ t ∈ Icc (0 : ℝ) 1, ‖η d t‖ < r := by
  have h1 : Bornology.IsBounded (⋃ d, η d '' Icc 0 1) :=
    Bornology.isBounded_iUnion.2 fun d => (isCompact_Icc.image_of_continuousOn (h d)).isBounded
  obtain ⟨r, hr, h2⟩ := h1.exists_pos_norm_lt
  exact ⟨r, hr, fun d t ht => h2 _ (mem_iUnion.2 ⟨d, mem_image_of_mem _ ht⟩)⟩

/-- A map of genus zero has a drawing in the plane: the pieces are drawn next to each other. -/
theorem exists_isPlaneMap [Finite D] (hα : ∀ d, α (α d) = d) (hne : ∀ d, α d ≠ d)
    (h : IsGenusZero σ α) : ∃ η, IsPlaneMap α σ η := by
  choose η hη using exists_isPlaneMap_piece hα hne h
  set R := Perm.SameCycle.setoid σ ⊔ Perm.SameCycle.setoid α with hR
  set q : D → D := fun d => (Quotient.mk R d).out with hq
  have hq1 : ∀ d, R d (q d) := fun d => R.symm (Quotient.mk_out (s := R) d)
  have hq2 : ∀ d e, R d e → q d = q e := fun d e hde => congrArg Quotient.out (Quotient.sound hde)
  obtain ⟨r, hr, hηr⟩ := exists_norm_lt (η := fun d => η (q d) d) fun d => (hη (q d) d (hq1 d)).1
  obtain ⟨k, hk⟩ := Countable.exists_injective_nat D
  -- points of different pieces are different
  have hne' : ∀ d e, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      η (q d) d s + (2 * r * k (q d) : ℝ) = η (q e) e t + (2 * r * k (q e) : ℝ) → q d = q e := by
    intro d e s hs t ht hst
    by_contra hde
    have h1 : (1 : ℝ) ≤ |(k (q d) : ℝ) - k (q e)| := by
      have h2 : (k (q d) : ℤ) - k (q e) ≠ 0 := fun h2 => hde (hk (by omega))
      exact_mod_cast Int.one_le_abs h2
    have h2 : η (q e) e t - η (q d) d s = ((2 * r * (k (q d) - k (q e)) : ℝ) : ℂ) := by
      push_cast at hst ⊢
      linear_combination -hst
    have h3 := norm_sub_le (η (q e) e t) (η (q d) d s)
    rw [h2, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)] at h3
    nlinarith [hηr d s hs, hηr e t ht]
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  refine ⟨fun d t => η (q d) d t + (2 * r * k (q d) : ℝ), fun d => ?_, fun d t => ?_,
    fun d e s hs t ht hst => ?_, fun d e => ⟨fun hde => ?_, fun hde => ?_⟩⟩
  · exact (hη (q d) d (hq1 d)).1.add continuousOn_const
  · have h1 : q (α d) = q d := hq2 _ _ (R.symm (sup_rel_apply_right σ α d))
    simp only [h1, (hη (q d) d (hq1 d)).2.1 t]
  · have h1 := hne' d e s (Ioo_subset_Icc_self hs) t ht hst
    simp only [← h1, add_left_inj] at hst
    exact ((hη (q d) d (hq1 d)).2.2 e (h1 ▸ hq1 e)).1 s hs t ht hst
  · have h1 := hne' d e 0 h01 0 h01 hde
    simp only [← h1, add_left_inj] at hde
    exact ((hη (q d) d (hq1 d)).2.2 e (h1 ▸ hq1 e)).2.1 hde
  · have h1 := hq2 d e ((le_sup_left : Perm.SameCycle.setoid σ ≤ R) hde)
    simp only [← h1, add_left_inj]
    exact ((hη (q d) d (hq1 d)).2.2 e (h1 ▸ hq1 e)).2.2 hde

end Checks.PlaneMap
