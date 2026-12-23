/-
Curves through pieces of a graph.
-/
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Curves through pieces of a graph

The pieces of a graph drawn in a space, its vertices and the inner points of its edges, are indexed
by a type.  Curves which run through such pieces can be put together at a vertex.

## Main definitions

* `DefectTQFT.FRS.IsCourse Φ a I b γ σ`: the curve `γ` runs from the piece `a` through the pieces
  `I` to the piece `b`.

## Main results

* `DefectTQFT.FRS.IsCourse.exists_trans`: curves put together.
* `DefectTQFT.FRS.IsCourse.injective`: curves through different pieces.
-/

open Set

namespace DefectTQFT.FRS

variable {Z A : Type*} [TopologicalSpace Z] {Φ : A → Z} {a b c : A} {I J : Set A} {γ γ' : ℝ → Z}
  {σ σ' : ℝ → A}

/-- The curve `γ` runs from the point with index `a` to the point with index `b`, and between them
once through every point with an index in `I`; the index of its point at `t` is `σ t`. -/
structure IsCourse (Φ : A → Z) (a : A) (I : Set A) (b : A) (γ : ℝ → Z) (σ : ℝ → A) : Prop where
  continuousOn : ContinuousOn γ (Icc 0 1)
  zero : γ 0 = Φ a
  one : γ 1 = Φ b
  bijOn : BijOn σ (Ioo 0 1) I
  eq : ∀ t ∈ Ioo (0 : ℝ) 1, γ t = Φ (σ t)

theorem IsCourse.symm (h : IsCourse Φ a I b γ σ) :
    IsCourse Φ b I a (fun t => γ (1 - t)) fun t => σ (1 - t) := by
  have hbij : BijOn (fun t : ℝ => 1 - t) (Ioo 0 1) (Ioo 0 1) :=
    ⟨fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩, fun s _ t _ h => by
      simpa using h, fun t ht => ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by simp⟩⟩
  exact ⟨h.continuousOn.comp (by fun_prop) fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩,
    by simpa using h.one, by simpa using h.zero, h.bijOn.comp hbij,
    fun t ht => h.eq _ (hbij.mapsTo ht)⟩

theorem IsCourse.image_eq (h : IsCourse Φ a I b γ σ) : γ '' Ioo 0 1 = Φ '' I := by
  rw [← h.bijOn.image_eq, image_image]
  exact image_congr h.eq

/-- **Two curves put together** at a vertex, each of which takes half of the time. -/
theorem IsCourse.exists_trans (h : IsCourse Φ a I b γ σ) (h' : IsCourse Φ b J c γ' σ')
    (hIJ : Disjoint I J) (hI : b ∉ I) (hJ : b ∉ J) : ∃ δ τ, IsCourse Φ a (insert b (I ∪ J)) c δ τ ∧
      I ⊆ τ '' Ioo 0 (1 / 2) ∧ J ⊆ τ '' Ioo (1 / 2) 1 := by
  let τ : ℝ → A := fun t =>
    if t < 1 / 2 then σ (2 * t) else if t = 1 / 2 then b else σ' (2 * t - 1)
  have hlt : ∀ t ∈ Ioo (0 : ℝ) 1, t < 1 / 2 → 2 * t ∈ Ioo (0 : ℝ) 1 ∧ τ t = σ (2 * t) :=
    fun t ht h => ⟨⟨by linarith [ht.1], by linarith⟩, if_pos h⟩
  have hgt : ∀ t ∈ Ioo (0 : ℝ) 1, 1 / 2 < t → 2 * t - 1 ∈ Ioo (0 : ℝ) 1 ∧ τ t = σ' (2 * t - 1) :=
    fun t ht h => ⟨⟨by linarith, by linarith [ht.2]⟩, by simp only [τ, h.not_gt, h.ne', if_false]⟩
  have heq : τ (1 / 2) = b := by simp [τ]
  have hI' : I ⊆ τ '' Ioo 0 (1 / 2) := fun x hx => by
    obtain ⟨s, hs, rfl⟩ := h.bijOn.surjOn hx
    refine ⟨s / 2, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
    rw [(hlt (s / 2) ⟨by linarith [hs.1], by linarith [hs.2]⟩ (by linarith [hs.2])).2]
    ring_nf
  have hJ' : J ⊆ τ '' Ioo (1 / 2) 1 := fun x hx => by
    obtain ⟨s, hs, rfl⟩ := h'.bijOn.surjOn hx
    refine ⟨(s + 1) / 2, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
    rw [(hgt ((s + 1) / 2) ⟨by linarith [hs.1], by linarith [hs.2]⟩ (by linarith [hs.1])).2]
    ring_nf
  refine ⟨fun t => if t ≤ 1 / 2 then γ (2 * t) else γ' (2 * t - 1), τ, ⟨?_, by simpa using h.zero,
    ?_, ⟨fun t ht => ?_, fun s hs t ht hst => ?_, ?_⟩, fun t ht => ?_⟩, hI', hJ'⟩
  · refine ContinuousOn.if (fun t ht => ?_) (h.continuousOn.comp (by fun_prop) ?_)
      (h'.continuousOn.comp (by fun_prop) ?_)
    · obtain rfl : t = 1 / 2 := frontier_le_subset_eq continuous_id continuous_const ht.2
      norm_num
      exact h.one.trans h'.zero.symm
    · rintro t ⟨ht, ht'⟩
      have h : t ≤ 1 / 2 := (closure_le_eq continuous_id continuous_const).subset ht'
      exact ⟨by linarith [ht.1], by linarith⟩
    · rintro t ⟨ht, ht'⟩
      simp only [not_le] at ht'
      have h : 1 / 2 ≤ t := closure_lt_subset_le continuous_const continuous_id ht'
      exact ⟨by linarith, by linarith [ht.2]⟩
  · norm_num
    exact h'.one
  · rcases lt_trichotomy t (1 / 2) with h₁ | rfl | h₁
    · exact (hlt t ht h₁).2 ▸ .inr (.inl (h.bijOn.mapsTo (hlt t ht h₁).1))
    · exact .inl heq
    · exact (hgt t ht h₁).2 ▸ .inr (.inr (h'.bijOn.mapsTo (hgt t ht h₁).1))
  · have hb : ∀ t ∈ Ioo (0 : ℝ) 1, τ t = b → t = 1 / 2 := fun t ht e => by
      rcases lt_trichotomy t (1 / 2) with h₁ | h₁ | h₁
      · exact absurd (((hlt t ht h₁).2 ▸ e :) ▸ h.bijOn.mapsTo (hlt t ht h₁).1) hI
      · exact h₁
      · exact absurd (((hgt t ht h₁).2 ▸ e :) ▸ h'.bijOn.mapsTo (hgt t ht h₁).1) hJ
    have hne : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, s < 1 / 2 → 1 / 2 < t → τ s ≠ τ t :=
      fun s hs t ht h₁ h₂ e => disjoint_left.1 hIJ (h.bijOn.mapsTo (hlt s hs h₁).1)
        (((hlt s hs h₁).2.symm.trans e).trans (hgt t ht h₂).2 ▸ h'.bijOn.mapsTo (hgt t ht h₂).1)
    rcases lt_trichotomy s (1 / 2) with h₁ | rfl | h₁
    · rcases lt_trichotomy t (1 / 2) with h₂ | rfl | h₂
      · have := h.bijOn.injOn (hlt s hs h₁).1 (hlt t ht h₂).1
          (((hlt s hs h₁).2.symm.trans hst).trans (hlt t ht h₂).2)
        linarith
      · exact hb s hs (hst.trans heq)
      · exact absurd hst (hne s hs t ht h₁ h₂)
    · exact (hb t ht (hst.symm.trans heq)).symm
    · rcases lt_trichotomy t (1 / 2) with h₂ | rfl | h₂
      · exact absurd hst.symm (hne t ht s hs h₂ h₁)
      · exact hb s hs (hst.trans heq)
      · have := h'.bijOn.injOn (hgt s hs h₁).1 (hgt t ht h₂).1
          (((hgt s hs h₁).2.symm.trans hst).trans (hgt t ht h₂).2)
        linarith
  · rintro x (rfl | hx | hx)
    · exact ⟨1 / 2, by norm_num, heq⟩
    · exact image_mono (Ioo_subset_Ioo_right (by norm_num)) (hI' hx)
    · exact image_mono (Ioo_subset_Ioo_left (by norm_num)) (hJ' hx)
  · rcases lt_trichotomy t (1 / 2) with h₁ | rfl | h₁
    · simp only [h₁.le, if_true]
      rw [(hlt t ht h₁).2]
      exact h.eq _ (hlt t ht h₁).1
    · rw [heq]
      norm_num
      exact h.one
    · simp only [h₁.not_ge, if_false]
      rw [(hgt t ht h₁).2]
      exact h'.eq _ (hgt t ht h₁).1

/-- **The edges of a graph.**  Curves which run through disjoint sets of pieces, and end at other
pieces, meet only at their ends. -/
theorem IsCourse.injective {E : Type*} {v : E → Bool → A} {I : E → Set A} {V : Set A}
    {γ : E → ℝ → Z} {σ : E → ℝ → A}
    (h : ∀ e, IsCourse Φ (v e false) (I e) (v e true) (γ e) (σ e)) (hΦ : InjOn Φ V)
    (hv : ∀ e i, v e i ∈ V) (hI : ∀ e, I e ⊆ V) (hdis : ∀ e e' x, x ∈ I e → x ∈ I e' → e = e')
    (hend : ∀ e i e', v e i ∉ I e') {e e' : E} {s s' : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hs' : s' ∈ Icc (0 : ℝ) 1) (he : γ e s = γ e' s') : e = e' ∧ s = s' := by
  have hs₁ := (h e).bijOn.mapsTo hs
  rw [(h e).eq s hs] at he
  rcases hs'.1.eq_or_lt with rfl | h0
  · exact absurd (hΦ (hI e hs₁) (hv e' false) (he.trans (h e').zero) ▸ hs₁) (hend e' false e)
  rcases hs'.2.eq_or_lt with rfl | h1
  · exact absurd (hΦ (hI e hs₁) (hv e' true) (he.trans (h e').one) ▸ hs₁) (hend e' true e)
  have hs₂ := (h e').bijOn.mapsTo ⟨h0, h1⟩
  have h' := hΦ (hI e hs₁) (hI e' hs₂) (he.trans ((h e').eq s' ⟨h0, h1⟩))
  obtain rfl := hdis e e' _ hs₁ (h' ▸ hs₂)
  exact ⟨rfl, (h e).bijOn.injOn hs ⟨h0, h1⟩ h'⟩

end DefectTQFT.FRS
