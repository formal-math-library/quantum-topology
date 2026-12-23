/-
The open book of a presentation with the monodromy moved by an isotopy of the page.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Layering.Basic
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Quotient

/-!
# The open book for an isotopic monodromy

A map of the page times the interval whose fibres are the classes of the gluing of a closed braid
becomes, after an isotopy of the page fixed on its boundary, a book map for the monodromy followed
by the end of the isotopy.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.innerPage`, `pageMonodromy`: the interior and the monodromy
  on the page.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.dense_pageInterior`: the page is the closure of its interior.
* `DefectTQFT.SurgeryHQFT.OpenBook.isBookMap_of_isotopy`: the book map.
-/

open Set Function Filter Topology

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook

variable {n : ℕ}

/-- The points of the interior, among those of the page. -/
def innerPage (n : ℕ) : Set (page n) :=
  {p | (p : ℂ) ∈ pageInterior n}

/-- **The page is the closure of its interior.** -/
theorem dense_pageInterior : Dense (innerPage n) := by
  rintro ⟨p, hp⟩
  rw [mem_closure_iff_nhds]
  intro s hs
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hs
  suffices h : ∃ v : ℂ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 100 →
      p + δ * v ∈ pageInterior n ∧ ‖(δ : ℂ) * v‖ ≤ δ by
    obtain ⟨v, hv⟩ := h
    obtain ⟨h1, h2⟩ := hv (min (ε / 2) (1 / 100)) (by positivity) (min_le_right _ _)
    refine ⟨⟨_, pageInterior_subset_page n h1⟩, hball ?_, h1⟩
    rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm, add_sub_cancel_left]
    exact h2.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hε))
  by_cases hk : ∃ k : Fin n, ‖p - k.val‖ ≤ 1 / 10
  · obtain ⟨k, hk⟩ := hk
    set o := p - k.val with ho
    have ho0 : 0 < ‖o‖ := lt_of_lt_of_le (by norm_num) (hp.2 k)
    refine ⟨o / ‖o‖, fun δ hδ hδ' => ?_⟩
    have e : p + (δ : ℂ) * (o / ‖o‖) = k.val + ((1 + δ / ‖o‖ : ℝ) : ℂ) * o := by
      push_cast
      rw [ho]
      ring
    have hno : ‖((1 + δ / ‖o‖ : ℝ) : ℂ) * o‖ = ‖o‖ + δ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), add_mul, one_mul,
        div_mul_cancel₀ _ ho0.ne']
    refine ⟨?_, ?_⟩
    · rw [e]
      refine ⟨norm_add_nine_lt_of_near (k := k) (by rw [add_sub_cancel_left, hno]; linarith), fun j => ?_⟩
      rcases eq_or_ne j k with rfl | hj
      · rw [add_sub_cancel_left, hno]
        linarith [hp.2 j]
      · have := norm_sub_slot_ge (p := (k.val : ℂ) + ((1 + δ / ‖o‖ : ℝ) : ℂ) * o) (k := k.val)
          (δ := 1 / 2) (by rw [add_sub_cancel_left, hno]; linarith) (j := j.val) fun h => hj (Fin.ext h)
        linarith
    · rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real, norm_norm, div_self ho0.ne',
        mul_one, Real.norm_of_nonneg hδ.le]
  · push Not at hk
    rcases eq_or_ne (p + 9) 0 with h0 | h0
    · refine ⟨0, fun δ hδ _ => ⟨?_, by simp [hδ.le]⟩⟩
      rw [mul_zero, add_zero]
      exact ⟨by rw [h0, norm_zero]; positivity, fun k => by linarith [hk k]⟩
    · refine ⟨-((p + 9) / ‖p + 9‖), fun δ hδ hδ' => ⟨?_, ?_⟩⟩
      · have hv : ‖(δ : ℂ) * -((p + 9) / ‖p + 9‖)‖ = δ := by
          rw [norm_mul, norm_neg, norm_div, Complex.norm_real, Complex.norm_real, norm_norm,
            div_self (norm_ne_zero_iff.2 h0), mul_one, Real.norm_of_nonneg hδ.le]
        refine ⟨?_, fun k => ?_⟩
        · rcases le_or_gt δ ‖p + 9‖ with h | h
          · have e : p + (δ : ℂ) * -((p + 9) / ‖p + 9‖) + 9 =
                ((1 - δ / ‖p + 9‖ : ℝ) : ℂ) * (p + 9) := by
              push_cast
              ring
            rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg
              (sub_nonneg.2 ((div_le_one (norm_pos_iff.2 h0)).2 h)), sub_mul, one_mul,
              div_mul_cancel₀ _ (norm_ne_zero_iff.2 h0)]
            linarith [hp.1]
          · have := norm_add_le (p + 9) ((δ : ℂ) * -((p + 9) / ‖p + 9‖))
            rw [hv, show p + 9 + (δ : ℂ) * -((p + 9) / ‖p + 9‖) =
              p + (δ : ℂ) * -((p + 9) / ‖p + 9‖) + 9 by ring] at this
            linarith [Nat.cast_nonneg (α := ℝ) n]
        · have := norm_sub_norm_le (p - k.val) (-((δ : ℂ) * -((p + 9) / ‖p + 9‖)))
          rw [norm_neg, hv, sub_neg_eq_add, show p - (k.val : ℂ) + (δ : ℂ) *
            -((p + 9) / ‖p + 9‖) = p + (δ : ℂ) * -((p + 9) / ‖p + 9‖) - k.val by ring] at this
          linarith [hk k]
      · rw [norm_mul, norm_neg, norm_div, Complex.norm_real, Complex.norm_real, norm_norm,
          div_self (norm_ne_zero_iff.2 h0), mul_one, Real.norm_of_nonneg hδ.le]

variable (w : List (Fin (n - 1) × Bool))

theorem monodromy_mem_pageInterior_iff {p : ℂ} :
    monodromy w p ∈ pageInterior n ↔ p ∈ pageInterior n := by
  have h₁ : ‖monodromy w p + 9‖ < n + 9 ↔ ‖p + 9‖ < n + 9 := norm_turn_add_nine_lt_iff (w := w) _
  have h₂ : (∀ k : Fin n, 1 / 20 < ‖monodromy w p - k.val‖) ↔
      ∀ k : Fin n, 1 / 20 < ‖p - k.val‖ := by
    refine ⟨fun h k => ?_, fun h j => ?_⟩ <;> by_contra hc
    · have hk := (not_lt.1 hc).trans (show (1 / 20 : ℝ) ≤ 1 / 10 by norm_num)
      have := h (Braid.strandPerm w k)
      rw [turn_length_sub_slot hk, add_sub_cancel_left] at this
      exact hc this
    · have hj := (not_lt.1 hc).trans (show (1 / 20 : ℝ) ≤ 1 / 10 by norm_num)
      exact hc ((exists_slot_of_monodromy_near hj).symm ▸ h _)
  exact and_congr h₁ h₂

/-- The monodromy on the page. -/
def pageMonodromy (p : page n) : page n :=
  ⟨monodromy w p, monodromy_mem_page_iff.2 p.2⟩

/-- The classes of the gluing off the binding have at most two points. -/
theorem eqvGen_glue_inner {x y : page n × Icc (0 : ℝ) 1} (h : Relation.EqvGen (Glue w) x y) :
    (x.1 ∈ innerPage n ↔ y.1 ∈ innerPage n) ∧ (x.1 ∈ innerPage n →
      x = y ∨ ((x.2 : ℝ) = 1 ∧ (y.2 : ℝ) = 0 ∧ pageMonodromy w x.1 = y.1) ∨
        ((x.2 : ℝ) = 0 ∧ (y.2 : ℝ) = 1 ∧ pageMonodromy w y.1 = x.1)) := by
  induction h with
  | rel a b hab =>
    rcases hab with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
    · refine ⟨?_, fun _ => Or.inr (Or.inl ⟨h1, h2, Subtype.ext h3.symm⟩)⟩
      show _ ∈ pageInterior n ↔ _ ∈ pageInterior n
      rw [h3, monodromy_mem_pageInterior_iff]
    · exact ⟨by rw [h1], fun ha => absurd ha h2⟩
  | refl a => exact ⟨Iff.rfl, fun _ => Or.inl rfl⟩
  | symm a b _ ih =>
    refine ⟨ih.1.symm, fun hb => ?_⟩
    rcases ih.2 (ih.1.2 hb) with e | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    exacts [Or.inl e.symm, Or.inr (Or.inr ⟨h2, h1, h3⟩), Or.inr (Or.inl ⟨h2, h1, h3⟩)]
  | trans a b c _ _ ih₁ ih₂ =>
    refine ⟨ih₁.1.trans ih₂.1, fun ha => ?_⟩
    rcases ih₁.2 ha with e | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact e ▸ ih₂.2 (ih₁.1.1 ha)
    · rcases ih₂.2 (ih₁.1.1 ha) with e | ⟨k1, -⟩ | ⟨k1, k2, k3⟩
      · exact e ▸ Or.inr (Or.inl ⟨h1, h2, h3⟩)
      · exact absurd (h2.symm.trans k1) zero_ne_one
      · refine Or.inl (Prod.ext (Subtype.ext (turn_injective w w.length ?_))
          (Subtype.ext (h1.trans k2.symm)))
        exact congrArg Subtype.val (h3.trans k3.symm)
    · rcases ih₂.2 (ih₁.1.1 ha) with e | ⟨k1, k2, k3⟩ | ⟨k1, -⟩
      · exact e ▸ Or.inr (Or.inr ⟨h1, h2, h3⟩)
      · exact Or.inl (Prod.ext (h3.symm.trans k3) (Subtype.ext (h1.trans k2.symm)))
      · exact absurd (h2.symm.trans k1) one_ne_zero

variable {M : Type} [TopologicalSpace M]

/-- **An isotopy of the page fixed on the boundary moves the monodromy by its end.** -/
theorem isBookMap_of_isotopy {q : C(page n × Icc (0 : ℝ) 1, M)} (hq : Surjective q)
    (hfib : ∀ a b, q a = q b ↔ Relation.EqvGen (Glue w) a b)
    (H : C(Icc (0 : ℝ) 1 × page n, page n)) (hH : ∀ t, Bijective fun p => H (t, p))
    (hH₀ : ∀ p, H (0, p) = p) (hfix : ∀ t, ∀ p ∉ innerPage n, H (t, p) = p) :
    IsBookMap (innerPage n) (fun p => pageMonodromy w (H (1, p)))
      (q.comp ⟨fun x => (H (x.2, x.1), x.2), by fun_prop⟩) := by
  have hin : ∀ t, ∀ p, H (t, p) ∈ innerPage n ↔ p ∈ innerPage n := fun t p => by
    refine ⟨fun h => by_contra fun hp => hp (hfix t p hp ▸ h), fun hp => by_contra fun h => h ?_⟩
    rwa [show H (t, p) = p from (hH t).1 (hfix t _ h)]
  refine ⟨(isOpen_pageInterior n).preimage continuous_subtype_val, dense_pageInterior,
    fun p hp => ?_, fun m => ?_, fun p hp p' t t' => ?_, fun p hp t t' => ?_⟩
  · exact (monodromy_mem_pageInterior_iff w).2 ((hin 1 p).2 hp)
  · obtain ⟨⟨p, t⟩, rfl⟩ := hq m
    obtain ⟨p', hp'⟩ := (hH t).2 p
    exact ⟨(p', t), congrArg q (Prod.ext hp' rfl)⟩
  · show q (H (t, p), t) = q (H (t', p'), t') ↔ _
    have h0 : ∀ s : Icc (0 : ℝ) 1, (s : ℝ) = 0 → s = 0 := fun s h => Subtype.ext h
    have h1 : ∀ s : Icc (0 : ℝ) 1, (s : ℝ) = 1 → s = 1 := fun s h => Subtype.ext h
    constructor
    · intro h
      rcases (eqvGen_glue_inner w ((hfib _ _).1 h)).2 ((hin t p).2 hp) with
        e | ⟨e₁, e₂, e₃⟩ | ⟨e₁, e₂, e₃⟩
      · obtain ⟨e₁, rfl⟩ := Prod.ext_iff.1 e
        exact Or.inl ⟨(hH t).1 e₁, rfl⟩
      · refine Or.inr (Or.inl ⟨e₁, e₂, ?_⟩)
        rw [← h1 t e₁]
        exact e₃.trans (by rw [h0 t' e₂, hH₀])
      · refine Or.inr (Or.inr ⟨e₁, e₂, ?_⟩)
        rw [← h1 t' e₂]
        exact e₃.trans (by rw [h0 t e₁, hH₀])
    · rintro (⟨rfl, rfl⟩ | ⟨e₁, e₂, e₃⟩ | ⟨e₁, e₂, e₃⟩)
      · rfl
      · refine (hfib _ _).2 (.rel _ _ (Or.inl ⟨e₁, e₂, ?_⟩))
        dsimp only
        rw [h0 t' e₂, h1 t e₁, hH₀, ← e₃]
        rfl
      · refine (hfib _ _).2 (.symm _ _ (.rel _ _ (Or.inl ⟨e₂, e₁, ?_⟩)))
        dsimp only
        rw [h0 t e₁, h1 t' e₂, hH₀, ← e₃]
        rfl
  · show q (H (t, p), t) = q (H (t', p), t')
    rw [hfix t p hp, hfix t' p hp]
    exact (hfib _ _).2 (.rel _ _ (Or.inr ⟨rfl, hp⟩))

end DefectTQFT.SurgeryHQFT.OpenBook

end
