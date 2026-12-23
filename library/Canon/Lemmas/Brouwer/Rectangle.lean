/-
Embeddings of the unit square in the plane whose sides lie on horizontal and vertical lines.
-/
import Canon.Lemmas.Brouwer.Convex
import Mathlib.Topology.UnitInterval

/-!
# Squares with straight sides

An embedding of the unit square in the plane that takes the left and the right side into vertical
lines and the lower and the upper side into horizontal lines fills the rectangle between these four
lines, although nothing is assumed about it inside the square.

The image contains the rectangle by Brouwer's theorem, in the form of Poincaré and Miranda. As the
sides of the square already cover the frontier of the rectangle, the image of the open square does
not meet it, and being connected it stays inside.

## Main results

* `Brouwer.uIcc_prod_uIcc_subset_range`: a continuous map with such sides covers the rectangle.
* `Brouwer.range_eq_uIcc_prod_uIcc`: if it is injective, the rectangle is its image.
-/

open Set unitInterval

namespace Brouwer

/-- A continuous map of the unit square to the plane, with opposite sides in parallel lines as
stated, covers the rectangle between the four lines. -/
theorem uIcc_prod_uIcc_subset_range (F : C(I × I, ℝ × ℝ)) {a b c d : ℝ}
    (ha : ∀ t, (F (0, t)).1 = a) (hb : ∀ t, (F (1, t)).1 = b)
    (hc : ∀ s, (F (s, 0)).2 = c) (hd : ∀ s, (F (s, 1)).2 = d) :
    uIcc a b ×ˢ uIcc c d ⊆ range F := by
  have key : ∀ u v x : ℝ, x ∈ uIcc u v → ∃ e : ℝ, e ≠ 0 ∧ e * (u - x) ≤ 0 ∧ 0 ≤ e * (v - x) := by
    intro u v x hx
    rcases mem_uIcc.1 hx with h | h
    · exact ⟨1, one_ne_zero, by linarith, by linarith⟩
    · exact ⟨-1, by norm_num, by linarith, by linarith⟩
  rintro ⟨p, q⟩ ⟨hp, hq⟩
  obtain ⟨e, he, hea, heb⟩ := key a b p hp
  obtain ⟨e', he', hec, hed⟩ := key c d q hq
  let g : ℝ → I := projIcc 0 1 zero_le_one
  obtain ⟨x, hx, h⟩ := KashaevVolumeConjecture.exists_mem_Icc_forall_sign (ι := Fin 2)
    (a := 0) (b := 1) (fun _ => zero_le_one)
    (G := fun x => ![e * ((F (g (x 0), g (x 1))).1 - p), e' * ((F (g (x 0), g (x 1))).2 - q)]) (by
      refine continuous_pi fun i => ?_
      fin_cases i <;> simp [g] <;> fun_prop)
  have h0 := h 0
  have h1 := h 1
  have hx0 := hx.1 0
  have hx1 := hx.1 1
  have hx0' := hx.2 0
  have hx1' := hx.2 1
  simp only [Pi.one_apply, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    at h0 h1 hx0 hx1 hx0' hx1'
  have e0 : e * ((F (g (x 0), g (x 1))).1 - p) = 0 := by
    refine le_antisymm ?_ ?_
    · rcases hx0.eq_or_lt with h | h
      · have : g (x 0) = 0 := by rw [← h]; exact projIcc_left _
        rw [this, ha]; exact hea
      · exact h0.2 h
    · rcases hx0'.eq_or_lt with h | h
      · have : g (x 0) = 1 := by rw [h]; exact projIcc_right _
        rw [this, hb]; exact heb
      · exact h0.1 h
  have e1 : e' * ((F (g (x 0), g (x 1))).2 - q) = 0 := by
    refine le_antisymm ?_ ?_
    · rcases hx1.eq_or_lt with h | h
      · have : g (x 1) = 0 := by rw [← h]; exact projIcc_left _
        rw [this, hc]; exact hec
      · exact h1.2 h
    · rcases hx1'.eq_or_lt with h | h
      · have : g (x 1) = 1 := by rw [h]; exact projIcc_right _
        rw [this, hd]; exact hed
      · exact h1.1 h
  exact ⟨_, Prod.ext (sub_eq_zero.1 ((mul_eq_zero.1 e0).resolve_left he))
    (sub_eq_zero.1 ((mul_eq_zero.1 e1).resolve_left he'))⟩

/-- The image of an embedding of the unit square in the plane that takes the left and the right side
into vertical lines and the lower and the upper side into horizontal lines is the rectangle between
these lines. -/
theorem range_eq_uIcc_prod_uIcc (F : C(I × I, ℝ × ℝ)) (hF : Function.Injective F) {a b c d : ℝ}
    (ha : ∀ t, (F (0, t)).1 = a) (hb : ∀ t, (F (1, t)).1 = b)
    (hc : ∀ s, (F (s, 0)).2 = c) (hd : ∀ s, (F (s, 1)).2 = d) :
    range F = uIcc a b ×ˢ uIcc c d := by
  have hsub := uIcc_prod_uIcc_subset_range F ha hb hc hd
  refine Subset.antisymm ?_ hsub
  have hab : a ≠ b := fun h => zero_ne_one (congrArg Prod.fst (hF (Prod.ext
    ((ha 0).trans (h.trans (hb 0).symm)) ((hc 0).trans (hc 1).symm))))
  have hcd : c ≠ d := fun h => zero_ne_one (congrArg Prod.snd (hF (Prod.ext
    ((ha 0).trans (ha 1).symm) ((hc 0).trans (h.trans (hd 0).symm)))))
  -- it is enough to treat the open square
  let U : Set (I × I) := Ioo 0 1 ×ˢ Ioo 0 1
  have hU : IsPreconnected U := isPreconnected_Ioo.prod isPreconnected_Ioo
  have hcl : closure U = univ := by
    rw [closure_prod_eq, closure_Ioo zero_ne_one]
    exact eq_univ_of_forall fun x => ⟨⟨x.1.2.1, x.1.2.2⟩, ⟨x.2.2.1, x.2.2.2⟩⟩
  suffices h : F '' U ⊆ uIcc a b ×ˢ uIcc c d by
    rintro _ ⟨x, rfl⟩
    have h1 : F x ∈ closure (F '' U) :=
      image_closure_subset_closure_image F.continuous ⟨x, hcl ▸ mem_univ x, rfl⟩
    exact closure_minimal h (isClosed_Icc.prod isClosed_Icc) h1
  -- no side of the rectangle meets the image of the open square
  have hside : ∀ x ∈ U, F x ∈ uIcc a b ×ˢ uIcc c d →
      F x ∈ Ioo (min a b) (max a b) ×ˢ Ioo (min c d) (max c d) := by
    rintro x hx ⟨h1, h2⟩
    have hv : ∀ s : I, s = 0 ∨ s = 1 → (F (s, 0)).1 ≠ (F x).1 := by
      intro s hs h
      obtain ⟨t, -, ht⟩ := intermediate_value_uIcc (a := (0 : I)) (b := 1)
        (f := fun t => (F (s, t)).2) (by fun_prop) (by rw [hc, hd]; exact h2)
      have hst : F (s, t) = F x := by
        refine Prod.ext ?_ ht
        rcases hs with rfl | rfl
        · rw [ha t, ← ha 0, h]
        · rw [hb t, ← hb 0, h]
      have := hF hst
      subst this
      rcases hs with rfl | rfl
      · exact hx.1.1.false
      · exact hx.1.2.false
    have hh : ∀ t : I, t = 0 ∨ t = 1 → (F (0, t)).2 ≠ (F x).2 := by
      intro t ht h
      obtain ⟨s, -, hs⟩ := intermediate_value_uIcc (a := (0 : I)) (b := 1)
        (f := fun s => (F (s, t)).1) (by fun_prop) (by rw [ha, hb]; exact h1)
      have hst : F (s, t) = F x := by
        refine Prod.ext hs ?_
        rcases ht with rfl | rfl
        · rw [hc s, ← hc 0, h]
        · rw [hd s, ← hd 0, h]
      have := hF hst
      subst this
      rcases ht with rfl | rfl
      · exact hx.2.1.false
      · exact hx.2.2.false
    have h3 := hv 0 (.inl rfl)
    have h4 := hv 1 (.inr rfl)
    have h5 := hh 0 (.inl rfl)
    have h6 := hh 1 (.inr rfl)
    rw [ha] at h3
    rw [hb] at h4
    rw [hc] at h5
    rw [hd] at h6
    refine ⟨⟨lt_of_le_of_ne h1.1 ?_, lt_of_le_of_ne h1.2 ?_⟩,
      ⟨lt_of_le_of_ne h2.1 ?_, lt_of_le_of_ne h2.2 ?_⟩⟩
    · rcases min_choice a b with h | h <;> rw [h] <;> assumption
    · rcases max_choice a b with h | h <;> rw [h] <;> exact Ne.symm ‹_›
    · rcases min_choice c d with h | h <;> rw [h] <;> assumption
    · rcases max_choice c d with h | h <;> rw [h] <;> exact Ne.symm ‹_›
  refine Subset.trans (IsPreconnected.subset_of_closure_inter_subset
    (u := Ioo (min a b) (max a b) ×ˢ Ioo (min c d) (max c d)) (hU.image F F.continuous.continuousOn)
    (isOpen_Ioo.prod isOpen_Ioo) ?_ ?_) (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  · have key : ∀ u v w : ℝ, w ∈ Ioo (min u v) (max u v) → w ≠ u ∧ w ≠ v := by
      rintro u v w ⟨h1, h2⟩
      constructor <;> rintro rfl <;> simp at h1 h2 <;> exact h1.not_gt h2
    obtain ⟨p, hp⟩ := exists_between (min_lt_max.2 hab)
    obtain ⟨q, hq⟩ := exists_between (min_lt_max.2 hcd)
    obtain ⟨⟨s, t⟩, hx⟩ := hsub (mk_mem_prod ⟨hp.1.le, hp.2.le⟩ ⟨hq.1.le, hq.2.le⟩)
    have h1 := key a b p hp
    have h2 := key c d q hq
    rw [← show (F (s, t)).1 = p from congrArg Prod.fst hx] at h1
    rw [← show (F (s, t)).2 = q from congrArg Prod.snd hx] at h2
    refine ⟨F (s, t), ⟨_, ⟨⟨lt_of_le_of_ne s.2.1 ?_, lt_of_le_of_ne s.2.2 ?_⟩,
      ⟨lt_of_le_of_ne t.2.1 ?_, lt_of_le_of_ne t.2.2 ?_⟩⟩, rfl⟩, hx ▸ mk_mem_prod hp hq⟩
    · rintro rfl; exact h1.1 (ha t)
    · rintro rfl; exact h1.2 (hb t)
    · rintro rfl; exact h2.1 (hc s)
    · rintro rfl; exact h2.2 (hd s)
  · rintro _ ⟨h, x, hx, rfl⟩
    refine hside x hx ?_
    rwa [closure_prod_eq, closure_Ioo (by simpa using hab), closure_Ioo (by simpa using hcd)] at h

end Brouwer
