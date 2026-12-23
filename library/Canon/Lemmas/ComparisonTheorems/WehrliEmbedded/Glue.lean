/-
Gluing two homeomorphisms of the solid cylinder that fix its top and its bottom disc.
-/
import Canon.Lemmas.BarNatan.CylinderGlue

/-!
# Gluing homeomorphisms of the solid cylinder along the middle level

The map `BarNatan.CylinderGlue.glue F₁ F₂` acts as `F₂`, rescaled, on the lower half of the solid
cylinder and as `F₁`, rescaled, on the upper half.  If the two maps are homeomorphisms of the
cylinder which fix the points of the two discs, so is the glued map, and it carries the stack of two
sets to the stack of their images.

## Main results

* `ComparisonTheorems.WehrliEmbedded.bijOn_glue`: the glued map is a bijection of the cylinder.
* `ComparisonTheorems.WehrliEmbedded.continuousOn_glue`: families of glued maps are continuous.
* `ComparisonTheorems.WehrliEmbedded.glue_image`: the image of a stack of two sets.
-/

open Set Metric BarNatan BarNatan.CylinderCobordism BarNatan.CylinderGlue

namespace ComparisonTheorems.WehrliEmbedded

variable {F₁ F₂ : ℂ × ℝ → ℂ × ℝ} {p : ℂ × ℝ}

/-- On the upper half, the middle level included, the glued map is the rescaled first map. -/
theorem glue_of_ge (h₁ : ∀ p ∈ solidCylinder, p.2 = 0 ∨ p.2 = 1 → F₁ p = p)
    (h₂ : ∀ p ∈ solidCylinder, p.2 = 0 ∨ p.2 = 1 → F₂ p = p) (hp : p ∈ solidCylinder)
    (h : 1 / 2 ≤ p.2) :
    glue F₁ F₂ p = ((F₁ (p.1, 2 * p.2 - 1)).1, ((F₁ (p.1, 2 * p.2 - 1)).2 + 1) / 2) := by
  rcases h.lt_or_eq with h' | h'
  · exact glue_of_gt h'
  · have e1 : 2 * p.2 = 1 := by linarith
    rw [glue_of_le h'.ge, h₂ _ (lower_mem hp h'.ge) (Or.inr e1), h₁ _ (upper_mem hp h)
      (Or.inl (by rw [e1, sub_self]))]
    exact Prod.ext rfl (by show 2 * p.2 / 2 = (2 * p.2 - 1 + 1) / 2; ring)

/-- Gluing two bijections of the cylinder that fix the points of the two discs gives a bijection of
the cylinder. -/
theorem bijOn_glue (b₁ : BijOn F₁ solidCylinder solidCylinder)
    (b₂ : BijOn F₂ solidCylinder solidCylinder)
    (h₁ : ∀ p ∈ solidCylinder, p.2 = 0 ∨ p.2 = 1 → F₁ p = p)
    (h₂ : ∀ p ∈ solidCylinder, p.2 = 0 ∨ p.2 = 1 → F₂ p = p) :
    BijOn (glue F₁ F₂) solidCylinder solidCylinder := by
  refine ⟨mapsTo_glue b₁.mapsTo b₂.mapsTo, fun p hp q hq hpq => ?_, fun q hq => ?_⟩
  · -- points of the upper half above the middle level stay there
    have up : ∀ {p : ℂ × ℝ}, p ∈ solidCylinder → 1 / 2 < p.2 → 1 / 2 < (glue F₁ F₂ p).2 := by
      intro p hp h
      rw [glue_of_gt h]
      have hw := upper_mem hp h.le
      have hF := mem_cyl.1 (b₁.mapsTo hw)
      have hne : (F₁ (p.1, 2 * p.2 - 1)).2 ≠ 0 := fun h0 => by
        have := b₁.injOn (b₁.mapsTo hw) hw (h₁ _ (b₁.mapsTo hw) (Or.inl h0))
        rw [this] at h0
        have h0' : 2 * p.2 - 1 = 0 := h0
        linarith
      have := lt_of_le_of_ne hF.2.1 hne.symm
      show 1 / 2 < ((F₁ (p.1, 2 * p.2 - 1)).2 + 1) / 2
      linarith
    have low : ∀ {p : ℂ × ℝ}, p ∈ solidCylinder → p.2 ≤ 1 / 2 → (glue F₁ F₂ p).2 ≤ 1 / 2 := by
      intro p hp h
      rw [glue_of_le h]
      have hF := mem_cyl.1 (b₂.mapsTo (lower_mem hp h))
      show (F₂ (p.1, 2 * p.2)).2 / 2 ≤ 1 / 2
      linarith
    rcases le_or_gt p.2 (1 / 2) with h | h <;> rcases le_or_gt q.2 (1 / 2) with h' | h'
    · rw [glue_of_le h, glue_of_le h', Prod.mk.injEq] at hpq
      have e := b₂.injOn (lower_mem hp h) (lower_mem hq h')
        (Prod.ext hpq.1 (by linarith [hpq.2]))
      rw [Prod.mk.injEq] at e
      exact Prod.ext e.1 (by linarith [e.2])
    · exact absurd (hpq ▸ low hp h) (not_le.2 (up hq h'))
    · exact absurd (hpq ▸ low hq h') (not_le.2 (up hp h))
    · rw [glue_of_gt h, glue_of_gt h', Prod.mk.injEq] at hpq
      have e := b₁.injOn (upper_mem hp h.le) (upper_mem hq h'.le)
        (Prod.ext hpq.1 (by linarith [hpq.2]))
      rw [Prod.mk.injEq] at e
      exact Prod.ext e.1 (by linarith [e.2])
  · rcases le_total q.2 (1 / 2) with h | h
    · obtain ⟨w, hw, hwq⟩ := b₂.surjOn (lower_mem hq h)
      have hwc := mem_cyl.1 hw
      refine ⟨(w.1, w.2 / 2), mem_cyl.2 ⟨hwc.1, by show 0 ≤ w.2 / 2; linarith,
        by show w.2 / 2 ≤ 1; linarith⟩, ?_⟩
      have e : (w.1, 2 * (w.2 / 2)) = w := Prod.ext rfl (by show 2 * (w.2 / 2) = w.2; ring)
      rw [glue_of_le (by show w.2 / 2 ≤ 1 / 2; linarith), e, hwq]
      exact Prod.ext rfl (by show 2 * q.2 / 2 = q.2; ring)
    · obtain ⟨w, hw, hwq⟩ := b₁.surjOn (upper_mem hq h)
      have hwc := mem_cyl.1 hw
      have hc : (w.1, (w.2 + 1) / 2) ∈ solidCylinder :=
        mem_cyl.2 ⟨hwc.1, by show 0 ≤ (w.2 + 1) / 2; linarith,
          by show (w.2 + 1) / 2 ≤ 1; linarith⟩
      refine ⟨_, hc, ?_⟩
      have e : (w.1, 2 * ((w.2 + 1) / 2) - 1) = w :=
        Prod.ext rfl (by show 2 * ((w.2 + 1) / 2) - 1 = w.2; ring)
      rw [glue_of_ge h₁ h₂ hc (by show 1 / 2 ≤ (w.2 + 1) / 2; linarith), e, hwq]
      exact Prod.ext rfl (by show (2 * q.2 - 1 + 1) / 2 = q.2; ring)

/-- The glued map fixes a point of the wall if both maps fix the points of the wall. -/
theorem glue_eq_self (hp : p ∈ solidCylinder)
    (h₁ : ∀ p ∈ solidCylinder, ‖p.1‖ = 1 ∨ p.2 = 0 ∨ p.2 = 1 → F₁ p = p)
    (h₂ : ∀ p ∈ solidCylinder, ‖p.1‖ = 1 ∨ p.2 = 0 ∨ p.2 = 1 → F₂ p = p)
    (h : ‖p.1‖ = 1 ∨ p.2 = 0 ∨ p.2 = 1) : glue F₁ F₂ p = p := by
  rcases le_or_gt p.2 (1 / 2) with h' | h'
  · have hb : ‖p.1‖ = 1 ∨ 2 * p.2 = 0 ∨ 2 * p.2 = 1 := by
      rcases h with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (by rw [h, mul_zero]))
      · rw [h] at h'
        norm_num at h'
    rw [glue_of_le h', h₂ _ (lower_mem hp h') hb]
    exact Prod.ext rfl (by show 2 * p.2 / 2 = p.2; ring)
  · have hb : ‖p.1‖ = 1 ∨ 2 * p.2 - 1 = 0 ∨ 2 * p.2 - 1 = 1 := by
      rcases h with h | h | h
      · exact Or.inl h
      · rw [h] at h'
        norm_num at h'
      · exact Or.inr (Or.inr (by rw [h]; norm_num))
    rw [glue_of_gt h', h₁ _ (upper_mem hp h'.le) hb]
    exact Prod.ext rfl (by show (2 * p.2 - 1 + 1) / 2 = p.2; ring)

/-- The glued map carries the stack of two sets in the cylinder, the set of points `(z, t)` with
`(z, 2 * t)` in `D` or `(z, 2 * t - 1)` in `C`, onto the stack of their images. -/
theorem glue_image (h₁ : ∀ p ∈ solidCylinder, p.2 = 0 ∨ p.2 = 1 → F₁ p = p)
    (h₂ : ∀ p ∈ solidCylinder, p.2 = 0 ∨ p.2 = 1 → F₂ p = p) {C D : Set (ℂ × ℝ)}
    (hC : C ⊆ solidCylinder) (hD : D ⊆ solidCylinder) :
    glue F₁ F₂ '' {p | (p.1, 2 * p.2) ∈ D ∨ (p.1, 2 * p.2 - 1) ∈ C} =
      {p | (p.1, 2 * p.2) ∈ F₂ '' D ∨ (p.1, 2 * p.2 - 1) ∈ F₁ '' C} := by
  ext q
  constructor
  · rintro ⟨p, hp | hp, rfl⟩
    · have hw := mem_cyl.1 (hD hp)
      rw [glue_of_le (by linarith [hw.2.2])]
      exact Or.inl ⟨_, hp, Prod.ext rfl (by show _ = 2 * (_ / 2); ring)⟩
    · have hw := mem_cyl.1 (hC hp)
      have h : 1 / 2 ≤ p.2 := by linarith [hw.2.1]
      rw [glue_of_ge (p := p) h₁ h₂ (mem_cyl.2 ⟨hw.1, by linarith, by linarith [hw.2.2]⟩) h]
      exact Or.inr ⟨_, hp, Prod.ext rfl (by show _ = 2 * ((_ + 1) / 2) - 1; ring)⟩
  · rintro (⟨w, hw, hq⟩ | ⟨w, hw, hq⟩)
    · have hwc := mem_cyl.1 (hD hw)
      have e : (w.1, 2 * (w.2 / 2)) = w := Prod.ext rfl (by show 2 * (w.2 / 2) = w.2; ring)
      refine ⟨(w.1, w.2 / 2), Or.inl (e.symm ▸ hw), ?_⟩
      rw [glue_of_le (by show w.2 / 2 ≤ 1 / 2; linarith), e, hq]
      exact Prod.ext rfl (by show 2 * q.2 / 2 = q.2; ring)
    · have hwc := mem_cyl.1 (hC hw)
      have e : (w.1, 2 * ((w.2 + 1) / 2) - 1) = w :=
        Prod.ext rfl (by show 2 * ((w.2 + 1) / 2) - 1 = w.2; ring)
      refine ⟨(w.1, (w.2 + 1) / 2), Or.inr (e.symm ▸ hw), ?_⟩
      rw [glue_of_ge (p := (w.1, (w.2 + 1) / 2)) h₁ h₂ (mem_cyl.2 ⟨hwc.1,
        by show 0 ≤ (w.2 + 1) / 2; linarith, by show (w.2 + 1) / 2 ≤ 1; linarith⟩)
        (by show 1 / 2 ≤ (w.2 + 1) / 2; linarith), e, hq]
      exact Prod.ext rfl (by show (2 * q.2 - 1 + 1) / 2 = q.2; ring)

/-- A family of glued maps is continuous on the cylinder, if the two families are continuous and
fix the points of the two discs. -/
theorem continuousOn_glue {A : Set ℝ} {F₁ F₂ : ℝ → ℂ × ℝ → ℂ × ℝ}
    (c₁ : ContinuousOn (fun x : ℝ × ℂ × ℝ => F₁ x.1 x.2) (A ×ˢ solidCylinder))
    (c₂ : ContinuousOn (fun x : ℝ × ℂ × ℝ => F₂ x.1 x.2) (A ×ˢ solidCylinder))
    (h₁ : ∀ s ∈ A, ∀ p ∈ solidCylinder, p.2 = 0 ∨ p.2 = 1 → F₁ s p = p)
    (h₂ : ∀ s ∈ A, ∀ p ∈ solidCylinder, p.2 = 0 ∨ p.2 = 1 → F₂ s p = p) :
    ContinuousOn (fun x : ℝ × ℂ × ℝ => glue (F₁ x.1) (F₂ x.1) x.2) (A ×ˢ solidCylinder) := by
  have hlow : ContinuousOn (fun x : ℝ × ℂ × ℝ => glue (F₁ x.1) (F₂ x.1) x.2)
      (A ×ˢ solidCylinder ∩ {x | x.2.2 ≤ 1 / 2}) := by
    have hin : ContinuousOn (fun x : ℝ × ℂ × ℝ => F₂ x.1 (x.2.1, 2 * x.2.2))
        (A ×ˢ solidCylinder ∩ {x | x.2.2 ≤ 1 / 2}) :=
      c₂.comp (f := fun x : ℝ × ℂ × ℝ => (x.1, (x.2.1, 2 * x.2.2))) (by fun_prop)
        fun x hx => ⟨hx.1.1, lower_mem hx.1.2 hx.2⟩
    exact (hin.fst.prodMk (hin.snd.div_const 2)).congr fun x hx => glue_of_le hx.2
  have hup : ContinuousOn (fun x : ℝ × ℂ × ℝ => glue (F₁ x.1) (F₂ x.1) x.2)
      (A ×ˢ solidCylinder ∩ {x | 1 / 2 ≤ x.2.2}) := by
    have hin : ContinuousOn (fun x : ℝ × ℂ × ℝ => F₁ x.1 (x.2.1, 2 * x.2.2 - 1))
        (A ×ˢ solidCylinder ∩ {x | 1 / 2 ≤ x.2.2}) :=
      c₁.comp (f := fun x : ℝ × ℂ × ℝ => (x.1, (x.2.1, 2 * x.2.2 - 1))) (by fun_prop)
        fun x hx => ⟨hx.1.1, upper_mem hx.1.2 hx.2⟩
    exact (hin.fst.prodMk ((hin.snd.add continuousOn_const).div_const 2)).congr
      fun x hx => glue_of_ge (h₁ _ hx.1.1) (h₂ _ hx.1.1) hx.1.2 hx.2
  intro x hx
  have hl : ContinuousWithinAt (fun x : ℝ × ℂ × ℝ => glue (F₁ x.1) (F₂ x.1) x.2)
      (A ×ˢ solidCylinder ∩ {x | x.2.2 ≤ 1 / 2}) x := by
    by_cases h : x.2.2 ≤ 1 / 2
    · exact hlow x ⟨hx, h⟩
    · refine continuousWithinAt_of_notMem_closure fun hc => h ?_
      exact (isClosed_le (by fun_prop) continuous_const).closure_subset_iff.2
        inter_subset_right hc
  have hu : ContinuousWithinAt (fun x : ℝ × ℂ × ℝ => glue (F₁ x.1) (F₂ x.1) x.2)
      (A ×ˢ solidCylinder ∩ {x | 1 / 2 ≤ x.2.2}) x := by
    by_cases h : 1 / 2 ≤ x.2.2
    · exact hup x ⟨hx, h⟩
    · refine continuousWithinAt_of_notMem_closure fun hc => h ?_
      exact (isClosed_le continuous_const (by fun_prop)).closure_subset_iff.2
        inter_subset_right hc
  refine (hl.union hu).mono fun y hy => ?_
  exact (le_total y.2.2 (1 / 2)).imp (fun h => ⟨hy, h⟩) fun h => ⟨hy, h⟩

end ComparisonTheorems.WehrliEmbedded
