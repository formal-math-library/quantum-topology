/-
Gluing two self-maps of the solid cylinder along the middle level.
-/
import Canon.BarNatan.CylinderCobordism

/-!
# Gluing two self-maps of the solid cylinder along the middle level

Two self-maps `F₁`, `F₂` of the solid cylinder `D × [0, 1]` give the self-map
`BarNatan.CylinderGlue.glue F₁ F₂` that acts as `F₂`, rescaled, on the lower half of the cylinder
and as `F₁`, rescaled, on the upper half.  If `F₁` is the identity near the bottom disc and `F₂`
is the identity near the top disc, the glued map is the identity near the middle level, so it is
smooth when the two maps are, it is invertible when they are, and it carries the stack of two
sets to the stack of their images.

## Main results

* `BarNatan.CylinderGlue.contDiffOn_glue`: a family of glued maps is smooth.
* `BarNatan.CylinderGlue.glue_glue`: gluing the inverses gives the inverse.
* `BarNatan.CylinderGlue.mem_glue_image_iff`: the image of a stack of two sets.
-/

open Set Metric Filter Topology
open scoped ContDiff

namespace BarNatan

namespace CylinderGlue

open CylinderCobordism

/-- The self-map of the cylinder that acts as `F₂` on the lower half and as `F₁` on the upper
half, the halves being rescaled to the whole cylinder. -/
noncomputable def glue (F₁ F₂ : ℂ × ℝ → ℂ × ℝ) (p : ℂ × ℝ) : ℂ × ℝ :=
  if p.2 ≤ 1 / 2 then ((F₂ (p.1, 2 * p.2)).1, (F₂ (p.1, 2 * p.2)).2 / 2)
  else ((F₁ (p.1, 2 * p.2 - 1)).1, ((F₁ (p.1, 2 * p.2 - 1)).2 + 1) / 2)

variable {F₁ F₂ G₁ G₂ : ℂ × ℝ → ℂ × ℝ} {p : ℂ × ℝ} {ε : ℝ}

/-- On the lower half `p.2 ≤ 1 / 2` of the cylinder, `glue F₁ F₂` is `F₂` at the point with the
height doubled, with the height of the value halved. -/
theorem glue_of_le (h : p.2 ≤ 1 / 2) :
    glue F₁ F₂ p = ((F₂ (p.1, 2 * p.2)).1, (F₂ (p.1, 2 * p.2)).2 / 2) :=
  if_pos h

/-- On the upper half `1 / 2 < p.2` of the cylinder, `glue F₁ F₂` is `F₁` at the point with the
height `2 * p.2 - 1`, with the height of the value moved to the upper half. -/
theorem glue_of_gt (h : 1 / 2 < p.2) :
    glue F₁ F₂ p = ((F₁ (p.1, 2 * p.2 - 1)).1, ((F₁ (p.1, 2 * p.2 - 1)).2 + 1) / 2) :=
  if_neg (not_le.2 h)

/-- A point `(z, t)` lies in the solid cylinder exactly when `‖z‖ ≤ 1` and `0 ≤ t ≤ 1`. -/
theorem mem_cyl {p : ℂ × ℝ} : p ∈ solidCylinder ↔ ‖p.1‖ ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 := by
  obtain ⟨z, t⟩ := p
  simp [solidCylinder]

/-- Doubling the height of a point of the lower half of the solid cylinder gives a point of the
solid cylinder. -/
theorem lower_mem (hp : p ∈ solidCylinder) (h : p.2 ≤ 1 / 2) :
    (p.1, 2 * p.2) ∈ solidCylinder := by
  have := mem_cyl.1 hp
  exact mem_cyl.2 ⟨this.1, by show 0 ≤ 2 * p.2; linarith, by show 2 * p.2 ≤ 1; linarith⟩

/-- Replacing the height `t` of a point of the upper half of the solid cylinder by `2 * t - 1` gives
a point of the solid cylinder. -/
theorem upper_mem (hp : p ∈ solidCylinder) (h : 1 / 2 ≤ p.2) :
    (p.1, 2 * p.2 - 1) ∈ solidCylinder := by
  have := mem_cyl.1 hp
  exact mem_cyl.2 ⟨this.1, by show 0 ≤ 2 * p.2 - 1; linarith, by show 2 * p.2 - 1 ≤ 1; linarith⟩

/-- The glued map preserves the cylinder. -/
theorem mapsTo_glue (h₁ : MapsTo F₁ solidCylinder solidCylinder)
    (h₂ : MapsTo F₂ solidCylinder solidCylinder) :
    MapsTo (glue F₁ F₂) solidCylinder solidCylinder := by
  intro p hp
  rcases le_or_gt p.2 (1 / 2) with h | h
  · rw [glue_of_le h]
    have := mem_cyl.1 (h₂ (lower_mem hp h))
    exact mem_cyl.2 ⟨this.1, by show 0 ≤ _ / 2; linarith, by show _ / 2 ≤ 1; linarith⟩
  · rw [glue_of_gt h]
    have := mem_cyl.1 (h₁ (upper_mem hp h.le))
    exact mem_cyl.2 ⟨this.1, by show 0 ≤ (_ + 1) / 2; linarith, by show (_ + 1) / 2 ≤ 1; linarith⟩

/-- Near the middle level the glued map is the identity, if `F₁` is the identity near the bottom
disc and `F₂` is the identity near the top disc. -/
theorem glue_eq_self_of_mid (hp : p ∈ solidCylinder)
    (hid₁ : ∀ p ∈ solidCylinder, p.2 < ε → F₁ p = p)
    (hid₂ : ∀ p ∈ solidCylinder, 1 - ε < p.2 → F₂ p = p) (h : 1 / 2 - ε / 2 < p.2)
    (h' : p.2 < 1 / 2 + ε / 2) : glue F₁ F₂ p = p := by
  rcases le_or_gt p.2 (1 / 2) with h2 | h2
  · rw [glue_of_le h2, hid₂ _ (lower_mem hp h2) (by show 1 - ε < 2 * p.2; linarith)]
    exact Prod.ext rfl (by show 2 * p.2 / 2 = p.2; ring)
  · rw [glue_of_gt h2, hid₁ _ (upper_mem hp h2.le) (by show 2 * p.2 - 1 < ε; linarith)]
    exact Prod.ext rfl (by show (2 * p.2 - 1 + 1) / 2 = p.2; ring)

/-- Near the two discs the glued map is the identity, if both maps are. -/
theorem glue_eq_self_of_end (hp : p ∈ solidCylinder)
    (hid₁ : ∀ p ∈ solidCylinder, p.2 < ε ∨ 1 - ε < p.2 → F₁ p = p)
    (hid₂ : ∀ p ∈ solidCylinder, p.2 < ε ∨ 1 - ε < p.2 → F₂ p = p)
    (h : p.2 < ε / 2 ∨ 1 - ε / 2 < p.2) : glue F₁ F₂ p = p := by
  rcases le_or_gt p.2 (1 / 2) with h2 | h2
  · rw [glue_of_le h2, hid₂ _ (lower_mem hp h2) (h.imp (fun h => by show 2 * p.2 < ε; linarith)
      fun h => by show 1 - ε < 2 * p.2; linarith)]
    exact Prod.ext rfl (by show 2 * p.2 / 2 = p.2; ring)
  · rw [glue_of_gt h2, hid₁ _ (upper_mem hp h2.le) (h.imp
      (fun h => by show 2 * p.2 - 1 < ε; linarith) fun h => by show 1 - ε < 2 * p.2 - 1; linarith)]
    exact Prod.ext rfl (by show (2 * p.2 - 1 + 1) / 2 = p.2; ring)

/-- The glued map moves the points of the side wall only vertically, if both maps do. -/
theorem glue_fst (hp : p ∈ solidCylinder) (hp1 : ‖p.1‖ = 1)
    (hw₁ : ∀ p ∈ solidCylinder, ‖p.1‖ = 1 → (F₁ p).1 = p.1)
    (hw₂ : ∀ p ∈ solidCylinder, ‖p.1‖ = 1 → (F₂ p).1 = p.1) : (glue F₁ F₂ p).1 = p.1 := by
  rcases le_or_gt p.2 (1 / 2) with h | h
  · rw [glue_of_le h]
    exact hw₂ _ (lower_mem hp h) hp1
  · rw [glue_of_gt h]
    exact hw₁ _ (upper_mem hp h.le) hp1

/-- Gluing the inverses of two maps gives the inverse of the glued map. -/
theorem glue_glue (hp : p ∈ solidCylinder) (hε : 0 < ε)
    (h₁ : MapsTo F₁ solidCylinder solidCylinder) (h₂ : MapsTo F₂ solidCylinder solidCylinder)
    (hinv₁ : ∀ p ∈ solidCylinder, G₁ (F₁ p) = p) (hinv₂ : ∀ p ∈ solidCylinder, G₂ (F₂ p) = p)
    (hid₁ : ∀ p ∈ solidCylinder, p.2 < ε → F₁ p = p) : glue G₁ G₂ (glue F₁ F₂ p) = p := by
  rcases le_or_gt p.2 (1 / 2) with h | h
  · have hw := lower_mem hp h
    have hFw := mem_cyl.1 (h₂ hw)
    rw [glue_of_le h, glue_of_le (by show (F₂ (p.1, 2 * p.2)).2 / 2 ≤ 1 / 2; linarith)]
    have e : ((F₂ (p.1, 2 * p.2)).1, 2 * ((F₂ (p.1, 2 * p.2)).2 / 2)) = F₂ (p.1, 2 * p.2) :=
      Prod.ext rfl (by show 2 * ((F₂ (p.1, 2 * p.2)).2 / 2) = _; ring)
    rw [e, hinv₂ _ hw]
    exact Prod.ext rfl (by show 2 * p.2 / 2 = p.2; ring)
  · have hw := upper_mem hp h.le
    have hFw := mem_cyl.1 (h₁ hw)
    have hpos : 0 < (F₁ (p.1, 2 * p.2 - 1)).2 := by
      rcases hFw.2.1.lt_or_eq with h0 | h0
      · exact h0
      · exfalso
        have e1 : F₁ (F₁ (p.1, 2 * p.2 - 1)) = F₁ (p.1, 2 * p.2 - 1) :=
          hid₁ _ (h₁ hw) (by rw [← h0]; exact hε)
        have e2 := hinv₁ _ (h₁ hw)
        rw [e1, hinv₁ _ hw] at e2
        have e3 : (2 * p.2 - 1 : ℝ) = (F₁ (p.1, 2 * p.2 - 1)).2 := congrArg Prod.snd e2
        linarith
    rw [glue_of_gt h, glue_of_gt (by show 1 / 2 < ((F₁ (p.1, 2 * p.2 - 1)).2 + 1) / 2; linarith)]
    have e : ((F₁ (p.1, 2 * p.2 - 1)).1, 2 * (((F₁ (p.1, 2 * p.2 - 1)).2 + 1) / 2) - 1) =
        F₁ (p.1, 2 * p.2 - 1) :=
      Prod.ext rfl (by show 2 * (((F₁ (p.1, 2 * p.2 - 1)).2 + 1) / 2) - 1 = _; ring)
    rw [e, hinv₁ _ hw]
    exact Prod.ext rfl (by show (2 * p.2 - 1 + 1) / 2 = p.2; ring)

/-- The glued map carries the stack of two sets in the cylinder, the set of points `(z, t)` with
`(z, 2 * t)` in `D` or `(z, 2 * t - 1)` in `C`, onto the stack of their images. -/
theorem mem_glue_image_iff {C D : Set (ℂ × ℝ)} (hC : C ⊆ solidCylinder)
    (hD : D ⊆ solidCylinder) (hε : 0 < ε)
    (hid₁ : ∀ p ∈ solidCylinder, p.2 < ε → F₁ p = p)
    (hid₂ : ∀ p ∈ solidCylinder, 1 - ε < p.2 → F₂ p = p) (q : ℂ × ℝ) :
    q ∈ glue F₁ F₂ '' {p | (p.1, 2 * p.2) ∈ D ∨ (p.1, 2 * p.2 - 1) ∈ C} ↔
      (q.1, 2 * q.2) ∈ F₂ '' D ∨ (q.1, 2 * q.2 - 1) ∈ F₁ '' C := by
  constructor
  · rintro ⟨p, hp | hp, rfl⟩
    · have hw := mem_cyl.1 (hD hp)
      have h : p.2 ≤ 1 / 2 := by linarith [hw.2.2]
      rw [glue_of_le h]
      exact Or.inl ⟨_, hp, Prod.ext rfl (by show _ = 2 * (_ / 2); ring)⟩
    · have hw := mem_cyl.1 (hC hp)
      rcases (show (1 : ℝ) / 2 ≤ p.2 by linarith [hw.2.1]).lt_or_eq with h | h
      · rw [glue_of_gt h]
        exact Or.inr ⟨_, hp, Prod.ext rfl (by show _ = 2 * ((_ + 1) / 2) - 1; ring)⟩
      · have h0 : 2 * p.2 - 1 = 0 := by linarith
        have hp' : (p.1, (0 : ℝ)) ∈ C := h0 ▸ hp
        have hpc : (p.1, (1 : ℝ)) ∈ solidCylinder := mem_cyl.2 ⟨hw.1, zero_le_one, le_rfl⟩
        have h1 : 2 * p.2 = 1 := by linarith
        rw [glue_of_le h.ge, h1, hid₂ _ hpc (by show 1 - ε < 1; linarith)]
        refine Or.inr ⟨(p.1, 0), hp', ?_⟩
        rw [hid₁ _ (hC hp') (by show (0 : ℝ) < ε; exact hε)]
        exact Prod.ext rfl (by show (0 : ℝ) = 2 * (1 / 2) - 1; norm_num)
  · rintro (⟨w, hw, hq⟩ | ⟨w, hw, hq⟩)
    · have hwc := mem_cyl.1 (hD hw)
      refine ⟨(w.1, w.2 / 2), Or.inl ?_, ?_⟩
      · show (w.1, 2 * (w.2 / 2)) ∈ D
        have : 2 * (w.2 / 2) = w.2 := by ring
        rw [this]
        exact hw
      · rw [glue_of_le (by show w.2 / 2 ≤ 1 / 2; linarith)]
        have e : (w.1, 2 * (w.2 / 2)) = w := Prod.ext rfl (by show 2 * (w.2 / 2) = w.2; ring)
        rw [e, hq]
        exact Prod.ext rfl (by show 2 * q.2 / 2 = q.2; ring)
    · have hwc := mem_cyl.1 (hC hw)
      refine ⟨(w.1, (w.2 + 1) / 2), Or.inr ?_, ?_⟩
      · show (w.1, 2 * ((w.2 + 1) / 2) - 1) ∈ C
        have : 2 * ((w.2 + 1) / 2) - 1 = w.2 := by ring
        rw [this]
        exact hw
      · rcases hwc.2.1.lt_or_eq with h0 | h0
        · rw [glue_of_gt (by show 1 / 2 < (w.2 + 1) / 2; linarith)]
          have e : (w.1, 2 * ((w.2 + 1) / 2) - 1) = w :=
            Prod.ext rfl (by show 2 * ((w.2 + 1) / 2) - 1 = w.2; ring)
          rw [e, hq]
          exact Prod.ext rfl (by show (2 * q.2 - 1 + 1) / 2 = q.2; ring)
        · have hwid : F₁ w = w := hid₁ w (hC hw) (by rw [← h0]; exact hε)
          rw [hwid] at hq
          have hq1 : w.1 = q.1 := by rw [hq]
          have hq2 : w.2 = 2 * q.2 - 1 := by rw [hq]
          have hpc : (w.1, (1 : ℝ)) ∈ solidCylinder := mem_cyl.2 ⟨hwc.1, zero_le_one, le_rfl⟩
          rw [glue_of_le (by show (w.2 + 1) / 2 ≤ 1 / 2; linarith)]
          have e : (w.1, 2 * ((w.2 + 1) / 2)) = (w.1, (1 : ℝ)) :=
            Prod.ext rfl (by show 2 * ((w.2 + 1) / 2) = 1; linarith)
          rw [e, hid₂ _ hpc (by show 1 - ε < 1; linarith)]
          exact Prod.ext hq1 (by show (1 : ℝ) / 2 = q.2; linarith)

/-- A family of glued maps is smooth on the cylinder, if the two families are smooth, the first
is the identity near the bottom disc and the second is the identity near the top disc. -/
theorem contDiffOn_glue {A : Set ℝ} {F₁ F₂ : ℝ → ℂ × ℝ → ℂ × ℝ} {ε : ℝ} (hε : 0 < ε)
    (h₁ : ContDiffOn ℝ ∞ (fun x : ℝ × ℂ × ℝ => F₁ x.1 x.2) (A ×ˢ solidCylinder))
    (h₂ : ContDiffOn ℝ ∞ (fun x : ℝ × ℂ × ℝ => F₂ x.1 x.2) (A ×ˢ solidCylinder))
    (hid₁ : ∀ s ∈ A, ∀ p ∈ solidCylinder, p.2 < ε → F₁ s p = p)
    (hid₂ : ∀ s ∈ A, ∀ p ∈ solidCylinder, 1 - ε < p.2 → F₂ s p = p) :
    ContDiffOn ℝ ∞ (fun x : ℝ × ℂ × ℝ => glue (F₁ x.1) (F₂ x.1) x.2)
      (A ×ˢ solidCylinder) := by
  intro x hx
  obtain ⟨hxA, hxc⟩ := hx
  rcases lt_trichotomy x.2.2 (1 / 2) with h | h | h
  · have hN : {y : ℝ × ℂ × ℝ | y.2.2 < 1 / 2} ∈ 𝓝 x :=
      (isOpen_lt (by fun_prop) continuous_const).mem_nhds h
    have hin : ContDiffOn ℝ ∞ (fun y : ℝ × ℂ × ℝ => F₂ y.1 (y.2.1, 2 * y.2.2))
        ((A ×ˢ solidCylinder) ∩ {y | y.2.2 < 1 / 2}) :=
      h₂.comp (f := fun y : ℝ × ℂ × ℝ => (y.1, (y.2.1, 2 * y.2.2)))
        (by fun_prop : ContDiff ℝ ∞ fun y : ℝ × ℂ × ℝ => (y.1, (y.2.1, 2 * y.2.2))).contDiffOn
        fun y hy => ⟨hy.1.1, lower_mem hy.1.2 (le_of_lt hy.2)⟩
    have hg := (hin.fst.prodMk (hin.snd.div_const 2)) x ⟨⟨hxA, hxc⟩, h⟩
    rw [contDiffWithinAt_inter hN] at hg
    refine hg.congr_of_eventuallyEq ?_ (glue_of_le h.le)
    filter_upwards [mem_nhdsWithin_of_mem_nhds hN] with y hy
    exact glue_of_le (le_of_lt hy)
  · have hO : IsOpen {y : ℝ × ℂ × ℝ | 1 / 2 - ε / 2 < y.2.2 ∧ y.2.2 < 1 / 2 + ε / 2} :=
      (isOpen_lt continuous_const continuous_snd.snd).inter
        (isOpen_lt continuous_snd.snd continuous_const)
    have hN : {y : ℝ × ℂ × ℝ | 1 / 2 - ε / 2 < y.2.2 ∧ y.2.2 < 1 / 2 + ε / 2} ∈ 𝓝 x :=
      hO.mem_nhds ⟨by rw [h]; linarith, by rw [h]; linarith⟩
    have hs : ContDiffWithinAt ℝ ∞ (fun y : ℝ × ℂ × ℝ => y.2) (A ×ˢ solidCylinder) x :=
      contDiff_snd.contDiffWithinAt
    refine hs.congr_of_eventuallyEq ?_
      (glue_eq_self_of_mid hxc (hid₁ _ hxA) (hid₂ _ hxA) (by rw [h]; linarith)
        (by rw [h]; linarith))
    filter_upwards [mem_nhdsWithin_of_mem_nhds hN, self_mem_nhdsWithin] with y hy hyS
    exact glue_eq_self_of_mid hyS.2 (hid₁ _ hyS.1) (hid₂ _ hyS.1) hy.1 hy.2
  · have hN : {y : ℝ × ℂ × ℝ | 1 / 2 < y.2.2} ∈ 𝓝 x :=
      (isOpen_lt continuous_const (by fun_prop)).mem_nhds h
    have hin : ContDiffOn ℝ ∞ (fun y : ℝ × ℂ × ℝ => F₁ y.1 (y.2.1, 2 * y.2.2 - 1))
        ((A ×ˢ solidCylinder) ∩ {y | 1 / 2 < y.2.2}) :=
      h₁.comp (f := fun y : ℝ × ℂ × ℝ => (y.1, (y.2.1, 2 * y.2.2 - 1)))
        (by fun_prop : ContDiff ℝ ∞ fun y : ℝ × ℂ × ℝ =>
          (y.1, (y.2.1, 2 * y.2.2 - 1))).contDiffOn
        fun y hy => ⟨hy.1.1, upper_mem hy.1.2 (le_of_lt hy.2)⟩
    have hg := (hin.fst.prodMk ((hin.snd.add (contDiffOn_const (c := (1 : ℝ)))).div_const 2)) x
      ⟨⟨hxA, hxc⟩, h⟩
    rw [contDiffWithinAt_inter hN] at hg
    refine hg.congr_of_eventuallyEq ?_ (glue_of_gt h)
    filter_upwards [mem_nhdsWithin_of_mem_nhds hN] with y hy
    exact glue_of_gt hy

end CylinderGlue

end BarNatan
