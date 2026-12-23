import Canon.Lemmas.CategoryTheory.Triangulated.HomCommutes

/-!
# The five lemma for maps out of an object and a filtered cocone

Five functors joined by natural transformations whose values are exact on maps out of `x`: if maps
out of `x` commute with a filtered cocone for the first, second, fourth and fifth, they do for the
third.  No compatibility of the functors with shifts is needed.

## Main results

* `CategoryTheory.Triangulated.HomCommutes.of_exact`: the five lemma.
-/

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.Triangulated

open Category Limits

variable {J : Type u₁} [Category.{v₁} J] [IsFilteredOrEmpty J] {T : Type u₂} [Category.{v₂} T]
  {D : J ⥤ T} {C : Type u₃} [Category.{v₃} C] [Preadditive C] {c : Cocone D}
  {Φ₀ Φ₁ Φ₂ Φ₃ Φ₄ : T ⥤ C} (a : Φ₀ ⟶ Φ₁) (b : Φ₁ ⟶ Φ₂) (d : Φ₂ ⟶ Φ₃) (e : Φ₃ ⟶ Φ₄) {x : C}

/-- The five lemma for filtered cocones. -/
theorem HomCommutes.of_exact (hab : a ≫ b = 0) (hde : d ≫ e = 0)
    (ex₁ : ∀ M (f : x ⟶ Φ₁.obj M), f ≫ b.app M = 0 → ∃ g, g ≫ a.app M = f)
    (hbd : b ≫ d = 0)
    (ex₂ : ∀ M (f : x ⟶ Φ₂.obj M), f ≫ d.app M = 0 → ∃ g, g ≫ b.app M = f)
    (ex₃ : ∀ M (f : x ⟶ Φ₃.obj M), f ≫ e.app M = 0 → ∃ g, g ≫ d.app M = f)
    (h₀ : HomCommutes Φ₀ c x) (h₁ : HomCommutes Φ₁ c x) (h₃ : HomCommutes Φ₃ c x)
    (h₄ : HomCommutes Φ₄ c x) : HomCommutes Φ₂ c x := by
  have hbd' : ∀ M, b.app M ≫ d.app M = 0 := fun M => by simp [← NatTrans.comp_app, hbd]
  have hde' : ∀ M, d.app M ≫ e.app M = 0 := fun M => by simp [← NatTrans.comp_app, hde]
  have hab' : ∀ M, a.app M ≫ b.app M = 0 := fun M => by simp [← NatTrans.comp_app, hab]
  let ι (k : J) : D.obj k ⟶ c.pt := c.ι.app k
  have hw : ∀ (Φ : T ⥤ C) {k k' : J} (l : k ⟶ k'),
      Φ.map (D.map l) ≫ Φ.map (ι k') = Φ.map (ι k) := fun Φ k k' l => by
    rw [← Φ.map_comp]; exact congrArg Φ.map (c.w l)
  refine ⟨fun f => ?_, fun k g hg => ?_⟩
  · obtain ⟨k, g₃, (hg₃ : g₃ ≫ Φ₃.map (ι k) = f ≫ d.app c.pt)⟩ := h₃.1 (f ≫ d.app _)
    obtain ⟨k', l, hl⟩ := h₄.2 k (g₃ ≫ e.app _) (by
      change (g₃ ≫ e.app _) ≫ Φ₄.map (ι k) = 0
      rw [assoc, ← e.naturality, ← assoc, hg₃, assoc, hde', comp_zero])
    obtain ⟨g₂, hg₂⟩ := ex₃ _ (g₃ ≫ Φ₃.map (D.map l)) (by rw [assoc, e.naturality, ← assoc, hl])
    obtain ⟨r, hr⟩ := ex₂ _ (f - g₂ ≫ Φ₂.map (ι k')) (by
      rw [Preadditive.sub_comp, assoc, d.naturality, ← assoc g₂, hg₂, assoc, hw, hg₃, sub_self])
    obtain ⟨k'', g₁, (hg₁ : g₁ ≫ Φ₁.map (ι k'') = r)⟩ := h₁.1 r
    refine ⟨IsFiltered.max k' k'', g₂ ≫ Φ₂.map (D.map (IsFiltered.leftToMax k' k'')) +
      g₁ ≫ Φ₁.map (D.map (IsFiltered.rightToMax k' k'')) ≫ b.app _, ?_⟩
    change _ ≫ Φ₂.map (ι _) = f
    rw [Preadditive.add_comp, assoc, assoc, assoc, hw, ← b.naturality, ← assoc (Φ₁.map _),
      hw, ← assoc g₁, hg₁, hr, add_sub_cancel]
  · replace hg : g ≫ Φ₂.map (ι k) = 0 := hg
    obtain ⟨k₁, l₁, hl₁⟩ := h₃.2 k (g ≫ d.app _) (by
      change (g ≫ d.app _) ≫ Φ₃.map (ι k) = 0
      rw [assoc, ← d.naturality, ← assoc, hg, zero_comp])
    obtain ⟨q, hq⟩ := ex₂ _ (g ≫ Φ₂.map (D.map l₁)) (by rw [assoc, d.naturality, ← assoc, hl₁])
    obtain ⟨r, hr⟩ := ex₁ _ (q ≫ Φ₁.map (ι k₁)) (by
      rw [assoc, b.naturality, ← assoc, hq, assoc, hw, hg])
    obtain ⟨k₂, p, (hp : p ≫ Φ₀.map (ι k₂) = r)⟩ := h₀.1 r
    let m₁ := D.map (IsFiltered.leftToMax k₁ k₂)
    let m₂ := D.map (IsFiltered.rightToMax k₁ k₂)
    obtain ⟨k₃, l₃, hl₃⟩ := h₁.2 (IsFiltered.max k₁ k₂)
      (q ≫ Φ₁.map m₁ - p ≫ Φ₀.map m₂ ≫ a.app _) (by
        change _ ≫ Φ₁.map (ι _) = 0
        rw [Preadditive.sub_comp, assoc, assoc, assoc, hw, ← a.naturality, ← assoc (Φ₀.map m₂),
          hw, ← assoc p, hp, hr, sub_self])
    refine ⟨k₃, l₁ ≫ IsFiltered.leftToMax k₁ k₂ ≫ l₃, ?_⟩
    rw [Preadditive.sub_comp, sub_eq_zero] at hl₃
    rw [D.map_comp, D.map_comp, Φ₂.map_comp, Φ₂.map_comp, ← assoc, ← hq, assoc,
      ← b.naturality_assoc, ← b.naturality, ← assoc, ← assoc, hl₃]
    simp only [assoc]
    rw [← a.naturality_assoc, hab', comp_zero, comp_zero, comp_zero]

end CategoryTheory.Triangulated
