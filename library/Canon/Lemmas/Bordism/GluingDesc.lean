/-
Maps out of a gluing of bordisms: image, injectivity, local diffeomorphisms.
-/
import Canon.Lemmas.Bordism.GluingAssoc
import Canon.Lemmas.Manifold.LocalDiffeomorphAt

/-!
# Maps out of a gluing of bordisms

Let `X` be a gluing of the bordisms `W₁` and `W₂` along `N`.  Two maps `f₁` and `f₂` out of the
pieces which agree along the seam determine a map `BordismB.IsGluing.desc` out of `X`.  This file
describes its image, gives a criterion for its injectivity, and shows that it is a local
diffeomorphism wherever the data are: at the points of the two pieces off the seam when `f₁`,
`f₂` are, and at the points of the seam when the bicollar `ℝ × N → Y` of `f₁` and `f₂` is.

## Main results

* `BordismB.IsGluing.desc_bicollar`, `BordismB.IsGluing.range_desc`,
  `BordismB.IsGluing.injective_desc`.
* `BordismB.IsGluing.isLocalDiffeomorphAt_desc_left`,
  `BordismB.IsGluing.isLocalDiffeomorphAt_desc_right`,
  `BordismB.IsGluing.isLocalDiffeomorphAt_desc_seam`.
-/

open scoped ContDiff Topology Manifold
open Set Manifold Function

noncomputable section

namespace BordismB

variable {m : ℕ} {M N P : ClosedOrientedManifold m}

namespace IsGluing

variable {W₁ : BordismB M N} {W₂ : BordismB N P} {X : BordismB M P}
  {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}

section Sets

variable {Y : Type*} {f₁ : W₁.carrier → Y} {f₂ : W₂.carrier → Y}

/-- The map out of a gluing given by two maps which agree along the seam carries the bicollar of
the gluing to the bicollar of the two maps. -/
theorem desc_bicollar (h : IsGluing W₁ W₂ X j₁ j₂)
    (hf : ∀ y, f₁ (W₁.outCollar (halfLineMk 0, y)) = f₂ (W₂.inCollar (halfLineMk 0, y)))
    (p : ℝ × N.carrier) :
    h.desc f₁ f₂ (bicollar W₁ W₂ j₁ j₂ p) = bicollar W₁ W₂ f₁ f₂ p := by
  unfold bicollar
  split_ifs
  · exact h.desc_left f₁ f₂ _
  · exact h.desc_right hf _

/-- The image of the map out of a gluing given by two maps which agree along the seam is the
union of their images. -/
theorem range_desc (h : IsGluing W₁ W₂ X j₁ j₂)
    (hf : ∀ y, f₁ (W₁.outCollar (halfLineMk 0, y)) = f₂ (W₂.inCollar (halfLineMk 0, y))) :
    range (h.desc f₁ f₂) = range f₁ ∪ range f₂ := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    have hx : x ∈ range j₁ ∪ range j₂ := h.range_union.symm ▸ mem_univ x
    rcases hx with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · exact Or.inl ⟨w, (h.desc_left f₁ f₂ w).symm⟩
    · exact Or.inr ⟨w, (h.desc_right hf w).symm⟩
  · rintro (⟨w, rfl⟩ | ⟨w, rfl⟩)
    · exact ⟨j₁ w, h.desc_left f₁ f₂ w⟩
    · exact ⟨j₂ w, h.desc_right hf w⟩

/-- The map out of a gluing given by two injective maps which agree along the seam, and only
there, is injective. -/
theorem injective_desc (h : IsGluing W₁ W₂ X j₁ j₂)
    (hf : ∀ y, f₁ (W₁.outCollar (halfLineMk 0, y)) = f₂ (W₂.inCollar (halfLineMk 0, y)))
    (h₁ : Injective f₁) (h₂ : Injective f₂)
    (h₁₂ : ∀ w₁ w₂, f₁ w₁ = f₂ w₂ → ∃ y : N.carrier,
      w₁ = W₁.outCollar (halfLineMk 0, y) ∧ w₂ = W₂.inCollar (halfLineMk 0, y)) :
    Injective (h.desc f₁ f₂) := by
  intro x x' hxx'
  have hx : x ∈ range j₁ ∪ range j₂ := h.range_union.symm ▸ mem_univ x
  have hx' : x' ∈ range j₁ ∪ range j₂ := h.range_union.symm ▸ mem_univ x'
  rcases hx with ⟨w, rfl⟩ | ⟨w, rfl⟩ <;> rcases hx' with ⟨w', rfl⟩ | ⟨w', rfl⟩
  · rw [h.desc_left, h.desc_left] at hxx'
    rw [h₁ hxx']
  · rw [h.desc_left, h.desc_right hf] at hxx'
    exact (h.eq_iff w w').2 (h₁₂ w w' hxx')
  · rw [h.desc_left, h.desc_right hf] at hxx'
    exact ((h.eq_iff w' w).2 (h₁₂ w' w hxx'.symm)).symm
  · rw [h.desc_right hf, h.desc_right hf] at hxx'
    rw [h₂ hxx']

end Sets

section Smooth

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {Y : Type*} [TopologicalSpace Y]
  [ChartedSpace H' Y] {f₁ : W₁.carrier → Y} {f₂ : W₂.carrier → Y}

/-- At the image of a point of the first piece off the seam, the map out of a gluing is a local
diffeomorphism as soon as the first of the two given maps is one at that point. -/
theorem isLocalDiffeomorphAt_desc_left (h : IsGluing W₁ W₂ X j₁ j₂) {w : W₁.carrier}
    (hw : w ∉ W₁.outCollar '' {p | p.1.1 0 = 0})
    (hf₁ : IsLocalDiffeomorphAt (𝓡∂ (m + 1)) J ∞ f₁ w) :
    IsLocalDiffeomorphAt (𝓡∂ (m + 1)) J ∞ (h.desc f₁ f₂) (j₁ w) := by
  apply Manifold.isLocalDiffeomorphAt_of_comp_right (h.isLocalDiffeomorphAt_left w hw)
  have hfun : h.desc f₁ f₂ ∘ j₁ = f₁ := funext (h.desc_left f₁ f₂)
  rwa [hfun]

/-- At the image of a point of the second piece off the seam, the map out of a gluing given by
two maps which agree along the seam is a local diffeomorphism as soon as the second map is one
at that point. -/
theorem isLocalDiffeomorphAt_desc_right (h : IsGluing W₁ W₂ X j₁ j₂)
    (hf : ∀ y, f₁ (W₁.outCollar (halfLineMk 0, y)) = f₂ (W₂.inCollar (halfLineMk 0, y)))
    {w : W₂.carrier} (hw : w ∉ W₂.inCollar '' {p | p.1.1 0 = 0})
    (hf₂ : IsLocalDiffeomorphAt (𝓡∂ (m + 1)) J ∞ f₂ w) :
    IsLocalDiffeomorphAt (𝓡∂ (m + 1)) J ∞ (h.desc f₁ f₂) (j₂ w) := by
  apply Manifold.isLocalDiffeomorphAt_of_comp_right (h.isLocalDiffeomorphAt_right w hw)
  have hfun : h.desc f₁ f₂ ∘ j₂ = f₂ := funext (h.desc_right hf)
  rwa [hfun]

/-- At a point of the seam, the map out of a gluing given by two maps which agree along the seam
is a local diffeomorphism as soon as the bicollar of the two maps is one at the corresponding
point of `ℝ × N`. -/
theorem isLocalDiffeomorphAt_desc_seam (h : IsGluing W₁ W₂ X j₁ j₂)
    (hf : ∀ y, f₁ (W₁.outCollar (halfLineMk 0, y)) = f₂ (W₂.inCollar (halfLineMk 0, y)))
    (y : N.carrier)
    (hb : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) J ∞ (bicollar W₁ W₂ f₁ f₂) (0, y)) :
    IsLocalDiffeomorphAt (𝓡∂ (m + 1)) J ∞ (h.desc f₁ f₂)
      (j₁ (W₁.outCollar (halfLineMk 0, y))) := by
  have h0 : bicollar W₁ W₂ j₁ j₂ (0, y) = j₁ (W₁.outCollar (halfLineMk 0, y)) := by
    simp [bicollar]
  rw [← h0]
  apply Manifold.isLocalDiffeomorphAt_of_comp_right (h.isLocalDiffeomorphAt_bicollar y)
  have hfun : h.desc f₁ f₂ ∘ bicollar W₁ W₂ j₁ j₂ = bicollar W₁ W₂ f₁ f₂ :=
    funext (h.desc_bicollar hf)
  rwa [hfun]

end Smooth

end IsGluing

end BordismB
