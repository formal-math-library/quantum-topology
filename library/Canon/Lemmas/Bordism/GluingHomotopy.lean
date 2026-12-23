/-
Homotopies of a gluing of bordisms from homotopies of the two pieces.
-/
import Canon.Lemmas.Bordism.GluingAssoc
import Mathlib.Topology.Homotopy.Basic

/-!
# Homotopies of a gluing of bordisms

Let `X` be a gluing of the bordisms `W₁` and `W₂` along `N`.

* `BordismB.IsGluing.continuous_desc_family`: a family of maps out of `X`, given by jointly
  continuous families of maps out of `W₁` and `W₂` which agree along the seam, is jointly
  continuous.
* `BordismB.IsGluing.homotopy`: two homotopies of the identities of `W₁` and `W₂` which keep the
  points of the seam fixed give a homotopy of the identity of `X`;
  `BordismB.IsGluing.homotopy_left`, `BordismB.IsGluing.homotopy_right`: its values.
-/

open Set Function Manifold
open scoped unitInterval

noncomputable section

namespace BordismB

namespace IsGluing

variable {m : ℕ} {M N P : ClosedOrientedManifold m} {W₁ : BordismB M N} {W₂ : BordismB N P}
  {X : BordismB M P} {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}

/-- A family of maps out of a gluing, given by two jointly continuous families of maps out of
the pieces which agree along the seam, is jointly continuous. -/
theorem continuous_desc_family (h : IsGluing W₁ W₂ X j₁ j₂) {T Y : Type*} [TopologicalSpace T]
    [TopologicalSpace Y] {f₁ : T → W₁.carrier → Y} {f₂ : T → W₂.carrier → Y}
    (hf : ∀ τ y, f₁ τ (W₁.outCollar (halfLineMk 0, y)) = f₂ τ (W₂.inCollar (halfLineMk 0, y)))
    (h₁ : Continuous (uncurry f₁)) (h₂ : Continuous (uncurry f₂)) :
    Continuous fun q : T × X.carrier => h.desc (f₁ q.1) (f₂ q.1) q.2 := by
  refine continuous_iff_isClosed.2 fun C hC => ?_
  have key : (fun q : T × X.carrier => h.desc (f₁ q.1) (f₂ q.1) q.2) ⁻¹' C =
      Prod.map id j₁ '' (uncurry f₁ ⁻¹' C) ∪ Prod.map id j₂ '' (uncurry f₂ ⁻¹' C) := by
    ext ⟨τ, x⟩
    have hx : x ∈ range j₁ ∪ range j₂ := h.range_union.symm ▸ mem_univ x
    constructor
    · intro hxC
      rcases hx with ⟨w, rfl⟩ | ⟨w, rfl⟩
      · left
        exact ⟨(τ, w), by simpa [desc_left] using hxC, rfl⟩
      · right
        exact ⟨(τ, w), by simpa [h.desc_right (hf τ)] using hxC, rfl⟩
    · rintro (⟨⟨τ', w⟩, hw, he⟩ | ⟨⟨τ', w⟩, hw, he⟩)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        simpa [desc_left] using hw
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        simpa [h.desc_right (hf _)] using hw
  rw [key]
  have e₁ : Topology.IsClosedEmbedding (Prod.map (id : T → T) j₁) :=
    Topology.IsClosedEmbedding.id.prodMap
      (h.continuous_left.isClosedEmbedding h.injective_left)
  have e₂ : Topology.IsClosedEmbedding (Prod.map (id : T → T) j₂) :=
    Topology.IsClosedEmbedding.id.prodMap
      (h.continuous_right.isClosedEmbedding h.injective_right)
  exact (e₁.isClosedMap _ (hC.preimage h₁)).union (e₂.isClosedMap _ (hC.preimage h₂))

/-- Two homotopies of the identities of the pieces `W₁` and `W₂` of a gluing `X` which keep the
points of the seam fixed give a homotopy of the identity of `X`: a point `j₁ w` moves as `w`
moves in `W₁`, and a point `j₂ w` as `w` moves in `W₂`. -/
def homotopy (h : IsGluing W₁ W₂ X j₁ j₂) {c₁ : C(W₁.carrier, W₁.carrier)}
    {c₂ : C(W₂.carrier, W₂.carrier)} (F₁ : (ContinuousMap.id W₁.carrier).Homotopy c₁)
    (F₂ : (ContinuousMap.id W₂.carrier).Homotopy c₂)
    (hF₁ : ∀ τ y, F₁ (τ, W₁.outCollar (halfLineMk 0, y)) = W₁.outCollar (halfLineMk 0, y))
    (hF₂ : ∀ τ y, F₂ (τ, W₂.inCollar (halfLineMk 0, y)) = W₂.inCollar (halfLineMk 0, y)) :
    (ContinuousMap.id X.carrier).Homotopy
      ⟨h.desc (j₁ ∘ c₁) (j₂ ∘ c₂), h.continuous_desc
        (fun y => by
          have e₁ := hF₁ 1 y
          have e₂ := hF₂ 1 y
          rw [F₁.apply_one] at e₁
          rw [F₂.apply_one] at e₂
          simp only [comp_apply, e₁, e₂, h.seam y])
        (h.continuous_left.comp c₁.continuous) (h.continuous_right.comp c₂.continuous)⟩ where
  toFun q := h.desc (fun w => j₁ (F₁ (q.1, w))) (fun w => j₂ (F₂ (q.1, w))) q.2
  continuous_toFun :=
    h.continuous_desc_family (f₁ := fun τ w => j₁ (F₁ (τ, w))) (f₂ := fun τ w => j₂ (F₂ (τ, w)))
      (fun τ y => by simp only [hF₁ τ y, hF₂ τ y, h.seam y])
      (h.continuous_left.comp F₁.continuous) (h.continuous_right.comp F₂.continuous)
  map_zero_left x := by
    have hx : x ∈ range j₁ ∪ range j₂ := h.range_union.symm ▸ mem_univ x
    rcases hx with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · simp [desc_left]
    · rw [h.desc_right (fun y => by simp only [hF₁ 0 y, hF₂ 0 y, h.seam y])]
      simp
  map_one_left x := by
    have hx : x ∈ range j₁ ∪ range j₂ := h.range_union.symm ▸ mem_univ x
    rcases hx with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · simp [desc_left]
    · rw [h.desc_right (fun y => by simp only [hF₁ 1 y, hF₂ 1 y, h.seam y])]
      change j₂ (F₂ (1, w)) = h.desc (j₁ ∘ c₁) (j₂ ∘ c₂) (j₂ w)
      rw [h.desc_right (fun y => by
        have e₁ := hF₁ 1 y
        have e₂ := hF₂ 1 y
        rw [F₁.apply_one] at e₁
        rw [F₂.apply_one] at e₂
        simp only [comp_apply, e₁, e₂, h.seam y])]
      simp

variable (h : IsGluing W₁ W₂ X j₁ j₂) {c₁ : C(W₁.carrier, W₁.carrier)}
  {c₂ : C(W₂.carrier, W₂.carrier)} (F₁ : (ContinuousMap.id W₁.carrier).Homotopy c₁)
  (F₂ : (ContinuousMap.id W₂.carrier).Homotopy c₂)
  (hF₁ : ∀ τ y, F₁ (τ, W₁.outCollar (halfLineMk 0, y)) = W₁.outCollar (halfLineMk 0, y))
  (hF₂ : ∀ τ y, F₂ (τ, W₂.inCollar (halfLineMk 0, y)) = W₂.inCollar (halfLineMk 0, y))

/-- The homotopy of a gluing moves the points of the first piece as the first homotopy does. -/
theorem homotopy_left (τ : I) (w : W₁.carrier) :
    h.homotopy F₁ F₂ hF₁ hF₂ (τ, j₁ w) = j₁ (F₁ (τ, w)) :=
  h.desc_left (fun w => j₁ (F₁ (τ, w))) (fun w => j₂ (F₂ (τ, w))) w

/-- The homotopy of a gluing moves the points of the second piece as the second homotopy
does. -/
theorem homotopy_right (τ : I) (w : W₂.carrier) :
    h.homotopy F₁ F₂ hF₁ hF₂ (τ, j₂ w) = j₂ (F₂ (τ, w)) :=
  h.desc_right (f₁ := fun w => j₁ (F₁ (τ, w))) (f₂ := fun w => j₂ (F₂ (τ, w)))
    (fun y => by simp only [hF₁ τ y, hF₂ τ y, h.seam y]) w

end IsGluing

end BordismB
