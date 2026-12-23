/-
Pieces of a gluing replaced along diffeomorphisms.
-/
import Canon.Lemmas.Bordism.FaceCollar

/-!
# Replacing a piece of a gluing

A manifold glued from two pieces along a face is also glued from pieces diffeomorphic to them, if
the diffeomorphisms preserve the orientations and the collars of the face.

## Main results

* `BordismB.IsSeamGluing.comp_diffeomorph_left`, `comp_diffeomorph_right`: the two pieces.
-/

open scoped Manifold ContDiff
open Set Function

namespace BordismB

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type} [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {F : Type} [TopologicalSpace F] [ChartedSpace H' F] [IsManifold J ∞ F]
  {A : Type} [TopologicalSpace A] [ChartedSpace H A] [IsManifold I ∞ A] [T2Space A]
  {A' : Type} [TopologicalSpace A'] [ChartedSpace H A'] [IsManifold I ∞ A'] [T2Space A']
  {B : Type} [TopologicalSpace B] [ChartedSpace H B] [IsManifold I ∞ B] [T2Space B]
  {B' : Type} [TopologicalSpace B'] [ChartedSpace H B'] [IsManifold I ∞ B'] [T2Space B']
  {X : Type} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {c₁ : EuclideanHalfSpace 1 × F → A} {c₂ : EuclideanHalfSpace 1 × F → B}
  {oA : Manifold.Orientation I A} {oA' : Manifold.Orientation I A'}
  {oB : Manifold.Orientation I B} {oB' : Manifold.Orientation I B'}
  {oX : Manifold.Orientation I X}
  {j₁ : A → X} {j₂ : B → X}

/-- The first piece of a gluing may be replaced by a manifold `A'` with an orientation-preserving
diffeomorphism onto it which carries the collar of the face to the collar of the face. -/
theorem IsSeamGluing.comp_diffeomorph_left (h : IsSeamGluing I J c₁ c₂ oA oB oX j₁ j₂)
    (e : A' ≃ₘ^∞⟮I, I⟯ A) (he : oA'.Preserves oA e) {c₁' : EuclideanHalfSpace 1 × F → A'}
    (hc : ∀ p, e (c₁' p) = c₁ p) : IsSeamGluing I J c₁' c₂ oA' oB oX (j₁ ∘ e) j₂ := by
  obtain ⟨⟨hc₁, hc₂⟩, ⟨hi₁, hi₂⟩, ⟨hr, heq⟩, hl₁, hl₂, hb, hcol₁, hcol₂⟩ := h
  have hseam : seamBicollar c₁' c₂ (j₁ ∘ e) j₂ = seamBicollar c₁ c₂ j₁ j₂ := by
    funext p
    simp only [seamBicollar, comp_apply, hc]
  refine ⟨⟨hc₁.comp e.continuous, hc₂⟩, ⟨hi₁.comp e.injective, hi₂⟩, ⟨?_, ?_⟩, ?_, hl₂,
    hseam ▸ hb, hcol₁.of_comp_eq e one_pos fun p _ => hc p, hcol₂⟩
  · rw [(EquivLike.surjective e).range_comp, hr]
  · intro a b
    rw [comp_apply, heq]
    constructor
    · rintro ⟨y, hy, hb'⟩
      exact ⟨y, e.injective (hy.trans (hc _).symm), hb'⟩
    · rintro ⟨y, rfl, hb'⟩
      exact ⟨y, hc _, hb'⟩
  · intro a ha
    have ha' : e a ∉ c₁ '' {p | p.1.1 0 = 0} := by
      rintro ⟨p, hp, hpa⟩
      exact ha ⟨p, hp, e.injective ((hc p).trans hpa)⟩
    obtain ⟨hd, ho⟩ := hl₁ (e a) ha'
    exact ⟨(e.isLocalDiffeomorph a).comp I X hd,
      ho.comp (he a) (hd.mdifferentiableAt (by simp)) (e.mdifferentiable (by simp) a)⟩

/-- The second piece of a gluing may be replaced by a manifold `B'` with an orientation-preserving
diffeomorphism onto it which carries the collar of the face to the collar of the face. -/
theorem IsSeamGluing.comp_diffeomorph_right (h : IsSeamGluing I J c₁ c₂ oA oB oX j₁ j₂)
    (e : B' ≃ₘ^∞⟮I, I⟯ B) (he : oB'.Preserves oB e) {c₂' : EuclideanHalfSpace 1 × F → B'}
    (hc : ∀ p, e (c₂' p) = c₂ p) : IsSeamGluing I J c₁ c₂' oA oB' oX j₁ (j₂ ∘ e) := by
  obtain ⟨⟨hc₁, hc₂⟩, ⟨hi₁, hi₂⟩, ⟨hr, heq⟩, hl₁, hl₂, hb, hcol₁, hcol₂⟩ := h
  have hseam : seamBicollar c₁ c₂' j₁ (j₂ ∘ e) = seamBicollar c₁ c₂ j₁ j₂ := by
    funext p
    simp only [seamBicollar, comp_apply, hc]
  refine ⟨⟨hc₁, hc₂.comp e.continuous⟩, ⟨hi₁, hi₂.comp e.injective⟩, ⟨?_, ?_⟩, hl₁, ?_,
    hseam ▸ hb, hcol₁, hcol₂.of_comp_eq e one_pos fun p _ => hc p⟩
  · rw [(EquivLike.surjective e).range_comp, hr]
  · intro a b
    rw [comp_apply, heq]
    constructor
    · rintro ⟨y, ha, hy⟩
      exact ⟨y, ha, e.injective (hy.trans (hc _).symm)⟩
    · rintro ⟨y, ha, rfl⟩
      exact ⟨y, ha, hc _⟩
  · intro b hb'
    have hb'' : e b ∉ c₂ '' {p | p.1.1 0 = 0} := by
      rintro ⟨p, hp, hpb⟩
      exact hb' ⟨p, hp, e.injective ((hc p).trans hpb)⟩
    obtain ⟨hd, ho⟩ := hl₂ (e b) hb''
    exact ⟨(e.isLocalDiffeomorph b).comp I X hd,
      ho.comp (he b) (hd.mdifferentiableAt (by simp)) (e.mdifferentiable (by simp) b)⟩

end BordismB
