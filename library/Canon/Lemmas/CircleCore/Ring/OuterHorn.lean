/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CircleCore.FibreTransport
import Canon.Lemmas.HigherCat.SegalComposition

/-!
# Composition with an arrow in the component of an identity

Let `Y₀` and `Y₁` be the spaces of objects and arrows of a Segal space with fibrant restriction
maps, let `X₁` be the space of arrows from certain objects, and `X₂` that of composable pairs of
such an arrow and any other. Composition with a fixed arrow is an equivalence of spaces of arrows if
the arrow lies in the path component of an identity.

## Main results

* `AdditionalLemmas.CircleCore.isWeakEquivalence_outer`
-/

universe u

open CategoryTheory Limits HomotopicalAlgebra SSet.modelCategoryQuillen HigherCat

namespace AdditionalLemmas.CircleCore

variable {Y₀ Y₁ X₁ X₂ Q A F G : SSet.{u}} {d₀ d₁ : Y₁ ⟶ Y₀} {c : X₁ ⟶ Y₀} {e₀ : X₂ ⟶ Y₁}
  {e₁ e₂ : X₂ ⟶ X₁} {s : Y₀ ⟶ Y₁} {s₁ : X₁ ⟶ X₂} {p : Q ⟶ X₁} {q : Q ⟶ Y₁} {θ : X₂ ⟶ Q}

/-- Composition with identities is an equivalence. -/
theorem isWeakEquivalence_outer_degenerate [SSet.KanComplex Y₁] [SSet.KanComplex X₂]
    [SSet.KanComplex Q] [SSet.KanComplex A] [Fibration c] [Fibration e₀]
    (sq : IsPullback p q c d₁) (hp : θ ≫ p = e₂) (hq : θ ≫ q = e₀) (hθ : IsWeakEquivalence θ)
    (hs₀ : s₁ ≫ e₀ = c ≫ s) (hs₁ : s₁ ≫ e₁ = 𝟙 X₁) (hs₂ : s₁ ≫ e₂ = 𝟙 X₁) (hs : s ≫ d₁ = 𝟙 Y₀)
    {y : A ⟶ Y₀} {k : F ⟶ X₂} {r : F ⟶ A} (hF : IsPullback k r e₀ (y ≫ s))
    {l : G ⟶ X₁} {t : G ⟶ A} (hG : IsPullback l t c y)
    {ψ : F ⟶ G} (h : ψ ≫ l = k ≫ e₁) (h' : ψ ≫ t = r) : IsWeakEquivalence ψ := by
  have : Fibration q := fibration_of_isPullback sq
  -- the arrows over the identities, with the identities
  let a : G ⟶ Q := sq.lift l (t ≫ y ≫ s) (by
    rw [Category.assoc, Category.assoc, hs, Category.comp_id, hG.w])
  have ha : a ≫ p = l := sq.lift_fst _ _ _
  have ha' : a ≫ q = t ≫ y ≫ s := sq.lift_snd _ _ _
  have hGQ : IsPullback a t q (y ≫ s) := by
    refine IsPullback.of_right ?_ ha' sq
    rw [ha, Category.assoc, hs, Category.comp_id]
    exact hG
  let χ : F ⟶ G := hG.lift (k ≫ e₂) r (by
    rw [Category.assoc, ← hp, Category.assoc, sq.w, ← Category.assoc θ, hq, ← Category.assoc, hF.w]
    simp [hs])
  have hχ : χ ≫ l = k ≫ e₂ := hG.lift_fst _ _ _
  have hχ' : χ ≫ t = r := hG.lift_snd _ _ _
  have w : IsWeakEquivalence χ := by
    refine isWeakEquivalence_of_isPullback_of_isPullback hθ hq hGQ hF ?_ hχ'
    refine sq.hom_ext ?_ ?_
    · rw [Category.assoc, ha, hχ, Category.assoc, hp]
    · rw [Category.assoc, ha', ← Category.assoc, hχ', Category.assoc, hq, hF.w]
  let σ : G ⟶ F := hF.lift (l ≫ s₁) t (by
    rw [Category.assoc, hs₀, ← Category.assoc, hG.w, Category.assoc])
  have hσ : σ ≫ k = l ≫ s₁ := hF.lift_fst _ _ _
  have hσ' : σ ≫ r = t := hF.lift_snd _ _ _
  have e : σ ≫ χ = 𝟙 G := hG.hom_ext
    (by rw [Category.assoc, hχ, ← Category.assoc, hσ, Category.assoc, hs₂, Category.comp_id,
      Category.id_comp])
    (by rw [Category.assoc, hχ', hσ', Category.id_comp])
  have e' : σ ≫ ψ = 𝟙 G := hG.hom_ext
    (by rw [Category.assoc, h, ← Category.assoc, hσ, Category.assoc, hs₁, Category.comp_id,
      Category.id_comp])
    (by rw [Category.assoc, h', hσ', Category.id_comp])
  have wσ : IsWeakEquivalence σ := w.of_comp_right (e ▸ isWeakEquivalence_id G)
  exact wσ.of_comp_left (e' ▸ isWeakEquivalence_id G)

/-- **Composition with an arrow in the component of an identity is an equivalence**: here `w` is
the arrow, `F` are the composable pairs with the second arrow `w`, and `G` are the arrows with the
target of `w`. -/
theorem isWeakEquivalence_outer [SSet.KanComplex Y₁] [SSet.KanComplex X₂]
    [SSet.KanComplex Q] [SSet.KanComplex A] [Fibration c] [Fibration e₀]
    (sq : IsPullback p q c d₁) (hp : θ ≫ p = e₂) (hq : θ ≫ q = e₀) (hθ : IsWeakEquivalence θ)
    (he : e₁ ≫ c = e₀ ≫ d₀) (hs₀ : s₁ ≫ e₀ = c ≫ s) (hs₁ : s₁ ≫ e₁ = 𝟙 X₁)
    (hs₂ : s₁ ≫ e₂ = 𝟙 X₁) (hs : s ≫ d₁ = 𝟙 Y₀) (hs' : s ≫ d₀ = 𝟙 Y₀)
    {w : A ⟶ Y₁} {y : A ⟶ Y₀} (H : SSet.Homotopy w (y ≫ s)) {k : F ⟶ X₂} {r : F ⟶ A}
    (hF : IsPullback k r e₀ w) {l : G ⟶ X₁} {t : G ⟶ A} (hG : IsPullback l t c (w ≫ d₀))
    {ψ : F ⟶ G} (h : ψ ≫ l = k ≫ e₁) (h' : ψ ≫ t = r) : IsWeakEquivalence ψ := by
  have sq' := IsPullback.of_hasPullback c d₀
  have : Fibration (pullback.snd c d₀) := fibration_of_isPullback sq'
  have hF' := IsPullback.of_hasPullback e₀ (y ≫ s)
  have hG' := IsPullback.of_hasPullback c y
  let a : G ⟶ pullback c d₀ := sq'.lift l (t ≫ w) (by rw [hG.w, Category.assoc])
  let a' : pullback c y ⟶ pullback c d₀ := sq'.lift (pullback.fst c y)
    (pullback.snd c y ≫ y ≫ s) (by
      rw [hG'.w, Category.assoc, Category.assoc, hs', Category.comp_id])
  let φ : X₂ ⟶ pullback c d₀ := sq'.lift e₁ e₀ he
  let ψ' : pullback e₀ (y ≫ s) ⟶ pullback c y := hG'.lift (pullback.fst e₀ (y ≫ s) ≫ e₁)
    (pullback.snd e₀ (y ≫ s)) (by
      rw [Category.assoc, he, ← Category.assoc, hF'.w, Category.assoc, Category.assoc, hs',
        Category.comp_id])
  have ha₁ : a ≫ pullback.fst c d₀ = l := sq'.lift_fst _ _ _
  have ha₂ : a ≫ pullback.snd c d₀ = t ≫ w := sq'.lift_snd _ _ _
  have ha₁' : a' ≫ pullback.fst c d₀ = pullback.fst c y := sq'.lift_fst _ _ _
  have ha₂' : a' ≫ pullback.snd c d₀ = pullback.snd c y ≫ y ≫ s := sq'.lift_snd _ _ _
  have hφ₁ : φ ≫ pullback.fst c d₀ = e₁ := sq'.lift_fst _ _ _
  have hφ₂ : φ ≫ pullback.snd c d₀ = e₀ := sq'.lift_snd _ _ _
  have hψ₁ : ψ' ≫ pullback.fst c y = pullback.fst e₀ (y ≫ s) ≫ e₁ := hG'.lift_fst _ _ _
  have hψ₂ : ψ' ≫ pullback.snd c y = pullback.snd e₀ (y ≫ s) := hG'.lift_snd _ _ _
  refine (isWeakEquivalence_fibre_iff hφ₂ H hF hF' (l₀ := a) (s₀ := t) (l₁ := a')
    (s₁ := pullback.snd c y) ?_ ?_ ?_ h' ?_ hψ₂).2
    (isWeakEquivalence_outer_degenerate sq hp hq hθ hs₀ hs₁ hs₂ hs hF' hG' hψ₁ hψ₂)
  · exact IsPullback.of_right (by rwa [ha₁]) ha₂ sq'
  · refine IsPullback.of_right ?_ ha₂' sq'
    rwa [ha₁', Category.assoc, hs', Category.comp_id]
  · refine sq'.hom_ext ?_ ?_
    · rw [Category.assoc, ha₁, Category.assoc, hφ₁, h]
    · rw [Category.assoc, ha₂, Category.assoc, hφ₂, ← Category.assoc, h', hF.w]
  · refine sq'.hom_ext ?_ ?_
    · rw [Category.assoc, ha₁', Category.assoc, hφ₁, hψ₁]
    · rw [Category.assoc, ha₂', Category.assoc, hφ₂, ← Category.assoc, hψ₂, hF'.w]

end AdditionalLemmas.CircleCore
