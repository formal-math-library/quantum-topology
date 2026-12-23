/-
Cobordisms of linked balls carried to each other along with the inner ball.
-/
import Canon.Lemmas.FoamCategories.Ball.Unframed

/-!
# Cobordisms carried along with the inner ball

An isotopy of the outer ball that is fixed near its sphere may carry the inner ball and the surface
of a cobordism of linked balls, with its framing if there is one, to those of another one.  Such
cobordisms are equivalent.

## Main definitions and results

* `AdditionalLemmas.LinkedBalls.IsCarriedTo f g`: such an isotopy carries `f` to `g`.
* `AdditionalLemmas.LinkedBalls.IsCarriedTo.equivalent`: then they are equivalent.
-/

open scoped Manifold ContDiff
open Set FoamCat

noncomputable section

namespace AdditionalLemmas.LinkedBalls

variable {X Y : BallLink} {framed : Bool}

/-- An isotopy that fixes a set fixes every smaller one. -/
theorem isIsotopyFixing_mono {S T : Set Y.space} {ψ : ℝ → Y.space ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Y.space}
    (h : IsIsotopyFixing T ψ) (hST : S ⊆ T) : IsIsotopyFixing S ψ :=
  ⟨h.1, h.2.1, fun t x hx => h.2.2 t x (hST hx)⟩

/-- An isotopy of the outer ball that is fixed near its sphere carries the inner ball, the oriented
surface and the framing of `f` to those of `g`. -/
def IsCarriedTo (f g : BallCobordism X Y framed) : Prop :=
  ∃ (U : Set Y.space) (ψ : ℝ → Y.space ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Y.space),
    IsOpen U ∧ (𝓡∂ 4).boundary Y.space ⊆ U ∧ IsIsotopyFixing U ψ ∧
    (∀ x, ψ 1 (f.embedding x) = g.embedding x) ∧
    ψ 1 '' f.surface.carrier = g.surface.carrier ∧
    Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ 1)) (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ 1)) ''
      f.surface.frames = g.surface.frames ∧
    tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ 1) '' f.framing = g.framing

/-- Without framings the last clause says nothing. -/
theorem isCarriedTo_iff {f g : BallCobordism X Y} : IsCarriedTo f g ↔
    ∃ (U : Set Y.space) (ψ : ℝ → Y.space ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Y.space),
      IsOpen U ∧ (𝓡∂ 4).boundary Y.space ⊆ U ∧ IsIsotopyFixing U ψ ∧
      (∀ x, ψ 1 (f.embedding x) = g.embedding x) ∧
      ψ 1 '' f.surface.carrier = g.surface.carrier ∧
      Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ 1)) (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ 1)) ''
        f.surface.frames = g.surface.frames := by
  simp [IsCarriedTo]

/-- The isotopy at rest carries a cobordism to any other one with its inner ball, its oriented
surface and its framing. -/
theorem IsCarriedTo.of_eq {f g : BallCobordism X Y framed} (he : g.embedding = f.embedding)
    (hc : f.surface.carrier = g.surface.carrier) (hf : f.surface.frames = g.surface.frames)
    (hn : f.framing = g.framing) : IsCarriedTo f g :=
  ⟨univ, fun _ => Diffeomorph.refl _ _ _, isOpen_univ, subset_univ _,
    ⟨contMDiff_snd, fun _ => rfl, fun _ _ _ => rfl⟩, fun x => (congrFun he x).symm,
    by simpa using hc, by simpa using hf, by simpa using hn⟩

/-- The isotopy at rest carries a cobordism to itself. -/
theorem IsCarriedTo.refl (f : BallCobordism X Y framed) : IsCarriedTo f f := .of_eq rfl rfl rfl rfl

/-- Cobordisms that are carried to each other are equivalent. -/
theorem IsCarriedTo.equivalent {f g : BallCobordism X Y framed} (h : IsCarriedTo f g) :
    f.Equivalent g :=
  let ⟨_, ψ, _, hb, hψ, he, hc, hf, hn⟩ := h
  ⟨ψ, isIsotopyFixing_mono hψ hb, fun e => absurd e Bool.false_ne_true, fun x _ => he x, hc, hf, hn⟩

end AdditionalLemmas.LinkedBalls

end
