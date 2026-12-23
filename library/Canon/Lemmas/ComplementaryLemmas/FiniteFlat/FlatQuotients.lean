import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.EffectiveEpi.Comp

/-!
# Flat surjective morphisms of schemes over a base

Flat surjective quasi-compact morphisms of schemes over `S` are effective epimorphisms among the
schemes over `S`, and points of the target of a flat surjective morphism lift after an epimorphism.

## Main results

* `ComplementaryLemmas.FiniteFlat.effectiveEpi_of_left`
* `ComplementaryLemmas.FiniteFlat.exists_epi_comp_eq`
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

noncomputable section

namespace ComplementaryLemmas.FiniteFlat

section General

variable {C : Type*} [Category* C]

/-- A morphism of objects over `B` is an effective epimorphism if it is one without its base. -/
theorem effectiveEpi_of_left {B : C} {X Y : Over B} (f : X ⟶ Y) [EffectiveEpi f.left] :
    EffectiveEpi f := by
  have key {W : Over B} (e : X ⟶ W)
      (h : ∀ {Z : Over B} (g₁ g₂ : Z ⟶ X), g₁ ≫ f = g₂ ≫ f → g₁ ≫ e = g₂ ≫ e) {Z : C}
      (g₁ g₂ : Z ⟶ X.left) (hg : g₁ ≫ f.left = g₂ ≫ f.left) : g₁ ≫ e.left = g₂ ≫ e.left := by
    have w : g₂ ≫ X.hom = g₁ ≫ X.hom := by rw [← Over.w f, ← Category.assoc, ← hg, Category.assoc]
    exact congrArg (·.left) (h (Z := Over.mk (g₁ ≫ X.hom)) (Over.homMk g₁) (Over.homMk g₂ w)
      (Over.OverMorphism.ext hg))
  refine ⟨⟨fun e h ↦ Over.homMk (EffectiveEpi.desc f.left e.left (key e h)) ?_, fun e h ↦ ?_,
    fun e h m hm ↦ ?_⟩⟩
  · rw [← cancel_epi f.left, EffectiveEpi.fac_assoc, Over.w, Over.w]
  · exact Over.OverMorphism.ext (EffectiveEpi.fac f.left e.left (key e h))
  · exact Over.OverMorphism.ext (EffectiveEpi.uniq f.left e.left (key e h) _ (congrArg (·.left) hm))

/-- A morphism isomorphic to an effective epimorphism is one. -/
theorem effectiveEpi_of_comp_eq {X Y X' Y' : C} (p : X ⟶ Y) [EffectiveEpi p] {m : X' ⟶ Y'}
    (e : X' ≅ X) (i : Y' ≅ Y) (h : m ≫ i.hom = e.hom ≫ p) : EffectiveEpi m := by
  rw [(Iso.eq_comp_inv i).2 h]
  infer_instance

end General

/-- Points of the target of a flat surjective morphism lift after an epimorphism. -/
theorem exists_epi_comp_eq {S : Scheme.{u}} {G H T : Over S} (p : G ⟶ H) [Flat p.left]
    [Surjective p.left] (y : T ⟶ H) :
    ∃ (T' : Over S) (c : T' ⟶ T) (x : T' ⟶ G), Epi c ∧ x ≫ p = c ≫ y := by
  let c : Over.mk (pullback.snd p.left y.left ≫ T.hom) ⟶ T := Over.homMk (pullback.snd _ _)
  have : Epi c.left := Flat.epi_of_flat_of_surjective (pullback.snd p.left y.left)
  refine ⟨_, c, Over.homMk (pullback.fst _ _) ?_, Over.epi_of_epi_left c,
    Over.OverMorphism.ext pullback.condition⟩
  rw [← Over.w p, pullback.condition_assoc, Over.w]
  rfl

end ComplementaryLemmas.FiniteFlat
