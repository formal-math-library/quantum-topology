/-
Dotted cobordisms and surfaces with handles in the place of the dots.
-/
import Canon.Lemmas.BarNatan.DottedComp
import Canon.Lemmas.Checks.AbstractCobordism.Composition
import Canon.Lemmas.Checks.AbstractCobordism.Realisation

/-!
# Dots as handles

A dot on a surface can be made visible by a number `N` of handles attached there.  A dotted
cobordism is known by the surfaces that arise in this way for all `N`, and the composition of
dotted cobordisms is the gluing of these surfaces.

## Main definition

* `Checks.AbstractCobordism.Shows`: a surface with `N` handles in the place of every dot.

## Main results

* `Checks.AbstractCobordism.eq_iff_shows`: the surfaces determine the dotted cobordism.
* `Checks.AbstractCobordism.Shows.comp`: the composite is shown by the glued surfaces.
-/

noncomputable section

namespace Checks.AbstractCobordism

open BarNatan OpenClosedTFT

variable {k : ℕ} {O O' O'' : Smoothing k} {X Y Z : CompactOrientedCurve} {N : ℕ}

/-- The surface `W` is that of the dotted cobordism `C`, with `N` handles in the place of every
dot. -/
def Shows (N : ℕ) (W : OpenClosedBordism X Y) (P : Drawing O X) (Q : Drawing O' Y)
    (C : DottedCobordism O O') : Prop :=
  HasSides W P Q ∧ IsRecord W P Q (C.weigh N)

/-- Every dotted cobordism is shown by surfaces. -/
theorem exists_shows (N : ℕ) (P : Drawing O X) (Q : Drawing O' Y) (C : DottedCobordism O O') :
    ∃ W, Shows N W P Q C :=
  exists_isRecord P Q (C.weigh N)

/-- **Dotted cobordisms are told apart by surfaces**: two of them are equal exactly when the same
surfaces show them, for every number of handles. -/
theorem eq_iff_shows (P : Drawing O X) (Q : Drawing O' Y) (C D : DottedCobordism O O') :
    C = D ↔ ∀ N W, Shows N W P Q C ↔ Shows N W P Q D := by
  refine ⟨fun h _ _ => h ▸ Iff.rfl, fun h => DottedCobordism.eq_of_weigh_eq fun N => ?_⟩
  obtain ⟨W, hW⟩ := exists_shows N P Q C
  exact hW.2.unique ((h N W).1 hW).2

/-- **The composition of dotted cobordisms** is the gluing of surfaces, and the glued surface keeps
the dots. -/
theorem Shows.comp {W₁ : OpenClosedBordism X Y} {W₂ : OpenClosedBordism Y Z}
    {V : OpenClosedBordism X Z} {j₁ : W₁.carrier → V.carrier} {j₂ : W₂.carrier → V.carrier}
    (h : OpenClosedBordism.IsGluing W₁ W₂ V j₁ j₂) {P : Drawing O X} {Q : Drawing O' Y}
    {R : Drawing O'' Z} {C₁ : DottedCobordism O O'} {C₂ : DottedCobordism O' O''}
    (h₁ : Shows N W₁ P Q C₁) (h₂ : Shows N W₂ Q R C₂) : Shows N V P R (C₁.comp C₂) := by
  unfold Shows
  rw [DottedCobordism.weigh_comp]
  exact isRecord_comp h h₁.1 h₁.2 h₂.1 h₂.2

end Checks.AbstractCobordism
