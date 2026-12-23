import Canon.Lemmas.ComplementaryLemmas.SymmetricSmash.Curry
import Canon.Lemmas.ComplementaryLemmas.SymmetricSmash.Exchange
import Canon.Lemmas.ComplementaryLemmas.SymmetricSmash.Path

/-!
# Homotopies and the spectrum of maps

The adjunction between the smash product and the spectrum of maps respects homotopies, and so does
composition in the spectrum of maps.

## Main statements

* `ComplementaryLemmas.SymmetricSmash.nonempty_homotopy_curry_iff`
* `ComplementaryLemmas.SymmetricSmash.nonempty_homotopy_homCompose`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial
open SSet.SymmetricSpectrum

noncomputable section

namespace ComplementaryLemmas.SymmetricSmash

variable {A X Y E E' E'' : SSet.SymmetricSpectrum.{u}}

/-- The exchange takes the ends of paths to the ends of paths. -/
theorem exchange_pathEnd (A E : SSet.SymmetricSpectrum.{u}) (i : Fin 2) :
    exchange A E ⊥ 0 ≫ pathEnd (homSpectrum A E) i = homCompose A (pathEnd E i) :=
  hom_ext_app fun n k φ => val_ext fun m k' η a => by
    refine (mv_refl (coval (val φ (𝟙 k ≫ η) a) (𝟙 k')
      ((Δ[1] : SSet.{u}).map η (vertex i k)))).trans ?_
    rw [map_vertex, Category.id_comp]
    rfl

/-- Composition in the spectrum of maps is functorial. -/
theorem homCompose_comp (A : SSet.SymmetricSpectrum.{u}) (f : E ⟶ E') (g : E' ⟶ E'') :
    homCompose A (f ≫ g) = homCompose A f ≫ homCompose A g :=
  rfl

/-- Composition with homotopic morphisms is homotopic. -/
theorem nonempty_homotopy_homCompose (A : SSet.SymmetricSpectrum.{u}) {f g : E ⟶ E'}
    (H : Nonempty (Homotopy f g)) : Nonempty (Homotopy (homCompose A f) (homCompose A g)) := by
  obtain ⟨h, rfl, rfl⟩ := nonempty_homotopy_iff.1 H
  refine nonempty_homotopy_iff.2 ⟨homCompose A h ≫ exchange A E' ⊥ 0, ?_, ?_⟩
  · rw [Category.assoc, exchange_pathEnd, homCompose_comp]
  · rw [Category.assoc, exchange_pathEnd, homCompose_comp]

/-- Maps out of a smash product are homotopic if and only if the adjoint maps are. -/
theorem nonempty_homotopy_curry_iff {f g : smash A X ⟶ E} :
    Nonempty (Homotopy (curry f) (curry g)) ↔ Nonempty (Homotopy f g) := by
  rw [nonempty_homotopy_iff, nonempty_homotopy_iff]
  constructor
  · rintro ⟨h, h₀, h₁⟩
    have e (i : Fin 2) : curry (uncurry (h ≫ (exchangeIso A E ⊥ 0).inv) ≫ pathEnd E i) =
        h ≫ pathEnd (homSpectrum A E) i := by
      rw [curry_comp, ← exchange_pathEnd]
      refine (congrArg (· ≫ _) ((curryEquiv A X (pathSpectrum E)).apply_symm_apply _)).trans ?_
      rw [Category.assoc]
      exact congrArg (h ≫ ·) ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (exchangeIso A E ⊥ 0).inv_hom_id).trans (Category.id_comp _)))
    exact ⟨uncurry (h ≫ (exchangeIso A E ⊥ 0).inv),
      (curryEquiv A X E).injective ((e 0).trans h₀), (curryEquiv A X E).injective ((e 1).trans h₁)⟩
  · rintro ⟨h, rfl, rfl⟩
    refine ⟨curry h ≫ exchange A E ⊥ 0, ?_, ?_⟩
    · rw [Category.assoc, exchange_pathEnd, curry_comp]
    · rw [Category.assoc, exchange_pathEnd, curry_comp]

end ComplementaryLemmas.SymmetricSmash
