/-
Classes of closed oriented surfaces as composites over lists of genera.
-/
import Canon.Lemmas.Bordism.HandledCount
import Canon.Lemmas.Surface.BordismModel

/-!
# Classes of closed surfaces

Every endomorphism of the empty one-manifold in the category of classes of bordisms, that is,
every class of closed oriented surfaces, is the composite of the classes of connected surfaces
over a list of genera.

## Main definitions

* `BordismPresentation.Generation.closedClass`: the composite over a list of genera.

## Main results

* `BordismPresentation.Generation.exists_eq_closedClass`: every class of closed surfaces is
  such a composite.
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory BordismB BordismB.ClosedOrientedManifold

noncomputable section

namespace BordismPresentation.Generation

/-- The classes of closed surfaces: the endomorphisms of the empty one-manifold. -/
abbrev ClosedClass : Type _ :=
  𝟙_ (ClosedOrientedManifold 1) ⟶ 𝟙_ (ClosedOrientedManifold 1)

/-- The class of the closed surface whose components have the genera of the list. -/
def closedClass : List ℕ → ClosedClass
  | [] => 𝟙 _
  | h :: hs => closedSurface h ≫ closedClass hs

/-- A geometric automorphism of the empty one-manifold is the identity. -/
theorem eq_id_of_isGeometric
    {φ : 𝟙_ (ClosedOrientedManifold 1) ≅ 𝟙_ (ClosedOrientedManifold 1)} (hφ : IsGeometric φ) :
    φ.hom = 𝟙 _ := by
  obtain ⟨d, hd, rfl⟩ := hφ
  exact (Hom.ofDiffeo_congr hd (preserves_refl _)
    fun y => isEmptyElim (α := (ClosedOrientedManifold.empty 1).carrier) y).trans rfl

/-- A handled forest without outgoing circle is, read as a class of closed surfaces, the class
of a list of genera. -/
theorem IsHandledForest.exists_closedClass {X : ClosedOrientedManifold 1}
    {f : 𝟙_ (ClosedOrientedManifold 1) ⟶ X} (hf : IsHandledForest f) :
    ∀ ψ : X ≅ 𝟙_ (ClosedOrientedManifold 1), IsGeometric ψ →
      ∃ hs, f ≫ ψ.hom = closedClass hs := by
  induction hf with
  | unit => exact fun ψ hψ => ⟨[], by rw [eq_id_of_isGeometric hψ, Category.id_comp]; rfl⟩
  | @tree Y g h k _ _ =>
    intro ψ hψ
    have h1 := hψ.card_circles_eq
    rw [card_circles_tensorObj, card_circles_tensorPow_circle, card_circles_unit] at h1
    omega
  | @closed Y g h _ ih =>
    intro ψ hψ
    obtain ⟨hs, e⟩ := ih ψ hψ
    exact ⟨h :: hs, by rw [Category.assoc, e]; rfl⟩
  | @iso X X' f φ hφ _ ih =>
    intro ψ hψ
    obtain ⟨hs, e⟩ := ih (φ ≪≫ ψ) (hφ.trans hψ)
    exact ⟨hs, by rw [Category.assoc]; exact e⟩

/-- **Every class of closed surfaces is the class of a list of genera.** -/
theorem exists_eq_closedClass (z : ClosedClass) : ∃ hs, z = closedClass hs := by
  obtain ⟨W, rfl⟩ := Hom.exists_rep z
  obtain ⟨hs, e⟩ := IsHandledForest.exists_closedClass (isHandledForest_mk W) (Iso.refl _)
    (isGeometric_refl _)
  exact ⟨hs, (Category.comp_id _).symm.trans e⟩

end BordismPresentation.Generation
