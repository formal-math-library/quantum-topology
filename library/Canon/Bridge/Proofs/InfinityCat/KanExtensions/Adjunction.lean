import Canon.Bridge.Proofs.InfinityCat.KanExtensions.Counit

/-!
# Left Kan extension as a left adjoint of restriction

For a map `f : C ⟶ D` of quasicategories and a quasicategory `E` in which the diagrams on the
slices `C ×_D D_{/d}` have colimits, restriction `Fun(D, E) ⟶ Fun(C, E)` along `f` has a left
adjoint.  It sends a diagram to the restriction to `D` of its pointwise left Kan extension to the
collage of `f`, and the unit is the transformation of this extension to its restriction to `D`.

See more: Lurie, *Higher topos theory*, Proposition 4.3.3.7.

## Main results

* `InfinityCat.KanExtensions.exists_leftAdjoint`
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite
open CartesianMonoidalCategory (fst snd lift)
open SSet (mapCollage)
open SSet.mapCollage (inclSource inclBase proj toBase)

universe u

noncomputable section

namespace InfinityCat.KanExtensions

variable {C D E : SSet.{u}} (f : C ⟶ D)

theorem ι₀_precompTransformation {X Y : SSet.{u}} (h : X ⊗ Δ[1] ⟶ Y) :
    SSet.ι₀ ≫ precompTransformation E h = (MonoidalClosed.pre (SSet.ι₀ ≫ h)).app E :=
  lift_const_precompTransformation _ h

theorem ι₁_precompTransformation {X Y : SSet.{u}} (h : X ⊗ Δ[1] ⟶ Y) :
    SSet.ι₁ ≫ precompTransformation E h = (MonoidalClosed.pre (SSet.ι₁ ≫ h)).app E :=
  lift_const_precompTransformation _ h

variable [SSet.Quasicategory E]

/-- The restriction along `f` between the quasicategories of functors. -/
abbrev restriction : (⟨(ihom D).obj E, inferInstance⟩ : SSet.QCat.{u}) ⟶
    ⟨(ihom C).obj E, inferInstance⟩ :=
  ObjectProperty.homMk ((MonoidalClosed.pre f).app E)

variable [SSet.Quasicategory C] [SSet.Quasicategory D]

/-- Restriction along `f` has a left adjoint, given by pointwise left Kan extensions. -/
theorem exists_leftAdjoint (hE : ∀ F : C ⟶ E, HasColimitsAlong f F) :
    ∃ L : (ihom C).obj E ⟶ (ihom (mapCollage f)).obj E,
      L ≫ sourceRestriction f E = 𝟙 _ ∧ IsLeftExtended f (MonoidalClosed.uncurry L) ∧
      ∃ (F : (⟨(ihom C).obj E, inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨(ihom D).obj E, inferInstance⟩)
        (adj : InfinityCat.Adjunction F (restriction f)),
        F.hom = L ≫ (MonoidalClosed.pre (inclBase f)).app E ∧
          adj.unit =
            L ▷ Δ[1] ≫ precompTransformation E (toBase f) ≫ sourceRestriction f E := by
  have := SSet.mapCollage.quasicategory f
  obtain ⟨L, hL, hext⟩ := exists_section f hE
  obtain ⟨ε, ε₀, ε₁, hερ, hLε⟩ := exists_counit f hE hL hext
  have hr : (MonoidalClosed.pre (proj f)).app E ≫ (MonoidalClosed.pre (inclBase f)).app E =
      𝟙 _ := by
    rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, SSet.mapCollage.inclBase_proj,
      MonoidalClosed.pre_id]
    rfl
  obtain ⟨adj, hadj⟩ := exists_adjunction_of_section
    (A := ⟨(ihom C).obj E, inferInstance⟩) (B := ⟨(ihom D).obj E, inferInstance⟩)
    (sourceRestriction f E) L ((MonoidalClosed.pre (inclBase f)).app E)
    ((MonoidalClosed.pre (proj f)).app E) ε (precompTransformation E (toBase f)) hL hr ε₀ ε₁
    (by rw [ι₀_precompTransformation, SSet.mapCollage.ι₀_toBase, MonoidalClosed.pre_id]; rfl)
    (by rw [ι₁_precompTransformation, SSet.mapCollage.ι₁_toBase, MonoidalClosed.pre_map]; rfl)
    _ _ _ _ hερ hLε
    (by rw [precompTransformation_comp, SSet.mapCollage.inclBase_toBase,
      precompTransformation_fst_comp])
    (by rw [whiskerRight_precompTransformation, SSet.mapCollage.toBase_proj,
      precompTransformation_fst_comp])
    (ObjectProperty.homMk (L ≫ (MonoidalClosed.pre (inclBase f)).app E)) (restriction f) rfl
    (by
      show (MonoidalClosed.pre f).app E = _
      rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, SSet.mapCollage.inclSource_proj])
  exact ⟨L, hL, hext, _, adj, rfl, hadj⟩

end InfinityCat.KanExtensions
