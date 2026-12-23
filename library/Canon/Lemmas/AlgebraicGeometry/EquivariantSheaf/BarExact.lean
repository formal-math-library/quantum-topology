/-
When the bar complex of a pullback is exact away from degree zero.
-/
import Canon.Lemmas.Algebra.Homology.ResolutionTensor.SectionBaseChange
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.BarOpen
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.Resolution

/-!
# Exactness of the bar complex of a pullback

The bar complex of a module and an equivariant morphism `φ` is exact away from degree zero if over
each open `U` the sum of the weights at `φ.base U` is flat, or is extended along a flat section of
the pullback of functions.

## Main results

* `AlgebraicGeometry.GradedRingDiagram.exactAt_bar_of_flat`
* `AlgebraicGeometry.GradedRingDiagram.exactAt_bar_of_section`
-/

open CategoryTheory Limits CategoryTheory.Linear.RightModule ComplexShape

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

variable {P Q : Type} [Preorder P] [Preorder Q] {X : GradedRingDiagram P}
  {Y : GradedRingDiagram Q}

/-- A module whose sums of weights vanish on every open is zero. -/
theorem isZero_of_totFunctor {M : X.Modules} (h : ∀ U, IsZero ((totFunctor U).obj M)) :
    IsZero M := by
  classical
  refine isZero_of_valueAt fun A => ?_
  have : Subsingleton (Tot M A.pos) := ModuleCat.subsingleton_of_isZero (h A.pos)
  exact ModuleCat.isZero_iff_subsingleton.2
    ((DirectSum.of_injective (β := fun d : ℤ => M.obj.obj (⟨A.pos, d⟩ : X.Site))
      A.wt).subsingleton)

/-- Exactness is tested on the sums of weights. -/
theorem exactAt_of_totFunctor {K : CochainComplex X.Modules ℤ} {n : ℤ}
    (h : ∀ U, (((totFunctor U).mapHomologicalComplex _).obj K).ExactAt n) : K.ExactAt n := by
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  exact isZero_of_totFunctor fun U =>
    ((HomologicalComplex.exactAt_iff_isZero_homology _ _).1 (h U)).of_iso
      ((K.sc n).mapHomologyIso (totFunctor U)).symm

variable {M : Y.Modules}

variable (φ : Map X Y)

/-- Exactness of the bar complex, from exactness open by open of the extended resolution. -/
theorem exactAt_bar_of_extendScalars {n : ℤ}
    (h : ∀ U, (((ModuleCat.extendScalars.{0, 0, 0} (φ.app U).toRingHom).mapHomologicalComplex _).obj
      (totResolution M (φ.base U))).ExactAt n) : ((bar φ.bimodule).obj M).ExactAt n :=
  exactAt_of_totFunctor fun U => (h U).of_iso (BarOpen.barIso φ U M)

/-- **The bar complex of a module flat on every open is exact away from degree zero.** -/
theorem exactAt_bar_of_flat
    (hM : ∀ U, Module.Flat (Y.ring (φ.base U)) ((totFunctor (φ.base U)).obj M)) {n : ℤ}
    (hn : n ≠ 0) : ((bar φ.bimodule).obj M).ExactAt n :=
  exactAt_bar_of_extendScalars φ fun U =>
    have := hM U
    CochainComplex.exactAt_map_extendScalars_of_flat (fun _ => Module.Flat.of_free)
      (totResolutionAug M _) (φ.app U).toRingHom hn

/-- **So is that of a module extended along flat sections of the pullback of functions.** -/
theorem exactAt_bar_of_section (g : ∀ U, X.ring U →+* Y.ring (φ.base U))
    (hg : ∀ U, (φ.app U).toRingHom.comp (g U) = RingHom.id _) (hflat : ∀ U, (g U).Flat)
    (M₀ : ∀ U, ModuleCat.{0} (X.ring U))
    (e : ∀ U, (totFunctor (φ.base U)).obj M ≅ (ModuleCat.extendScalars (g U)).obj (M₀ U)) {n : ℤ}
    (hn : n ≠ 0) : ((bar φ.bimodule).obj M).ExactAt n :=
  exactAt_bar_of_extendScalars φ fun U =>
    CochainComplex.exactAt_map_extendScalars_of_section (fun _ => Module.Flat.of_free)
      (totResolutionAug M _) (φ.app U).toRingHom (g U) (hg U) (hflat U) (e U) hn

end AlgebraicGeometry.GradedRingDiagram
