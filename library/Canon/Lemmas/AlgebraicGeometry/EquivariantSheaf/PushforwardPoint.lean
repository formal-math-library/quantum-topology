/-
Pushforward along a projection from a factor with one chart.
-/
import Canon.AlgebraicGeometry.EquivariantSheaf.Pushforward
import Canon.Lemmas.Algebra.Homology.AlternatingCech.Unique
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

/-!
# Pushforward along a projection from a factor with one chart

If the first factor is covered by a single chart, the derived pushforward along the second
projection is the restriction of modules to the opens over that chart, applied termwise.  For a
point this is the identification of sheaves on the product with sheaves on the second factor.

## Main results

* `GradedRingDiagram.derivedPushforwardSndUniqueIso`
-/

open CategoryTheory CategoryTheory.Linear

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

variable {P Q : Type} [Preorder P] [Preorder Q] (X : GradedRingDiagram P) (Y : GradedRingDiagram Q)

instance sndSite_additive (U : P) : (sndSite X Y U).Additive where
  map_add {A B f g} := by
    show siteHom (X := X) (le_refl U) (f + g) = siteHom le_rfl f + siteHom le_rfl g
    have h := siteHom_linear (X := X) (le_refl U) (1 : ℂ) f g
    rwa [one_smul, one_smul] at h

instance sndSite_linear (U : P) : (sndSite X Y U).Linear ℂ where
  map_smul {A B} f r := by
    show siteHom (X := X) (le_refl U) (r • f) = r • siteHom le_rfl f
    have h := siteHom_linear (X := X) (le_refl U) r f 0
    have h0 : siteHom (X := X) (le_refl U) (0 : A ⟶ B) = 0 := (sndSite X Y U).map_zero A B
    rwa [h0, add_zero, add_zero] at h

variable {ι : Type} (pos : Finset ι → P)
  (hpos : ∀ {S T : Finset ι}, S.Nonempty → S ⊆ T → pos S ≤ pos T)

/-- At a non-empty set the system is the restriction to the opens over it. -/
def sndSystemEvalIso {S : Finset ι} (hS : S.Nonempty) :
    sndSystem (X := X) (Y := Y) pos hpos ⋙ (evaluation _ _).obj S ≅
      RightModule.restrict (k := ℂ) (sndSite X Y (pos S)) :=
  NatIso.ofComponents (fun M => ObjectProperty.isoMk _ (NatIso.ofComponents (fun A =>
    LinearEquiv.toModuleIso
      { toFun := fun x => sndAt x hS
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun y _ => y
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }) fun _ => rfl)) fun _ => rfl

end AlgebraicGeometry.GradedRingDiagram

namespace CochainComplex

variable {C : Type*} [Category C] [Abelian C] {D : Type*} [Category D] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] (H : C ⥤ D) [H.Additive]
  [Limits.PreservesFiniteLimits H] [Limits.PreservesFiniteColimits H]

/-- An exact functor applied termwise descends to its derived functor. -/
def descendMapIso :
    descend (H.mapHomologicalComplex (ComplexShape.up ℤ)) ≅ H.mapDerivedCategory :=
  have : Localization.Lifting DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
      (H.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q) H.mapDerivedCategory :=
    ⟨H.mapDerivedCategoryFactors⟩
  Localization.liftNatIso DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
    (H.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    (H.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q) _ _ (Iso.refl _)

end CochainComplex

namespace AlgebraicGeometry.GradedRingDiagram

variable {ι : Type} [LinearOrder ι] [Fintype ι] [Unique ι] {Q : Type} [Preorder Q]
  (X : GradedRingDiagram {s : Finset ι // s.Nonempty}) (Y : GradedRingDiagram Q)

/-- **Pushforward from a single chart is restriction to the opens over it.** -/
def derivedPushforwardSndUniqueIso :
    derivedPushforwardSnd X Y ≅
      (RightModule.restrict (k := ℂ) (sndSite X Y (chartPos {default}))).mapDerivedCategory :=
  CochainComplex.descendNatIso
      (AlternatingCech.totalOnUniqueIso (sndSystem chartPos fun hS h => chartPos_mono hS h) ≪≫
        NatIso.mapHomologicalComplex
          (sndSystemEvalIso X Y chartPos (fun hS h => chartPos_mono hS h)
            (Finset.singleton_nonempty default)) (ComplexShape.up ℤ)) ≪≫
    CochainComplex.descendMapIso _

end AlgebraicGeometry.GradedRingDiagram

end
