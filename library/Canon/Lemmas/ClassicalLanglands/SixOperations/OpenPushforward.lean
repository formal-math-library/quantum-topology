/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Algebra.Homology.DerivedCategory.RightDerivedKInjective
import Canon.Lemmas.ClassicalLanglands.SixOperations.DegreeZeroImage
import Canon.Lemmas.ClassicalLanglands.SixOperations.DirectImageRestrictionKInjective
import Canon.Lemmas.ClassicalLanglands.SixOperations.FlasqueDirectImage
import Canon.Lemmas.ClassicalLanglands.SixOperations.OpenDirectImage
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives

/-!
# Derived direct image of an extension from an open

Let `h : X ⟶ Y` be a map of spaces with sheaves of rings and `D` an open of `X`. The derived
direct image of the extension from `D` of a K-injective complex `I` is computed by a bounded below
complex that is isomorphic to `I` over `D` and whose terms there are adapted to direct image from
`D` to `Y`.

## Main definitions

* `ClassicalLanglands.openRingMap`: the structure map of the direct image from `D` to `Y`.

## Main results

* `ClassicalLanglands.nonempty_iso_derived_pushforward_extendComplex`
-/

noncomputable section

universe w₁ w₂ w₃ u

open CategoryTheory TopologicalSpace Opposite Limits

namespace ClassicalLanglands

variable {X Y : TopCat.{u}} {h : X ⟶ Y} (D : Opens X)
  {S : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  (φ : R ⟶ ((Opens.map h).sheafPushforwardContinuous RingCat.{u}
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj S)

instance : (Opens.map h ⋙ Opens.map D.inclusion').IsContinuous (Opens.grothendieckTopology Y)
    (Opens.grothendieckTopology ((Opens.toTopCat X).obj D)) :=
  Functor.isContinuous_comp (Opens.map h) (Opens.map D.inclusion')
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X) _

/-- The structure map of the direct image from the open `D` along `h`. -/
def openRingMap : R ⟶
    ((Opens.map h ⋙ Opens.map D.inclusion').sheafPushforwardContinuous RingCat.{u}
      (Opens.grothendieckTopology Y)
      (Opens.grothendieckTopology ((Opens.toTopCat X).obj D))).obj (restrictSheafRing D S) :=
  φ ≫ ((Opens.map h).sheafPushforwardContinuous RingCat.{u}
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).map (directImageRingMap D S)

/-- Direct image from `D` along `h` is the composite of the two direct images. -/
def directImageCompIso :
    directImageModules D S ⋙ SheafOfModules.pushforward.{u} φ ≅
      SheafOfModules.pushforward.{u} (openRingMap D φ) :=
  Iso.refl _

/-- Direct image from `D` along `h` after restriction is direct image of the extension from
`D`. -/
def openPushforwardIso :
    restrictModules D S ⋙ SheafOfModules.pushforward.{u} (openRingMap D φ) ≅
      extendFromOpen D S ⋙ SheafOfModules.pushforward.{u} φ :=
  Functor.isoWhiskerLeft (restrictModules D S) (directImageCompIso D φ).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (restrictDirectImageIso D S) (SheafOfModules.pushforward.{u} φ)

variable [(SheafOfModules.pushforward.{u} φ).Additive]
  [(SheafOfModules.pushforward.{u} (openRingMap D φ)).Additive]
  [PreservesFiniteLimits (SheafOfModules.pushforward.{u} (openRingMap D φ))]
  [HasDerivedCategory.{w₁} (SheafOfModules.{u} S)] [HasDerivedCategory.{w₂} (SheafOfModules.{u} R)]
  [HasDerivedCategory.{w₃} (SheafOfModules.{u} (restrictSheafRing D S))]
  [(DerivedCategory.Qh (C := SheafOfModules.{u} S)).IsLeftAdjoint]

/-- **The derived direct image of an extension from an open.** If the K-injective complex `I` is
isomorphic over `D` to a bounded below complex whose terms are adapted to direct image from `D`,
the derived direct image of its extension is the direct image of the extension of that complex. -/
theorem nonempty_iso_derived_pushforward_extendComplex
    {P : ObjectProperty (SheafOfModules.{u} (restrictSheafRing D S))}
    (hP : (SheafOfModules.pushforward.{u} (openRingMap D φ)).IsAcyclicClass P)
    {I : CochainComplex (SheafOfModules.{u} S) ℤ} [I.IsKInjective]
    (L : CochainComplex (SheafOfModules.{u} S) ℤ) (a : ℤ) [L.IsStrictlyGE a]
    (hL : ∀ n, P ((restrictModules D S).obj (L.X n)))
    (e : DerivedCategory.Q.obj (((restrictModules D S).mapHomologicalComplex _).obj L) ≅
      DerivedCategory.Q.obj (((restrictModules D S).mapHomologicalComplex _).obj I)) :
    Nonempty ((DerivedCategory.Qh.rightAdjoint ⋙
        (SheafOfModules.pushforward.{u} φ).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
          DerivedCategory.Qh).obj (DerivedCategory.Q.obj (extendComplex D I)) ≅
      DerivedCategory.Q.obj (((extendFromOpen D S ⋙
        SheafOfModules.pushforward.{u} φ).mapHomologicalComplex _).obj L)) := by
  let r := (restrictModules D S).mapHomologicalComplex (ComplexShape.up ℤ)
  let G := SheafOfModules.pushforward.{u} (openRingMap D φ)
  have := SheafOfModules.isGrothendieckAbelian (restrictSheafRing D S)
  let J := ((directImageModules D S).mapHomologicalComplex (ComplexShape.up ℤ)).obj (r.obj I)
  have : CochainComplex.IsKInjective (r.obj I) := isKInjective_restrictModules D S I
  have : CochainComplex.IsKInjective J :=
    (restrictModulesAdjunction D S).isKInjective_mapHomologicalComplex_obj (r.obj I)
  let eJ : extendComplex D I ≅ J :=
    (NatIso.mapHomologicalComplex (restrictDirectImageIso D S).symm (ComplexShape.up ℤ)).app I
  obtain ⟨e₁⟩ := DerivedCategory.nonempty_iso_rightAdjointComp_obj
    (SheafOfModules.pushforward.{u} φ) (DerivedCategory.Q.mapIso eJ)
  have : CochainComplex.IsStrictlyGE (r.obj L) a := inferInstance
  obtain ⟨g, hg⟩ := DerivedCategory.Q_map_surjective_of_isKInjective (r.obj L) (r.obj I) e.hom
  have : QuasiIso g :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ g).1 (by rw [show DerivedCategory.Q.map g = e.hom from hg]; infer_instance)
  have := hP.quasiIso_map_of_isKInjective a hL g
  let e₂ : DerivedCategory.Q.obj ((G.mapHomologicalComplex _).obj (r.obj L)) ≅
      DerivedCategory.Q.obj ((G.mapHomologicalComplex _).obj (r.obj I)) :=
    asIso (DerivedCategory.Q.map ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map g))
  let c : ((SheafOfModules.pushforward.{u} φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj J ≅
      (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj (r.obj I) :=
    (NatIso.mapHomologicalComplex (directImageCompIso D φ) (ComplexShape.up ℤ)).app (r.obj I)
  exact ⟨e₁ ≪≫ DerivedCategory.Q.mapIso c ≪≫ e₂.symm ≪≫ DerivedCategory.Q.mapIso
    ((NatIso.mapHomologicalComplex (openPushforwardIso D φ) (ComplexShape.up ℤ)).app L)⟩

end ClassicalLanglands
