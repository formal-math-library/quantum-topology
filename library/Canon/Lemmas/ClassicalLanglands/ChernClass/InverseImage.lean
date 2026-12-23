import Canon.Lemmas.ClassicalLanglands.Connection.GeneratorPullback
import Canon.Lemmas.LanglandsSatake.Pinning.ChernNaturality

/-!
# The first Chern class of an inverse image

The inverse image of a line bundle is a line bundle: frames pull back to frames. Along a map of
smooth schemes its first Chern class is the inverse image of the class of the bundle, through
`Lf^* O_Y ≅ O_X`.

## Main results

* `ClassicalLanglands.HasFrames.pullback`: the inverse image of a line bundle.
* `ClassicalLanglands.map_chernClass_pullback`: its first Chern class.
-/

universe w w' u

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace DerivedGeometry DerivedCategory
  LanglandsSatake

namespace ClassicalLanglands

section Frames

variable {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))} {L : Y.left.Modules}

/-- A line bundle is quasi-coherent. -/
theorem HasFrames.isQuasicoherent (hL : HasFrames L) : L.IsQuasicoherent :=
  (Scheme.Modules.isInvertible_of_isGenerator hL).isQuasicoherent

/-- The unit of the adjunction takes frames of a line bundle to frames of its inverse image. -/
theorem IsFrame.unit_app (f : X ⟶ Y) (hL : HasFrames L) {U : Y.left.Opens} {e : Γ(L, U)}
    (he : IsFrame L e) :
    IsFrame ((Scheme.Modules.pullback f.left).obj L) (V := f.left ⁻¹ᵁ U)
      (((Scheme.Modules.pullbackPushforwardAdjunction f.left).unit.app L).app U e) := by
  have h := Scheme.Modules.IsGenerator.pullbackSection f.left hL.isQuasicoherent he
  rwa [show Scheme.Modules.pullbackSectionHom f.left L (le_refl (f.left ⁻¹ᵁ U)) e = _ from
    Scheme.Modules.res_self _] at h

/-- The inverse image of a line bundle is a line bundle. -/
theorem HasFrames.pullback (f : X ⟶ Y) (hL : HasFrames L) :
    HasFrames ((Scheme.Modules.pullback f.left).obj L) := fun x => by
  obtain ⟨U, hx, e, he⟩ := hL (f.left x)
  exact ⟨f.left ⁻¹ᵁ U, hx, _, he.unit_app f hL⟩

end Frames

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] {L : Y.left.Modules}
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf X))]

attribute [local instance] SheafOfModules.hasExt

/-- The first Chern class of the inverse image of a line bundle is the inverse image of its first
Chern class. -/
theorem map_chernClass_pullback (f : X ⟶ Y) (hL : HasFrames L) :
    ShiftedHom.map (chernClass Y L hL).hom (derivedInverseImage f) ≫
        (derivedInverseImageStructureModuleIso f).hom⟦((2 : ℕ) : ℤ)⟧' =
      (derivedInverseImageStructureModuleIso f).hom ≫
        (chernClass X ((Scheme.Modules.pullback f.left).obj L) (hL.pullback f)).hom :=
  map_chernClass_comp f hL (hL.pullback f)
    ((Scheme.Modules.pullbackPushforwardAdjunction f.left).unit.app L)
    fun _ _ he => he.unit_app f hL

end ClassicalLanglands
