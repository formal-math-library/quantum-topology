import Canon.AlgebraicTopology.StableHomotopy.Equivariant
import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms

/-!
# Zero maps of spectra

The zero map `X → Y` of spectra, and of naive `G`-spectra, is the map that is constant at the
base point on every space. With these maps the categories of spectra and of naive `G`-spectra have
zero morphisms.
-/

universe u

open CategoryTheory

namespace SequentialSpectrum

instance : Limits.HasZeroMorphisms SequentialSpectrum.{u} where
  zero _ Y := ⟨⟨fun n => ContinuousMap.const _ (Y.base n), fun _ => rfl,
    fun n t _ => (Y.structMap_base n t).symm⟩⟩
  comp_zero _ _ := hom_ext fun _ _ => rfl
  zero_comp _ {_ _} f := hom_ext fun n _ => f.app_base n

/-- The zero map of spectra is constant at the base point on every space. -/
@[simp]
theorem zero_app_apply {X Y : SequentialSpectrum.{u}} (n : ℕ) (x : X.space n) :
    Hom.app (0 : X ⟶ Y) n x = Y.base n :=
  rfl

end SequentialSpectrum

namespace GSpectrum

variable {G : Type u} [Group G] [TopologicalSpace G]

instance : Limits.HasZeroMorphisms (GSpectrum.{u} G) where
  zero _ Y := ⟨⟨0, fun n g _ => (Y.act_base n g).symm⟩⟩
  comp_zero _ _ := hom_ext (Limits.comp_zero)
  zero_comp _ {_ _} _ := hom_ext (Limits.zero_comp)

/-- The zero map of naive `G`-spectra is the zero map of the underlying spectra. -/
@[simp]
theorem zero_hom {X Y : GSpectrum.{u} G} :
    Hom.hom (0 : X ⟶ Y) = (0 : X.toSequentialSpectrum ⟶ Y.toSequentialSpectrum) :=
  rfl

end GSpectrum
