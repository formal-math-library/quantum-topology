import Canon.Lemmas.ComplementaryLemmas.LinearSmash.TestedFree
import Mathlib.CategoryTheory.Monad.Algebra

/-!
# The linear isometries monad on tested spectra

The algebras over the restriction of the linear isometries monad to the spectra that are tested by
compact Hausdorff spaces are the tested `𝕃`-spectra.

## Main definitions

* `ComplementaryLemmas.LinearSmash.testedMonad`: the monad on tested spectra.
* `ComplementaryLemmas.LinearSmash.toLSpectrum`: the full inclusion of its algebras into the `𝕃`-spectra.
-/

universe u

open CategoryTheory CoordinateFree

noncomputable section

namespace ComplementaryLemmas.LinearSmash

variable (U : Type u) [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- The spectra that are tested by compact Hausdorff spaces. -/
def testedSpectra : ObjectProperty (Prespectrum.{u, u} (IndexingSet.univ : IndexingSet U)) :=
  fun X => X.IsSpectrum ∧ IsTested X

/-- The inclusion of the tested spectra into the spectra. -/
abbrev toSpectrum :
    (testedSpectra U).FullSubcategory ⥤ Spectrum.{u, u} (IndexingSet.univ : IndexingSet U) :=
  ObjectProperty.ιOfLE fun _ h => h.1

variable {U} (𝕃 : LinearIsometriesMonad.{u, u} U)

/-- The linear isometries monad on tested spectra. -/
def testedMonad : Monad (testedSpectra U).FullSubcategory where
  obj X := ⟨(𝕃.toMonad.obj ((toSpectrum U).obj X)).obj, (𝕃.toMonad.obj _).property,
    isTested_free 𝕃 X.property.2⟩
  map f := ObjectProperty.homMk (𝕃.toMonad.map ((toSpectrum U).map f)).hom
  map_id X := (toSpectrum U).map_injective (𝕃.toMonad.map_id ((toSpectrum U).obj X))
  map_comp f g := (toSpectrum U).map_injective
    (𝕃.toMonad.map_comp ((toSpectrum U).map f) ((toSpectrum U).map g))
  η :=
    { app := fun X => ObjectProperty.homMk (𝕃.toMonad.η.app ((toSpectrum U).obj X)).hom
      naturality := fun _ _ f => (toSpectrum U).map_injective
        (𝕃.toMonad.η.naturality ((toSpectrum U).map f)) }
  μ :=
    { app := fun X => ObjectProperty.homMk (𝕃.toMonad.μ.app ((toSpectrum U).obj X)).hom
      naturality := fun _ _ f => (toSpectrum U).map_injective
        (𝕃.toMonad.μ.naturality ((toSpectrum U).map f)) }
  assoc X := (toSpectrum U).map_injective (𝕃.toMonad.assoc ((toSpectrum U).obj X))
  left_unit X := (toSpectrum U).map_injective (𝕃.toMonad.left_unit ((toSpectrum U).obj X))
  right_unit X := (toSpectrum U).map_injective (𝕃.toMonad.right_unit ((toSpectrum U).obj X))

/-- The inclusion of the tested `𝕃`-spectra into the `𝕃`-spectra. -/
def toLSpectrum : (testedMonad 𝕃).Algebra ⥤ LSpectrum 𝕃 where
  obj M :=
    { A := (toSpectrum U).obj M.A
      a := ObjectProperty.homMk M.a.hom
      unit := congrArg (toSpectrum U).map M.unit
      assoc := congrArg (toSpectrum U).map M.assoc }
  map f := ⟨(toSpectrum U).map f.f, congrArg (toSpectrum U).map f.h⟩

instance : (toLSpectrum 𝕃).Faithful where
  map_injective h :=
    Monad.Algebra.Hom.ext ((toSpectrum U).map_injective (congrArg (fun f => f.f) h))

instance : (toLSpectrum 𝕃).Full where
  map_surjective f := ⟨⟨ObjectProperty.homMk f.f.hom, (toSpectrum U).map_injective f.h⟩, rfl⟩

variable {𝕃}

/-- An `𝕃`-spectrum whose spectrum is tested, as an algebra over the monad on tested spectra. -/
def ofLSpectrum (M : LSpectrum 𝕃) (h : IsTested M.A.obj) : (testedMonad 𝕃).Algebra where
  A := ⟨M.A.obj, M.A.property, h⟩
  a := ObjectProperty.homMk M.a.hom
  unit := (toSpectrum U).map_injective M.unit
  assoc := (toSpectrum U).map_injective M.assoc

/-- Maps of tested `𝕃`-spectra that are unique among the maps of `𝕃`-spectra. -/
theorem existsUnique_ofLSpectrum {M : LSpectrum 𝕃} (h : IsTested M.A.obj)
    {P : (testedMonad 𝕃).Algebra} {p : (M ⟶ (toLSpectrum 𝕃).obj P) → Prop} (hp : ∃! φ, p φ) :
    ∃! ψ : ofLSpectrum M h ⟶ P, p ((toLSpectrum 𝕃).map ψ) := by
  obtain ⟨φ, hφ, hu⟩ := hp
  obtain ⟨ψ, rfl⟩ := (toLSpectrum 𝕃).map_surjective (X := ofLSpectrum M h) φ
  exact ⟨ψ, hφ, fun ψ' hψ' => (toLSpectrum 𝕃).map_injective (hu _ hψ')⟩

end ComplementaryLemmas.LinearSmash
