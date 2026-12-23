import Canon.Lemmas.ClassicalLanglands.Mukai.DerivedAdjunctionModel
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.QuasiCoherent.KFlat
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.QuasiCoherent.OpenPartSections

/-!
# The part of a K-flat complex over an affine open

On a separated scheme the part over an affine open of a K-flat complex of quasi-coherent sheaves is
another one.  The two have the same inverse image along a morphism that lands in the open.

## Main definitions and results

* `AlgebraicGeometry.Scheme.kFlatPart`: the part over an affine open;
* `AlgebraicGeometry.Scheme.toKFlatPart`, `kFlatPartRes`: the map to it, and that to a smaller part;
* `AlgebraicGeometry.Scheme.isIso_kFlatPullback_map_toKFlatPart`.
-/

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AlgebraicGeometry.Scheme

open Modules

variable {X : Scheme.{u}} [X.IsSeparated] {U U' : X.Opens} (hU : IsAffineOpen U)
  (hU' : IsAffineOpen U') (K : (isKFlatQuasicoherent X).FullSubcategory)

/-- The part of a complex over an affine open. -/
def kFlatPart : (isKFlatQuasicoherent X).FullSubcategory :=
  ⟨((openPart U).mapHomologicalComplex _).obj K.obj, isKFlatQuasicoherent_openPart hU K.property⟩

/-- A complex maps to its part over an affine open. -/
def toKFlatPart : K ⟶ kFlatPart hU K :=
  ObjectProperty.homMk ((NatTrans.mapHomologicalComplex (toOpenPart U) _).app K.obj)

/-- The part of a complex over an affine open maps to that over a smaller one. -/
def kFlatPartRes (h : U' ≤ U) : kFlatPart hU K ⟶ kFlatPart hU' K :=
  ObjectProperty.homMk ((NatTrans.mapHomologicalComplex (openPartRes h) _).app K.obj)

theorem toKFlatPart_comp_kFlatPartRes (h : U' ≤ U) :
    toKFlatPart hU K ≫ kFlatPartRes hU hU' K h = toKFlatPart hU' K := by
  refine ObjectProperty.hom_ext _ (HomologicalComplex.hom_ext _ _ fun n => ?_)
  exact congrArg (fun t => t.app (K.obj.X n)) (toOpenPart_comp_openPartRes h)

/-- Over an affine open a complex is its part over it. -/
theorem isIso_kFlatPullback_map_toKFlatPart {Y : Scheme.{u}} (f : Y ⟶ X) (h : f ⁻¹ᵁ U = ⊤) :
    IsIso ((kFlatPullback f).map (toKFlatPart hU K)) := by
  rw [← isIso_iff_of_reflects_iso _ (isKFlatQuasicoherent Y).ι]
  have : ∀ n, IsIso (((isKFlatQuasicoherent Y).ι.map
      ((kFlatPullback f).map (toKFlatPart hU K))).f n) := fun n =>
    isIso_pullback_map_toOpenPart f h (K.obj.X n)
  exact HomologicalComplex.Hom.isIso_of_components _

end AlgebraicGeometry.Scheme
