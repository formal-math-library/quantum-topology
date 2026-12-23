import Canon.DerivedGeometry.QuasiCoherentComplexes
import Canon.Lemmas.Algebra.Homology.KFlatQuasiIso
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.QuasiCoherent.OpenPart
import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-!
# Parts of K-flat complexes of quasi-coherent sheaves

On a separated scheme, the part over an affine open of a K-flat complex of quasi-coherent sheaves
is K-flat: its sections over an affine open `V` are those of the complex over an affine open of
`V`, and restriction of scalars along a flat map preserves K-flatness.

## Main results

* `AlgebraicGeometry.Scheme.flat_presheaf_map`: restriction between affine opens is flat;
* `AlgebraicGeometry.Scheme.isKFlatQuasicoherent_openPart`.
-/

universe u

open CategoryTheory Opposite

noncomputable section

namespace AlgebraicGeometry.Scheme

open Modules

variable {X : Scheme.{u}}

/-- Restriction of functions between affine opens is flat. -/
lemma flat_presheaf_map {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : V ≤ U) :
    (X.presheaf.map (homOfLE h).op).hom.Flat := by
  have := (𝟙 X : X ⟶ X).flat_appLE hU hV h
  have e : (𝟙 X : X ⟶ X).appLE U V h = X.presheaf.map (homOfLE h).op := Category.id_comp _
  rwa [e] at this

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Sections of the part of a module over `W` on `V`, as restricted sections of the module. -/
def openPartSectionsEquiv (W V : X.Opens) (M : X.Modules) :
    Γ((openPart W).obj M, V) ≃ₗ[Γ(X, V)]
      (ModuleCat.restrictScalars (X.presheaf.map (homOfLE (partOpen_le W V)).op).hom).obj
        (((toPresheafOfModules X).obj M).obj (op (partOpen W V))) where
  toFun x := partSection x
  invFun x := x
  map_add' _ _ := rfl
  map_smul' r x := smul_openPart r x
  left_inv _ := rfl
  right_inv _ := rfl

/-- The complex of sections on `V` of the part over `W` of a complex. -/
def sectionsComplexOpenPartIso (W V : X.Opens) (K : CochainComplex X.Modules ℤ) :
    sectionsComplex (((openPart W).mapHomologicalComplex _).obj K) V ≅
      CochainComplex.restrict (X.presheaf.map (homOfLE (partOpen_le W V)).op).hom
        (sectionsComplex K (partOpen W V)) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ (openPartSectionsEquiv W V (K.X n)).toModuleIso) fun _ _ _ ↦ rfl

/-- On a separated scheme, the part over an affine open of a K-flat complex of quasi-coherent
sheaves is one. -/
theorem isKFlatQuasicoherent_openPart [X.IsSeparated] {W : X.Opens} (hW : IsAffineOpen W)
    {K : CochainComplex X.Modules ℤ} (hK : isKFlatQuasicoherent X K) :
    isKFlatQuasicoherent X (((openPart W).mapHomologicalComplex _).obj K) := by
  refine ⟨fun n ↦ ?_, fun V hV ↦ ?_⟩
  · have : SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf) (K.X n) := hK.1 n
    exact isQuasicoherent_openPart hW (K.X n)
  · have hWV : IsAffineOpen (partOpen W V) := partOpen_eq W V ▸ hW.inf hV
    exact ((hK.2 _ hWV).restrictScalars (flat_presheaf_map hV hWV _)).of_iso
      (sectionsComplexOpenPartIso W V K).symm

end AlgebraicGeometry.Scheme
