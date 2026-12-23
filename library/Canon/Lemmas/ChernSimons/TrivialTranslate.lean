/-
Translations of the torus as isomorphisms of fields of the trivial group, and their maps of lines.
-/
import Canon.ChernSimons.Classical.Operations
import Canon.Lemmas.ChernSimons.LinePushforward
import Canon.Lemmas.ChernSimons.TrivialFields
import Canon.Lemmas.Manifold.FlatTorusDiffeo

/-!
# Translations as isomorphisms of fields

A translation of the torus is an isomorphism of its field of the trivial group, other than the
identity unless it is by zero, and has a map of lines.

## Main results

* `ChernSimons.TrivialGroup.translateIso`
* `ChernSimons.TrivialGroup.translateIso_ne_id`
* `ChernSimons.TrivialGroup.exists_isPushforwardOf_translateIso`
-/

open Bundle MulOpposite Set
open Manifold (FlatTorus)
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons.TrivialGroup

attribute [local instance] charts lieGroup

/-- The torus with its standard orientation. -/
abbrev torusSurface : BordismB.ClosedOrientedManifold 2 := ⟨FlatTorus 2, FlatTorus.orientation 2⟩

/-- The translation by `a` as an isomorphism of fields. -/
@[reducible] def translateIso (a : FlatTorus 2) :
    SurfaceField.Iso (surfaceField torusSurface) (surfaceField torusSurface) where
  base := FlatTorus.addDiffeo a
  preserves := FlatTorus.preserves_addDiffeo a
  map := FlatTorus.addDiffeo a
  mem_connectionMaps := mem_connectionMaps (FlatTorus.addDiffeo a).contMDiff
  proj_map _ := rfl

/-- A translation by a non-zero element is not the identity. -/
theorem translateIso_ne_id {a : FlatTorus 2} (ha : a ≠ 0) : ⇑(translateIso a).base ≠ id :=
  fun h => ha ((add_zero a).symm.trans (congrFun h 0))

/-- A translation has a map of lines. -/
theorem exists_isPushforwardOf_translateIso [MulAction Unit Unit] (c : ℝ) (a : FlatTorus 2) :
    ∃ Ψ, IsPushforwardOf (data c) (translateIso a) Ψ :=
  UniversalData.exists_isPushforward (translateIso a).mem_connectionMaps
    (translateIso a).preserves (translateIso a).proj_map

end ChernSimons.TrivialGroup
