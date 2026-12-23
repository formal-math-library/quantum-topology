/-
Formal complexes of embedded cobordisms up to planar isotopy.
-/
import Canon.BarNatan.Bracket.EmbeddedCob3Local
import Canon.Lemmas.BarNatan.EmbeddedLocal.PlanarIsotopy
import Canon.Lemmas.BarNatan.PlanarAlgebra.Relabelling

/-!
# Formal complexes up to planar isotopy

The smoothings in the category `Cob³/l` are curves in the disc, which count as equal in a planar
algebra if a planar isotopy carries one to the other. Accordingly formal complexes count as equal if
they have the same summands, up to planar isotopy and up to their order, and the same matrices.

## Main definitions

* `RefinedNotions.planarIsotopies`: planar isotopies as morphisms of `Cob³/l`.
* `RefinedNotions.equalComplexes`: equality of formal complexes.
-/

open CategoryTheory Set BarNatan BarNatan.EmbeddedCob3

namespace RefinedNotions

open EmbeddedLocal

/-- The morphisms of `Cob³/l(B)` that are swept out by planar isotopies. The isotopy `Θ` keeps the
points of the unit circle, and it moves the curve on the way from the top of the cylinder to the
bottom. -/
def planarIsotopies (B : Set ℂ) : MorphismProperty (EmbeddedCob3l B) := fun S _ f =>
  ∃ Θ, IsDiscIsotopy Θ ∧ ∃ hC hv,
    f = EmbeddedCob3l.homMk (homMk (track Θ (fun t => ramp (1 - t)) (curve S.as)) hC hv)

/-- They are the isomorphisms that planar isotopies give. -/
theorem planarIsotopies_iff_trackIso {B : Set ℂ} {S S' : EmbeddedCob3l B} {f : S ⟶ S'} :
    planarIsotopies B f ↔ ∃ (Θ : ℝ → ℂ → ℂ) (h : IsDiscIsotopy Θ)
      (hS : Θ 1 '' curve S.as = curve S'.as), f = EmbeddedCob3l.homMk (trackIso h hS).hom := by
  constructor
  · rintro ⟨Θ, h, hC, hv, rfl⟩
    refine ⟨Θ, h, ext fun z => Iff.trans ?_ (hC.2.2.2.2.2.1 z), rfl⟩
    simp [track, ramp_of_ge (show (2 / 3 : ℝ) ≤ 1 by norm_num)]
  · rintro ⟨Θ, h, hS, rfl⟩
    exact ⟨Θ, h, isCobordism_track_ramp h hS, isVertical_track_ramp _, rfl⟩

/-- Formal complexes of embedded cobordisms are **equal up to planar isotopy** if they have the same
smoothings as summands, up to planar isotopies and the order of the summands, and the same matrices
with respect to these isotopies. This is finer than isomorphism
(`RefinedNotions.exists_iso_not_isRelabelled`). -/
instance equalComplexes (B : Set ℂ) : Setoid (Kom (Mat_ (EmbeddedCob3l B))) :=
  Relation.EqvGen.setoid (IsRelabelled (planarIsotopies B))

end RefinedNotions
