import Canon.DerivedGeometry.SmoothDescent.Proofs.Clauses
import Canon.Lemmas.DerivedGeometry.ArtinStack.AffineDiagonal
import Canon.Lemmas.DerivedGeometry.SmoothPointsInitial
import Canon.Lemmas.DerivedGeometry.SupportConditions.QuasiSmoothSections

/-!
# Coherent sheaves with prescribed support as a limit

On a quasi-smooth Artin stack with affine diagonal the coherent sheaves with singular support in a
closed conical subset of the singularities are the limit of those on the affines smooth over the
stack, along the smooth maps between these affines.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Section 8.2.

## Main results

* `DerivedGeometry.Prestack.IsArtinStack.mem_smoothPoints_iff`: the affines smooth over the stack.
* `DerivedGeometry.Prestack.IsArtinStack.exists_isEquivalence_supportedCoherent`: the limit.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat

noncomputable section

namespace DerivedGeometry.Prestack

/-- **The affines of the limit are all affines smooth over the stack**, if this is an Artin stack
with affine diagonal. -/
theorem IsArtinStack.mem_smoothPoints_iff {k : Type u} [CommRing k] {Y : Prestack k}
    (hY : IsArtinStack Y) (y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    y ∈ (smoothPoints Y).obj (op ⦋0⦌) ↔ IsSmoothOver Y ((dgPoints.point Y).app _ y) :=
  ⟨fun h => hY.isSmoothOver_iff.2 (isSmoothPoint_of_mem_smoothPoints ⟨y, h⟩),
    fun h => mem_smoothPoints_of_isSmoothPoint (hY.isSmoothOver_iff.1 h)⟩

/-- **Coherent sheaves with singular support in `N` are the limit of those on the affines smooth
over the stack**, along the smooth maps between these affines, on every quasi-smooth Artin stack
with affine diagonal. -/
theorem IsArtinStack.exists_isEquivalence_supportedCoherent {k : Type u} [Field k] [CharZero k]
    {Y : Prestack k} (hY : IsArtinStack Y) (hq : IsQuasiSmoothStack Y) {N : SupportCondition Y}
    (hN : IsConicalSupportCondition Y N) :
    ∃ E : (supportedCoherent Y N : SSet.{u + 1}) ⟶
        (coCartesianSections (supportedModulesProj Y N)
          (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) : SSet.{u + 1}),
      InfinityCat.IsEquivalence E ∧ E ≫ (coCartesianSections _ _).ι ≫ fst _ _ =
        MonoidalClosed.curry (supportedRestriction Y N) :=
  hq.exists_isEquivalence_supportedCoherent_sections hN
    (isEquivalence_diagramRestriction_smoothAffinesSmoothMaps_of_isArtinStack Y hY)

end DerivedGeometry.Prestack
