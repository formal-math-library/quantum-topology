import Canon.Bridge.Proofs.DerivedGeometry.SupportConditions.ZeroSectionSheaves
import Canon.Lemmas.DerivedGeometry.ArtinStack.QuasiSmooth
import Canon.Lemmas.DerivedGeometry.SupportConditions.QuasiSmoothPoints
import Canon.DerivedGeometry.QuasiSmoothStack
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.FiniteHomology.Bounded
import Canon.Lemmas.DerivedGeometry.SmoothPoints.FiniteType
import Canon.Lemmas.DerivedGeometry.SupportConditions.SmoothPointsQuasicategory

/-!
# Algebras of the affines smooth over a quasi-smooth stack

The affines smooth over a quasi-smooth stack have algebras with Noetherian `H₀` that are coherent
over themselves.

See more: Arinkin–Gaitsgory, singular support paper, Section 4.4.

## Main results

* `DerivedGeometry.Prestack.noetherian_isCoherent_smoothPoints`
-/

universe u

open CategoryTheory CategoryTheory.Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory
  Opposite InfinityCat

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k}

/-- The algebras of the affines smooth over a quasi-smooth stack have Noetherian `H₀` and are
coherent over themselves. -/
theorem noetherian_isCoherent_smoothPoints (hY : IsQuasiSmoothStack Y)
    (y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) :
    IsNoetherianRing
        (CommDGAlgCat.zeroHomology (algebraOf ((smoothPoints.algebra Y).app _ y)).1) ∧
      (DGModule.self (algebraOf ((smoothPoints.algebra Y).app _ y)).1.obj).IsCoherent := by
  have := finiteType_zeroHomology_smoothPoints hY.2.1 y
  obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree (algebraOf ((smoothPoints.algebra Y).app _ y)).2
  exact ⟨Algebra.FiniteType.isNoetherianRing k _,
    isCoherent_self_of_isPerfectOfTorAmplitude G (hY.isQuasiSmoothAlgebra y)⟩

end DerivedGeometry.Prestack

end
