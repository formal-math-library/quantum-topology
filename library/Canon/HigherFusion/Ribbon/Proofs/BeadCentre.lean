import Canon.HigherFusion.Ribbon.Proofs.BeadSpace
import Canon.HigherFusion.Ribbon.Proofs.CentreHomotopy

/-!
# Spread tubes with beads with and without tangles

The straight paths of aligned trivialisations keep the tube, its normal coordinates and its
frames, hence also a colour, a height and zones with beads.  So forgetting the tangle of a spread
tube with beads is a homotopy equivalence over the parameters, with inverse the centre.

## Main definitions

* `HigherFusion.beadCentre`: spread tubes with beads with the tangles on their centres.

## Main results

* `HigherFusion.isFibreHomotopyEquivalence_beadCentre`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace HigherFusion

variable {S : Type} {c : ℕ} {J : Cell} {p : ℕ}

/-- A spread tube with beads with the tangle on its centre. -/
def BeadSpreadSimplex.centre (a : BeadSpreadSimplex S c J p) : BeadAlignedSimplex S c J p :=
  ⟨a.toFramedSpreadSimplex.centre, a.rot_eq, a.colour, a.height, a.zoneRate, a.isBeadTube⟩

/-- A spread tube with beads with the tangle trivialised on the way to the centre. -/
def BeadAlignedSimplex.path (a : BeadAlignedSimplex S c J p) (β : (Δ[1] : SSet.{0}) _⦋p⦌) :
    BeadAlignedSimplex S c J p :=
  ⟨a.toFramedAlignedSimplex.path β, a.rot_eq, a.colour, a.height, a.zoneRate, a.isBeadTube⟩

variable (S c J)

/-- Spread tubes with beads with the tangles on their centres, as a map. -/
def beadCentre : beadSpreadSSet S c J ⟶ beadAlignedSSet S c J where
  app _ := TypeCat.ofHom BeadSpreadSimplex.centre
  naturality _ _ f := by
    ext a : 3
    exact BeadAlignedSimplex.ext' (ConcreteCategory.congr_hom
      ((framedCentre J).naturality f) a.toFramedSpreadSimplex :) rfl rfl rfl

/-- The homotopy to the centre, with beads. -/
def beadCentreHomotopy : beadAlignedSSet S c J ⊗ Δ[1] ⟶ beadAlignedSSet S c J where
  app _ := TypeCat.ofHom fun z => BeadAlignedSimplex.path z.1 z.2
  naturality _ _ f := by
    ext z : 3
    exact BeadAlignedSimplex.ext'
      (FramedAlignedSimplex.path_restrict f.unop.toOrderHom z.1.toFramedAlignedSimplex z.2)
      rfl rfl rfl

/-- **Spread tubes with beads are homotopy equivalent over the parameters to those with
tangles.** -/
theorem isFibreHomotopyEquivalence_beadCentre :
    IsFibreHomotopyEquivalence (beadSpreadProj S c J)
      (beadAlignedToSpread S c J ≫ beadSpreadProj S c J) (beadCentre S c J) := by
  refine ⟨rfl, beadAlignedToSpread S c J, rfl, .refl _, .symm _ _ (.rel _ _
    ⟨beadCentreHomotopy S c J, rfl, ?_, ?_⟩)⟩
  · ext L a : 4
    exact BeadAlignedSimplex.ext'
      (FramedAlignedSimplex.path_const_zero a.toFramedAlignedSimplex) rfl rfl rfl
  · ext L a : 4
    exact BeadAlignedSimplex.ext'
      (FramedAlignedSimplex.path_const_one a.toFramedAlignedSimplex) rfl rfl rfl

end HigherFusion

end
