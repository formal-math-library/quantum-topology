/-
Pictures into the point are framed tangles up to homotopy over the parameters.
-/
import Canon.HigherFusion.Ribbon.Proofs.CentreHomotopy
import Canon.HigherFusion.Ribbon.Proofs.FramedFibration
import Canon.HigherFusion.Ribbon.Proofs.PictureFamilies
import Canon.HigherFusion.Ribbon.Proofs.PictureSqueeze
import Canon.HigherFusion.Ribbon.Proofs.SpreadRescale

/-!
# Pictures into the point and framed tangles

The framed tangle of a picture into the cell of one point is found in three steps: the framed
spread tube of the picture, the tangle on its centre, and the framed tangle of the two.  The first
two are homotopy equivalences over the parameters and the last is a trivial fibration.

## Main results

* `HigherFusion.isFibreHomotopyEquivalence_pictureTangle`
-/

open CategoryTheory Simplicial Opposite HigherBord Set

noncomputable section

namespace HigherFusion

variable {J : Cell} {p : ℕ}

/-- The centre of the framed spread tube of a picture carries the framed tangle of the picture. -/
theorem PictureSimplex.centre_toFramedTangle (a : PictureSimplex J p) :
    a.toFramedSpread.centre.toFramedTangle = a.framedTangle := by
  have hmem : ∀ x : SpacePoint p, x ∈ a.toFramedSpread.centre.toTangle.points ↔
      x ∈ a.tangle.points := fun x =>
    (a.toFramedSpread.centre.mem_iff ((0 : Fin 0 → ℝ), x)).trans a.mem_tangle.symm
  have hn : ∀ x ∈ a.tangle.points, a.toFramedSpread.centre.tangle.normal (0, x) =
      planeRows (spaceJacobian a.picture.tube.ψ x) := fun x hx =>
    (SpreadSimplex.centre_normal _ ((hmem x).2 hx)).trans
      (planeRows_spaceJacobian _ (a.mem_tangle.1 hx).1).symm
  refine FramedTangleSimplex.ext' (TangleSimplex.ext' rfl (OrientedTangSimplex.ext_normal
    (PBordSimplex.ext (a.toFramedSpread.centre.tangle_I.trans a.tangle.tangle_I.symm) ?_) ?_)) rfl
      (funext fun x => ?_)
  · ext ⟨z, x⟩
    obtain rfl : z = 0 := Subsingleton.elim _ _
    exact hmem x
  · rintro ⟨z, x⟩ hx
    obtain rfl : z = 0 := Subsingleton.elim _ _
    exact (hn x ((hmem x).1 hx)).trans (a.tangle_normal ((hmem x).1 hx)).symm
  · change a.toFramedSpread.centre.tangleFrame x = a.tangle.points.indicator a.pushedFrame x
    by_cases hx : x ∈ a.tangle.points
    · have hU := (a.mem_tangle.1 hx).1
      refine (indicator_of_mem ((hmem x).2 hx) _).trans
        (Eq.trans ?_ (indicator_of_mem hx _).symm)
      have h0 : (a.pushedFrame x 0).det ≠ 0 :=
        (a.det_pushedFrame_pos hU (surjective_planeRows_tube _ hU) 0).ne'
      have hrows : planeRows (a.pushedFrame x 0) =
          planeRows (spaceJacobian a.picture.tube.ψ x) :=
        (planeRows_pushThird _ _).trans (congrArg planeRows (a.picture.frame_zero x hU))
      refine (congrArg₂ movedFrame ((hn x hx).trans hrows.symm)
        (indicator_of_mem hU a.pushedFrame)).trans (movedFrame_self h0)
    · exact (indicator_of_notMem (fun h => hx ((hmem x).1 h)) _).trans
        (indicator_of_notMem hx _).symm

variable (J)

/-- The framed tangles of pictures factor through framed spread tubes with tangles. -/
theorem pictureSpread_framedCentre_toTangle :
    pictureSpread J ≫ framedCentre J ≫ framedAlignedToTangle J = pictureTangle J := by
  ext L a : 4
  exact PictureSimplex.centre_toFramedTangle a

/-- **Pictures into the point are framed tangles up to homotopy over the parameters.** -/
theorem isFibreHomotopyEquivalence_pictureTangle :
    IsFibreHomotopyEquivalence (pictureProj J) (framedTangleProj J) (pictureTangle J) := by
  rw [← pictureSpread_framedCentre_toTangle]
  exact IsFibreHomotopyEquivalence.comp
    ⟨pictureSpread_proj J, spreadPicture J, spreadPicture_proj J,
      fibreHomotopic_pictureSpread_spreadPicture J, fibreHomotopic_spreadPicture_pictureSpread J⟩
    ((isFibreHomotopyEquivalence_framedCentre J).comp
      (.of_rlp (framedAlignedToSpread_proj J).symm (rlp_framedAlignedToTangle J)))

/-- **Natural families of pictures into the point are framed tangles up to weak equivalence.** -/
theorem isWeakEquivalence_singularToFramedTangles_app (J : BoxCellᵒᵖ) :
    HigherCat.IsWeakEquivalence (singularToFramedTangles.app J) :=
  isWeakEquivalence_singularToFramedTangles isFibreHomotopyEquivalence_pictureTangle J

end HigherFusion

end
