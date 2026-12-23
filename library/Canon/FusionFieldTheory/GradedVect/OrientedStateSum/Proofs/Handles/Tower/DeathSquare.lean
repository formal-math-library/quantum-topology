/-
The half disc before the middle of a cut bridge as an oriented square with one maximum.
-/
import Canon.CobordismGeneral.Values.Proofs.Reverse.Bordisms
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.HalfDiscSquare
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SideMembers

/-!
# The square of a death half disc

Reflecting the last time sends an oriented square with one maximum to one with one minimum, and
commutes with orienting frames.  So the reflected standard disc lies in the component of the
maximum of the second births, and every oriented square whose member is the half disc of a cut
bridge before the middle does, as its reflection is joined to the standard disc.

## Main definitions

* `FusionFieldTheory.reversedDisc`: the standard disc with the last time reflected.

## Main results

* `FusionFieldTheory.π₀_mk_maximumMember`: **it is in the component of the maximum.**
* `FusionFieldTheory.Handles.Tower.π₀_mk_eq_reversedDisc_of_halfDisc`: **so is the death half
  disc.**
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismGeneral.Values
open CobordismLow.Opens (fieldBord)
open FusionFieldTheory.Extension (Signs frameAt)
open FusionFieldTheory.RotationSphere (discIndex)

noncomputable section

namespace FusionFieldTheory

/-- Reflecting twice gives back a sign of frames. -/
theorem map_reflectTimes_reflectTimes (x : (structureClassType 2 (Signs 2)).Value) :
    (structureClassType 2 (Signs 2)).map (reflectTimes (1 : Fin 2) : Ambient 2 →ₗ[ℝ] Ambient 2)
      ((structureClassType 2 (Signs 2)).map
        (reflectTimes (1 : Fin 2) : Ambient 2 →ₗ[ℝ] Ambient 2) x) = x := by
  obtain ⟨⟨s, w⟩, rfl⟩ := Quotient.exists_rep x
  change mapClass _ (mapClass _ (Quotient.mk _ (s, w))) = _
  rw [mapClass_mk, mapClass_mk]
  simp

/-- Reflecting a time commutes with orienting frames. -/
theorem timeReversal_frameAt (s : Signs 2) {d : CobordismLow.Local.Index 2} {L : SimplexCategoryᵒᵖ}
    (σ : ((fieldBord (frameType 2 2)).obj d).obj L) :
    ((timeReversal (1 : Fin 2)).app d).app L (((frameAt s).app d).app L σ) =
      ((frameAt s).app d).app L (((timeReversal (1 : Fin 2)).app d).app L σ) := by
  obtain ⟨h₁, h₂⟩ := Extension.value_frameAt s σ
  obtain ⟨k₁, k₂⟩ := Extension.value_frameAt s (d := d) (L := L)
    (reverseStructured (1 : Fin 2) (σ : StructuredFamily (fieldStructure (frameType 2 2)) _ _ _))
  refine StructuredFamily.eq_of_value_eq
    ((congrArg (reverseFamily (1 : Fin 2)) h₁).trans k₁.symm) fun p hp hp' ↦ ?_
  refine Eq.trans ?_ (k₂ p hp' (k₁ ▸ hp')).symm
  exact congrArg ((structureClassType 2 (Signs 2)).map
    (reflectTimes (1 : Fin 2) : Ambient 2 →ₗ[ℝ] Ambient 2))
      (h₂ _ ((mem_total_reverseFamily (1 : Fin 2)).1 hp) _)

/-- **The standard disc with the last time reflected**, oriented. -/
def reversedDisc : ((fieldBord (structureClassType 2 (Signs 2))).obj discIndex) _⦋0⦌ :=
  ((timeReversal (1 : Fin 2)).app discIndex).app (op ⦋0⦌) orientedDisc

/-- **The reflected disc is in the component of the maximum of the second births.** -/
theorem π₀_mk_maximumMember :
    SSet.π₀.mk (Extension.squareMember.app (op ⦋0⦌) reversedDisc) =
      SSet.π₀.mk Extension.maximumMember := by
  let z : ((fieldBord (structureClassType 2 (Signs 2))).obj discIndex) _⦋0⦌ :=
    ((frameAt (QuotientGroup.mk 1 : Signs 2)).app discIndex).app (op ⦋0⦌) Extension.lowerStage
  have hz : SSet.π₀.mk z = SSet.π₀.mk orientedDisc := by
    have hv : Extension.lowerExtremum.1.1.total = z.1.total :=
      congrArg BordismFamily.total (Extension.value_frameAt (QuotientGroup.mk 1 : Signs 2)
        (d := discIndex) (L := op ⦋0⦌) Extension.lowerStage).1.symm
    have hx := Extension.lowerExtremum.2.isExtremum
    obtain ⟨e, he⟩ := hx.exists_centre (stdSimplex.vertex 0)
    refine π₀_mk_eq_orientedDisc z (e := e) (s := stdSimplex.vertex 0) ?_ ?_ ?_ <;> rw [← hv]
    exacts [hx.form, he.1, he.2]
  have h₁ := congrArg (SSet.mapπ₀ (((timeReversal (1 : Fin 2)).app discIndex) ≫
    Extension.squareMember)) hz
  replace h₁ := (SSet.mapπ₀_mk _ _).symm.trans (h₁.trans (SSet.mapπ₀_mk _ _))
  refine Eq.trans h₁.symm (Eq.trans ?_ Extension.π₀_mk_upperMember)
  refine ((SSet.mapπ₀_mk Extension.squareMember _).symm.trans ((congrArg
    (SSet.mapπ₀ Extension.squareMember) ?_).trans (SSet.mapπ₀_mk Extension.squareMember _)))
  refine Eq.trans ?_ Extension.π₀_mk_signMap_shearedUpper_extremum.symm
  exact congrArg SSet.π₀.mk (timeReversal_frameAt (d := discIndex) _ Extension.lowerStage)

namespace Handles.Tower

variable {g : ℕ} {lam : Fin g → ℝ} {i : Fin g} {t x₀ y₀ η : ℝ}

/-- Reflecting the last time changes the direction of a square of space. -/
theorem reflectTimes_squarePoint (q : EuclideanSpace ℝ (Fin 3)) :
    reflectTimes (1 : Fin 2) (inclLinear 2 1 (squarePoint 0 1 q)) =
      inclLinear 2 1 (squarePoint 0 (-1) q) :=
  Prod.ext (funext fun j ↦ by rcases j with _ | j <;> simp [inclLinear, squarePoint])
    (funext fun j ↦ by fin_cases j <;> simp [inclLinear, squarePoint, timeSign])

/-- **The death half disc is in the component of the reflected disc**: every oriented square whose
member is the part of the level over `y > 0` in intervals that suit the half before the middle
once the last time is reflected. -/
theorem π₀_mk_eq_reversedDisc_of_halfDisc (h : IsHalfDisc g lam i t (-1) x₀ y₀ η)
    (z : ((fieldBord (structureClassType 2 (Signs 2))).obj discIndex) _⦋0⦌)
    (hI : IsHalfDiscGrid g lam i t 0 (-1) (-x₀) η (reverseGrid (1 : Fin 2) z.1.intervals))
    (htotal : z.1.total = halfDiscSet g lam t 0 1 z.1.intervals) :
    SSet.π₀.mk z = SSet.π₀.mk reversedDisc := by
  have htot : (reverseFamily (1 : Fin 2) z.1).total =
      halfDiscSet g lam t 0 (-1) (reverseGrid (1 : Fin 2) z.1.intervals) := by
    rw [total_reverseFamily, htotal]
    ext p
    refine and_congr (timeParam_mem_box_reverseGrid (1 : Fin 2) z.1.intervals p).symm
      (exists_congr fun q ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_)
    change reflectTimes (1 : Fin 2) p.1 = _ ↔ _
    rw [← (Function.LeftInverse.injective (reflectTimes_reflectTimes (1 : Fin 2))).eq_iff,
      reflectTimes_reflectTimes, reflectTimes_squarePoint]
  have hw := π₀_mk_eq_orientedDisc_of_halfDisc
    (((timeReversal (1 : Fin 2)).app discIndex).app (op ⦋0⦌) z) h
    (show IsHalfDiscGrid g lam i t 0 (-1) (-1 * (x₀ - 0)) η (reverseGrid (1 : Fin 2) z.1.intervals)
      by simpa using hI) htot
  have h₁ := (SSet.mapπ₀_mk _ _).symm.trans ((congrArg (SSet.mapπ₀
    ((timeReversal (D := structureClassType 2 (Signs 2)) (1 : Fin 2)).app discIndex)) hw).trans
      (SSet.mapπ₀_mk _ _))
  exact (congrArg SSet.π₀.mk (timeReversal_timeReversal (1 : Fin 2)
    map_reflectTimes_reflectTimes z).symm).trans h₁

end Handles.Tower

end FusionFieldTheory
