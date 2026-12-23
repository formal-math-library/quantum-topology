import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Grading
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Reversal.Mirror
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Reversal.Reversal

/-!
# Models of the plain functions of a given degree

The plain functions of the points with given sums `D` around the holes are those of the points
with non-negative sums on a ribbon graph with the same charts on the `A`-space: the graph itself
when there are several holes, the graph or its mirror image when there is one.

## Main definitions

* `plainCurve`: the plain function of coordinates of an `X`-point.

## Main statements

* `exists_model`.
-/

namespace ConjectureProofs.FGDuality

open FockGoncharov FockGoncharov.TrivalentRibbonGraph

variable {E : Type*} [Fintype E] [DecidableEq E] (Γ : TrivalentRibbonGraph E)

/-- The function of the curves of the `X`-point with the coordinates `x`, in the coordinates of
the chart of `Γ`. -/
noncomputable def plainCurve (x : E → ℤ) : FractionRing (MvPolynomial E ℤ) :=
  (XTropicalPoint.ofCoord x : XTropicalPoint Γ).curveValue coord

/-- The sums around the holes of the `X`-point with the coordinates `x`. -/
def coordHoleSum (x : E → ℤ) : Γ.Hole → ℤ :=
  (XTropicalPoint.ofCoord x : XTropicalPoint Γ).holeSum

/-- The canonical function of a point is the image of its plain function. -/
theorem canonicalX_eq_plainCurve (l : XTropicalPoint Γ) :
    canonicalX Γ l = decorationInvolution Γ (negHoles Γ l.holeSum) (plainCurve Γ l.coord) := by
  rw [negHoles_holeSum, plainCurve, IXFlip.ofCoord_coord, IXFlip.canonicalX_eq_decorationInvolution]

/-- The sums around the holes of the coordinates of a point are those of the point. -/
theorem coordHoleSum_coord (l : XTropicalPoint Γ) : coordHoleSum Γ l.coord = l.holeSum := by
  rw [coordHoleSum, IXFlip.ofCoord_coord]

open Reversal in
/-- Graded good functions are graded on the mirror image. -/
theorem isGraded_mirror {g : FractionRing (MvPolynomial E ℤ)} {D : Γ.Hole → ℤ}
    (hg : g ∈ goodLaurent (aAtlas Γ)) (hD : IsGraded Γ D g) :
    IsGraded (mirror Γ) (fun q => D (mirrorHole Γ q)) g := by
  have hA : aAtlas (mirror Γ) = aAtlas Γ := funext (aAtlas_mirror Γ)
  refine isGraded_of_mem_goodLaurent _ (hA ▸ hg) fun v => ?_
  have hscale : scale (mirror Γ) v = scale Γ (fun p => v ((mirrorHole Γ).symm p)) := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial E ℤ))
      (MvPolynomial.ringHom_ext (fun n => by simp) fun e => ?_)
    show scale (mirror Γ) v (coord e) = scale Γ _ (coord e)
    rw [scale_coord, scale_coord]
    congr 2
    have h : ∀ d, (mirrorHole Γ).symm (Γ.hole (otherEnd d)) = (mirror Γ).hole d := fun d => by
      rw [← mirrorHole_hole, Equiv.symm_apply_apply]
    simp only [holeExp]
    rw [← h (e, false), ← h (e, true), add_comm]
    rfl
  rw [hscale, hD.homogeneous]
  congr 2
  exact (Fintype.sum_equiv (mirrorHole Γ) _ _ fun q => by simp).symm

open Reversal in
/-- **The plain functions of the degree `D` on a model of non-negative degree.** -/
theorem exists_model (hΓ : Γ.IsConnected) (D : Γ.Hole → ℤ) :
    ∃ (Δ : TrivalentRibbonGraph E) (D' : Δ.Hole → ℤ) (R : (E → ℤ) ≃ (E → ℤ)),
      Δ.IsConnected ∧ (∀ q, 0 ≤ D' q) ∧ aAtlas Δ = aAtlas Γ ∧
      (∀ x, coordHoleSum Γ x = D ↔ coordHoleSum Δ (R x) = D') ∧
      (∀ x, plainCurve Δ (R x) = plainCurve Γ x) ∧
      ∀ g ∈ goodLaurent (aAtlas Γ), IsGraded Γ (fun p => |D p|) g → IsGraded Δ D' g := by
  rcases subsingleton_or_nontrivial Γ.Hole with h1 | h1
  · by_cases hpos : ∀ p, 0 ≤ D p
    · exact ⟨Γ, D, Equiv.refl _, hΓ, hpos, rfl, fun x => Iff.rfl, fun x => rfl,
        fun g _ hg => (funext fun p => abs_of_nonneg (hpos p) : (fun p => |D p|) = D) ▸ hg⟩
    push Not at hpos
    obtain ⟨p₀, hp₀⟩ := hpos
    have hneg : ∀ p, |D p| = -D p := fun p => by
      rw [Subsingleton.elim p p₀, abs_of_neg hp₀]
    refine ⟨mirror Γ, fun q => |D (mirrorHole Γ q)|, Equiv.neg _, isConnected_mirror Γ hΓ,
      fun q => abs_nonneg _, funext (aAtlas_mirror Γ), fun x => ?_, fun x => ?_,
      fun g hg hD => isGraded_mirror Γ hg hD⟩
    · simp only [coordHoleSum, Equiv.neg_apply, funext_iff, holeSum_mirror, hneg, neg_inj]
      exact ⟨fun h q => h _, fun h p => by simpa using h ((mirrorHole Γ).symm p)⟩
    · exact curveValue_mirror Γ x coord
  · obtain ⟨R, hR⟩ := exists_equiv_natAbs Γ D fun P _ => exists_otherSide Γ hΓ P
    exact ⟨Γ, fun p => |D p|, R, hΓ, fun p => abs_nonneg _, rfl, fun x => (hR x).1,
      fun x => (hR x).2, fun g _ hg => hg⟩

end ConjectureProofs.FGDuality
