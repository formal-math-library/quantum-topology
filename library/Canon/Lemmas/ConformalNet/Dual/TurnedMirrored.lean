/-
Mirrored sectors turned upside down.
-/
import Canon.Lemmas.ConformalNet.Dual.IdentityExchanged

/-!
# Mirrored sectors turned upside down

Turning upside down commutes with the mirror that exchanges the colours. So when a unitary
carries a sector to its mirror, one carries the sector turned upside down to its mirror.

## Main results

* `ConformalNet.Sector.turnedMirror`: this unitary.
* `ConformalNet.Sector.turnedMirror_upper`, `turnedMirror_lower`: it intertwines the halves.
-/

open VonNeumannAlgebra

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

open BiInterval (standard isUpper_standard isLower_standard_reverse standardExchanged)

namespace Sector

/-- A linear unitary that carries an operator to a transposed one, conjugated, carries their
transposes. -/
theorem intertwine_transposed {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {i j i' : K ≃ₗᵢ⋆[ℂ] K} (hi : ∀ v, i (i v) = v) (hj : ∀ v, j (j v) = v)
    (hi' : ∀ v, i' (i' v) = v) (V : K ≃ₗᵢ[ℂ] K) {a b : K →L[ℂ] K}
    (hV : ∀ v, V (star a v) = transpose i (star b) (V v)) (v : K) :
    ((((j.trans V).trans i).trans j).trans i') (transpose j a v) =
      transpose i' (transpose j b) (((((j.trans V).trans i).trans j).trans i') v) := by
  show i' (j (i (V (j (transpose j a v))))) =
    transpose i' (transpose j b) (i' (j (i (V (j v)))))
  rw [transpose_apply, transpose_apply, ← transpose_star hj, transpose_apply, star_star, hj,
    hi', hj, hV, transpose_apply, star_star, hi]

/-- The unitary between a turned sector and its mirror, from one between the sector and its
mirror. -/
def turnedMirror {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (i j i' : K ≃ₗᵢ⋆[ℂ] K) (V : K ≃ₗᵢ[ℂ] K) : K ≃ₗᵢ[ℂ] K :=
  (((j.trans V).trans i).trans j).trans i'

variable {B : Net} {D' E' : BicolouredNet B B} {H₀ : Sector D' E'} (κD : DefectIso D' D'.exchanged)
  (κE : DefectIso E' E'.exchanged) {i : H₀.space ≃ₗᵢ⋆[ℂ] H₀.space} (hi : ∀ v, i (i v) = v)
  (V : H₀.space ≃ₗᵢ[ℂ] H₀.space) {j : H₀.space ≃ₗᵢ⋆[ℂ] H₀.space} (hj : ∀ v, j (j v) = v)
  {i' : H₀.space ≃ₗᵢ⋆[ℂ] H₀.space} (hi' : ∀ v, i' (i' v) = v)

/-- The upper half of a turned sector and of its mirror. -/
theorem turnedMirror_upper
    (hl : ∀ x v, V (H₀.lower _ isLower_standard_reverse x v) =
      (((H₀.rotated.turned hi).congrLower κE).congrUpper κD).lower _ isLower_standard_reverse x
        (V v))
    (x : (E'.alg standard).Elements) (v : H₀.space) :
    turnedMirror i j i' V ((H₀.turned hj).upper _ isUpper_standard x v) =
      ((((H₀.turned hj).rotated.turned (j := i') hi').congrUpper κE).congrLower κD).upper _
        isUpper_standard x (turnedMirror i j i' V v) := by
  let z := E'.map standard.flip x
  let z' := E'.map standard.flip (E'.map standardExchanged (κE.hom standard x))
  show turnedMirror i j i' V (transpose j (H₀.lower _ isLower_standard_reverse z) v) = _
  refine Eq.trans ?_ (congrArg (fun T : H₀.space →L[ℂ] H₀.space => T (turnedMirror i j i' V v))
    ((H₀.turned hj).mirrored_upper hi' (κE.hom standard x))).symm
  refine intertwine_transposed hi hj hi' V
    (b := H₀.lower _ isLower_standard_reverse z') (fun w => ?_) v
  refine Eq.trans (congrArg (fun T : H₀.space →L[ℂ] H₀.space => V (T w))
    (StarHomClass.map_star (H₀.lower _ isLower_standard_reverse) z).symm)
    ((hl (star z) w).trans (congrArg (fun T : H₀.space →L[ℂ] H₀.space => T (V w)) ?_))
  refine Eq.trans ?_ (congrArg (transpose i) (StarHomClass.map_star
    (H₀.lower _ isLower_standard_reverse) z'))
  refine (H₀.mirrored_lower hi _).trans (congrArg (fun u => transpose i
    (H₀.lower _ isLower_standard_reverse u)) ?_)
  have e : E'.exchanged.map standard.reverse.flip (κE.hom standard.reverse (star z)) =
      star (κE.hom standard x) := by
    refine Eq.trans (congrArg (E'.exchanged.map standard.reverse.flip)
      ((map_star (κE.hom standard.reverse).toStarAlgHom z).trans
        (congrArg star (κE.natural standard.flip x)))) ?_
    refine ((E'.exchanged.map_oriented _).map_star _).trans (congrArg star ?_)
    exact (E'.exchanged.map_comp _ _ _).symm.trans (E'.exchanged.map_id _ _)
  refine (congrArg (fun u => E'.map standard.flip (E'.map standardExchanged u)) e).trans ?_
  exact ((congrArg (E'.map standard.flip) ((E'.map_oriented _).map_star _)).trans
    ((E'.map_oriented _).map_star _))

/-- The lower half of a turned sector and of its mirror. -/
theorem turnedMirror_lower
    (hu : ∀ x v, V (H₀.upper _ isUpper_standard x v) =
      (((H₀.rotated.turned hi).congrLower κE).congrUpper κD).upper _ isUpper_standard x (V v))
    (x : (D'.alg standard.reverse).Elements) (v : H₀.space) :
    turnedMirror i j i' V ((H₀.turned hj).lower _ isLower_standard_reverse x v) =
      ((((H₀.turned hj).rotated.turned (j := i') hi').congrUpper κE).congrLower κD).lower _
        isLower_standard_reverse x (turnedMirror i j i' V v) := by
  let y := D'.map standard.reverse.flip x
  let z := D'.map standard.flip (D'.map standardExchanged
    (D'.exchanged.map standard.reverse.flip (κD.hom standard.reverse x)))
  let z' := D'.map standard.reverse.flip (D'.map standard.flip (D'.map standardExchanged
    (D'.exchanged.map standard.reverse.flip (κD.hom standard.reverse x))))
  have hy : ∀ w, D'.map standard.reverse.flip (D'.map standard.flip w) = w := fun w =>
    (D'.map_comp _ _ w).symm.trans (D'.map_id _ w)
  show turnedMirror i j i' V (transpose j (H₀.upper _ isUpper_standard y) v) = _
  refine Eq.trans ?_ (congrArg (fun T : H₀.space →L[ℂ] H₀.space => T (turnedMirror i j i' V v))
    ((H₀.turned hj).mirrored_lower hi' (κD.hom standard.reverse x))).symm
  refine intertwine_transposed hi hj hi' V
    (b := H₀.upper _ isUpper_standard z') (fun w => ?_) v
  refine Eq.trans (congrArg (fun T : H₀.space →L[ℂ] H₀.space => V (T w))
    (StarHomClass.map_star (H₀.upper _ isUpper_standard) y).symm)
    ((hu (star y) w).trans (congrArg (fun T : H₀.space →L[ℂ] H₀.space => T (V w)) ?_))
  refine Eq.trans ?_ (congrArg (transpose i) (StarHomClass.map_star
    (H₀.upper _ isUpper_standard) z'))
  refine (H₀.mirrored_upper hi _).trans (congrArg (fun u => transpose i
    (H₀.upper _ isUpper_standard u)) ?_)
  refine Eq.trans ?_ (congrArg star (hy (D'.map standardExchanged
    (D'.exchanged.map standard.reverse.flip (κD.hom standard.reverse x))))).symm
  refine (congrArg (D'.map standardExchanged) ((map_star (κD.hom standard).toStarAlgHom y).trans
    (congrArg star (κD.natural standard.reverse.flip x)))).trans ?_
  exact (D'.map_oriented _).map_star _

end Sector

end ConformalNet
