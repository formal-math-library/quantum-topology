/-
The lift of the normalised twisted sheaf of a crossing.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Dots.CrossingLiftSheaf
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.CrossingTriangles
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.TwistLift

/-!
# The lift of the normalised twisted sheaf of a crossing

The twisted sheaf of a crossing with its weights lowered by `d` lifts by the lift of the twisted
sheaf with its weights lowered by `d`.

## Main definitions and results

* `CautisKamnitzer.normalisedTwistedCrossingLift`, with its surjectivity, kernel and flatness
-/

noncomputable section

open CategoryTheory AlgebraicGeometry GradedRingDiagram

namespace CautisKamnitzer

variable {N n : ℕ} (hn₂ : n + 2 < N) (d : ℤ) (w : Fin 2 → ℤ) (c : Fin (n + 2) → ℂ)
  (i : Fin (n + 1))

/-- The lifted module. -/
abbrev deformedNormalisedCrossing : (deformedPair hn₂ hn₂ c (swapDirection i c) d w).Modules :=
  ((deformedPair hn₂ hn₂ c (swapDirection i c) d w).twist d).obj
    (deformedRestrict hn₂ hn₂ c (swapDirection i c) d w
      (deformedStepTwist hn₂ d w c i (swapDirection i c))
      (deformedCrossingIdealFamily hn₂ d w c i)
      (res_mem_deformedCrossingIdealFamily hn₂ d w c i)).toModule

/-- **The lift of the normalised twisted sheaf of a crossing**, onto its direct image. -/
def normalisedTwistedCrossingLift :
    deformedNormalisedCrossing hn₂ d w c i ⟶
      (deformedProductImage hn₂ hn₂ c (swapDirection i c) d w).directImage.obj
        (normalisedTwistedCrossing hn₂.le d w i) :=
  (deformedProductImage hn₂ hn₂ c (swapDirection i c) d w).twistMap d
    (twistedCrossingSheafLift hn₂ d w c i)

/-- It is onto. -/
theorem surjective_normalisedTwistedCrossingLift
    (B : (deformedPair hn₂ hn₂ c (swapDirection i c) d w).Site) :
    Function.Surjective ((normalisedTwistedCrossingLift hn₂ d w c i).hom.app B) :=
  (deformedProductImage hn₂ hn₂ c (swapDirection i c) d w).surjective_twistMap d
    (twistedCrossingSheafLift hn₂ d w c i) (surjective_twistedCrossingSheafLift hn₂ d w c i) B

/-- It kills only the multiples of the parameter. -/
theorem exists_map_eq_of_normalisedTwistedCrossingLift_eq_zero
    (U : ChartSet (n + 2) × ChartSet (n + 2)) {j j' : ℤ} (hj : j' + -d = j)
    (x : (deformedNormalisedCrossing hn₂ d w c i).obj.obj
      (⟨U, j⟩ : (deformedPair hn₂ hn₂ c (swapDirection i c) d w).Site))
    (hx : (normalisedTwistedCrossingLift hn₂ d w c i).hom.app ⟨U, j⟩ x = 0) :
    ∃ y, (deformedNormalisedCrossing hn₂ d w c i).obj.map
      (Site.homMk (w := j')
        (A := (⟨U, j⟩ : (deformedPair hn₂ hn₂ c (swapDirection i c) d w).Site)) le_rfl
        (productEps_mem_piece hn₂ hn₂ c (swapDirection i c) d w U hj)) y = x :=
  (deformedProductImage hn₂ hn₂ c (swapDirection i c) d w).exists_map_eq_of_twistMap_eq_zero d
    (twistedCrossingSheafLift hn₂ d w c i) (e := -d)
    (f := fun U => productEps hn₂ hn₂ c (swapDirection i c) d w U)
    (fun U _ _ h => productEps_mem_piece hn₂ hn₂ c (swapDirection i c) d w U h)
    (fun U _ _ h x hx => exists_map_eq_of_twistedCrossingSheafLift_eq_zero hn₂ d w c i U h x hx)
    U hj x hx

/-- It is flat over the parameter. -/
theorem smulExact_tot_normalisedTwistedCrossingLift (U : ChartSet (n + 2) × ChartSet (n + 2)) :
    Function.Exact
      (fun z : Tot (deformedNormalisedCrossing hn₂ d w c i) U =>
        productEps hn₂ hn₂ c (swapDirection i c) d w U • z)
      fun z => productEps hn₂ hn₂ c (swapDirection i c) d w U • z :=
  smulExact_tot_twist d (smulExact_tot_twistedCrossingSheafLift hn₂ d w c i U)

/-- The two parameters act alike on it. -/
theorem productEps_smul_eq_normalisedTwistedCrossingLift
    (U : ChartSet (n + 2) × ChartSet (n + 2))
    (z : Tot (deformedNormalisedCrossing hn₂ d w c i) U) :
    productEps hn₂ hn₂ c (swapDirection i c) d w U • z =
      productEps' hn₂ hn₂ c (swapDirection i c) d w U • z :=
  smul_eq_tot_twist d (productEps_smul_eq_twistedCrossingSheafLift hn₂ d w c i U) z

end CautisKamnitzer

end
