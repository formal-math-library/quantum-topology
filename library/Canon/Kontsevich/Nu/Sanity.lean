/-
Tests for `Canon.Kontsevich.Nu`: the element `ν = Z(U)⁻¹` of the completed algebra of chord
diagrams with support a circle.
-/
import Canon.Kontsevich.Nu
import Canon.Lemmas.Kontsevich.NuInverse
import Canon.Lemmas.Kontsevich.Wheels.Unknot
import Canon.Lemmas.Kontsevich.UnknotPositions
import Canon.Lemmas.Jacobi.TwoChords
import Canon.Lemmas.Jacobi.SupportSO3Weight

/-!
# Tests for the element `ν`

* For the connected sum of Le, Murakami and Ohtsuki of chord diagrams with support a circle,
  whose dashed graphs may have components without univalent vertices, `ν` is an inverse of
  `Z(U)` on both sides, and the only one; its terms are those of the inverse of `Z(U)` among the
  closed diagrams, and lie in the parts of the space of their degrees.
* The first terms: `ν = 1 + (1/24) (Θ² - X) + …`, with `Θ²` two chords side by side and `X` two
  crossing chords; there is no term of degree one, and the term of degree two is not zero: `ν` is
  neither the unit nor `Z(U)`, and `Z(U)` depends on the curve `U`, as the integral of the round
  unknot is the unit.
* The source's remark: the normalised integral of an unknot with framing zero is `ν`, for every
  Morse knot isotopic to the unknot.
-/

noncomputable section

namespace Kontsevich

namespace NuSanity

open scoped Manifold

open Jacobi ChordDiagram SmallDiagram

/-- The unit of the connected sum of series, on the circle next to the empty family of other
components in which a connected sum takes its values: the diagram with empty dashed graph in
degree zero, and zero in the other degrees. -/
def unitTerm (n : ℕ) :
    SupportSpace ℂ (Sum.elim (fun _ : {x : Unit // x ≠ ()} => true) (fun _ : Unit => true)) :=
  if n = 0 then
    SupportSpace.of ℂ (Sum.elim (fun _ : {x : Unit // x ≠ ()} => true) (fun _ : Unit => true))
      (ListedDiagram.empty ({x : Unit // x ≠ ()} ⊕ Unit))
  else 0

/-- The series `Z(U)` of chord diagrams with support a circle has as its terms the classes of the
terms of the framed integral of `U`, each read as a diagram with support a circle. -/
theorem integral_apply (d : ℕ) :
    nu.integral d = SupportSpace.ofClosedSpace ℂ (GradedCompletion.component _ d
      (ofCompletedChordSpace ℂ (framedIntegral hump 0))) :=
  LinearMap.congr_fun (SupportSpace.liftQ_toSupport_eq ℂ) _

/-- `ν` is an inverse of `Z(U)` for the connected sum: in every degree `n` the connected sums of
the terms of `Z(U)` with the terms of `ν` of complementary degrees add up to the term of the
unit. -/
theorem product_integral_nu (n : ℕ) : nu.product nu.integral nu.1 n = unitTerm n :=
  nu.exists_inverse.choose_spec n

/-- The term of degree `d` of `ν` is the term of degree `d` of the inverse of `Z(U)` among the
closed Jacobi diagrams, read as a chord diagram with support a circle. -/
theorem nu_apply (d : ℕ) :
    nu.1 d = SupportSpace.ofClosedSpace ℂ (GradedCompletion.component _ d
      (Ring.inverse (ofCompletedChordSpace ℂ (framedIntegral hump 0)))) :=
  connSum_inverse_framedIntegral_eq hump 0 product_integral_nu d

/-- `ν` is the only inverse of `Z(U)`: a series whose product with `Z(U)` is the unit is `ν`. -/
theorem eq_nu_of_product_integral (y : ℕ → SupportSpace ℂ (fun _ : Unit => true))
    (h : ∀ n, nu.product nu.integral y n = unitTerm n) : y = nu.1 :=
  funext fun d => (connSum_inverse_framedIntegral_eq hump 0 h d).trans (nu_apply d).symm

/-- The inverse on the other side: the connected sums of the terms of `ν` with those of `Z(U)`
add up to the unit as well. -/
theorem product_nu_integral (n : ℕ) : nu.product nu.1 nu.integral n = unitTerm n := by
  rw [funext nu_apply, funext integral_apply, nu.product, unitTerm,
    sum_connSumAlong_eq_unit_iff
      (fun i => SupportSpace.ofClosedSpace ℂ (GradedCompletion.component _ i
        (Ring.inverse (ofCompletedChordSpace ℂ (framedIntegral hump 0)))))
      (fun i => SupportSpace.ofClosedSpace ℂ (GradedCompletion.component _ i
        (ofCompletedChordSpace ℂ (framedIntegral hump 0)))) n,
    sum_connSumAlong_ofClosedSpace]
  rw [Ring.inverse_mul_cancel _ (isUnit_ofCompletedChordSpace ℂ (isUnit_framedIntegral hump 0)),
    GradedCompletion.component_one]
  split_ifs with h
  · rw [ClosedSpace.one_def, SupportSpace.ofClosedSpace_of]
    rfl
  · exact map_zero _

/-- The term of degree `d` of `ν` lies in the part of degree `d` of the space of chord diagrams
with support a circle. -/
theorem nu_apply_mem_degreePart (d : ℕ) :
    nu.1 d ∈ SupportSpace.degreePart ℂ (fun _ : Unit => true) d :=
  nu.2 d

/-- The series `ν` begins with the chord diagram with empty dashed graph, the unit of the
connected sum. -/
theorem nu_apply_zero :
    nu.1 0 = SupportSpace.of ℂ (fun _ : Unit => true) (ListedDiagram.empty Unit) := by
  rw [nu_apply, component_zero_ringInverse_ofCompletedChordSpace_framedIntegral,
    ClosedSpace.one_def, SupportSpace.ofClosedSpace_of]
  rfl

/-- The series `ν` has no term of degree one: the framing number of `U` is zero. -/
theorem nu_apply_one : nu.1 1 = 0 := by
  rw [nu_apply, component_one_ringInverse_ofCompletedChordSpace_framedIntegral]
  simp

/-- The term of degree two of `ν` is `1/24` times the difference of the chord diagram with two
chords side by side and the chord diagram with two crossing chords. -/
theorem nu_apply_two :
    nu.1 2 = (1 / 24 : ℂ) •
      (SupportSpace.of ℂ (fun _ : Unit => true) parallelChords.toSupport
        - SupportSpace.of ℂ (fun _ : Unit => true) crossedChords.toSupport) := by
  rw [nu_apply, component_two_ringInverse_ofCompletedChordSpace_framedIntegral_hump, map_smul,
    map_sub, SupportSpace.ofClosedSpace_of, SupportSpace.ofClosedSpace_of]

/-- The term of degree two of `ν` is not zero. -/
theorem nu_apply_two_ne_zero : nu.1 2 ≠ 0 := by
  rw [nu_apply_two]
  exact smul_ne_zero (by norm_num) (sub_ne_zero.2
    (SupportSpace.of_crossedChords_ne_of_parallelChords ℂ (fun _ : Unit => true)).symm)

/-- `ν` is not the unit: `Z(U)` is not the series `1`, which is the integral of the round
unknot. -/
theorem nu_ne_unit :
    nu.1 ≠ fun n => if n = 0 then
      SupportSpace.of ℂ (fun _ : Unit => true) (ListedDiagram.empty Unit) else 0 := fun h =>
  nu_apply_two_ne_zero ((congrFun h 2).trans (if_neg two_ne_zero))

/-- `Z(U)` depends on the curve `U`: for the circle of a horizontal plane, an unknot as well,
the series read in the same way is the unit, and `ν` is not. -/
theorem nu_ne_integral_unknot :
    nu.1 ≠ fun d => SupportSpace.ofClosedSpace ℂ (GradedCompletion.component _ d
      (ofCompletedChordSpace ℂ (framedIntegral Knot.unknot 0))) := by
  intro h
  refine nu_apply_two_ne_zero ?_
  rw [h]
  simp only [framedIntegral_zero, integral_unknot, framedIntegral.toFramed_one,
    ofCompletedChordSpace_one, GradedCompletion.component_one, if_neg two_ne_zero, map_zero]

/-- The source's remark, among the chord diagrams with support a circle: the normalised integral
of the trivial knot with framing zero is `ν`. For every Morse knot `K` isotopic to the unknot,
each term of the final framed Kontsevich integral of `K` with framing zero is the term of `ν` of
the same degree. -/
theorem ofClosedSpace_finalFramedIntegral_unknot
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (hK : K.IsMorse) (hO : K.IsotopicB Knot.unknot) (d : ℕ) :
    SupportSpace.ofClosedSpace ℂ (GradedCompletion.component _ d
      (ofCompletedChordSpace ℂ (finalFramedIntegral K 0))) = nu.1 d := by
  rw [finalFramedIntegral_eq_inverse_of_isotopic_unknot K hK hO, ← framedIntegral_zero,
    ofCompletedChordSpace_ringInverse ℂ (isUnit_framedIntegral hump 0), nu_apply]

end NuSanity

end Kontsevich

end
