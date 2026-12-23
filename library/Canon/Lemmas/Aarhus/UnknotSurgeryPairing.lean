import Canon.Lemmas.Aarhus.SurgeryPairing

/-!
# The surgery pairing of the unknot

The wheels element glued to itself through the exponential of a strut is an exponential of the theta
graph times the wheels element. So its pairing with the kernel of a rational surgery is the pairing
of a lens space times an exponential of the theta graph.

## Main results

* `Aarhus.seriesPairing_wheels_mul_strutExponential`: the strut leaves an exponential of `θ`.
* `Aarhus.seriesPairing_wheels_surgeryKernel`: the pairing with the kernel of a surgery.
-/

noncomputable section

namespace Aarhus

open Jacobi Jacobi.GaussianParts GradedCompletion

variable {G : GradedCompletion (TangleSpace.degreePart ℂ (fun _ : Unit => SiteKind.asterisk))}

/-- The exponential of zero times the strut is the unit. -/
theorem strutExponential_zero : strutExponential 0 = 1 := by
  refine GradedCompletion.ext fun s => ?_
  rw [component_strutExponential, component_one]
  rcases s with _ | s <;> simp

/-- The pairing of the wheels element with wheels and the exponential of a strut, with the wheels
element as the series that is glued in. -/
theorem component_seriesPairing_wheels (hG : ∀ i, component _ i G ∈ OpenSpace.wheelsSpan ℂ i)
    (c : ℂ) {n m : ℕ} (hm : n ≤ m) :
    component (Space.degreePart ℂ) n
        (seriesPairing (FullOpenSpace.wheels ℂ) (fullSeries G * strutExponential c)) =
      ∑ i ∈ Finset.range (2 * m + 1), component (Space.degreePart ℂ) n
        (glueSeries (strutPairing (surgeryWeights (-2 * c))) (wheelsColour ℂ (0 : Colour 2))
          (atColour ℂ (1 : Colour 2) (component _ i G))) := by
  have hΩ := OpenSpace.component_wheelsElement_mem_wheelsSpan ℂ
  have hG' : ∀ d, component _ d
      (GradedCompletion.map (atColour ℂ (1 : Colour 2)) (atColour_mem_degreePart 1) G) ∈
        strutlessPart ℂ {(1 : Colour 2)} d := fun d => by
    rw [component_map]
    exact atColour_mem_strutlessPart 1 (hG d)
  rw [← FullOpenSpace.map_ofOpenAlgHom_wheelsElement ℂ]
  refine (component_seriesPairing_strutExponential (C := wheelsElement ℂ)
    (fun e => strutlessPart_le_strutFreePart _ _ (atColour_mem_strutlessPart 0 (hΩ e))) hG c
      n).trans ?_
  simp only [component_glueSeries_of_mem _ hG' (atColour_mem_strutlessPart 0 (hΩ _)),
    component_glueSeries_of_mem _ (component_wheelsColour_mem 0)
      (atColour_mem_strutlessPart 1 (hG _))]
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_bij' (fun e _ => 2 * n - e) (fun i _ => 2 * n - i) ?_ ?_ ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_range] at he ⊢
    omega
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
    omega
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_range] at he
    omega
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    omega
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_range] at he
    rw [show 2 * n - (2 * n - e) = e by omega, component_map, component_wheelsColour,
      union_one_eq_atColour, colouredOpenAlgebra.mul_comm]

/-- **The wheels element glued to itself through a strut** is an exponential of `θ` times the wheels
element. -/
theorem seriesPairing_wheels_mul_strutExponential
    (hG : ∀ i, component _ i G ∈ OpenSpace.wheelsSpan ℂ i) (c : ℂ) :
    seriesPairing (FullOpenSpace.wheels ℂ) (fullSeries G * strutExponential c) =
      thetaExp (c / 24) * seriesPairing (FullOpenSpace.wheels ℂ) (fullSeries G) := by
  have hone : scaledWheelsColour (1 : ℂ) (0 : Colour 2) = wheelsColour ℂ 0 :=
    GradedCompletion.ext fun d => by rw [component_scaledWheelsColour, one_pow, one_smul]
  have hE : thetaExp (c / 24) = thetaExp (-(surgeryWeights (-2 * c) 0 0) / 48) := by
    congr 1
    simp only [surgeryWeights, Matrix.of_apply, Matrix.cons_val_zero]
    ring
  have hstep : ∀ i, glueSeries (strutPairing (surgeryWeights (-2 * c)))
      (wheelsColour ℂ (0 : Colour 2)) (atColour ℂ (1 : Colour 2) (component _ i G)) =
      thetaExp (c / 24) * glueSeries (strutPairing (surgeryWeights (-2 * 0)))
        (wheelsColour ℂ (0 : Colour 2)) (atColour ℂ (1 : Colour 2) (component _ i G)) := fun i => by
    rw [hE, glueSeries_wheelsColour_single (isSymm_surgeryWeights _) (isSymm_surgeryWeights (-2 * 0))
      (by simp [surgeryWeights]) (by simp [surgeryWeights]) (by simp [surgeryWeights]) (hG i) _
      (component_thetaExp_neg_div _), ← hone]
    congr 3
    simp [surgeryWeights]
  have hzero : seriesPairing (FullOpenSpace.wheels ℂ) (fullSeries G) =
      seriesPairing (FullOpenSpace.wheels ℂ) (fullSeries G * strutExponential 0) := by
    rw [strutExponential_zero, mul_one]
  refine GradedCompletion.ext fun n => ?_
  rw [component_seriesPairing_wheels hG c le_rfl, hzero, component_mul]
  simp only [hstep, component_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [component_seriesPairing_wheels hG 0 (m := n) (by rw [Finset.mem_antidiagonal] at hz; omega),
    Finset.mul_sum]

/-- **The pairing of the wheels element with the kernel of a surgery** is that of a lens space times
an exponential of `θ`. -/
theorem seriesPairing_wheels_surgeryKernel (p : ℕ) (c : ℂ) :
    seriesPairing (FullOpenSpace.wheels ℂ) (GradedCompletion.exp (-FullOpenSpace.wheelSeries ℂ) *
        scaledWheels p * strutExponential c) = thetaExp (c / 24) * lensPairing p := by
  obtain ⟨G, hG, -, hfull⟩ := exists_surgerySeries p _ (Or.inl rfl)
  rw [← hfull, seriesPairing_wheels_mul_strutExponential hG, hfull]
  rfl

end Aarhus

end
