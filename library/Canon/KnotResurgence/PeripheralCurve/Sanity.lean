/-
Tests of peripheral simple closed curves.
-/
import Canon.KnotResurgence.PeripheralCurve
import Canon.Lemmas.KnotResurgence.FigureEightQuads
import Canon.Lemmas.KnotResurgence.SimpleLoops
import Canon.Lemmas.KnotResurgence.TenStepLoop

/-!
# Tests: peripheral simple closed curves

* The short meridian of the figure-eight knot, in either direction, and the parallel one past the
  end of an edge are peripheral simple closed curves; their fluxes are cycles with the periods
  `(±1, 0)`, and the two parallel meridians are homologous on the cusp.
* Circles around ends of edges are no peripheral curves, as they bound, even when they are
  simple; the meridian run twice is essential but no peripheral curve, as it is not simple.
* A curve of ten steps, which passes two of the eight triangles of the cusp twice, is a peripheral
  simple closed curve, with the periods `(-2, 1)`.
* The curve of a peripheral loop lies on the cusp and does not meet itself.
-/

noncomputable section

open Finset

namespace TuraevViro.GluedTetrahedra.PeripheralCurveSanity

open IdealExamples FigureEightCusp
open FigureEightQuads (isPeripheralCurve_of_periods isPeripheralCurve_shortLoop periods_eq_zero
  flux_linkingLoop_mem shortLoop_spec loops_spec shortLoopBack)
open IndexExamples (periods mem_peripheralBoundaries_iff)

/-- Another short meridian, past the end of an edge. -/
@[reducible] def parallelLoop : figureEight.CuspLoop where
  n := 1
  step := ![(false, ofValues ![1, 2, 0, 3] ![2, 0, 1, 3] (by decide) (by decide)),
    (true, ofValues ![1, 2, 3, 0] ![3, 0, 1, 2] (by decide) (by decide))]
  ideal_step _ := trivial
  tet_step_succ := by decide +kernel
  vertex_step_succ := by decide +kernel

/-- The flux with decidable equality of the tetrahedra. -/
theorem flux_eq (L : figureEight.CuspLoop) :
    L.flux = fun t a b => ∑ i,
      ((if (L.step i).1 = t ∧ (L.step i).2 0 = a ∧ (L.step i).2 3 = b then (1 : ℤ) else 0) -
        if (L.step i).1 = t ∧ (L.step i).2 0 = a ∧ (L.step i).2 2 = b then 1 else 0) := by
  funext t a b
  simp only [CuspLoop.flux]
  congr!

/-- The fluxes of the short meridians are cycles on the cusp. -/
theorem flux_mem_peripheralCycles :
    shortLoop.flux ∈ figureEight.peripheralCycles ∧
      parallelLoop.flux ∈ figureEight.peripheralCycles ∧
        shortLoop.twice.flux ∈ figureEight.peripheralCycles :=
  by
  simp only [flux_eq]
  exact ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel⟩,
    ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩,
    ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩

/-- Their periods: the meridian counts once, backwards minus once, run twice twice. -/
theorem periods_flux :
    periods shortLoop.flux = (1, 0) ∧ periods parallelLoop.flux = (1, 0) ∧
      periods shortLoopBack.flux = (-1, 0) ∧ periods shortLoop.twice.flux = (2, 0) := by
  simp only [flux_eq]
  decide +kernel

/-- The short meridian, either way, and the parallel one are peripheral simple closed curves. -/
theorem isPeripheralCurve_meridians :
    shortLoop.IsPeripheralCurve ∧ shortLoopBack.IsPeripheralCurve ∧
      parallelLoop.IsPeripheralCurve :=
  ⟨isPeripheralCurve_shortLoop,
    isPeripheralCurve_of_periods (by decide +kernel) (by rw [periods_flux.2.2.1]; decide),
    isPeripheralCurve_of_periods (by decide +kernel) (by rw [periods_flux.2.1]; decide)⟩

/-- A longer slope, which passes two triangles twice: a peripheral simple closed curve with the
periods `(-2, 1)`. -/
theorem isPeripheralCurve_tenStepLoop :
    tenStepLoop.IsPeripheralCurve ∧ periods tenStepLoop.flux = (-2, 1) ∧
      ¬Function.Injective fun i => ((tenStepLoop.step i).1, (tenStepLoop.step i).2 0) := by
  have h : periods tenStepLoop.flux = (-2, 1) := by
    simp only [flux_eq]
    decide +kernel
  refine ⟨⟨exists_isSimpleRealization_tenStepLoop, fun h' => ?_⟩, h, fun h' => ?_⟩
  · exact absurd (h.symm.trans (periods_eq_zero h')) (by decide)
  · exact absurd (h' (a₁ := (2 : Fin 10)) (a₂ := (4 : Fin 10)) (by decide +kernel)) (by decide)

/-- The parallel meridians are homologous on the cusp. -/
theorem flux_sub_mem_peripheralBoundaries :
    parallelLoop.flux - shortLoop.flux ∈ figureEight.peripheralBoundaries :=
  (mem_peripheralBoundaries_iff _ (figureEight.peripheralCycles.sub_mem
    flux_mem_peripheralCycles.2.1 flux_mem_peripheralCycles.1)).2
    (by simp only [flux_eq]; decide +kernel)

/-- Non-example: the circle around an end of an edge of the figure-eight triangulation bounds. -/
theorem not_isPeripheralCurve_linkingLoop : ¬(linkingLoop true).IsPeripheralCurve :=
  fun h => h.2 flux_linkingLoop_mem

/-- The circle around the end of the edge of valence one of an oriented gluing of one
tetrahedron. -/
@[reducible] def valenceOneLoop : SphereCusp.gluing.CuspLoop where
  n := 0
  step := ![((), ofValues ![2, 3, 1, 0] ![3, 2, 0, 1] (by decide) (by decide))]
  ideal_step _ := trivial
  tet_step_succ := by decide +kernel
  vertex_step_succ := by decide +kernel

/-- Non-example: a circle that does not meet itself and bounds is no peripheral curve. -/
theorem not_isPeripheralCurve_valenceOneLoop :
    SphereCusp.gluing.IsOrientedIdeal ∧
      (∃ (x : _) (γ : Path x x), valenceOneLoop.IsSimpleRealization γ) ∧
        ¬valenceOneLoop.IsPeripheralCurve := by
  refine ⟨⟨fun _ _ => trivial, by decide +kernel⟩, ?_, fun h => h.2 ?_⟩
  · obtain ⟨x, γ, hγ⟩ := valenceOneLoop.exists_isRealization
    exact ⟨x, γ, CuspLoop.isSimpleRealization_of_injective (L := valenceOneLoop)
      (by decide +kernel) hγ⟩
  · let col : SphereCusp.gluing.Corner → ℤ := fun x => if x.1.2 = (2, 3) then -1 else 0
    have hc : ∀ x y, SphereCusp.gluing.CornerStep x y → col x = col y := by
      rintro ⟨⟨⟨⟩, a, c⟩, hac⟩ ⟨y, hy'⟩ ⟨f, -, ha, hc, hy⟩
      obtain rfl : y = _ := hy
      revert ha hc hac hy'
      fin_cases f <;> fin_cases a <;> fin_cases c <;> decide
    refine ⟨Quot.lift col hc, ?_⟩
    funext t a b
    show ∑ π : Equiv.Perm (Fin 4) with Equiv.Perm.sign π = 1 ∧ π 0 = a ∧ π 1 = b, _ = _
    simp only [CuspLoop.flux, vertexWeight, vertexAt, col]
    obtain ⟨⟩ := t
    fin_cases a <;> fin_cases b <;> simp +decide

/-- Non-example: the meridian run twice is not null-homologous, yet has no simple curve. -/
theorem not_isPeripheralCurve_twice :
    shortLoop.twice.flux ∉ figureEight.peripheralBoundaries ∧
      (∃ (x : _) (γ : Path x x), shortLoop.twice.IsRealization γ) ∧
        ¬shortLoop.twice.IsPeripheralCurve := by
  refine ⟨fun h => ?_, shortLoop.twice.exists_isRealization, fun ⟨⟨x, γ, hγ⟩, _⟩ => ?_⟩
  · have := periods_eq_zero h
    rw [periods_flux.2.2.2] at this
    exact absurd this (by decide)
  · exact CuspLoop.not_isSimpleRealization_twice
      (fun i => decide (Equiv.Perm.sign (shortLoop.step i).2 = 1))
      (fun i => (CuspLoop.corner_succ_iff isOrientedIdeal_figureEight shortLoop i).trans
        (by rcases Int.units_eq_one_or (Equiv.Perm.sign (shortLoop.step i).2) with a | a <;>
          rcases Int.units_eq_one_or (Equiv.Perm.sign (shortLoop.step (i + 1)).2) with b | b <;>
          simp [a, b])) γ hγ

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} (L : T.CuspLoop)

/-- The curve of a peripheral loop does not meet itself and runs on the truncation triangles. -/
theorem exists_injOn_of_isPeripheralCurve (h : L.IsPeripheralCurve) :
    ∃ (x : M) (γ : Path x x), Set.InjOn γ {s | (s : ℝ) < 1} ∧
      ∀ t : unitInterval, (t : ℝ) < 1 → ∃ (u : T.Tet) (a : Fin 4)
        (p : ↥(truncatedTetrahedron (T.ideal u))),
          T.ideal u a ∧ (p : Fin 4 → ℝ) a = 2 / 3 ∧ γ t = T.homeo (Quot.mk _ ⟨u, p⟩) := by
  obtain ⟨⟨x, γ, hinj, a, b, hγ⟩, -⟩ := h
  refine ⟨x, γ, hinj, fun t ht => ?_⟩
  obtain ⟨i, s, -, rfl⟩ := CuspLoop.exists_time L ht
  refine ⟨_, (L.step i).2 0, ⟨CuspLoop.chordPoint (L.step i).2 (a i) (b i) s,
    CuspLoop.chordPoint_mem _ _ _ s _⟩, L.ideal_step i, by simp [CuspLoop.chordPoint], ?_⟩
  rw [← Path.extend_apply γ (CuspLoop.time i s).2]
  exact hγ i s

end TuraevViro.GluedTetrahedra.PeripheralCurveSanity

end
