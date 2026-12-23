import Canon.CobordismLow.DimensionOne.Proofs.Open.MidTime

/-!
# Grids of intervals of one radius about moving centres

A sequence of centres and a radius, continuous in a parameter, give a grid of intervals in
dimension one over each simplex of parameters, naturally in the simplex.

## Main definitions

* `CobordismLow.DimensionOne.IntervalData`: centres and a radius over a space of parameters.
* `CobordismLow.DimensionOne.IntervalData.grid`: the grid over a simplex of parameters.
-/

open CategoryTheory Set Canon.Bordism

namespace CobordismLow.DimensionOne

/-- Weakly increasing centres and a positive radius, continuous in a parameter. -/
structure IntervalData (P : Type*) [TopologicalSpace P] (k : ℕ) where
  /-- The centres. -/
  centre : Fin (k + 1) → C(P, ℝ)
  /-- The radius. -/
  radius : C(P, ℝ)
  monotone_centre : ∀ s, Monotone fun j ↦ centre j s
  radius_pos : ∀ s, 0 < radius s

namespace IntervalData

variable {P : Type*} [TopologicalSpace P] {k : Fin 1 → ℕ} (D : IntervalData P (k 0))
  {l : ℕ} (g : C(Canon.TopologicalSimplex l, P))

/-- The intervals of the given radius about the centres, over a simplex of parameters. -/
def grid : IntervalGrid k l := fun i ↦
  { lo := fun j s ↦ D.centre (Fin.cast (by rw [Fin.fin_one_eq_zero i]) j) (g s) - D.radius (g s)
    hi := fun j s ↦ D.centre (Fin.cast (by rw [Fin.fin_one_eq_zero i]) j) (g s) + D.radius (g s)
    continuous_lo := fun _ ↦ by fun_prop
    continuous_hi := fun _ ↦ by fun_prop
    lo_lt_hi := fun _ s ↦ by linarith [D.radius_pos (g s)]
    monotone_lo := fun s j j' h ↦ by
      have := D.monotone_centre (g s)
        (show Fin.cast (by rw [Fin.fin_one_eq_zero i]) j ≤
          Fin.cast (by rw [Fin.fin_one_eq_zero i]) j' from h)
      simpa using this
    monotone_hi := fun s j j' h ↦ by
      have := D.monotone_centre (g s)
        (show Fin.cast (by rw [Fin.fin_one_eq_zero i]) j ≤
          Fin.cast (by rw [Fin.fin_one_eq_zero i]) j' from h)
      simpa using this }

/-- The left end of an interval. -/
@[simp]
theorem grid_lo (j : Fin (k 0 + 1)) (s : Canon.TopologicalSimplex l) :
    (D.grid g 0).lo j s = D.centre j (g s) - D.radius (g s) :=
  rfl

/-- The right end of an interval. -/
@[simp]
theorem grid_hi (j : Fin (k 0 + 1)) (s : Canon.TopologicalSimplex l) :
    (D.grid g 0).hi j s = D.centre j (g s) + D.radius (g s) :=
  rfl

/-- The middle of an interval is its centre. -/
theorem mid_grid (j : Fin (k 0 + 1)) (s : Canon.TopologicalSimplex l) :
    (D.grid g 0).midTime j s = D.centre j (g s) := by
  rw [IntervalFamily.midTime, grid_lo, grid_hi]
  ring

/-- The box of the grid. -/
theorem mem_box_grid {q : (Fin 1 → ℝ) × Canon.TopologicalSimplex l} :
    q ∈ (D.grid g).box ↔ q.1 0 ∈ Ioo (D.centre 0 (g q.2) - D.radius (g q.2))
      (D.centre (Fin.last (k 0)) (g q.2) + D.radius (g q.2)) :=
  ⟨fun h ↦ h 0, fun h i ↦ by obtain rfl : i = 0 := Fin.fin_one_eq_zero i; exact h⟩

end IntervalData

end CobordismLow.DimensionOne
