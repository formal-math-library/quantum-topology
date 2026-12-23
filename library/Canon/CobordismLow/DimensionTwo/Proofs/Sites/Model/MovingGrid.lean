import Canon.Other.Proofs.HigherCategory.Bordism.PBord

/-!
# Grids of moving intervals

Ordered intervals in each direction, continuous in a parameter, give a grid over each simplex of
parameters, naturally in the simplex.  Mixing two such grids linearly gives a grid over the
parameters times an interval.

## Main definitions

* `CobordismLow.MovingGrid`: the intervals over a space of parameters.
* `CobordismLow.MovingGrid.grid`: the grid over a simplex of parameters.
-/

open CategoryTheory Set Canon.Bordism

namespace CobordismLow

/-- Weakly ordered closed intervals of positive length in each direction, continuous in a
parameter. -/
structure MovingGrid (P : Type*) [TopologicalSpace P] {n : ℕ} (k : Fin n → ℕ) where
  /-- The left ends. -/
  lo : ∀ r, Fin (k r + 1) → C(P, ℝ)
  /-- The right ends. -/
  hi : ∀ r, Fin (k r + 1) → C(P, ℝ)
  lo_lt_hi : ∀ r j s, lo r j s < hi r j s
  monotone_lo : ∀ r s, Monotone fun j ↦ lo r j s
  monotone_hi : ∀ r s, Monotone fun j ↦ hi r j s

namespace MovingGrid

variable {P : Type*} [TopologicalSpace P] {n : ℕ} {k : Fin n → ℕ} (D : MovingGrid P k)
  {l : ℕ} (g : C(Canon.TopologicalSimplex l, P))

/-- The intervals over a simplex of parameters. -/
def grid : IntervalGrid k l := fun r ↦
  { lo := fun j s ↦ D.lo r j (g s)
    hi := fun j s ↦ D.hi r j (g s)
    continuous_lo := fun _ ↦ by fun_prop
    continuous_hi := fun _ ↦ by fun_prop
    lo_lt_hi := fun j s ↦ D.lo_lt_hi r j (g s)
    monotone_lo := fun s ↦ D.monotone_lo r (g s)
    monotone_hi := fun s ↦ D.monotone_hi r (g s) }

/-- The left end of an interval over a simplex. -/
@[simp]
theorem grid_lo (r : Fin n) (j : Fin (k r + 1)) (s : Canon.TopologicalSimplex l) :
    (D.grid g r).lo j s = D.lo r j (g s) :=
  rfl

/-- The right end of an interval over a simplex. -/
@[simp]
theorem grid_hi (r : Fin n) (j : Fin (k r + 1)) (s : Canon.TopologicalSimplex l) :
    (D.grid g r).hi j s = D.hi r j (g s) :=
  rfl

/-- The times strictly inside the outer ends at a parameter. -/
def span (s : P) : Set (Fin n → ℝ) :=
  {t | ∀ r, t r ∈ Ioo (D.lo r 0 s) (D.hi r (Fin.last (k r)) s)}

/-- The box over a simplex consists of the times inside the outer ends. -/
theorem mem_box_grid {q : (Fin n → ℝ) × Canon.TopologicalSimplex l} :
    q ∈ (D.grid g).box ↔ q.1 ∈ D.span (g q.2) :=
  Iff.rfl

/-- A grid pulled back along a map of parameters. -/
def comap {Q : Type*} [TopologicalSpace Q] (φ : C(Q, P)) : MovingGrid Q k where
  lo r j := (D.lo r j).comp φ
  hi r j := (D.hi r j).comp φ
  lo_lt_hi r j s := D.lo_lt_hi r j (φ s)
  monotone_lo r s := D.monotone_lo r (φ s)
  monotone_hi r s := D.monotone_hi r (φ s)

/-- Two grids over a space, mixed linearly over the product with an interval of parameters. -/
noncomputable def mix (D' : MovingGrid P k) : MovingGrid (P × unitInterval) k where
  lo r j := ⟨fun x ↦ (1 - (x.2 : ℝ)) * D.lo r j x.1 + (x.2 : ℝ) * D'.lo r j x.1, by fun_prop⟩
  hi r j := ⟨fun x ↦ (1 - (x.2 : ℝ)) * D.hi r j x.1 + (x.2 : ℝ) * D'.hi r j x.1, by fun_prop⟩
  lo_lt_hi r j x := by
    obtain ⟨s, t, ht₀, ht₁⟩ := x
    rcases ht₀.lt_or_eq with h | h
    · exact add_lt_add_of_le_of_lt
        (mul_le_mul_of_nonneg_left (D.lo_lt_hi r j s).le (sub_nonneg.2 ht₁))
        (mul_lt_mul_of_pos_left (D'.lo_lt_hi r j s) h)
    · simp [← h, D.lo_lt_hi r j s]
  monotone_lo r x i j h :=
    add_le_add (mul_le_mul_of_nonneg_left (D.monotone_lo r x.1 h) (sub_nonneg.2 x.2.2.2))
      (mul_le_mul_of_nonneg_left (D'.monotone_lo r x.1 h) x.2.2.1)
  monotone_hi r x i j h :=
    add_le_add (mul_le_mul_of_nonneg_left (D.monotone_hi r x.1 h) (sub_nonneg.2 x.2.2.2))
      (mul_le_mul_of_nonneg_left (D'.monotone_hi r x.1 h) x.2.2.1)

end MovingGrid

end CobordismLow
