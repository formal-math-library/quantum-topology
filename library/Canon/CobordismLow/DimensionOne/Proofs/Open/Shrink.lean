import Canon.CobordismLow.DimensionOne.Proofs.Open.BallGrid
import Canon.CobordismLow.DimensionOne.Proofs.Open.Restrict
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.EdgeParam

/-!
# Shrinking the intervals of open families to small intervals about spread centres

The intervals of a family move linearly into small intervals of one radius about centres which
are the middles spread apart in the order of the intervals.  The centres and the radius are
natural in the parameter, so restriction along this path is a homotopy of the space of open
families from the identity.  The radius carries a factor in `(0, 1]`, so that two cuttings can be
nested in one another about the same centres.

## Main definitions

* `CobordismLow.DimensionOne.shrunkData`: the spread centres and the small radius.
* `CobordismLow.DimensionOne.shrinkGrid`: the path of grids.
* `CobordismLow.DimensionOne.shrinkHomotopy`: the homotopy, from the identity to `shrunkMap`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Canon.Bordism

namespace CobordismLow.DimensionOne

section Data

variable {k l : ℕ} (F : IntervalFamily k l)

/-- The least half length of an interval. -/
noncomputable def minHalfLength (s : Canon.TopologicalSimplex l) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun j ↦ (F.hi j s - F.lo j s) / 2

/-- The least half length is positive. -/
theorem minHalfLength_pos (s : Canon.TopologicalSimplex l) : 0 < minHalfLength F s :=
  (Finset.lt_inf'_iff _).2 fun j _ ↦ by linarith [F.lo_lt_hi j s]

/-- The least half length is at most each of them. -/
theorem minHalfLength_le (j : Fin (k + 1)) (s : Canon.TopologicalSimplex l) :
    minHalfLength F s ≤ (F.hi j s - F.lo j s) / 2 :=
  Finset.inf'_le _ (Finset.mem_univ j)

/-- The least half length is continuous. -/
theorem continuous_minHalfLength : Continuous (minHalfLength F) :=
  Continuous.finset_inf'_apply _ fun j _ ↦
    ((F.continuous_hi j).sub (F.continuous_lo j)).div_const 2

/-- The step by which consecutive middles are spread. -/
noncomputable def spread (s : Canon.TopologicalSimplex l) : ℝ :=
  minHalfLength F s / (2 * (k + 1))

/-- The step is positive. -/
theorem spread_pos (s : Canon.TopologicalSimplex l) : 0 < spread F s :=
  div_pos (minHalfLength_pos F s) (by positivity)

/-- The middle of an interval moved by its number of steps. -/
noncomputable def shiftedCentre (j : Fin (k + 1)) : C(Canon.TopologicalSimplex l, ℝ) where
  toFun s := F.midTime j s + spread F s * (j : ℕ)
  continuous_toFun := by
    have := F.continuous_lo j
    have := F.continuous_hi j
    have := continuous_minHalfLength F
    unfold IntervalFamily.midTime spread
    fun_prop

/-- The spread centres are apart by at least the steps between them. -/
theorem shiftedCentre_gap {j j' : Fin (k + 1)} (h : j < j') (s : Canon.TopologicalSimplex l) :
    shiftedCentre F j s + spread F s ≤ shiftedCentre F j' s := by
  have hlo := F.monotone_lo s h.le
  have hhi := F.monotone_hi s h.le
  have hj : ((j : ℕ) : ℝ) + 1 ≤ ((j' : ℕ) : ℝ) := by exact_mod_cast h
  have := mul_le_mul_of_nonneg_left hj (spread_pos F s).le
  simp only [shiftedCentre, ContinuousMap.coe_mk, IntervalFamily.midTime] at *
  linarith

/-- The spread centres increase strictly. -/
theorem strictMono_shiftedCentre (s : Canon.TopologicalSimplex l) :
    StrictMono fun j ↦ shiftedCentre F j s :=
  fun _ _ h ↦ lt_of_lt_of_le (lt_add_of_pos_right _ (spread_pos F s)) (shiftedCentre_gap F h s)

/-- A fourth of the step times a factor, as a radius. -/
noncomputable def shrunkRadius (r : Ioc (0 : ℝ) 1) : C(Canon.TopologicalSimplex l, ℝ) where
  toFun s := r * (spread F s / 4)
  continuous_toFun :=
    continuous_const.mul (((continuous_minHalfLength F).div_const _).div_const _)

/-- The radius is positive. -/
theorem shrunkRadius_pos (r : Ioc (0 : ℝ) 1) (s : Canon.TopologicalSimplex l) :
    0 < shrunkRadius F r s :=
  mul_pos r.2.1 (div_pos (spread_pos F s) four_pos)

/-- The spread centres and the small radius. -/
noncomputable def shrunkData (r : Ioc (0 : ℝ) 1) :
    IntervalData (Canon.TopologicalSimplex l) k where
  centre := shiftedCentre F
  radius := shrunkRadius F r
  monotone_centre s := (strictMono_shiftedCentre F s).monotone
  radius_pos s := shrunkRadius_pos F r s

/-- Twice the radius about a spread centre stays inside the interval. -/
theorem shrunk_inside (r : Ioc (0 : ℝ) 1) (j : Fin (k + 1)) (s : Canon.TopologicalSimplex l) :
    F.lo j s < shiftedCentre F j s - 2 * shrunkRadius F r s ∧
      shiftedCentre F j s + 2 * shrunkRadius F r s < F.hi j s := by
  have := mul_le_mul_of_nonneg_right r.2.2 (div_pos (spread_pos F s) four_pos).le
  have hk : ((j : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.le_of_lt_succ j.2
  have hη := spread_pos F s
  have hμ : spread F s * (2 * ((k : ℝ) + 1)) = minHalfLength F s :=
    div_mul_cancel₀ _ (by positivity)
  have := minHalfLength_le F j s
  have := mul_le_mul_of_nonneg_left hk hη.le
  have := mul_nonneg hη.le (Nat.cast_nonneg (α := ℝ) (j : ℕ))
  change F.lo j s < F.midTime j s + spread F s * (j : ℕ) - 2 * (r * (spread F s / 4)) ∧
    F.midTime j s + spread F s * (j : ℕ) + 2 * (r * (spread F s / 4)) < F.hi j s
  rw [IntervalFamily.midTime]
  constructor <;> nlinarith

end Data

section Grid

variable {k : Fin 1 → ℕ} {l : ℕ} (r : Ioc (0 : ℝ) 1) (G : IntervalGrid k l)
  (u : C(Canon.TopologicalSimplex l, unitInterval))

/-- The intervals part of the way to the small intervals about the spread centres. -/
noncomputable def shrinkFamily {k : ℕ} (F : IntervalFamily k l) : IntervalFamily k l where
  lo j s := (1 - (u s : ℝ)) * F.lo j s +
    (u s : ℝ) * (shiftedCentre F j s - shrunkRadius F r s)
  hi j s := (1 - (u s : ℝ)) * F.hi j s +
    (u s : ℝ) * (shiftedCentre F j s + shrunkRadius F r s)
  continuous_lo j := by have := F.continuous_lo j; fun_prop
  continuous_hi j := by have := F.continuous_hi j; fun_prop
  lo_lt_hi j s := by
    have h₁ := F.lo_lt_hi j s
    have h₂ := shrunkRadius_pos F r s
    rcases (u s).2.1.eq_or_lt with h | h
    · rw [← h]; linarith
    · nlinarith [mul_le_mul_of_nonneg_left h₁.le (sub_nonneg.2 (u s).2.2), mul_pos h h₂]
  monotone_lo s j j' h := by
    have h₁ := mul_le_mul_of_nonneg_left (F.monotone_lo s h) (sub_nonneg.2 (u s).2.2)
    have h₂ := mul_le_mul_of_nonneg_left ((strictMono_shiftedCentre F s).monotone h) (u s).2.1
    simp only [mul_sub] at *
    linarith
  monotone_hi s j j' h := by
    have h₁ := mul_le_mul_of_nonneg_left (F.monotone_hi s h) (sub_nonneg.2 (u s).2.2)
    have h₂ := mul_le_mul_of_nonneg_left ((strictMono_shiftedCentre F s).monotone h) (u s).2.1
    simp only [mul_add] at *
    linarith

/-- The path of grids from a grid to the small intervals about spread centres. -/
noncomputable def shrinkGrid : IntervalGrid k l := fun i ↦ shrinkFamily r u (G i)

/-- The path of grids stays inside the grid. -/
theorem refines_shrinkGrid : (shrinkGrid r G u).Refines G (ContinuousMap.id _) := fun i j s ↦ by
  obtain ⟨h₁, h₂⟩ := shrunk_inside (G i) r j s
  have hr := shrunkRadius_pos (G i) r s
  refine ⟨j, ?_, ?_⟩ <;> simp only [shrinkGrid, shrinkFamily, ContinuousMap.id_apply] <;>
    nlinarith [(u s).2.1, (u s).2.2]

/-- The path starts at the grid. -/
theorem shrinkGrid_of_eq_zero (hu : ∀ s, (u s : ℝ) = 0) : shrinkGrid r G u = G := by
  funext i
  ext j s <;> simp [shrinkGrid, shrinkFamily, hu]

/-- The path ends at the grid about the spread centres. -/
theorem shrinkGrid_of_eq_one (hu : ∀ s, (u s : ℝ) = 1) :
    shrinkGrid r G u = (shrunkData (G 0) r).grid (k := k) (ContinuousMap.id _) := by
  funext i
  obtain rfl : i = 0 := Fin.fin_one_eq_zero i
  ext j s <;> simp [shrinkGrid, shrinkFamily, shrunkData, hu]

end Grid

section Map

variable {d : Index} (r : Ioc (0 : ℝ) 1)

/-- A family cut along the path of grids. -/
noncomputable def shrinkSimplex {L : SimplexCategoryᵒᵖ} (x : (openBord.obj d).obj L)
    (u : C(Canon.TopologicalSimplex L.unop.len, unitInterval)) : (openBord.obj d).obj L :=
  ⟨restrictFramed x.1 (ContinuousMap.id _) (shrinkGrid r x.1.family.intervals u)
      (refines_shrinkGrid r _ u),
    x.2.restrictFramed _⟩

/-- Cutting along the path is natural in the parameter. -/
theorem map_shrinkSimplex {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (x : (openBord.obj d).obj L)
    (u : C(Canon.TopologicalSimplex L.unop.len, unitInterval)) :
    (openBord.obj d).map f (shrinkSimplex r x u) =
      shrinkSimplex r ((openBord.obj d).map f x)
        (u.comp (Canon.TopologicalSimplex.map f.unop)) := by
  refine Subtype.ext ?_
  refine (reindex_restrictFramed x.1 _ _ (refines_shrinkGrid r _ u) f.unop ?_).trans ?_
  · exact fun i j s ↦ refines_shrinkGrid r x.1.family.intervals u i j _
  · exact (restrictFramed_reindex (ContinuousMap.id _) _ x.1 f.unop
      (refines_shrinkGrid r _ (u.comp (Canon.TopologicalSimplex.map f.unop))) fun i j s ↦
        refines_shrinkGrid r x.1.family.intervals u i j
          (Canon.TopologicalSimplex.map f.unop s)).symm

/-- Cutting by an unchanged grid changes nothing. -/
theorem shrinkSimplex_of_eq_zero {L : SimplexCategoryᵒᵖ} (x : (openBord.obj d).obj L)
    {u : C(Canon.TopologicalSimplex L.unop.len, unitInterval)} (hu : ∀ s, (u s : ℝ) = 0) :
    shrinkSimplex r x u = x := by
  refine Subtype.ext (StructuredFamily.eq_of_vec_eq (BordismFamily.ext
    (shrinkGrid_of_eq_zero r _ u hu) (funext fun β ↦ Set.ext fun p ↦ ⟨fun hp ↦ hp.2, fun hp ↦ ?_⟩))
    fun p hp hp' ↦ rfl)
  refine ⟨?_, hp⟩
  rw [shrinkGrid_of_eq_zero r _ u hu]
  exact (x.1.family.isBordismFamily β).mem_box _ hp

/-- Cutting an open family to the small intervals about its spread centres. -/
noncomputable def shrunkMap (d : Index) (r : Ioc (0 : ℝ) 1) : openBord.obj d ⟶ openBord.obj d where
  app _ := ↾fun x ↦ shrinkSimplex r x (ContinuousMap.const _ 1)
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun x ↦
    (map_shrinkSimplex r f x (ContinuousMap.const _ 1)).symm

/-- The homotopy cutting open families along the paths of grids. -/
noncomputable def shrinkHomotopy (d : Index) (r : Ioc (0 : ℝ) 1) :
    openBord.obj d ⊗ Δ[1] ⟶ openBord.obj d where
  app _ := ↾fun x ↦ shrinkSimplex r x.1 (edgeParam x.2)
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun x ↦ by
    refine Eq.trans ?_ (map_shrinkSimplex r f x.1 (edgeParam x.2)).symm
    change shrinkSimplex r _ (edgeParam ((Δ[1] : SSet.{0}).map f x.2)) = _
    rw [edgeParam_map]
    rfl

/-- The homotopy starts at the identity. -/
theorem ι₀_shrinkHomotopy (d : Index) (r : Ioc (0 : ℝ) 1) :
    SSet.ι₀ ≫ shrinkHomotopy d r = 𝟙 (openBord.obj d) :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦
    shrinkSimplex_of_eq_zero r x fun s ↦ edgeParam_ι₀ x s

/-- The homotopy ends at the cutting to small intervals. -/
theorem ι₁_shrinkHomotopy (d : Index) (r : Ioc (0 : ℝ) 1) :
    SSet.ι₁ ≫ shrinkHomotopy d r = shrunkMap d r :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦
    congrArg (shrinkSimplex r x) (ContinuousMap.ext fun s ↦ Subtype.ext (edgeParam_ι₁ x s))

/-- The grid of a family cut to small intervals. -/
theorem intervals_shrunkMap {L : SimplexCategoryᵒᵖ} (x : (openBord.obj d).obj L) :
    ((shrunkMap d r).app L x).1.family.intervals =
      (shrunkData (x.1.family.intervals 0) r).grid (ContinuousMap.id _) :=
  shrinkGrid_of_eq_one r _ _ fun _ ↦ rfl

/-- The parts of a family cut to small intervals. -/
theorem mem_part_shrunkMap {L : SimplexCategoryᵒᵖ} (x : (openBord.obj d).obj L) (β : Fin d.1)
    (p : Point 1 L.unop.len) : p ∈ ((shrunkMap d r).app L x).1.family.part β ↔
      timeParam p ∈
        ((shrunkData (x.1.family.intervals 0) r).grid
          (k := fun i ↦ (d.2.unop i).len) (ContinuousMap.id _)).box ∧
        p ∈ x.1.family.part β := by
  rw [← intervals_shrunkMap r x]
  exact Iff.rfl

end Map

end CobordismLow.DimensionOne
