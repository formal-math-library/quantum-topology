import Canon.Lemmas.CobordismSingularities.IntervalDatum

/-!
# Circles with a cone point as a link

For every `r` a datum of length two in dimension `n + 2` with one label in each codimension: the
link of codimension one is two points and the link of codimension two is `r` disjoint circles,
each with one marked point, at which it is the cone on the two points.  So for `r ≥ 1` a link is
itself singular, with exactly `r` singular points, and for odd `r` it is no union of intervals.

A circle is the part `x₀ ≥ 0` of the closed curve `coneRise x₀ ^ 2 + (2 x₁ - 1) ^ 2 = 1` in the
radial coordinate `x₀` and the first body coordinate, whose two lines over `|x₀| ≤ 1` meet at the
vertex, and the `r` copies are at the values `0, …, r - 1` of the second body coordinate.  Its
frame is that of the interval, so at the vertex the two branches have opposite second vectors.

## Main definitions

* `CobordismSingularities.markedCirclesDatum n r`: the datum.

## Main results

* `CobordismSingularities.markedCirclesDatum_singular`: the singular points of the link.
* `CobordismSingularities.markedCirclesDatum_regular`: the regular stratum is not empty.
* `CobordismSingularities.markedCirclesDatum_point_link`: the link at a singular point is not
  empty.
-/

open scoped ContDiff
open CategoryTheory Bundle HigherBord HigherCat

namespace CobordismSingularities

/-! ### The equations -/

/-- The polynomial whose roots are the places `0, …, r - 1` of the circles. -/
noncomputable def circlePlaces (r : ℕ) (x : ℝ) : ℝ := ∏ c ∈ Finset.range r, (x - (c : ℝ))

/-- The roots of the places are `0, …, r - 1`. -/
theorem circlePlaces_eq_zero_iff {r : ℕ} {x : ℝ} : circlePlaces r x = 0 ↔ ∃ c < r, x = (c : ℝ) := by
  simp [circlePlaces, Finset.prod_eq_zero_iff, sub_eq_zero]

/-- The places are smooth. -/
theorem contDiff_circlePlaces (r : ℕ) : ContDiff ℝ ∞ (circlePlaces r) :=
  contDiff_prod fun _ _ => contDiff_id.sub contDiff_const

/-- The places are simple roots. -/
theorem deriv_circlePlaces_ne_zero {r : ℕ} {x : ℝ} (h : circlePlaces r x = 0) :
    deriv (circlePlaces r) x ≠ 0 := by
  obtain ⟨c, hc, rfl⟩ := circlePlaces_eq_zero_iff.1 h
  classical
  have hsplit : circlePlaces r =
      fun x : ℝ => (x - (c : ℝ)) * ∏ d ∈ (Finset.range r).erase c, (x - (d : ℝ)) :=
    funext fun x => (Finset.mul_prod_erase _ _ (Finset.mem_range.2 hc)).symm
  have hQ : ContDiff ℝ ∞ fun x : ℝ => ∏ d ∈ (Finset.range r).erase c, (x - (d : ℝ)) :=
    contDiff_prod fun _ _ => contDiff_id.sub contDiff_const
  have hd : HasDerivAt (circlePlaces r)
      (∏ d ∈ (Finset.range r).erase c, ((c : ℝ) - (d : ℝ))) (c : ℝ) := by
    rw [hsplit]
    simpa using ((hasDerivAt_id' (c : ℝ)).sub_const (c : ℝ)).fun_mul
      ((hQ.differentiable (by simp)) (c : ℝ)).hasDerivAt
  rw [hd.deriv]
  refine Finset.prod_ne_zero_iff.2 fun d hd' => sub_ne_zero.2 ?_
  exact_mod_cast (Finset.ne_of_mem_erase hd').symm

/-- The change of coordinates from a circle to the interval. -/
def circleToInterval (v : Fin 3 → ℝ) : Fin 3 → ℝ := ![v 0, 0, 2 * v 1 - 1]

/-- The derivative of the change of coordinates. -/
def circleToIntervalLinear : (Fin 3 → ℝ) →ₗ[ℝ] Fin 3 → ℝ where
  toFun u := ![u 0, 0, 2 * u 1]
  map_add' u w := by
    funext i
    fin_cases i <;> simp [mul_add]
  map_smul' a u := by
    funext i
    fin_cases i <;> simp [mul_left_comm]

/-- The equations of the doubles of the circles. -/
noncomputable def circlesEquation (r : ℕ) (v : Fin 3 → ℝ) : Fin 2 → ℝ :=
  ![circlePlaces r (v 2), coneRise (v 0) ^ 2 + (2 * v 1 - 1) ^ 2 - 1]

/-- The equations of the marked points. -/
noncomputable def marksEquation (r : ℕ) (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![v 0, v 1, circlePlaces r (v 2)]

/-- A point is on a double at a place, over the closed curve. -/
theorem circlesEquation_eq_zero_iff {r : ℕ} {v : Fin 3 → ℝ} :
    circlesEquation r v = 0 ↔
      circlePlaces r (v 2) = 0 ∧ coneRise (v 0) ^ 2 + (2 * v 1 - 1) ^ 2 = 1 := by
  simp [circlesEquation, sub_eq_zero]

/-- A marked point is at a place, over the origin. -/
theorem marksEquation_eq_zero_iff {r : ℕ} {v : Fin 3 → ℝ} :
    marksEquation r v = 0 ↔ v 0 = 0 ∧ v 1 = 0 ∧ circlePlaces r (v 2) = 0 := by
  simp [marksEquation]

/-- A point of a double goes to a point of the double of the interval. -/
theorem intervalEquation_circleToInterval {r : ℕ} {v : Fin 3 → ℝ}
    (h : circlesEquation r v = 0) : intervalEquation (circleToInterval v) = 0 :=
  (intervalEquation_eq_zero_iff _).2 ⟨rfl, (circlesEquation_eq_zero_iff.1 h).2⟩

/-- The equations of the doubles are smooth. -/
theorem contDiff_circlesEquation (r : ℕ) : ContDiff ℝ ∞ (circlesEquation r) := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact (contDiff_circlePlaces r).comp (contDiff_apply ℝ ℝ 2)
  · exact (((contDiff_coneRise.comp (contDiff_apply ℝ ℝ 0)).pow 2).add
      (((contDiff_const.mul (contDiff_apply ℝ ℝ 1)).sub contDiff_const).pow 2)).sub contDiff_const

/-- The equations of the marked points are smooth. -/
theorem contDiff_marksEquation (r : ℕ) : ContDiff ℝ ∞ (marksEquation r) := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact contDiff_apply ℝ ℝ 0
  · exact contDiff_apply ℝ ℝ 1
  · exact (contDiff_circlePlaces r).comp (contDiff_apply ℝ ℝ 2)

/-- The derivative of the places along a line. -/
theorem hasDerivAt_circlePlaces_line (r : ℕ) (v u : Fin 3 → ℝ) :
    HasDerivAt (fun s : ℝ => circlePlaces r (v 2 + s * u 2))
      (deriv (circlePlaces r) (v 2) * u 2) 0 := by
  have h : HasDerivAt (circlePlaces r) (deriv (circlePlaces r) (v 2)) (v 2 + 0 * u 2) := by
    rw [zero_mul, add_zero]
    exact (((contDiff_circlePlaces r).differentiable (by simp)) (v 2)).hasDerivAt
  have hl : HasDerivAt (fun s : ℝ => v 2 + s * u 2) (u 2) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (u 2)).const_add (v 2)
  exact h.comp (0 : ℝ) hl

/-- The derivative of the equations of the doubles. -/
theorem fderiv_circlesEquation (r : ℕ) (v u : Fin 3 → ℝ) :
    fderiv ℝ (circlesEquation r) v u = ![deriv (circlePlaces r) (v 2) * u 2,
      2 * coneRise (v 0) * deriv coneRise (v 0) * u 0 + 2 * (2 * v 1 - 1) * (2 * u 1)] := by
  refine fderiv_apply_eq_of_forall_hasDerivAt_line
    ((contDiff_circlesEquation r).differentiable (by simp) v) fun i => ?_
  have hl : ∀ p, HasDerivAt (fun s : ℝ => v p + s * u p) (u p) 0 := fun p => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (u p)).const_add (v p)
  have hr : HasDerivAt (fun s : ℝ => coneRise (v 0 + s * u 0)) (deriv coneRise (v 0) * u 0) 0 := by
    have h : HasDerivAt coneRise (deriv coneRise (v 0)) (v 0 + 0 * u 0) := by
      rw [zero_mul, add_zero]
      exact ((contDiff_coneRise.differentiable (by simp)) (v 0)).hasDerivAt
    exact h.comp (0 : ℝ) (hl 0)
  fin_cases i
  · simpa [circlesEquation] using hasDerivAt_circlePlaces_line r v u
  · have hy : HasDerivAt (fun s : ℝ => 2 * (v 1 + s * u 1) - 1) (2 * u 1) 0 :=
      ((hl 1).const_mul 2).sub_const 1
    have h : HasDerivAt (fun s : ℝ => coneRise (v 0 + s * u 0) ^ 2 +
          (2 * (v 1 + s * u 1) - 1) ^ 2 - 1)
        (2 * coneRise (v 0) * deriv coneRise (v 0) * u 0 + 2 * (2 * v 1 - 1) * (2 * u 1)) 0 :=
      (((hr.pow 2).add (hy.pow 2)).sub_const 1).congr_deriv (by simp; ring)
    simpa [circlesEquation] using h

/-- The derivative of the equations of the marked points. -/
theorem fderiv_marksEquation (r : ℕ) (v u : Fin 3 → ℝ) :
    fderiv ℝ (marksEquation r) v u = ![u 0, u 1, deriv (circlePlaces r) (v 2) * u 2] := by
  refine fderiv_apply_eq_of_forall_hasDerivAt_line
    ((contDiff_marksEquation r).differentiable (by simp) v) fun i => ?_
  have hl : ∀ p, HasDerivAt (fun s : ℝ => v p + s * u p) (u p) 0 := fun p => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (u p)).const_add (v p)
  fin_cases i
  · simpa [marksEquation] using hl 0
  · simpa [marksEquation] using hl 1
  · simpa [marksEquation] using hasDerivAt_circlePlaces_line r v u

/-- The derivative of the equations of the doubles is surjective on them. -/
theorem surjective_fderiv_circlesEquation (r : ℕ) (v : Fin 3 → ℝ) (h : circlesEquation r v = 0) :
    Function.Surjective (fderiv ℝ (circlesEquation r) v) := by
  intro y
  obtain ⟨u, hu⟩ := surjective_fderiv_intervalEquation (circleToInterval v)
    (intervalEquation_circleToInterval h) ![0, y 1]
  rw [fderiv_intervalEquation] at hu
  have hu1 : 2 * coneRise (v 0) * deriv coneRise (v 0) * u 0 + 2 * (2 * v 1 - 1) * u 2 = y 1 :=
    congrFun hu 1
  have hd := deriv_circlePlaces_ne_zero (circlesEquation_eq_zero_iff.1 h).1
  refine ⟨![u 0, u 2 / 2, y 0 / deriv (circlePlaces r) (v 2)], ?_⟩
  rw [fderiv_circlesEquation]
  funext i
  fin_cases i
  · simp [mul_div_cancel₀ _ hd]
  · simp
    linear_combination hu1

/-- The derivative of the equations of the marked points is surjective on them. -/
theorem surjective_fderiv_marksEquation (r : ℕ) (v : Fin 3 → ℝ) (h : marksEquation r v = 0) :
    Function.Surjective (fderiv ℝ (marksEquation r) v) := by
  intro y
  have hd := deriv_circlePlaces_ne_zero (marksEquation_eq_zero_iff.1 h).2.2
  refine ⟨![y 0, y 1, y 2 / deriv (circlePlaces r) (v 2)], ?_⟩
  rw [fderiv_marksEquation]
  funext i
  fin_cases i <;> simp [mul_div_cancel₀ _ hd]

/-- The doubles are bounded. -/
theorem isBounded_circlesEquation (r : ℕ) :
    Bornology.IsBounded (circlesEquation r ⁻¹' {0}) := by
  obtain ⟨R, hR⟩ := isBounded_intervalEquation.subset_closedBall 0
  refine (Metric.isBounded_closedBall (x := (0 : Fin 3 → ℝ))
    (r := |R| + r + 1)).subset fun v hv => ?_
  have hb : ‖circleToInterval v‖ ≤ R :=
    mem_closedBall_zero_iff.1 (hR (intervalEquation_circleToInterval hv))
  obtain ⟨c, hc, hv2⟩ := circlePlaces_eq_zero_iff.1 (circlesEquation_eq_zero_iff.1 hv).1
  have hcr : (c : ℝ) ≤ r := by exact_mod_cast hc.le
  have h0 : |v 0| ≤ R := (norm_le_pi_norm (circleToInterval v) 0).trans hb
  have h1 : |2 * v 1 - 1| ≤ R := (norm_le_pi_norm (circleToInterval v) 2).trans hb
  have hR0 : R ≤ |R| := le_abs_self R
  have hr0 : (0 : ℝ) ≤ r := r.cast_nonneg
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  fin_cases i
  · show |v 0| ≤ _
    linarith
  · show |v 1| ≤ _
    rw [abs_le] at h1 ⊢
    constructor <;> linarith
  · show |v 2| ≤ _
    rw [hv2, abs_of_nonneg (Nat.cast_nonneg c)]
    linarith [abs_nonneg R]

/-- The marked points are bounded. -/
theorem isBounded_marksEquation (r : ℕ) : Bornology.IsBounded (marksEquation r ⁻¹' {0}) := by
  refine (isBounded_circlesEquation r).subset fun v hv => ?_
  obtain ⟨h0, h1, h2⟩ := marksEquation_eq_zero_iff.1 hv
  exact circlesEquation_eq_zero_iff.2 ⟨h2, by simp [h0, h1, coneRise_eq_zero]⟩

/-! ### The frames -/

/-- The frame of the doubles: that of the double of the interval. -/
noncomputable def circlesFrame (n : ℕ) (v : Fin 3 → ℝ) :
    (Fin 3 → ℝ) × (Fin (n + 2) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 2)) :=
  (intervalFrame n (circleToInterval v)).comp (circleToIntervalLinear.prodMap LinearMap.id)

/-- The frame of the marked points: the times after the first. -/
noncomputable def marksFrame (n : ℕ) (_ : Fin 3 → ℝ) :
    (Fin 3 → ℝ) × (Fin (n + 2) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  endFrame n ![0, 0, 1]

/-- The frame of the doubles is continuous. -/
theorem continuous_circlesFrame (n : ℕ) :
    Continuous fun q : (Fin 3 → ℝ) × ((Fin 3 → ℝ) × (Fin (n + 2) → ℝ)) =>
      circlesFrame n q.1 q.2 := by
  refine (continuous_intervalFrame n).comp
    (f := fun q : (Fin 3 → ℝ) × ((Fin 3 → ℝ) × (Fin (n + 2) → ℝ)) =>
      (circleToInterval q.1, (circleToIntervalLinear q.2.1, q.2.2)))
    (.prodMk ?_ (.prodMk ?_ continuous_snd.snd))
  · refine continuous_pi fun i => ?_
    fin_cases i <;> simp [circleToInterval] <;> fun_prop
  · exact circleToIntervalLinear.continuous_of_finiteDimensional.comp continuous_snd.fst

/-- The frame of the marked points is continuous. -/
theorem continuous_marksFrame (n : ℕ) :
    Continuous fun q : (Fin 3 → ℝ) × ((Fin 3 → ℝ) × (Fin (n + 2) → ℝ)) =>
      marksFrame n q.1 q.2 :=
  (continuous_endFrame n).comp (continuous_const.prodMk continuous_snd)

/-- The frame of the doubles is injective on their tangent spaces. -/
theorem circlesFrame_injective {n r : ℕ} {v : Fin 3 → ℝ} (hv : circlesEquation r v = 0)
    {u : (Fin 3 → ℝ) × (Fin (n + 2) → ℝ)} (hu : fderiv ℝ (circlesEquation r) v u.1 = 0)
    (hu0 : u.2 0 = 0) (h : circlesFrame n v u = 0) : u = 0 := by
  rw [fderiv_circlesEquation] at hu
  have hu' : 2 * coneRise (v 0) * deriv coneRise (v 0) * u.1 0 +
      2 * (2 * v 1 - 1) * (2 * u.1 1) = 0 := congrFun hu 1
  have h' : (circleToIntervalLinear u.1, u.2) = 0 := by
    refine intervalFrame_injective (intervalEquation_circleToInterval hv) ?_ hu0 h
    rw [fderiv_intervalEquation]
    funext i
    fin_cases i
    · rfl
    · exact hu'
  have hd := deriv_circlePlaces_ne_zero (circlesEquation_eq_zero_iff.1 hv).1
  refine Prod.ext (funext fun i => ?_) (congrArg Prod.snd h' :)
  fin_cases i
  · exact congrFun (congrArg Prod.fst h') 0
  · have := congrFun (congrArg Prod.fst h') 2
    simpa [circleToIntervalLinear] using this
  · exact (mul_eq_zero.1 (congrFun hu 0)).resolve_left hd

/-- The frame of the marked points is injective on their tangent spaces. -/
theorem marksFrame_injective {n r : ℕ} {v : Fin 3 → ℝ} (hv : marksEquation r v = 0)
    {u : (Fin 3 → ℝ) × (Fin (n + 2) → ℝ)} (hu : fderiv ℝ (marksEquation r) v u.1 = 0)
    (hu0 : u.2 0 = 0) (h : marksFrame n v u = 0) : u = 0 := by
  rw [fderiv_marksEquation] at hu
  have hd := deriv_circlePlaces_ne_zero (marksEquation_eq_zero_iff.1 hv).2.2
  have h' : ((0 : Fin 3 → ℝ), u.2) = 0 := by
    refine endFrame_injective (v := ![0, 0, 1]) ((endsEquation_eq_zero_iff _).2 (by simp))
      (map_zero _) hu0 ?_
    refine Eq.trans ?_ h
    ext q
    simp [marksFrame, endFrame]
  refine Prod.ext (funext fun i => ?_) (congrArg Prod.snd h' :)
  fin_cases i
  · exact congrFun hu 0
  · exact congrFun hu 1
  · exact (mul_eq_zero.1 (congrFun hu 2)).resolve_left hd

/-! ### The two points -/

/-- The sign of the second frame vector at the places `0` and `1`. -/
def branchSign (β : Fin 2) : ℝ := 2 * ((β : ℕ) : ℝ) - 1

/-- The frame of a branch: the coordinates, the second one negated at the place `0`. -/
noncomputable def branchFrame (n : ℕ) (β : Fin 2) :
    (Fin (n + 2) → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 2)) :=
  (LinearEquiv.piCongrRight fun d : Fin (n + 2) =>
    if β = 0 ∧ (d : ℕ) = 1 then LinearEquiv.neg ℝ else LinearEquiv.refl ℝ ℝ).trans
    (WithLp.linearEquiv 2 ℝ (Fin (n + 2) → ℝ)).symm

/-- The frame of a branch multiplies the second coordinate by its sign. -/
theorem branchFrame_apply (n : ℕ) (β : Fin 2) (v : Fin (n + 2) → ℝ) (d : Fin (n + 2)) :
    branchFrame n β v d = (if (d : ℕ) = 1 then branchSign β else 1) * v d := by
  fin_cases β <;> by_cases hd : (d : ℕ) = 1 <;> simp [branchFrame, branchSign, hd]; norm_num

/-- A branch as link of codimension one: the framed point at the place `β`. -/
noncomputable def branchGraphs (n : ℕ) (β : Fin 2) : Set (StratumGraph (n + 2) 0 PUnit 0) :=
  GraphInf.shift ((β : ℕ) : ℝ) '' (StrSimplex.box (linkIntervals (n + 2) 0)
    (WithTopology.toTopology ⊥ PUnit.unit) (branchFrame n β)).graphInf

/-- The triples of a branch. -/
theorem mem_branchGraphs {n : ℕ} {β : Fin 2} {z : StratumGraph (n + 2) 0 PUnit 0} :
    z ∈ branchGraphs n β ↔
      z.1.1.1 = shiftInf ((β : ℕ) : ℝ) 0 ∧ z.1.1.2 ∈ boxFamily (linkIntervals (n + 2) 0) ∧
        z.1.2.1 = shiftInf 0 0 ∧
          z.2 = ⟨WithTopology.toTopology ⊥ PUnit.unit, branchFrame n β z.1.2.2⟩ := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨h1, h2, h3, h4⟩ := (StrSimplex.mem_graphInf_box _ _ _ w).1 hw
    exact ⟨congrArg (shiftInf ((β : ℕ) : ℝ)) h1, h2, congrArg (shiftInf (0 : ℝ)) h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨(((0, z.1.1.2), (0, z.1.2.2)), z.2),
      (StrSimplex.mem_graphInf_box _ _ _ _).2 ⟨rfl, h2, rfl, h4⟩,
      Prod.ext (Prod.ext (Prod.ext h1.symm rfl) (Prod.ext h3.symm rfl)) rfl⟩

/-- The two branches are disjoint framed bordisms. -/
theorem isStratum_branchGraphs (n : ℕ) :
    IsStratum 0 (linkIntervals (n + 2) 0) (branchGraphs n) := by
  refine (isStratum_zero_iff _ _).2 ⟨⟨0 + 1, fun β => ?_⟩, fun β β' hne => ?_⟩
  · generalize hτ : StrSimplex.box (F := EuclideanSpace ℝ (Fin (n + 2)))
      (E := Trivial (WithDiscreteTopology PUnit) (EuclideanSpace ℝ (Fin (n + 2))))
      (linkIntervals (n + 2) 0) (WithTopology.toTopology ⊥ PUnit.unit) (branchFrame n β) = τ
    refine ⟨τ.shift ((β : ℕ) : ℝ), hτ ▸ rfl, ?_⟩
    rw [τ.graphInf_shift, branchGraphs, hτ]
  refine Set.disjoint_left.2 ?_
  rintro y ⟨z, hz, rfl⟩ ⟨z', hz', e⟩
  have h : z'.1.1.1 0 = z.1.1.1 0 := congrArg (fun w => w.1 0) e
  rw [(mem_branchGraphs.1 hz).1, (mem_branchGraphs.1 hz').1] at h
  exact hne (Fin.ext (Nat.cast_injective (R := ℝ) h).symm)

/-- The two points, as link of codimension one. -/
noncomputable def twoPointStrata (n : ℕ) : Set (StratumGraph (n + 2) 0 PUnit 0) :=
  ⋃ β : Fin 2, branchGraphs n β

/-! ### The datum -/

/-- The strata of the links: of codimension one two points, of codimension two `r` circles and
their marked points. -/
noncomputable def markedCirclesStrata (n r : ℕ) :
    ∀ (_ j : ℕ), Set (StratumGraph (n + 2) j PUnit 0)
  | 0, 0 => twoPointStrata n
  | 1, 0 => levelCylinderGraph (linkIntervals (n + 2) 1) (circlesEquation r) 1 PUnit.unit
      (circlesFrame n)
  | 1, 1 => levelCylinderGraph (linkIntervals (n + 2) 1) (marksEquation r) 0 PUnit.unit
      (marksFrame n)
  | _, _ => ∅

/-- The shape with two points and `r` marked circles as links. -/
noncomputable def markedCirclesShape (n r : ℕ) : SingularityShape (n + 2) 2 :=
  ⟨fun _ => PUnit, fun i _ j => markedCirclesStrata n r i j⟩

/-- The doubles are a stratum with one wall. -/
theorem isStratum_circles (n r : ℕ) :
    IsStratum 1 (linkIntervals (n + 2) 1) fun _ : Fin 1 => markedCirclesStrata n r 1 0 :=
  isStratum_levelCylinderGraph (contDiff_circlesEquation r) (surjective_fderiv_circlesEquation r)
    (isBounded_circlesEquation r) (halfFree_interval n) (by omega)
    (fun v hv p hp => by
      obtain rfl : p = 0 := Fin.ext (Nat.lt_one_iff.1 hp)
      obtain ⟨h1, h2⟩ := circlesEquation_eq_zero_iff.1 hv
      refine circlesEquation_eq_zero_iff.2 ⟨?_, ?_⟩
      · rw [Function.update_of_ne (by decide)]
        exact h1
      · rw [Function.update_self, Function.update_of_ne (by decide), coneRise_neg, neg_sq]
        exact h2)
    (continuous_circlesFrame n) fun _ hv _ h1 h2 h3 => circlesFrame_injective hv h1 h2 h3

/-- The marked points are a stratum without corners. -/
theorem isStratum_marks (n r : ℕ) :
    IsStratum 0 (linkIntervals (n + 2) 1) fun _ : Fin 1 => markedCirclesStrata n r 1 1 :=
  isStratum_levelCylinderGraph (contDiff_marksEquation r) (surjective_fderiv_marksEquation r)
    (isBounded_marksEquation r) (halfFree_interval n) (by omega)
    (fun _ _ p hp => absurd hp (Nat.not_lt_zero _))
    (continuous_marksFrame n) fun _ hv _ h1 h2 h3 => marksFrame_injective hv h1 h2 h3

/-- A radial coordinate and a place of a branch added to a point of the last coordinate alone,
after padding with zeros. -/
theorem single_add_linkEmb_branch (a c : ℝ) {v : Fin 3 → ℝ} (h0 : v 0 = 0) (h1 : v 1 = 0) :
    (Pi.single 0 a + linkEmb 1 0 (shiftInf c 0) + extendZero 3 v : ℕ → ℝ) =
      extendZero 3 ![a, c, v 2] := by
  have hinj : Function.Injective (linkCoord 1 0) := fun p q h => by
    simp only [linkCoord, linkBody, Nat.not_lt_zero, if_false, pow_zero, one_dvd, if_true,
      Nat.div_one, Nat.sub_zero, one_mul] at h
    omega
  funext p
  simp only [Pi.add_apply]
  have hne : ∀ q, linkCoord 1 0 q ≠ 0 ∧ linkCoord 1 0 q ≠ 2 := fun q => by
    simp only [linkCoord, linkBody, Nat.not_lt_zero, if_false, pow_zero, one_dvd, if_true,
      Nat.div_one, Nat.sub_zero, one_mul]
    omega
  match p with
  | 0 =>
    rw [linkEmb, Function.extend_apply' _ _ _ (fun ⟨q, hq⟩ => (hne q).1 hq)]
    simp [extendZero, h0]
  | 1 =>
    have e : linkEmb 1 0 (shiftInf c 0) 1 = c := hinj.extend_apply _ _ 0
    rw [e]
    simp [extendZero, h1]
  | 2 =>
    rw [linkEmb, Function.extend_apply' _ _ _ (fun ⟨q, hq⟩ => (hne q).2 hq)]
    simp [extendZero]
  | p + 3 =>
    have e : linkEmb 1 0 (shiftInf c 0) (p + 3) = 0 := by
      by_cases hq : ∃ q, linkCoord 1 0 q = p + 3
      · obtain ⟨q, hq⟩ := hq
        rw [linkEmb, ← hq, hinj.extend_apply]
        match q with
        | 0 => simp [linkCoord, linkBody] at hq
        | q + 1 => rfl
      · rw [linkEmb, Function.extend_apply' _ _ _ hq]
        rfl
    rw [e]
    simp [extendZero]

/-- Near its marked points the link is exactly the cone on the two points over them: where the
radial coordinate is below `1`. -/
theorem mem_circles_iff_coneGraph (n r : ℕ)
    (z : ((markedCirclesShape n r).truncate 1 one_le_two).Graph 0 0)
    (hz : z.1.1.1 0 < 1) :
    z ∈ markedCirclesStrata n r 1 0 ↔
      z ∈ ((markedCirclesShape n r).truncate 1 one_le_two).coneGraph 0 0
        (markedCirclesStrata n r 1 1) := by
  constructor
  · rintro ⟨x, hx, hpos, u, hu, hu0, rfl⟩
    have hz' : x.1 0 < 1 := hz
    have hr : |x.1 0| < 1 := abs_lt.2 ⟨by linarith [hpos 0 Nat.zero_lt_one], hz'⟩
    obtain ⟨h1, h2⟩ := circlesEquation_eq_zero_iff.1 hx.2.1
    rw [coneRise_eq_zero hr.le] at h2
    rw [fderiv_circlesEquation, coneRise_eq_zero hr.le] at hu
    obtain ⟨β, hβ⟩ : ∃ β : Fin 2, x.1 1 = ((β : ℕ) : ℝ) := by
      have h3 : x.1 1 * (x.1 1 - 1) = 0 := by linear_combination h2 / 4
      rcases mul_eq_zero.1 h3 with h | h
      · exact ⟨0, by simp [h]⟩
      · exact ⟨1, by simp [sub_eq_zero.1 h]⟩
    have hy : (2 * x.1 1 - 1) * (2 * x.1 1 - 1) = 1 := by linear_combination h2
    have hu2 : u.1 2 = 0 :=
      (mul_eq_zero.1 (congrFun hu 0)).resolve_left (deriv_circlePlaces_ne_zero h1)
    have hu1 : u.1 1 = 0 := by
      have h4 : 2 * (2 * x.1 1 - 1) * (2 * u.1 1) = 0 := by simpa using congrFun hu 1
      linear_combination (2 * x.1 1 - 1) / 4 * h4 - u.1 1 * hy
    refine ⟨(((extendZero 3 ![0, 0, x.1 2], x.2), (extendZero 3 0, u.2)),
        ⟨WithTopology.toTopology ⊥ PUnit.unit, marksFrame n ![0, 0, x.1 2] (0, u.2)⟩),
      ⟨(![0, 0, x.1 2], x.2), ⟨hx.1, marksEquation_eq_zero_iff.2 ⟨rfl, rfl, h1⟩, hx.2.2⟩,
        fun p hp => absurd hp p.1.not_lt_zero, (0, u.2), map_zero _, hu0, rfl⟩, ?_⟩
    let te : Fin (n + 2) → ℝ := fun d => if (d : ℕ) = 0 then 7 / 8 else 1 / 2
    refine ⟨(((shiftInf ((β : ℕ) : ℝ) 0, (te, ExtSimplex.vertex 0)),
        (shiftInf 0 0, linkDirection (n + 2) 0 (u.1 0) (marksFrame n ![0, 0, x.1 2] (0, u.2)))),
        ⟨WithTopology.toTopology ⊥ PUnit.unit, branchFrame n β
          (linkDirection (n + 2) 0 (u.1 0) (marksFrame n ![0, 0, x.1 2] (0, u.2)))⟩),
      Set.mem_iUnion.2 ⟨β, mem_branchGraphs.2 ⟨rfl, ?_, rfl, rfl⟩⟩,
      x.1 0, u.1 0, hpos 0 Nat.zero_lt_one, ?_, ?_, rfl, ?_⟩
    · intro d
      simp only [linkIntervals, Nat.not_lt_zero, if_false]
      by_cases hd : (d : ℕ) = 0
      · simp only [hd, if_true, te]
        exact ⟨show (3 / 4 : ℝ) < 7 / 8 by norm_num, show (7 / 8 : ℝ) < 1 by norm_num⟩
      · simp only [hd, if_false, te]
        exact ⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩
    · refine Prod.ext ?_ rfl
      refine Eq.trans ?_ (single_add_linkEmb_branch (x.1 0) _ (v := ![0, 0, x.1 2]) rfl rfl).symm
      refine congrArg (extendZero 3) (funext fun i => ?_)
      fin_cases i <;> simp [hβ]
    · refine Prod.ext ?_ rfl
      refine Eq.trans ?_ (single_add_linkEmb_branch (u.1 0) _ (v := 0) rfl rfl).symm
      refine congrArg (extendZero 3) (funext fun i => ?_)
      fin_cases i <;> simp [hu1, hu2]
    · refine TotalSpace.ext rfl (heq_of_eq ?_)
      ext d
      show (circlesFrame n x.1 u : EuclideanSpace ℝ (Fin (n + 2))) d =
        branchFrame n β
          (linkDirection (n + 2) 0 (u.1 0) (marksFrame n ![0, 0, x.1 2] (0, u.2))) d
      rw [branchFrame_apply]
      have hs : coneRise (x.1 0) = 0 := coneRise_eq_zero hr.le
      rcases d with ⟨_ | _ | d, hd⟩
      · simp [circlesFrame, circleToInterval, circleToIntervalLinear, intervalFrame,
          linkDirection, hs]
        linear_combination u.1 0 * hy
      · simp [circlesFrame, circleToInterval, circleToIntervalLinear, intervalFrame,
          linkDirection, marksFrame, endFrame, branchSign, hs, hβ]
      · simp [circlesFrame, circleToInterval, circleToIntervalLinear, intervalFrame,
          linkDirection, marksFrame, endFrame]
  · rintro ⟨zS, ⟨x, hx, -, u, hu, hu0, rfl⟩, zE, hzE, a, b, ha, h1, h2, h3, h4⟩
    obtain ⟨β, hzE⟩ := Set.mem_iUnion.1 hzE
    obtain ⟨hE1, -, hE3, hE4⟩ := mem_branchGraphs.1 hzE
    obtain ⟨hx0, hx1, hx2⟩ := marksEquation_eq_zero_iff.1 hx.2.1
    rw [fderiv_marksEquation] at hu
    have hu0' : u.1 0 = 0 := congrFun hu 0
    have hu1 : u.1 1 = 0 := congrFun hu 1
    have hu2 : u.1 2 = 0 :=
      (mul_eq_zero.1 (congrFun hu 2)).resolve_left (deriv_circlePlaces_ne_zero hx2)
    have hp1 : z.1.1.1 = extendZero 3 ![a, ((β : ℕ) : ℝ), x.1 2] := by
      rw [congrArg Prod.fst h1, hE1]
      exact single_add_linkEmb_branch a _ hx0 hx1
    have hp2 : z.1.2.1 = extendZero 3 ![b, 0, 0] := by
      rw [congrArg Prod.fst h2, hE3]
      refine (single_add_linkEmb_branch b 0 (v := u.1) hu0' hu1).trans ?_
      rw [hu2]
    have ha1 : a < 1 := by
      rw [hp1] at hz
      simpa [extendZero] using hz
    have hs : coneRise a = 0 := coneRise_eq_zero (abs_le.2 ⟨by linarith, ha1.le⟩)
    have hsq : (2 * ((β : ℕ) : ℝ) - 1) ^ 2 = 1 := by fin_cases β <;> norm_num
    refine ⟨(![a, ((β : ℕ) : ℝ), x.1 2], x.2),
      ⟨hx.1, circlesEquation_eq_zero_iff.2 ⟨hx2, by simp [hs, hsq]⟩, hx.2.2⟩, ?_,
      (![b, 0, 0], u.2), ?_, hu0, ?_⟩
    · intro p hp
      obtain rfl : p = 0 := Fin.ext (Nat.lt_one_iff.1 hp)
      simpa using ha
    · rw [fderiv_circlesEquation]
      funext i
      fin_cases i <;> simp [hs]
    refine Prod.ext (Prod.ext (Prod.ext hp1 (congrArg (fun y : TotalInf (n + 2) 0 => y.2) h1 :))
      (Prod.ext hp2 (congrArg (fun y : (ℕ → ℝ) × (Fin (n + 2) → ℝ) => y.2) h2 :))) ?_
    rw [h4, hE4, h3]
    refine TotalSpace.ext rfl (heq_of_eq ?_)
    ext d
    show branchFrame n β (linkDirection (n + 2) 0 b (marksFrame n x.1 u)) d =
      (circlesFrame n ![a, ((β : ℕ) : ℝ), x.1 2] (![b, 0, 0], u.2) :
        EuclideanSpace ℝ (Fin (n + 2))) d
    rw [branchFrame_apply]
    rcases d with ⟨_ | _ | d, hd⟩
    · simp [circlesFrame, circleToInterval, circleToIntervalLinear, intervalFrame, linkDirection,
        hs]
      linear_combination -b * hsq
    · simp [circlesFrame, circleToInterval, circleToIntervalLinear, intervalFrame, linkDirection,
        marksFrame, endFrame, branchSign, hs]
    · simp [circlesFrame, circleToInterval, circleToIntervalLinear, intervalFrame, linkDirection,
        marksFrame, endFrame]

/-- The two points and the marked circles are links. -/
theorem isLink_markedCirclesShape (n r : ℕ) (i : Fin 2)
    (x : (markedCirclesShape n r).Label i.succ) : (markedCirclesShape n r).IsLink i x := by
  induction i using Fin.cases with
  | zero =>
    have h := (isStratum_branchGraphs n).gamma (m' := 1) ![0, 1, 1]
    refine ⟨⟨fun j => ?_, SingularityShape.hasCones_zero _ _ _⟩, fun j z hz => ?_⟩
    · have e : (fun b : Fin 1 => ⋃ β : Fin 2, ⋃ (_ : (![0, 1, 1] : Fin 3 → Fin 2) β.succ = b.succ),
          branchGraphs n β) = fun _ => twoPointStrata n := funext fun b => by
        obtain rfl : b = 0 := Fin.eq_zero b
        refine Set.iUnion_congr fun β => ?_
        fin_cases β <;> simp
      obtain rfl : j = 0 := Fin.eq_zero (j : Fin 1)
      exact e ▸ h
    · obtain rfl : j = 0 := Fin.eq_zero (j : Fin 1)
      obtain ⟨β, hβ⟩ := Set.mem_iUnion.1 hz
      obtain ⟨h1, -, h3, h4⟩ := mem_branchGraphs.1 hβ
      exact ⟨fun d hd => absurd hd (Nat.not_lt_zero _),
        fun t _ ht => Set.mem_iUnion.2 ⟨β, mem_branchGraphs.2 ⟨h1, ht, h3, h4⟩⟩⟩
  | succ i =>
    obtain rfl : i = 0 := Fin.eq_zero i
    refine ⟨⟨fun j => ?_, fun j β z hz p hp => ?_, fun i j β => ?_⟩, fun j z hz => ?_⟩
    · match j with
      | ⟨0, _⟩ => exact isStratum_circles n r
      | ⟨1, _⟩ => exact isStratum_marks n r
    · match j with
      | ⟨0, _⟩ =>
        refine absurd ?_ hp
        exact (lt_or_ge p 1).imp id fun h => ⟨h, one_dvd _⟩
      | ⟨1, _⟩ =>
        obtain ⟨y, hy, -, u, hu, -, rfl⟩ := hz
        obtain ⟨hy0, hy1, -⟩ := marksEquation_eq_zero_iff.1 hy.2.1
        rw [fderiv_marksEquation] at hu
        show extendZero 3 y.1 p = 0 ∧ extendZero 3 u.1 p = 0
        match p with
        | 0 =>
          exact ⟨by simp [extendZero, hy0], by
            simpa [extendZero] using congrFun hu 0⟩
        | 1 =>
          exact ⟨by simp [extendZero, hy1], by
            simpa [extendZero] using congrFun hu 1⟩
        | 2 => exact absurd (Or.inr ⟨Nat.le_succ 1, dvd_refl 2⟩) hp
        | p + 3 => simp [extendZero]
    · obtain rfl : i = (0 : Fin 1) := Fin.eq_zero (i : Fin 1)
      obtain rfl : j = 0 := Fin.eq_zero (j : Fin 1)
      exact ⟨fun _ => 1, continuousOn_const, fun _ _ => one_pos,
        mem_circles_iff_coneGraph n r⟩
    · match j with
      | ⟨0, _⟩ =>
        obtain ⟨h0, h1, h2⟩ := levelCylinderGraph_translate hz
        exact ⟨fun d hd => by
          obtain rfl : d = 0 := Fin.ext (Nat.lt_one_iff.1 hd)
          exact ⟨h0, h1⟩, fun t ht hb => h2 t ((ht 0 Nat.zero_lt_one).trans h0) hb⟩
      | ⟨1, _⟩ =>
        obtain ⟨h0, h1, h2⟩ := levelCylinderGraph_translate hz
        exact ⟨fun d hd => by
          obtain rfl : d = 0 := Fin.ext (Nat.lt_one_iff.1 hd)
          exact ⟨h0, h1⟩, fun t ht hb => h2 t ((ht 0 Nat.zero_lt_one).trans h0) hb⟩

/-- The datum of length two in dimension `n + 2` with two points as link of codimension one and
`r` circles with one marked point each as link of codimension two. -/
noncomputable def markedCirclesDatum (n r : ℕ) : SingularityDatum (n + 2) 2 where
  length_le := Nat.le_add_left 2 n
  Label := (markedCirclesShape n r).Label
  link := (markedCirclesShape n r).link
  isLink := isLink_markedCirclesShape n r

/-- The singular stratum of the link is at exactly the points with second body coordinate
`0, …, r - 1` and the other coordinates `0`. -/
theorem markedCirclesDatum_singular (n r : ℕ)
    (x : (markedCirclesDatum n r).Label (Fin.succ 1)) :
    (fun z => z.1.1.1) '' (markedCirclesDatum n r).link 1 x 1 =
      (fun c : ℕ => extendZero 3 ![0, 0, (c : ℝ)]) '' Set.Iio r := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨z, ⟨y, hy, -, u, -, -, rfl⟩, rfl⟩
    obtain ⟨h0, h1, h2⟩ := marksEquation_eq_zero_iff.1 hy.2.1
    obtain ⟨c, hc, h2⟩ := circlePlaces_eq_zero_iff.1 h2
    refine ⟨c, hc, ?_⟩
    refine congrArg (extendZero 3) (funext fun i => ?_)
    fin_cases i <;> simp [h0, h1, h2]
  · rintro _ ⟨c, hc, rfl⟩
    obtain ⟨t, ht, hbox⟩ := exists_time_interval n
    exact ⟨_, ⟨(![0, 0, (c : ℝ)], (t, ExtSimplex.vertex 0)),
      ⟨hbox, marksEquation_eq_zero_iff.2 ⟨rfl, rfl, circlePlaces_eq_zero_iff.2 ⟨c, hc, rfl⟩⟩, ht⟩,
      fun p hp => absurd hp p.1.not_lt_zero, 0, map_zero _, rfl, rfl⟩, rfl⟩

/-- For `r ≥ 1` the regular stratum of the link is not empty. -/
theorem markedCirclesDatum_regular (n r : ℕ) (hr : 0 < r)
    (x : (markedCirclesDatum n r).Label (Fin.succ 1)) :
    ((markedCirclesDatum n r).link 1 x 0).Nonempty := by
  obtain ⟨t, ht, hbox⟩ := exists_time_interval n
  exact ⟨_, ⟨(![0, 1, 0], (t, ExtSimplex.vertex 0)),
    ⟨hbox, circlesEquation_eq_zero_iff.2
      ⟨circlePlaces_eq_zero_iff.2 ⟨0, hr, by simp⟩, by simp [coneRise_eq_zero]; norm_num⟩, ht⟩,
    fun p hp => by
      obtain rfl : p = 0 := Fin.ext (Nat.lt_one_iff.1 hp)
      simp,
    0, map_zero _, rfl, rfl⟩⟩

/-- The link at the label of a singular point of the link is not empty. -/
theorem markedCirclesDatum_point_link (n r : ℕ)
    (x : (markedCirclesDatum n r).Label (Fin.succ 0)) :
    ((markedCirclesDatum n r).link 0 x 0).Nonempty := by
  let te : Fin (n + 2) → ℝ := fun d => if (d : ℕ) = 0 then 7 / 8 else 1 / 2
  refine ⟨(((shiftInf (((0 : Fin 2) : ℕ) : ℝ) 0, (te, ExtSimplex.vertex 0)), (shiftInf 0 0, 0)),
    ⟨WithTopology.toTopology ⊥ PUnit.unit, branchFrame n 0 0⟩),
    Set.mem_iUnion.2 ⟨0, mem_branchGraphs.2 ⟨rfl, fun d => ?_, rfl, rfl⟩⟩⟩
  simp only [linkIntervals, Nat.not_lt_zero, if_false]
  by_cases hd : (d : ℕ) = 0
  · simp only [hd, if_true, te]
    exact ⟨show (3 / 4 : ℝ) < 7 / 8 by norm_num, show (7 / 8 : ℝ) < 1 by norm_num⟩
  · simp only [hd, if_false, te]
    exact ⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩

end CobordismSingularities
