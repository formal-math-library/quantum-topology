import Canon.Lemmas.ComplementaryLemmas.LinearSphere.MapCocycle
import Canon.Lemmas.ComplementaryLemmas.MultiCocycle.Weights

/-!
# The loop in the linear combinations of points of the circle

The points of the circle form a loop in the space of linear combinations. Its cocycle on the unit
interval is the coboundary of a function with the value `0` at `0` and `1` at `1`.

## Main definitions and results

* `ComplementaryLemmas.LinearSphere.loop`: the loop.
* `ComplementaryLemmas.LinearSphere.exists_coboundary_eq_loop`: the function.
-/

open AlgebraicTopology CategoryTheory Opposite Simplicial SymmetricSpectrum
open scoped unitInterval

noncomputable section

namespace ComplementaryLemmas.LinearSphere

open MultiCocycle

variable (R : Type) [CommRing R]

/-- The loop of the points of the circle. -/
def loop : C(I, LinearSphere R 1) :=
  ⟨fun t => (OrthogonalSpectrum.reducedLinearization R).σ 0 1 1 rfl (LinearSphereRing.one R)
    (circleCoord.1 t), by
      have h := ((OrthogonalSpectrum.reducedLinearization R).continuous_σ 0 1 1 rfl).uncurry_left
        (LinearSphereRing.one R)
      exact h.comp circleCoord.1.continuous⟩

variable {R} in
/-- The loop is zero at its ends. -/
theorem loop_eq_base {t : I} (h : t = 0 ∨ t = 1) :
    loop R t = (OrthogonalSpectrum.reducedLinearization R).base 1 := by
  refine Eq.trans (congrArg ((OrthogonalSpectrum.reducedLinearization R).σ 0 1 1 rfl _) ?_)
    ((OrthogonalSpectrum.reducedLinearization R).σ_infty 0 1 1 rfl (LinearSphereRing.one R))
  rcases h with rfl | rfl
  exacts [circleCoord.2.1, circleCoord.2.2]

/-- The path from `0` to `1`, as a singular simplex of the interval. -/
def path : C(stdSimplex ℝ (Fin 2), I) :=
  ⟨fun t => weightPlace t 1, (continuous_upperWeight 1).subtype_mk _⟩

/-- Along the path from `0` to `1` the loop is the singular simplex of a multicocycle. -/
theorem loop_comp_path : (loop R).comp path =
    pointMap (n := 1) (N := 1) (separate (fun _ => 1) (1 : R)) := by
  classical
  refine ContinuousMap.ext fun t => LinearSphere.ext fun x => ?_
  refine Eq.trans ?_ (coeff_point_separate (u := fun _ => weightPlace t 1) (fun _ => rfl) 1 x).symm
  refine (LinearSphereRing.value_σ (n := 0) (m := 1) (k := 1) rfl (LinearSphereRing.one R)
    (circleCoord.1 (weightPlace t 1)) x).trans (if_congr ?_ (LinearSphereRing.value_one _) rfl)
  rw [cubeCollapse_eq_coe_iff, Fin.forall_fin_one, ← circleCoord_eq_iff]
  exact Eq.congr_right (congrArg OnePoint.some (funext fun _ => congrArg x (Subsingleton.elim _ _)))

/-- That multicocycle has the value `1` at the edge. -/
theorem steps_separate : steps (separate (fun _ : Fin 1 => (1 : Fin 2)) (1 : R)) = 1 := by
  simp [steps, separate]

/-- The value of a coboundary at an edge. -/
theorem coboundary_apply_one {S : SSet.{0}} (c : S _⦋0⦌ → R) (s : S _⦋1⦌) :
    SSet.coboundary c s = c (S.δ 0 s) - c (S.δ 1 s) := by
  simp [SSet.coboundary, Fin.sum_univ_two, sub_eq_add_neg]

/-- The inclusion of `0` in the interval is a homotopy equivalence. -/
theorem isHomotopyEquiv_zero :
    (ContinuousMap.const PUnit (0 : I)).IsHomotopyEquiv := by
  refine ⟨.const _ PUnit.unit, .refl _, ⟨⟨⟨fun p => p.1 * p.2, by fun_prop⟩, fun x => ?_,
    fun x => ?_⟩⟩⟩
  · exact zero_mul x
  · exact one_mul x

/-- The cocycle of the loop is the coboundary of a function with the value `0` at `0` and `1` at
`1`. -/
theorem exists_coboundary_eq_loop : ∃ φ : I → R, φ 0 = 0 ∧ φ 1 = 1 ∧
    SSet.coboundary (X := TopCat.toSSet.obj (TopCat.of I))
      (fun s => φ (TopCat.toSSetObjEquiv (TopCat.of I) _ s default)) =
        mapCocycle (X := TopCat.of I) (loop R) := by
  obtain ⟨w, hw⟩ := StableMappingClass.isCoboundary_of_pull
    (CobordismProgram.Realization.isWeakEquivalence_toSSet_map_of_isHomotopyEquiv
      (S := TopCat.of PUnit) (T := TopCat.of I) (TopCat.ofHom (.const PUnit (0 : I)))
      isHomotopyEquiv_zero)
    (coboundary_mapCocycle (X := TopCat.of I) (loop R)) (by
      rw [show SSet.pullCochain _ (mapCocycle (X := TopCat.of I) (loop R)) = 0 from
        funext fun s => mapCocycle_eq_zero fun _ => loop_eq_base (.inl rfl)]
      exact StableMappingClass.isCoboundary_zero)
  let pt (x : I) : (TopCat.toSSet.obj (TopCat.of I)) _⦋0⦌ :=
    (TopCat.toSSetObjEquiv (TopCat.of I) _).symm (.const _ x)
  have hpt (s : (TopCat.toSSet.obj (TopCat.of I)) _⦋0⦌) {x : I}
      (h : TopCat.toSSetObjEquiv (TopCat.of I) _ s default = x) : s = pt x :=
    (Equiv.eq_symm_apply _).2
      (ContinuousMap.ext fun t => (congrArg _ (Subsingleton.elim _ _)).trans h)
  refine ⟨fun x => w (pt x) - w (pt 0), sub_self _, ?_, ?_⟩
  · let q : (TopCat.toSSet.obj (TopCat.of I)) _⦋1⦌ :=
      (TopCat.toSSetObjEquiv (TopCat.of I) _).symm path
    have hq (i : Fin 2) {x : I} (hx : (stdSimplex.vertex (i.succAbove 0) : stdSimplex ℝ (Fin 2)) 1 =
        x) : (TopCat.toSSet.obj (TopCat.of I)).δ i q = pt x := hpt _ (by
      rw [TopCat.toSSetObjEquiv_δ_apply, Subsingleton.elim default (stdSimplex.vertex 0),
        stdSimplex.map_vertex]
      exact Subtype.ext ((upperWeight_last _).trans hx))
    have h0 := hq 0 (x := 1) (by simp)
    have h1 := hq 1 (x := 0) (by simp)
    change w (pt 1) - w (pt 0) = 1
    rw [← h0, ← h1, ← coboundary_apply_one, hw, mapCocycle_apply]
    refine (congrArg (fun g => universal R 1 ((TopCat.toSSetObjEquiv _ _).symm g))
      (loop_comp_path R)).trans ?_
    exact (universal_pointMap _).trans (steps_separate R)
  · rw [← hw]
    funext s
    rw [coboundary_apply_one, coboundary_apply_one, sub_sub_sub_cancel_right, ← hpt _ rfl,
      ← hpt _ rfl]

end ComplementaryLemmas.LinearSphere
