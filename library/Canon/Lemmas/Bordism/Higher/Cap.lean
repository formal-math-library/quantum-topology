import Canon.Lemmas.Bordism.Higher.Cup

/-!
# The cap over four intervals

Example 5.2 of Calaque and Scheimbauer, in coordinates: in the plane with coordinates `(v, t)`
the arc `t = 3/2 - v^2`, `0 < t` of a parabola, together with the four intervals
`[0, 1] ≤ [2, 3] ≤ [4, 5] ≤ [6, 7]` of the `t`-axis, is a `0`-simplex of the level `3` of the
space of `1`-dimensional bordisms embedded in `ℝ × ℝ`. The height `t` has one critical value
on the arc, `3/2`, which lies in the gap between the first two intervals: over the first
interval the arc consists of two strands, over the other three it is empty.

## Main results

* `HigherBord.PBordSimplex.exists_cap`: the cap is a `0`-simplex.
-/

open scoped ContDiff Topology

namespace HigherBord

/-- The four constant intervals `[0, 1] ≤ [2, 3] ≤ [4, 5] ≤ [6, 7]`. -/
noncomputable def capIntervals : IntSimplex 3 0 where
  a j _ := ![0, 2, 4, 6] j
  b j _ := ![1, 3, 5, 7] j
  smooth_a _ := ExtSimplex.isSmooth_const _
  smooth_b _ := ExtSimplex.isSmooth_const _
  lt j _ := by fin_cases j <;> norm_num
  a_mono i j hij _ := by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num
  b_mono i j hij _ := by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num

/-- The left end points of the intervals of the cap. -/
@[simp]
theorem capIntervals_a (j : Fin 4) (s : ExtSimplex 0) : capIntervals.a j s = ![0, 2, 4, 6] j :=
  rfl

/-- The right end points of the intervals of the cap. -/
@[simp]
theorem capIntervals_b (j : Fin 4) (s : ExtSimplex 0) : capIntervals.b j s = ![1, 3, 5, 7] j :=
  rfl

/-- The cap: the points `(v, t)` of the plane with `t = 3/2 - v^2` and `0 < t`. -/
def capSet : Set ((Fin 1 → ℝ) × (Fin 1 → ℝ)) :=
  {y | y.2 0 = 3 / 2 - y.1 0 ^ 2 ∧ 0 < y.2 0}

/-- The equation `t - 3/2 + v^2` of the parabola of the cap. -/
noncomputable def capEquation (y : (Fin 1 → ℝ) × (Fin 1 → ℝ)) : Fin 1 → ℝ :=
  fun _ => y.2 0 - 3 / 2 + y.1 0 ^ 2

/-- The equation of the cap is smooth. -/
theorem contDiff_capEquation : ContDiff ℝ ∞ capEquation := by
  rw [contDiff_pi]
  intro _
  show ContDiff ℝ ∞ fun y : (Fin 1 → ℝ) × (Fin 1 → ℝ) => y.2 0 - 3 / 2 + y.1 0 ^ 2
  fun_prop

/-- The derivative of the equation of the cap. -/
theorem fderiv_capEquation (x e : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    fderiv ℝ capEquation x e = fun _ => e.2 0 + 2 * x.1 0 * e.1 0 := by
  refine fderiv_apply_eq_of_forall_hasDerivAt_line
    (contDiff_capEquation.differentiable (by simp) x) fun _ => ?_
  have hv : HasDerivAt (fun s : ℝ => x.1 0 + s * e.1 0) (e.1 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (e.1 0)).const_add (x.1 0)
  have ht : HasDerivAt (fun s : ℝ => x.2 0 + s * e.2 0) (e.2 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (e.2 0)).const_add (x.2 0)
  have h : HasDerivAt (fun s : ℝ => x.2 0 + s * e.2 0 - 3 / 2 + (x.1 0 + s * e.1 0) ^ 2)
      (e.2 0 + 2 * x.1 0 * e.1 0) 0 :=
    ((ht.sub_const (3 / 2)).add (hv.pow 2)).congr_deriv (by norm_num)
  simpa [capEquation] using h

/-- The derivative of the equation of the cap is onto at every point. -/
theorem surjective_fderiv_capEquation (x : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    Function.Surjective (fderiv ℝ capEquation x) := by
  intro y
  refine ⟨(0, fun _ => y 0), ?_⟩
  rw [fderiv_capEquation]
  funext i
  rw [Fin.fin_one_eq_zero i]
  simp

/-- The equation of the parabola is a local equation of the cap at each of its points. -/
theorem isLocalEquation_cap {x : (Fin 1 → ℝ) × (Fin 1 → ℝ)} (hx : x ∈ capSet) :
    IsLocalEquation capSet x capEquation := by
  refine ⟨contDiff_capEquation, surjective_fderiv_capEquation _,
    {y : (Fin 1 → ℝ) × (Fin 1 → ℝ) | 0 < y.2 0}, ?_, hx.2, ?_⟩
  · exact isOpen_lt (by fun_prop) (by fun_prop)
  · ext y
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, -⟩
      refine ⟨?_, h2⟩
      funext _
      show y.2 0 - 3 / 2 + y.1 0 ^ 2 = 0
      linarith
    · rintro ⟨h, h2⟩
      have h0 : y.2 0 - 3 / 2 + y.1 0 ^ 2 = 0 := congrFun h 0
      exact ⟨⟨by linarith, h2⟩, h2⟩

/-- The cap of Example 5.2 of Calaque and Scheimbauer: the arc `t = 3/2 - v^2`, `0 < t` of a
parabola in the plane with coordinates `(v, t)`, with the four intervals
`[0, 1] ≤ [2, 3] ≤ [4, 5] ≤ [6, 7]`, is a `0`-simplex of the level `3` of the space of
`1`-dimensional bordisms embedded in `ℝ × ℝ`. -/
theorem PBordSimplex.exists_cap :
    ∃ σ : PBordSimplex 1 1 1 (fun _ => 3) 0,
      σ.I = (fun _ => capIntervals) ∧ σ.M = {x | (x.1, x.2.1) ∈ capSet} := by
  refine PBordSimplex.exists_of_isSubmanifold (fun _ => capIntervals) capSet ?_ ?_ ?_ ?_ ?_
  · rintro y ⟨h1, h2⟩ i
    rw [Fin.fin_one_eq_zero i]
    refine ⟨h2, ?_⟩
    show y.2 0 < 7
    nlinarith [sq_nonneg (y.1 0)]
  · refine (Metric.isBounded_closedBall (x := (0 : Fin 1 → ℝ)) (r := 2)).subset ?_
    rintro v ⟨y, ⟨h1, h2⟩, rfl⟩
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_two]
    intro i
    rw [Fin.fin_one_eq_zero i, Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [sq_nonneg (y.1 0 - 2), sq_nonneg (y.1 0 + 2)]
  · intro y hy hbox
    have hcl : IsClosed {y : (Fin 1 → ℝ) × (Fin 1 → ℝ) | y.2 0 = 3 / 2 - y.1 0 ^ 2} :=
      isClosed_eq (by fun_prop) (by fun_prop)
    exact ⟨hcl.closure_subset_iff.2 (fun z hz => hz.1) hy, (hbox 0).1⟩
  · intro x hx
    exact ⟨1, capEquation, by simp, isLocalEquation_cap hx⟩
  · intro i j y hy h1 h2
    have hi : i ≤ 0 := (Fin.fin_one_eq_zero i).le
    have h12 : y.2 0 ≤ 1 ∨ 2 ≤ y.2 0 := by
      rw [Fin.fin_one_eq_zero i] at h1 h2
      fin_cases j
      · left
        simpa using h2
      · right
        simpa using h1
      · right
        have h4 : (4 : ℝ) ≤ y.2 0 := by simpa using h1
        linarith
      · right
        have h6 : (6 : ℝ) ≤ y.2 0 := by simpa using h1
        linarith
    have hv : y.1 0 ≠ 0 := by
      intro h0
      have ht : y.2 0 = 3 / 2 := by rw [hy.1, h0]; norm_num
      rw [ht] at h12
      norm_num at h12
    refine ⟨hy, 1, capEquation, by simp, isLocalEquation_cap hy, fun _ _ => trivial, fun w _ => ?_⟩
    refine ⟨(fun _ => -(w ⟨0, hi⟩) / (2 * y.1 0), fun _ => w ⟨0, hi⟩), ?_, ?_⟩
    · rw [fderiv_capEquation]
      funext _
      show w ⟨0, hi⟩ + 2 * y.1 0 * (-(w ⟨0, hi⟩) / (2 * y.1 0)) = 0
      field_simp
      ring
    · funext m
      have hm : m = ⟨0, hi⟩ := Subsingleton.elim _ _
      rw [hm]
      rfl

end HigherBord
