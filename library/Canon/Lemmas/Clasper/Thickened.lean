/-
Graphs over the interval and round circles in a thickened manifold `X × [0, 1]`: the facts that
make them arcs and circles of links with arc components.
-/
import Canon.Lemmas.Clasper.Interval
import Canon.Lemmas.Virtual.Curves
import Canon.Lemmas.Knot.StandardCurves

/-!
# Arcs and circles in a thickened manifold  For a manifold `X` without boundary it describes the boundary and the
interior of the product `X × [0, 1]`, shows that a graph `t ↦ (p t, t)` over the interval is an
immersed arc which is transverse to the boundary at its end points, and provides the closed
links of the thickened plane whose single component lies over a round unit circle of the plane.

* `Clasper.mem_boundary_thickened_iff`, `Clasper.mem_interior_thickened_iff`: the boundary of
  `X × [0, 1]` consists of the points of height `0` or `1`.
* `Clasper.mfderiv_graph_ne_zero`, `Clasper.exists_transverse_graph`: graphs over the interval.
* `Clasper.planeCircle`, `Clasper.liftedCircle`: the unit circle about the point `(x, 0)` of the
  plane, and the closed link of the thickened plane that runs over it at given heights.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Clasper

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} {X : Type*} [TopologicalSpace X] [ChartedSpace G X]

/-- A point of the product `X × [0, 1]` of a manifold without boundary and the interval lies on
the boundary exactly when its height is `0` or `1`. -/
theorem mem_boundary_thickened_iff [BoundarylessManifold J X] (q : X × Set.Icc (0 : ℝ) 1) :
    q ∈ (J.prod (𝓡∂ 1)).boundary (X × Set.Icc (0 : ℝ) 1) ↔ (q.2 : ℝ) = 0 ∨ (q.2 : ℝ) = 1 := by
  rw [ModelWithCorners.boundary_of_boundaryless_left, boundary_Icc]
  constructor
  · rintro ⟨-, h | h⟩
    · exact Or.inl (congrArg Subtype.val h)
    · exact Or.inr (congrArg Subtype.val h)
  · rintro (h | h)
    · exact ⟨trivial, Or.inl (Subtype.ext h)⟩
    · exact ⟨trivial, Or.inr (Subtype.ext h)⟩

/-- A point of the product `X × [0, 1]` of a manifold without boundary and the interval is an
interior point exactly when its height lies strictly between `0` and `1`. -/
theorem mem_interior_thickened_iff [BoundarylessManifold J X] (q : X × Set.Icc (0 : ℝ) 1) :
    q ∈ (J.prod (𝓡∂ 1)).interior (X × Set.Icc (0 : ℝ) 1) ↔ 0 < (q.2 : ℝ) ∧ (q.2 : ℝ) < 1 := by
  rw [← ModelWithCorners.compl_boundary, Set.mem_compl_iff, mem_boundary_thickened_iff]
  have h0 := q.2.2.1
  have h1 := q.2.2.2
  constructor
  · intro h
    exact ⟨lt_of_le_of_ne h0 fun h' => h (Or.inl h'.symm),
      lt_of_le_of_ne h1 fun h' => h (Or.inr h')⟩
  · rintro ⟨h2, h3⟩ (h | h)
    · exact absurd h h2.ne'
    · exact absurd h h3.ne

/-- The graph `t ↦ (p t, t)` of a smooth map of the interval is an immersed arc of the product
`X × [0, 1]`: its differential vanishes nowhere. -/
theorem mfderiv_graph_ne_zero {p : Set.Icc (0 : ℝ) 1 → X} (hp : ContMDiff (𝓡∂ 1) J ∞ p)
    (t : Set.Icc (0 : ℝ) 1) :
    mfderiv (𝓡∂ 1) (J.prod (𝓡∂ 1)) (fun s => (p s, s)) t ≠ 0 := by
  intro h0
  have h1 : MDifferentiableAt (𝓡∂ 1) (J.prod (𝓡∂ 1)) (fun s => (p s, s)) t :=
    ((hp.prodMk contMDiff_id).mdifferentiableAt (by simp))
  have h2 : MDifferentiableAt (J.prod (𝓡∂ 1)) (𝓡∂ 1)
      (Prod.snd : X × Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1) (p t, t) :=
    mdifferentiableAt_snd
  have h3 := mfderiv_comp (f := fun s => (p s, s)) t h2 h1
  have h4 : (Prod.snd : X × Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1) ∘ (fun s => (p s, s)) = id :=
    rfl
  rw [h4, mfderiv_id, h0, ContinuousLinearMap.comp_zero] at h3
  have h5 := congrArg
    (fun φ => mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) t (φ 1)) h3
  simp only [ContinuousLinearMap.id_apply, zero_apply, map_zero] at h5
  rw [mfderiv_subtypeVal_Icc_one] at h5
  exact (one_ne_zero : (1 : ℝ) ≠ 0) h5

/-- A graph `t ↦ (p t, t)` over the interval is not tangent to the boundary of the product
`X × [0, 1]` at its end points: the smooth function `(x, u) ↦ u (1 - u)` vanishes on the boundary
and has non-zero derivative along the graph at the parameters `0` and `1`. -/
theorem exists_transverse_graph [BoundarylessManifold J X] (p : Set.Icc (0 : ℝ) 1 → X)
    (t : Set.Icc (0 : ℝ) 1) (ht : (t : ℝ) = 0 ∨ (t : ℝ) = 1) :
    ∃ f : X × Set.Icc (0 : ℝ) 1 → ℝ, ContMDiff (J.prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ f ∧
      (∀ x ∈ (J.prod (𝓡∂ 1)).boundary (X × Set.Icc (0 : ℝ) 1), f x = 0) ∧
      mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (fun s => f (p s, s)) t ≠ 0 := by
  refine ⟨fun q => (q.2 : ℝ) * (1 - (q.2 : ℝ)), ?_, ?_, ?_⟩
  · have h1 : ContMDiff (J.prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞
        (fun q : X × Set.Icc (0 : ℝ) 1 => (q.2 : ℝ)) :=
      contMDiff_subtypeVal_Icc.comp contMDiff_snd
    have h2 : ContDiff ℝ ∞ (fun u : ℝ => u * (1 - u)) :=
      contDiff_id.mul (contDiff_const.sub contDiff_id)
    exact h2.contMDiff.comp h1
  · intro q hq
    rcases (mem_boundary_thickened_iff q).1 hq with h | h
    · change (q.2 : ℝ) * (1 - (q.2 : ℝ)) = 0
      rw [h]; ring
    · change (q.2 : ℝ) * (1 - (q.2 : ℝ)) = 0
      rw [h]; ring
  · intro h0
    have h2 : HasDerivAt (fun u : ℝ => u * (1 - u)) (1 * (1 - (t : ℝ)) + (t : ℝ) * -1) (t : ℝ) :=
      (hasDerivAt_id' (t : ℝ)).mul ((hasDerivAt_id' (t : ℝ)).const_sub 1)
    have h1 := mfderiv_comp_subtypeVal_Icc_one (g := fun u : ℝ => u * (1 - u)) t
      h2.differentiableAt
    change mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (fun s : Set.Icc (0 : ℝ) 1 => (s : ℝ) * (1 - (s : ℝ))) t = 0
      at h0
    rw [h0, h2.deriv] at h1
    have h3 : (0 : ℝ) = 1 * (1 - (t : ℝ)) + (t : ℝ) * -1 := h1
    rcases ht with ht | ht
    · rw [ht] at h3; norm_num at h3
    · rw [ht] at h3; norm_num at h3

/-! ### Round circles in the thickened plane -/

/-- The unit circle about the point `(x, 0)` of the plane, run counterclockwise:
`t ↦ (x + cos t, sin t)`. -/
def planeCircle (x t : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[x + Real.cos t, Real.sin t]

/-- The first coordinate of a point of a round unit circle. -/
theorem planeCircle_apply_zero (x t : ℝ) : planeCircle x t 0 = x + Real.cos t := rfl

/-- The second coordinate of a point of a round unit circle. -/
theorem planeCircle_apply_one (x t : ℝ) : planeCircle x t 1 = Real.sin t := rfl

/-- A round unit circle of the plane is a smooth curve. -/
theorem contDiff_planeCircle (x : ℝ) : ContDiff ℝ ∞ (planeCircle x) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact contDiff_const.add Real.contDiff_cos
  · exact Real.contDiff_sin

/-- A round unit circle of the plane has period `2π`. -/
theorem periodic_planeCircle (x : ℝ) : Function.Periodic (planeCircle x) (2 * Real.pi) := by
  intro t
  unfold planeCircle
  rw [Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The velocity of a round unit circle of the plane vanishes nowhere. -/
theorem mfderiv_planeCircle_ne_zero (x t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (planeCircle x) t ≠ 0 := by
  have h : HasDerivAt (planeCircle x) !₂[-Real.sin t, Real.cos t] t := by
    rw [Knot.hasDerivAt_euclidean_iff]
    intro i
    fin_cases i
    · exact (Real.hasDerivAt_cos t).const_add x
    · exact Real.hasDerivAt_sin t
  refine Virtual.Witnesses.mfderiv_ne_zero_of_hasDerivAt h ?_
  intro h0
  have h1 : -Real.sin t = 0 := congrFun (congrArg (fun v => v.ofLp) h0) 0
  have h2 : Real.cos t = 0 := congrFun (congrArg (fun v => v.ofLp) h0) 1
  have h3 := Real.sin_sq_add_cos_sq t
  have h4 : Real.sin t = 0 := by linarith
  rw [h4, h2] at h3
  norm_num at h3

/-- Two parameters with the same point on a round unit circle differ by a multiple of `2π`. -/
theorem planeCircle_inj {x s t : ℝ} (h : planeCircle x s = planeCircle x t) :
    ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have h1 : x + Real.cos s = x + Real.cos t := congrFun (congrArg (fun v => v.ofLp) h) 0
  have h2 : Real.sin s = Real.sin t := congrFun (congrArg (fun v => v.ofLp) h) 1
  exact Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq (add_left_cancel h1) h2

/-- The closed link of the thickened plane with one component that runs over the unit circle
about the point `(x, 0)` at the heights `h t`: the curve `t ↦ ((x + cos t, sin t), h t)`, for a
smooth `2π`-periodic function `h` with values in `[0, 1]`. -/
def liftedCircle (x : ℝ) (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h)
    (hper : Function.Periodic h (2 * Real.pi)) (hmem : ∀ t, h t ∈ Set.Icc (0 : ℝ) 1) :
    Knot.Link ((𝓡 2).prod (𝓡∂ 1)) (EuclideanSpace ℝ (Fin 2) × Set.Icc (0 : ℝ) 1) 1 :=
  Virtual.Witnesses.shadowLink (fun _ => planeCircle x) (fun _ t => ⟨h t, hmem t⟩)
    (fun _ => (contDiff_planeCircle x).contMDiff)
    (fun _ => by
      rw [contMDiff_iff_comp_subtypeVal_Icc]
      exact ⟨hh.continuous.subtype_mk hmem, hh.contMDiff⟩)
    (fun _ => periodic_planeCircle x) (fun _ t => Subtype.ext (hper t))
    (fun _ t => Or.inl (mfderiv_planeCircle_ne_zero x t))
    (fun i j _ _ hc _ => ⟨Subsingleton.elim i j, planeCircle_inj hc⟩)

/-- The points of the closed link `Clasper.liftedCircle`. -/
theorem liftedCircle_apply (x : ℝ) (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h)
    (hper : Function.Periodic h (2 * Real.pi)) (hmem : ∀ t, h t ∈ Set.Icc (0 : ℝ) 1)
    (j : Fin 1) (t : ℝ) :
    (liftedCircle x h hh hper hmem).toFun j t = (planeCircle x t, ⟨h t, hmem t⟩) := rfl

end Clasper
