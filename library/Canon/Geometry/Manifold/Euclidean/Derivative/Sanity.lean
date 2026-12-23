import Canon.Geometry.Manifold.Euclidean.Derivative
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul

open scoped ContDiff
open Set Filter Topology

namespace CoordinateSpace

variable {A B : Type*}

/-- The smooth path with velocity `v` that `derivative` chooses. -/
noncomputable abbrev chosenPath {M : Set (A → ℝ)} {x : M} (v : tangentSpace M (x : A → ℝ)) :
    SmoothPath M (x : A → ℝ) :=
  Classical.choose (v.2 : ∃ p : SmoothPath M (x : A → ℝ), p.velocity = v)

/-- The chosen path has velocity `v`. -/
theorem chosenPath_velocity {M : Set (A → ℝ)} {x : M} (v : tangentSpace M (x : A → ℝ)) :
    (chosenPath v).velocity = v :=
  Classical.choose_spec (v.2 : ∃ p : SmoothPath M (x : A → ℝ), p.velocity = v)

/-- Each coordinate of a smooth path has derivative the coordinate of its velocity at `0`. -/
theorem hasDerivAt_coord {M : Set (A → ℝ)} {x : A → ℝ} (p : SmoothPath M x) (a : A) :
    HasDerivAt (fun t => p.toFun t a) (p.velocity a) 0 :=
  ((p.smoothOn a).differentiableOn (by simp)).hasDerivAt
    (Ioo_mem_nhds (neg_lt_zero.mpr p.ε_pos) p.ε_pos)

/-- Product rule for two coordinates of a smooth path through `x`. -/
theorem hasDerivAt_coord_mul {M : Set (A → ℝ)} {x : A → ℝ} (p : SmoothPath M x) (a b : A) :
    HasDerivAt (fun t => p.toFun t a * p.toFun t b)
      (x a * p.velocity b + p.velocity a * x b) 0 := by
  have h := (hasDerivAt_coord p a).mul (hasDerivAt_coord p b)
  rw [p.map_zero] at h
  exact h.congr_deriv (by ring)

/-- A real function given by an ambient formula `F` that is `C^∞` along every smooth chart is in
`C^∞(M, ℝ)` on a smooth manifold `M`. -/
theorem mem_smoothFunctions_of_ambient {M : Set (A → ℝ)} {n : ℕ} (hM : IsSmoothManifold M n)
    (F : (A → ℝ) → ℝ) (hF : ∀ (g : (Fin n → ℝ) → A → ℝ) (U : Set (Fin n → ℝ)),
      SmoothOn g U → ContDiffOn ℝ ∞ (fun u => F (g u)) U) :
    (fun y : M => F y) ∈ smoothFunctions M := by
  show ∀ x, SmoothAt M (fun y (_ : Unit) => F y) x
  intro x
  obtain ⟨φ, hx⟩ := hM x x.2
  exact ⟨n, φ, hx, φ.source, φ.open_source, φ.toOpenPartialHomeomorph.map_target hx, subset_rfl,
    fun _ => hF _ _ φ.smoothOn⟩

/-- Near `t = 0` the image path of `p` under the restriction of an ambient map `F` is `F ∘ p`, so
its derivative at `0` is that of `F ∘ p`. -/
theorem hasDerivAt_imagePath {M : Set (A → ℝ)} {x : A → ℝ} (p : SmoothPath M x)
    (F : (A → ℝ) → B → ℝ) (w : B → ℝ) (h : ∀ b, HasDerivAt (fun t => F (p.toFun t) b) (w b) 0)
    (b : B) : HasDerivAt (fun t => p.imagePath (fun y => F y) t b) (w b) 0 := by
  refine (h b).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr p.ε_pos) p.ε_pos] with t ht
  simp only [SmoothPath.imagePath, dif_pos (p.mapsTo ht)]

/-- The derivative of the inclusion `M ↪ ℝ^A` at `x` is the identity of `DM_x`. -/
theorem derivative_val {M : Set (A → ℝ)} (x : M) (v : tangentSpace M (x : A → ℝ)) :
    derivative M (fun y => (y : A → ℝ)) x v = v := by
  funext a
  exact (hasDerivAt_imagePath (chosenPath v) (fun z => z) _ (hasDerivAt_coord _) a).deriv.trans
    (congrFun (chosenPath_velocity v) a)

/-- A constant map has derivative `0`. -/
theorem derivative_const {M : Set (A → ℝ)} (c : B → ℝ) (x : M) (v : tangentSpace M (x : A → ℝ)) :
    derivative M (fun _ => c) x v = 0 := by
  funext b
  exact (hasDerivAt_imagePath (chosenPath v) (fun _ => c) (fun _ => 0)
    (fun b => hasDerivAt_const _ (c b)) b).deriv

/-- On `ℝ = ℝ^Unit`, the square `y ↦ y²` has derivative `v ↦ 2xv` at `x`. -/
theorem derivative_sq_real (x : (univ : Set (Unit → ℝ)))
    (v : tangentSpace (univ : Set (Unit → ℝ)) (x : Unit → ℝ)) :
    derivative univ (fun y (_ : Unit) => (y : Unit → ℝ) () * (y : Unit → ℝ) ()) x v =
      fun _ => 2 * (x : Unit → ℝ) () * (v : Unit → ℝ) () := by
  funext b
  refine (hasDerivAt_imagePath (chosenPath v) (fun z _ => z () * z ()) _
    (fun _ => hasDerivAt_coord_mul (chosenPath v) () ()) b).deriv.trans ?_
  simp only [chosenPath_velocity]
  ring

/-- The tangent map of the inclusion `M ↪ ℝ^A` is the inclusion `DM ↪ ℝ^A × ℝ^A`. -/
theorem tangentMap_val {M : Set (A → ℝ)} (p : tangentManifold M) :
    tangentMap M (fun y => (y : A → ℝ)) p = p := by
  funext s
  cases s with
  | inl a => rfl
  | inr a =>
    exact congrFun (derivative_val (M := M) ⟨(p : A ⊕ A → ℝ) ∘ Sum.inl, p.2.1⟩
      ⟨(p : A ⊕ A → ℝ) ∘ Sum.inr, p.2.2⟩) a

/-- The tangent map of a constant map `c` sends every `(x, v)` to `(c, 0)`. -/
theorem tangentMap_const {M : Set (A → ℝ)} (c : B → ℝ) (p : tangentManifold M) :
    tangentMap M (fun _ => c) p = Sum.elim c 0 := by
  funext s
  cases s with
  | inl a => rfl
  | inr a =>
    exact congrFun (derivative_const (M := M) c ⟨(p : A ⊕ A → ℝ) ∘ Sum.inl, p.2.1⟩
      ⟨(p : A ⊕ A → ℝ) ∘ Sum.inr, p.2.2⟩) a

/-- The directional derivative of the coordinate function `y ↦ y_a` in the direction `v` is
`v_a`. -/
theorem directionalDeriv_coord {M : Set (A → ℝ)} (a : A) (x : M)
    (v : tangentSpace M (x : A → ℝ)) :
    directionalDeriv M (fun y => (y : A → ℝ) a) x v = (v : A → ℝ) a :=
  (hasDerivAt_imagePath (chosenPath v) (fun z _ => z a) _
    (fun _ => hasDerivAt_coord _ a) ()).deriv.trans (congrFun (chosenPath_velocity v) a)

/-- The directional derivative of a constant function is `0`. -/
theorem directionalDeriv_const {M : Set (A → ℝ)} (c : ℝ) (x : M)
    (v : tangentSpace M (x : A → ℝ)) : directionalDeriv M (fun _ => c) x v = 0 :=
  (hasDerivAt_imagePath (chosenPath v) (fun _ _ => c) (fun _ => 0)
    (fun _ => hasDerivAt_const _ c) ()).deriv

/-- On `ℝ`, the directional derivative of `y ↦ y²` at `x` in the direction `v` is `2xv`. -/
theorem directionalDeriv_sq_real (x : (univ : Set (Unit → ℝ)))
    (v : tangentSpace (univ : Set (Unit → ℝ)) (x : Unit → ℝ)) :
    directionalDeriv univ (fun y => (y : Unit → ℝ) () * (y : Unit → ℝ) ()) x v =
      2 * (x : Unit → ℝ) () * (v : Unit → ℝ) () := by
  refine (hasDerivAt_imagePath (chosenPath v) (fun z _ => z () * z ()) _
    (fun _ => hasDerivAt_coord_mul (chosenPath v) () ()) ()).deriv.trans ?_
  simp only [chosenPath_velocity]
  ring

/-- The differential of the coordinate function `y ↦ y_a` at `x` is the projection `v ↦ v_a`. -/
theorem differential_coord {M : Set (A → ℝ)} (a : A) (x : M) :
    differential M (fun y => (y : A → ℝ) a) x =
      fun v : tangentSpace M (x : A → ℝ) => (v : A → ℝ) a := by
  funext v
  exact (hasDerivAt_imagePath (chosenPath v) (fun z _ => z a) _
    (fun _ => hasDerivAt_coord _ a) ()).deriv.trans (congrFun (chosenPath_velocity v) a)

/-- Leibniz's rule for the differential on coordinates:
`d(y_a y_b)(x)(v) = x_a v_b + v_a x_b`. -/
theorem differential_mul_coord {M : Set (A → ℝ)} (a b : A) (x : M)
    (v : tangentSpace M (x : A → ℝ)) :
    differential M (fun y => (y : A → ℝ) a * (y : A → ℝ) b) x v =
      (x : A → ℝ) a * (v : A → ℝ) b + (v : A → ℝ) a * (x : A → ℝ) b := by
  refine (hasDerivAt_imagePath (chosenPath v) (fun z _ => z a * z b) _
    (fun _ => hasDerivAt_coord_mul (chosenPath v) a b) ()).deriv.trans ?_
  simp only [chosenPath_velocity]

/-- The differential of a constant function is `0`. -/
theorem differential_const {M : Set (A → ℝ)} (c : ℝ) (x : M) :
    differential M (fun _ => c) x = 0 := by
  funext v
  exact (hasDerivAt_imagePath (chosenPath v) (fun _ _ => c) (fun _ => 0)
    (fun _ => hasDerivAt_const _ c) ()).deriv

/-- On a one-point `M = {x₀}` (dimension zero), every function has differential `0`. -/
theorem differential_singleton (x₀ : A → ℝ) (f : ({x₀} : Set (A → ℝ)) → ℝ)
    (x : ({x₀} : Set (A → ℝ))) : differential {x₀} f x = 0 := by
  rw [show f = fun _ => f x from funext fun y => congrArg f (Subsingleton.elim y x)]
  exact differential_const _ x

/-- On a smooth manifold, the derivation of `v ∈ DM_x` sends the coordinate function `y ↦ y_a` to
`v_a`. -/
theorem pointDerivation_coord {M : Set (A → ℝ)} {n : ℕ} (hM : IsSmoothManifold M n) (a : A)
    (x : M) (v : tangentSpace M (x : A → ℝ)) :
    pointDerivation M x v ⟨_, mem_smoothFunctions_of_ambient hM (fun z => z a)
      fun _ _ hg => hg a⟩ = (v : A → ℝ) a :=
  (hasDerivAt_imagePath (chosenPath v) (fun z _ => z a) _
    (fun _ => hasDerivAt_coord _ a) ()).deriv.trans (congrFun (chosenPath_velocity v) a)

/-- On a smooth manifold, the derivation of a tangent vector kills constants (so it is not the
evaluation `f ↦ f(x)`). -/
theorem pointDerivation_const {M : Set (A → ℝ)} {n : ℕ} (hM : IsSmoothManifold M n) (c : ℝ)
    (x : M) (v : tangentSpace M (x : A → ℝ)) :
    pointDerivation M x v ⟨_, mem_smoothFunctions_of_ambient hM (fun _ => c)
      fun _ _ _ => contDiffOn_const⟩ = 0 :=
  (hasDerivAt_imagePath (chosenPath v) (fun _ _ => c) (fun _ => 0)
    (fun _ => hasDerivAt_const _ c) ()).deriv

/-- On a smooth manifold, Leibniz's rule `X(fg) = f(x) X(g) + X(f) g(x)` for the coordinate
functions `f = y_a`, `g = y_b`. -/
theorem pointDerivation_leibniz_coord {M : Set (A → ℝ)} {n : ℕ} (hM : IsSmoothManifold M n)
    (a b : A) (x : M) (v : tangentSpace M (x : A → ℝ)) :
    pointDerivation M x v ⟨_, mem_smoothFunctions_of_ambient hM (fun z => z a * z b)
        fun _ _ hg => (hg a).mul (hg b)⟩ =
      (x : A → ℝ) a * pointDerivation M x v ⟨_, mem_smoothFunctions_of_ambient hM (fun z => z b)
        fun _ _ hg => hg b⟩ +
      pointDerivation M x v ⟨_, mem_smoothFunctions_of_ambient hM (fun z => z a)
        fun _ _ hg => hg a⟩ * (x : A → ℝ) b := by
  rw [pointDerivation_coord hM b, pointDerivation_coord hM a]
  refine (hasDerivAt_imagePath (chosenPath v) (fun z _ => z a * z b) _
    (fun _ => hasDerivAt_coord_mul (chosenPath v) a b) ()).deriv.trans ?_
  simp only [chosenPath_velocity]

end CoordinateSpace
