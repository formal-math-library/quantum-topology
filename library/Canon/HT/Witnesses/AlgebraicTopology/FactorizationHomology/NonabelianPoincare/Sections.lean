import Canon.AlgebraicTopology.FactorizationHomology.NonabelianPoincare.Sections
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.CWComplex.Classical.Finite

namespace HT.Witnesses.AlgebraicTopology.FactorizationHomology.NonabelianPoincare.Sections

open CategoryTheory TopologicalSpace Set Metric Real unitInterval

noncomputable section

/-- The projection `B × X → B` is a Serre fibration: lift `H` by keeping the `X`-coordinate. -/
theorem isSerreFibration_fst (B : TopCat.{0}) (X : Type) [TopologicalSpace X] :
    TopCat.IsSerreFibration
      (TopCat.ofHom (ContinuousMap.fst : C(B × X, B)) : TopCat.of (B × X) ⟶ B) :=
  fun _ g H hH => ⟨⟨fun q => (H q, (g q.1).2), by fun_prop⟩,
    fun c => Prod.ext (hH c) rfl, ContinuousMap.ext fun _ => rfl⟩

/-- The product fibration `pr₁ : B × X → B` with section `b ↦ (b, x₀)`. -/
def productFibration (B : TopCat.{0}) (X : Type) [TopologicalSpace X] (x₀ : X) :
    SectionedSerreFibration B :=
  ⟨RetractiveSpace.mk' (E := TopCat.of (B × X)) (TopCat.ofHom ContinuousMap.fst)
    (TopCat.ofHom ⟨fun b => (b, x₀), by fun_prop⟩) (by ext; rfl), isSerreFibration_fst B X⟩

/-- The trivial circle bundle `pr₁ : ℝ × S¹ → ℝ` with section `x ↦ (x, 1)`: a sectioned Serre
fibration over the 1-manifold `ℝ` whose fibre is the circle; `Γ(U; E)` is the mapping space
`Map(U, S¹)` and `Γc(U; E)` the maps `U → S¹` equal to `1` off a compact set.
See more: Lurie, Higher Algebra, Definition 5.5.6.2 (the case `E = M × X`, Theorem 5.5.6.6). -/
def realS1Fib : SectionedSerreFibration (TopCat.of ℝ) :=
  productFibration (TopCat.of ℝ) Circle 1

/-- Every point of `ℝ × S¹` lies over its first coordinate. -/
theorem realS1Fib_proj (q : (TopCat.of ℝ × Circle)) :
    realS1Fib.proj.hom q = q.1 := rfl

/-- The fibre of `ℝ × S¹ → ℝ` is not a point: `(0, -1)` is not on the section. -/
theorem realS1Fib_ne_sect : ((0 : ℝ), (-1 : Circle)) ≠ realS1Fib.sect.hom 0 :=
  fun h => by
    have h' : ((-1 : Circle) : ℂ) = 1 := congrArg (fun q : ℝ × Circle => (q.2 : ℂ)) h
    norm_num [Circle.coe_neg] at h'

/-- `arg (exp (θ i)) = θ` for `θ ∈ (-π, π)`. -/
theorem arg_exp_mul_I_of_mem {θ : ℝ} (h₁ : -π < θ) (h₂ : θ < π) :
    Complex.arg (Complex.exp (θ * Complex.I)) = θ := by
  rw [Complex.arg_exp_mul_I, toIocMod_eq_self]
  exact ⟨h₁, by linarith⟩

/-- On the unit circle, `exp (arg y · i) = y`. -/
theorem exp_arg_mul_I_circle (y : Circle) :
    Complex.exp (Complex.arg (y : ℂ) * Complex.I) = y := by
  simpa [Circle.norm_coe] using Complex.norm_mul_exp_arg_mul_I (y : ℂ)

/-- A point `x` of `ℝ¹ = Fin 1 → ℝ` lies in the open unit ball iff `|x 0| < 1`. -/
theorem mem_ball_fin_one {x : Fin 1 → ℝ} : x ∈ ball (0 : Fin 1 → ℝ) 1 ↔ |x 0| < 1 := by
  rw [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one, Fin.forall_fin_one, Real.norm_eq_abs]

/-- A point `x` of `ℝ¹ = Fin 1 → ℝ` lies in the closed unit ball iff `|x 0| ≤ 1`. -/
theorem mem_closedBall_fin_one {x : Fin 1 → ℝ} :
    x ∈ closedBall (0 : Fin 1 → ℝ) 1 ↔ |x 0| ≤ 1 := by
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one, Fin.forall_fin_one,
    Real.norm_eq_abs]

/-- For `y ≠ 1` on the circle, `arg (-y) ≠ π`: `-y` avoids the branch cut of `arg`. -/
theorem arg_neg_ne_pi {y : Circle} (hy : y ≠ 1) : Complex.arg (-(y : ℂ)) ≠ π := fun h ↦ hy <| by
  have := exp_arg_mul_I_circle (-y)
  rw [Circle.coe_neg, h, Complex.exp_pi_mul_I] at this
  exact Circle.ext (by simpa using this.symm)

/-- The characteristic map of the 1-cell of `S¹ = e⁰ ∪ e¹`: `x ↦ -exp (π x₀ i)`. -/
noncomputable def circleCellMap : PartialEquiv (Fin 1 → ℝ) Circle where
  toFun x := -Circle.exp (π * x 0)
  invFun y := fun _ ↦ Complex.arg (-(y : ℂ)) / π
  source := ball 0 1
  target := {y | y ≠ 1}
  map_source' x hx := by
    rw [mem_ball_fin_one, abs_lt] at hx
    intro h
    have h' : ((-Circle.exp (π * x 0) : Circle) : ℂ) = 1 := by rw [h]; rfl
    rw [Circle.coe_neg, Circle.coe_exp, neg_eq_iff_eq_neg] at h'
    have := congrArg Complex.arg h'
    rw [arg_exp_mul_I_of_mem (by nlinarith [pi_pos]) (by nlinarith [pi_pos]),
      Complex.arg_neg_one] at this
    nlinarith [pi_pos]
  map_target' y hy := by
    rw [mem_ball_fin_one, abs_div, abs_of_pos pi_pos, div_lt_one pi_pos, abs_lt]
    exact ⟨Complex.neg_pi_lt_arg _, lt_of_le_of_ne (Complex.arg_le_pi _) (arg_neg_ne_pi hy)⟩
  left_inv' x hx := by
    rw [mem_ball_fin_one, abs_lt] at hx
    funext i
    rw [Fin.fin_one_eq_zero i, Circle.coe_neg, neg_neg, Circle.coe_exp,
      arg_exp_mul_I_of_mem (by nlinarith [pi_pos]) (by nlinarith [pi_pos])]
    field_simp [pi_ne_zero]
  right_inv' y hy := by
    apply Circle.ext
    rw [Circle.coe_neg, Circle.coe_exp, mul_div_cancel₀ _ pi_ne_zero, neg_eq_iff_eq_neg]
    simpa using exp_arg_mul_I_circle (-y)

/-- The endpoints `±1` of `D¹` go to the point `1`. -/
theorem circleCellMap_of_abs_eq_one {x : Fin 1 → ℝ} (hx : |x 0| = 1) : circleCellMap x = 1 := by
  apply Circle.ext
  show -Complex.exp (↑(π * x 0) * Complex.I) = 1
  rcases abs_eq (zero_le_one' ℝ) |>.1 hx with h | h <;> rw [h]
  · push_cast
    rw [mul_one, Complex.exp_pi_mul_I, neg_neg]
  · rw [show (↑(π * -1) : ℂ) * Complex.I = -(π * Complex.I) by push_cast; ring,
      Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num

/-- `circleCellMap` is continuous. -/
theorem continuous_circleCellMap : Continuous circleCellMap := by
  refine continuous_induced_rng.2 ?_
  show Continuous fun x : Fin 1 → ℝ ↦ -Complex.exp (↑(π * x 0) * Complex.I)
  fun_prop

/-- The inverse of `circleCellMap` is continuous on `S¹ ∖ {1}`. -/
theorem continuousOn_circleCellMap_symm :
    ContinuousOn circleCellMap.symm circleCellMap.target := by
  intro y hy
  have hy : y ≠ 1 := hy
  refine ContinuousAt.continuousWithinAt (continuousAt_pi.2 fun _ ↦ ?_)
  show ContinuousAt (fun y : Circle ↦ Complex.arg (-(y : ℂ)) / π) y
  refine ContinuousAt.div_const ?_ _
  refine (Complex.continuousAt_arg ?_).comp continuous_subtype_val.neg.continuousAt
  rw [Complex.mem_slitPlane_iff_arg]
  exact ⟨arg_neg_ne_pi hy, neg_ne_zero.2 (Circle.coe_ne_zero y)⟩

variable {α : Type} [TopologicalSpace α]

/-- The 1-cell `x ↦ (u, -exp (π x₀ i))` of `α × S¹` relative to `α × {1}`. -/
noncomputable def prodCellMap (u : α) : PartialEquiv (Fin 1 → ℝ) (α × Circle) where
  toFun x := (u, circleCellMap x)
  invFun p := circleCellMap.symm p.2
  source := ball 0 1
  target := {p | p.1 = u ∧ p.2 ≠ 1}
  map_source' _ hx := ⟨rfl, circleCellMap.map_source hx⟩
  map_target' _ hp := circleCellMap.map_target hp.2
  left_inv' _ hx := circleCellMap.left_inv hx
  right_inv' _ hp := Prod.ext hp.1.symm (circleCellMap.right_inv hp.2)

/-- The cells of `α × S¹` relative to `α × {1}`: one 1-cell for each point of `α`. -/
def prodCell (α : Type) : ℕ → Type
  | 1 => α
  | _ => PEmpty

/-- The characteristic maps of the cells of `α × S¹` relative to `α × {1}`. -/
noncomputable def prodMap : (n : ℕ) → prodCell α n → PartialEquiv (Fin n → ℝ) (α × Circle)
  | 1, u => prodCellMap u
  | 0, i => PEmpty.elim i
  | _ + 2, i => PEmpty.elim i

/-- `α × {1}` is the set of points with second coordinate `1`. -/
theorem isClosed_prod_one : IsClosed {p : α × Circle | p.2 = 1} :=
  isClosed_eq continuous_snd continuous_const

/-- For finite `α`, `α × S¹` is a relative CW complex relative to `D = α × {1}`, with one 1-cell
`{u} × S¹` per point `u`. -/
@[instance_reducible]
noncomputable def prodRelCWComplex [Finite α] (D : Set (α × Circle))
    (hD : D = {p | p.2 = 1}) : Topology.RelCWComplex (univ : Set (α × Circle)) D :=
  Topology.RelCWComplex.mkFinite univ D (prodCell α) prodMap
    (eventually_isEmpty_cell := Filter.eventually_atTop.2 ⟨2, fun n hn ↦ by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      exact (inferInstance : IsEmpty PEmpty.{1})⟩)
    (finite_cell := fun n ↦ match n with
      | 1 => (inferInstance : Finite α)
      | 0 => (inferInstance : Finite PEmpty.{1})
      | _ + 2 => (inferInstance : Finite PEmpty.{1}))
    (source_eq := fun n i ↦ match n, i with
      | 1, _ => rfl
      | 0, i => PEmpty.elim i
      | _ + 2, i => PEmpty.elim i)
    (continuousOn := fun n i ↦ match n, i with
      | 1, u => (continuous_const.prodMk continuous_circleCellMap).continuousOn
      | 0, i => PEmpty.elim i
      | _ + 2, i => PEmpty.elim i)
    (continuousOn_symm := fun n i ↦ match n, i with
      | 1, u => continuousOn_circleCellMap_symm.comp continuous_snd.continuousOn
          fun _ hp => hp.2
      | 0, i => PEmpty.elim i
      | _ + 2, i => PEmpty.elim i)
    (pairwiseDisjoint' := by
      rintro ⟨n, i⟩ - ⟨m, j⟩ - hne
      rcases n with _ | _ | n
      · exact PEmpty.elim i
      · rcases m with _ | _ | m
        · exact PEmpty.elim j
        · have hij : i ≠ j := fun h => hne (h ▸ rfl)
          rw [Function.onFun, Set.disjoint_left]
          rintro _ ⟨a, -, rfl⟩ ⟨b, -, hba⟩
          exact hij (congrArg Prod.fst hba).symm
        · exact PEmpty.elim j
      · exact PEmpty.elim i)
    (disjointBase' := fun n i ↦ match n, i with
      | 1, u => by
        subst hD
        rw [Set.disjoint_left]
        rintro _ ⟨a, ha, rfl⟩ h
        exact circleCellMap.map_source ha h
      | 0, i => PEmpty.elim i
      | _ + 2, i => PEmpty.elim i)
    (mapsTo := fun n i ↦ match n, i with
      | 1, u => by
        intro x hx
        have hx' : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 hx
        have h1 : |x 0| = 1 := le_antisymm
          (mem_closedBall_fin_one.1 (mem_closedBall_zero_iff.2 hx'.le))
          (not_lt.1 fun h ↦ (mem_ball_zero_iff.1 (mem_ball_fin_one.2 h)).ne hx')
        left
        subst hD
        exact circleCellMap_of_abs_eq_one h1
      | 0, i => PEmpty.elim i
      | _ + 2, i => PEmpty.elim i)
    (isClosedBase := hD ▸ isClosed_prod_one)
    (union' := by
      subst hD
      refine eq_univ_of_forall fun p ↦ ?_
      by_cases hp : p.2 = 1
      · exact Or.inl hp
      · refine Or.inr (mem_iUnion.2 ⟨1, mem_iUnion.2 ⟨(p.1 : prodCell α 1), ?_⟩⟩)
        exact ⟨circleCellMap.symm p.2, ball_subset_closedBall (circleCellMap.map_target hp),
          Prod.ext rfl (circleCellMap.right_inv hp)⟩)

variable {M : TopCat.{0}} [DiscreteTopology M]

/-- Over a discrete base, every point of the homotopy fibre of `U × S¹ → U` over `b` is
`((b, y), const b)` for some `y`: the path is constant since `I` is connected. -/
theorem productFibration_fiber_eq (U : Opens M) (b : TopCat.of U)
    (q : ((productFibration (TopCat.of U) Circle 1).toRetractiveSpace.fiber b).right) :
    q.1.2 = ContinuousMap.const _ b ∧ q.1.1.1 = b := by
  have : DiscreteTopology (PointedTopCat.of (TopCat.of U) b).right :=
    inferInstanceAs (DiscreteTopology U)
  have hc : ∀ t, q.1.2 t = b := fun t =>
    (PreconnectedSpace.constant inferInstance q.1.2.continuous (x := t) (y := 0)).trans q.2.1
  refine ⟨ContinuousMap.ext hc, ?_⟩
  exact q.2.2.symm.trans (hc 1)

/-- The homotopy fibres of `U × S¹ → U` over a discrete base are path connected. -/
theorem productFibration_fiber_pathConnected (U : Opens M) (b : TopCat.of U) :
    PathConnectedSpace ((productFibration (TopCat.of U) Circle 1).toRetractiveSpace.fiber b).right
    := by
  let F : C(Circle, ((productFibration (TopCat.of U) Circle 1).toRetractiveSpace.fiber b).right) :=
    ⟨fun y => ⟨((b, y), ContinuousMap.const _ b), rfl, rfl⟩, by fun_prop⟩
  have hF : ∀ q, ∃ y, q = F y := fun q => by
    obtain ⟨h2, h1⟩ := productFibration_fiber_eq U b q
    exact ⟨q.1.1.2, Subtype.ext (Prod.ext (Prod.ext h1 rfl) h2)⟩
  refine ⟨⟨F 1⟩, fun q q' => ?_⟩
  obtain ⟨y, rfl⟩ := hF q
  obtain ⟨y', rfl⟩ := hF q'
  exact (PathConnectedSpace.joined y y').map F.continuous

/-- For `M` finite and discrete and `U ⊆ M` open, the sectioned Serre fibration
`pr₁ : U × S¹ → U`, section `u ↦ (u, 1)`, is an object of `A_U` for `k = 1`: `U × S¹` is `U × {1}`
with one 1-cell attached for each `u ∈ U`, and the fibres `S¹` are path connected. -/
noncomputable def circleObj [Finite M] (U : Opens M) : ConnectiveSectionedFibration U 1 where
  toSectionedSerreFibration := productFibration (TopCat.of U) Circle 1
  relCWComplex := prodRelCWComplex (α := U) _ (by
    ext ⟨a, y⟩
    exact ⟨fun ⟨_, h⟩ => (congrArg Prod.snd h).symm, fun h => ⟨a, Prod.ext rfl h.symm⟩⟩)
  isConnective b k hk := by
    obtain rfl : k = 0 := by omega
    have := productFibration_fiber_pathConnected U b
    exact (HomotopyGroup.pi0EquivZerothHomotopy).subsingleton

/-- The object `pr₁ : U × S¹ → U`, section `u ↦ (u, 1)`, of `A_U` for `M` the discrete two-point
space `{false, true}` (a 0-manifold), `U = M` and `k = 1`: the trivial circle bundle over two
points, built from `U × {1}` by attaching two 1-cells, with path-connected fibres `S¹`.
See more: Lurie, Higher Algebra, Remark 5.5.6.11 (objects of `A_U`). -/
noncomputable def boolS1Obj : ConnectiveSectionedFibration (⊤ : Opens (TopCat.of Bool)) 1 :=
  circleObj (M := TopCat.of Bool) ⊤

/-- The total space of `boolS1Obj` is not the section: `(u, -1)` lies off `s(U)`. -/
theorem boolS1Obj_ne_sect (u : (⊤ : Opens (TopCat.of Bool))) :
    (u, (-1 : Circle)) ≠ boolS1Obj.sect.hom u := fun h => by
  have h' : ((-1 : Circle) : ℂ) = 1 :=
    congrArg (fun q : (⊤ : Opens (TopCat.of Bool)) × Circle => (q.2 : ℂ)) h
  norm_num [Circle.coe_neg] at h'

/-- The homotopy fibres of `pr₁ : B × X → B` are path connected when `X` is: a point
`((u, y), γ)` is joined to `((b, y), const b)` by shrinking `γ` onto its start `b`, and then along
a path of `X`. -/
theorem productFibration_fiber_pathConnected_of_pathConnected (B : TopCat.{0}) (X : Type)
    [TopologicalSpace X] [PathConnectedSpace X] (x₀ : X) (b : B) :
    PathConnectedSpace ((productFibration B X x₀).toRetractiveSpace.fiber b).right := by
  let c : C(X, ((productFibration B X x₀).toRetractiveSpace.fiber b).right) :=
    ⟨fun y => ⟨((b, y), ContinuousMap.const _ b), rfl, rfl⟩, by fun_prop⟩
  have shrink : ∀ q, Joined q (c q.1.1.2) := fun q => by
    let K : C(I × I, B) := ⟨fun p => q.1.2 ⟨(σ p.1).1 * p.2.1, mul_mem (σ p.1).2 p.2.2⟩,
      q.1.2.continuous.comp ((((continuous_subtype_val.comp continuous_symm).comp
        continuous_fst).mul (continuous_subtype_val.comp continuous_snd)).subtype_mk _)⟩
    let H : C(I, ((productFibration B X x₀).toRetractiveSpace.fiber b).right) :=
      ⟨fun s => ⟨((q.1.2 (σ s), q.1.1.2), K.curry s), by
          refine (congrArg q.1.2 (Subtype.ext ?_)).trans q.2.1
          simp, by
          refine congrArg q.1.2 (Subtype.ext ?_)
          simp⟩, by fun_prop⟩
    refine ⟨⟨H, ?_, ?_⟩⟩
    · refine Subtype.ext (Prod.ext (Prod.ext ((congrArg q.1.2 (by simp)).trans q.2.2) rfl)
      (ContinuousMap.ext fun r => ?_))
      exact congrArg q.1.2 (Subtype.ext (by simp))
    · refine Subtype.ext (Prod.ext (Prod.ext ?_ rfl) (ContinuousMap.ext fun r => ?_))
      · exact (congrArg q.1.2 (Subtype.ext (by simp))).trans q.2.1
      · exact (congrArg q.1.2 (Subtype.ext (by simp))).trans q.2.1
  exact ⟨⟨c x₀⟩, fun q q' => ((shrink q).trans ((PathConnectedSpace.joined _ _).map
    c.continuous)).trans (shrink q').symm⟩

/-- `pr₁ : B × X → B` has `1`-connective fibres when `X` is path connected. -/
theorem productFibration_isConnective_one (B : TopCat.{0}) (X : Type) [TopologicalSpace X]
    [PathConnectedSpace X] (x₀ : X) :
    (productFibration B X x₀).toRetractiveSpace.IsConnective 1 := fun b k hk => by
  obtain rfl : k = 0 := by omega
  have := productFibration_fiber_pathConnected_of_pathConnected B X x₀ b
  exact (HomotopyGroup.pi0EquivZerothHomotopy).subsingleton

/-- A point `x` of `ℝ² = Fin 2 → ℝ` lies in the open unit ball (sup norm) iff
`|x 0| < 1` and `|x 1| < 1`. -/
theorem mem_ball_fin_two {x : Fin 2 → ℝ} :
    x ∈ ball (0 : Fin 2 → ℝ) 1 ↔ |x 0| < 1 ∧ |x 1| < 1 := by
  rw [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one, Fin.forall_fin_two, Real.norm_eq_abs,
    Real.norm_eq_abs]

/-- A point `x` of `ℝ² = Fin 2 → ℝ` lies in the closed unit ball (sup norm) iff
`|x 0| ≤ 1` and `|x 1| ≤ 1`. -/
theorem mem_closedBall_fin_two {x : Fin 2 → ℝ} :
    x ∈ closedBall (0 : Fin 2 → ℝ) 1 ↔ |x 0| ≤ 1 ∧ |x 1| ≤ 1 := by
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one, Fin.forall_fin_two,
    Real.norm_eq_abs, Real.norm_eq_abs]

/-- The characteristic map of the 2-cell `e¹ × e¹` of `α × S¹`, `α ≅ S¹` by `e`:
`x ↦ (e⁻¹ (-exp (π x₀ i)), -exp (π x₁ i))`. -/
noncomputable def torusCellMap (e : α ≃ₜ Circle) : PartialEquiv (Fin 2 → ℝ) (α × Circle) where
  toFun x := (e.symm (circleCellMap fun _ => x 0), circleCellMap fun _ => x 1)
  invFun p := ![circleCellMap.symm (e p.1) 0, circleCellMap.symm p.2 0]
  source := ball 0 1
  target := {p | e p.1 ≠ 1 ∧ p.2 ≠ 1}
  map_source' x hx := by
    rw [mem_ball_fin_two] at hx
    have h₀ : circleCellMap (fun _ => x 0) ≠ 1 :=
      circleCellMap.map_source ((mem_ball_fin_one (x := fun _ => x 0)).2 hx.1)
    have h₁ : circleCellMap (fun _ => x 1) ≠ 1 :=
      circleCellMap.map_source ((mem_ball_fin_one (x := fun _ => x 1)).2 hx.2)
    exact ⟨by rw [e.apply_symm_apply]; exact h₀, h₁⟩
  map_target' p hp := by
    rw [mem_ball_fin_two]
    exact ⟨mem_ball_fin_one.1 (circleCellMap.map_target hp.1),
      mem_ball_fin_one.1 (circleCellMap.map_target hp.2)⟩
  left_inv' x hx := by
    rw [mem_ball_fin_two] at hx
    have h₀ := circleCellMap.left_inv ((mem_ball_fin_one (x := fun _ => x 0)).2 hx.1)
    have h₁ := circleCellMap.left_inv ((mem_ball_fin_one (x := fun _ => x 1)).2 hx.2)
    ext i
    fin_cases i
    · simp only [e.apply_symm_apply, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      exact congrFun h₀ 0
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact congrFun h₁ 0
  right_inv' p hp := by
    have h₀ : (fun _ : Fin 1 => circleCellMap.symm (e p.1) 0) = circleCellMap.symm (e p.1) :=
      funext fun i => by rw [Fin.fin_one_eq_zero i]
    have h₁ : (fun _ : Fin 1 => circleCellMap.symm p.2 0) = circleCellMap.symm p.2 :=
      funext fun i => by rw [Fin.fin_one_eq_zero i]
    refine Prod.ext ?_ ?_
    · simp only [Matrix.cons_val_zero]
      rw [h₀, circleCellMap.right_inv hp.1, e.symm_apply_apply]
    · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [h₁, circleCellMap.right_inv hp.2]

/-- The inverse of `torusCellMap` is continuous on `(S¹ ∖ {1})²`. -/
theorem continuousOn_torusCellMap_symm (e : α ≃ₜ Circle) :
    ContinuousOn (torusCellMap e).symm (torusCellMap e).target := by
  refine continuousOn_pi.2 fun j => ?_
  fin_cases j
  · show ContinuousOn (fun p : α × Circle => circleCellMap.symm (e p.1) 0)
      {p | e p.1 ≠ 1 ∧ p.2 ≠ 1}
    exact (continuous_apply 0).comp_continuousOn
      (continuousOn_circleCellMap_symm.comp (e.continuous.comp continuous_fst).continuousOn
        fun _ hp => hp.1)
  · show ContinuousOn (fun p : α × Circle => circleCellMap.symm p.2 0)
      {p | e p.1 ≠ 1 ∧ p.2 ≠ 1}
    exact (continuous_apply 0).comp_continuousOn
      (continuousOn_circleCellMap_symm.comp continuous_snd.continuousOn fun _ hp => hp.2)

/-- The cells of `α × S¹` relative to `α × {1}`, `α ≅ S¹`: one 1-cell `{1} × e¹` and one 2-cell
`e¹ × e¹`. -/
def torusCell : ℕ → Type
  | 1 => Unit
  | 2 => Unit
  | _ => PEmpty

/-- The characteristic maps of the cells of `α × S¹` relative to `α × {1}`. -/
noncomputable def torusMap (e : α ≃ₜ Circle) :
    (n : ℕ) → torusCell n → PartialEquiv (Fin n → ℝ) (α × Circle)
  | 1, _ => prodCellMap (e.symm 1)
  | 2, _ => torusCellMap e
  | 0, i => PEmpty.elim i
  | _ + 3, i => PEmpty.elim i

/-- `circleCellMap` sends the closed unit ball of `ℝ¹` onto the circle. -/
theorem circleCellMap_surjOn (y : Circle) :
    ∃ x ∈ closedBall (0 : Fin 1 → ℝ) 1, circleCellMap x = y := by
  by_cases hy : y = 1
  · refine ⟨fun _ => 1, mem_closedBall_fin_one.2 (by simp), ?_⟩
    rw [hy]; exact circleCellMap_of_abs_eq_one (by simp)
  · exact ⟨circleCellMap.symm y, ball_subset_closedBall (circleCellMap.map_target hy),
      circleCellMap.right_inv hy⟩

/-- `α × S¹`, `α ≅ S¹` by `e`, is a finite relative CW complex relative to `D = α × {1}`, with
one 1-cell `{e⁻¹ 1} × e¹` and one 2-cell `e¹ × e¹`. -/
@[instance_reducible]
noncomputable def torusRelCWComplex (e : α ≃ₜ Circle) (D : Set (α × Circle))
    (hD : D = {p | p.2 = 1}) : Topology.RelCWComplex (univ : Set (α × Circle)) D :=
  Topology.RelCWComplex.mkFinite univ D torusCell (torusMap e)
    (eventually_isEmpty_cell := Filter.eventually_atTop.2 ⟨3, fun n hn ↦ by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
      exact (inferInstance : IsEmpty PEmpty.{1})⟩)
    (finite_cell := fun n ↦ match n with
      | 1 => (inferInstance : Finite Unit)
      | 2 => (inferInstance : Finite Unit)
      | 0 => (inferInstance : Finite PEmpty.{1})
      | _ + 3 => (inferInstance : Finite PEmpty.{1}))
    (source_eq := fun n i ↦ match n, i with
      | 1, _ => rfl
      | 2, _ => rfl
      | 0, i => PEmpty.elim i
      | _ + 3, i => PEmpty.elim i)
    (continuousOn := fun n i ↦ match n, i with
      | 1, _ => (continuous_const.prodMk continuous_circleCellMap).continuousOn
      | 2, _ => Continuous.continuousOn (by
          have h₀ : Continuous fun x : Fin 2 → ℝ => fun _ : Fin 1 => x 0 := by fun_prop
          have h₁ : Continuous fun x : Fin 2 → ℝ => fun _ : Fin 1 => x 1 := by fun_prop
          exact (e.symm.continuous.comp (continuous_circleCellMap.comp h₀)).prodMk
            (continuous_circleCellMap.comp h₁))
      | 0, i => PEmpty.elim i
      | _ + 3, i => PEmpty.elim i)
    (continuousOn_symm := fun n i ↦ match n, i with
      | 1, _ => continuousOn_circleCellMap_symm.comp continuous_snd.continuousOn
          fun _ hp => hp.2
      | 2, _ => continuousOn_torusCellMap_symm e
      | 0, i => PEmpty.elim i
      | _ + 3, i => PEmpty.elim i)
    (pairwiseDisjoint' := by
      rintro ⟨n, i⟩ - ⟨m, j⟩ - hne
      rw [Function.onFun, Set.disjoint_left]
      match n, i, m, j with
      | 1, (), 1, () => exact (hne rfl).elim
      | 2, (), 2, () => exact (hne rfl).elim
      | 1, (), 2, () =>
          rintro _ ⟨a, -, rfl⟩ ⟨b, hb, hba⟩
          exact (torusCellMap e).map_source hb |>.1 (by
            rw [show ((torusCellMap e) b).1 = e.symm 1 from congrArg Prod.fst hba]
            exact e.apply_symm_apply 1)
      | 2, (), 1, () =>
          rintro _ ⟨b, hb, rfl⟩ ⟨a, -, hab⟩
          exact (torusCellMap e).map_source hb |>.1 (by
            rw [show ((torusCellMap e) b).1 = e.symm 1 from (congrArg Prod.fst hab).symm]
            exact e.apply_symm_apply 1)
      | 0, i, _, _ => exact PEmpty.elim i
      | _ + 3, i, _, _ => exact PEmpty.elim i
      | 1, _, 0, j => exact PEmpty.elim j
      | 1, _, _ + 3, j => exact PEmpty.elim j
      | 2, _, 0, j => exact PEmpty.elim j
      | 2, _, _ + 3, j => exact PEmpty.elim j)
    (disjointBase' := fun n i ↦ match n, i with
      | 1, _ => by
        subst hD
        rw [Set.disjoint_left]
        rintro _ ⟨a, ha, rfl⟩ h
        exact circleCellMap.map_source ha h
      | 2, _ => by
        subst hD
        rw [Set.disjoint_left]
        rintro _ ⟨a, ha, rfl⟩ h
        exact ((torusCellMap e).map_source ha).2 h
      | 0, i => PEmpty.elim i
      | _ + 3, i => PEmpty.elim i)
    (mapsTo := fun n i ↦ match n, i with
      | 1, _ => by
        intro x hx
        have hx' : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 hx
        have h1 : |x 0| = 1 := le_antisymm
          (mem_closedBall_fin_one.1 (mem_closedBall_zero_iff.2 hx'.le))
          (not_lt.1 fun h ↦ (mem_ball_zero_iff.1 (mem_ball_fin_one.2 h)).ne hx')
        left
        subst hD
        exact circleCellMap_of_abs_eq_one h1
      | 2, _ => by
        intro x hx
        have hx' : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 hx
        have hc := mem_closedBall_fin_two.1 (mem_closedBall_zero_iff.2 hx'.le)
        have hb : ¬ (|x 0| < 1 ∧ |x 1| < 1) := fun h ↦
          (mem_ball_zero_iff.1 (mem_ball_fin_two.2 h)).ne hx'
        by_cases h1 : |x 1| = 1
        · left
          subst hD
          exact circleCellMap_of_abs_eq_one (x := fun _ => x 1) h1
        · have h0 : |x 0| = 1 := le_antisymm hc.1 (not_lt.1 fun h ↦
            hb ⟨h, lt_of_le_of_ne hc.2 h1⟩)
          right
          refine mem_iUnion₂.2 ⟨1, by norm_num, mem_iUnion.2 ⟨(show torusCell 1 from ()),
            fun _ => x 1,
            mem_closedBall_fin_one.2 hc.2, ?_⟩⟩
          refine Prod.ext ?_ rfl
          show e.symm 1 = e.symm (circleCellMap fun _ => x 0)
          rw [circleCellMap_of_abs_eq_one (x := fun _ => x 0) h0]
      | 0, i => PEmpty.elim i
      | _ + 3, i => PEmpty.elim i)
    (isClosedBase := hD ▸ isClosed_prod_one)
    (union' := by
      subst hD
      refine eq_univ_of_forall fun p ↦ ?_
      by_cases hp : p.2 = 1
      · exact Or.inl hp
      · by_cases hp1 : e p.1 = 1
        · refine Or.inr (mem_iUnion.2 ⟨1, mem_iUnion.2 ⟨(show torusCell 1 from ()), ?_⟩⟩)
          refine ⟨circleCellMap.symm p.2, ball_subset_closedBall (circleCellMap.map_target hp),
            Prod.ext ?_ (circleCellMap.right_inv hp)⟩
          show e.symm 1 = p.1
          rw [← hp1, e.symm_apply_apply]
        · refine Or.inr (mem_iUnion.2 ⟨2, mem_iUnion.2 ⟨(show torusCell 2 from ()), ?_⟩⟩)
          exact ⟨(torusCellMap e).symm p, ball_subset_closedBall
            ((torusCellMap e).map_target ⟨hp1, hp⟩), (torusCellMap e).right_inv ⟨hp1, hp⟩⟩)

/-- The circle `S¹` as the open `⊤` of itself. -/
def topCircleHomeomorph : (⊤ : Opens (TopCat.of Circle)) ≃ₜ Circle where
  toFun x := x.1
  invFun y := ⟨y, trivial⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val
  continuous_invFun := continuous_id.subtype_mk _

/-- The torus `pr₁ : S¹ × S¹ → S¹`, section `u ↦ (u, 1)`, as an object of `A_U` for `M = S¹` (a
1-manifold), `U = M` and `k = 1`: `S¹ × S¹` is built from `s(S¹) = S¹ × {1}` by attaching one
1-cell `{1} × e¹` and one 2-cell `e¹ × e¹`, and the fibres `S¹` are path connected.
See more: Lurie, Higher Algebra, Remark 5.5.6.11 (objects of `A_U`). -/
noncomputable def torusObj : ConnectiveSectionedFibration (⊤ : Opens (TopCat.of Circle)) 1 where
  toSectionedSerreFibration := productFibration (TopCat.of (⊤ : Opens (TopCat.of Circle))) Circle 1
  relCWComplex := torusRelCWComplex topCircleHomeomorph _ (by
    ext ⟨a, y⟩
    exact ⟨fun ⟨_, h⟩ => (congrArg Prod.snd h).symm, fun h => ⟨a, Prod.ext rfl h.symm⟩⟩)
  isConnective := productFibration_isConnective_one _ Circle 1

/-- The torus is not the section: `(u, -1)` lies off `s(S¹)`. -/
theorem torusObj_ne_sect (u : (⊤ : Opens (TopCat.of Circle))) :
    (u, (-1 : Circle)) ≠ torusObj.sect.hom u := fun h => by
  have h' : ((-1 : Circle) : ℂ) = 1 :=
    congrArg (fun q : (⊤ : Opens (TopCat.of Circle)) × Circle => (q.2 : ℂ)) h
  norm_num [Circle.coe_neg] at h'

end

end HT.Witnesses.AlgebraicTopology.FactorizationHomology.NonabelianPoincare.Sections
