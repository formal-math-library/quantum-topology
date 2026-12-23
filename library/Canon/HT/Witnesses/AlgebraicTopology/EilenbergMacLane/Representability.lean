import Canon.AlgebraicTopology.EilenbergMacLane.Representability
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.CWComplex.Classical.Finite
import Mathlib.Topology.Homotopy.Lifting

namespace HT.Witnesses.AlgebraicTopology.EilenbergMacLane.Representability

open Set Metric Real
open scoped Topology Topology.Homotopy unitInterval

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

/-- The endpoints `±1` of `D¹` go to the 0-cell `1`. -/
theorem circleCellMap_of_abs_eq_one {x : Fin 1 → ℝ} (hx : |x 0| = 1) : circleCellMap x = 1 := by
  apply Circle.ext
  show -Complex.exp (↑(π * x 0) * Complex.I) = 1
  rcases abs_eq (zero_le_one' ℝ) |>.1 hx with h | h <;> rw [h]
  · push_cast
    rw [mul_one, Complex.exp_pi_mul_I, neg_neg]
  · rw [show (↑(π * -1) : ℂ) * Complex.I = -(π * Complex.I) by push_cast; ring,
      Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num

/-- The unique point of `ℝ⁰` lies in the open unit ball. -/
theorem mem_zero_ball : ![] ∈ ball (0 : Fin 0 → ℝ) 1 := by
  rw [Subsingleton.elim ![] 0]
  exact mem_ball_self zero_lt_one

/-- The unique point of `ℝ⁰` lies in the closed unit ball. -/
theorem mem_zero_closedBall : ![] ∈ closedBall (0 : Fin 0 → ℝ) 1 :=
  ball_subset_closedBall mem_zero_ball

/-- The cells of `S¹ = e⁰ ∪ e¹`: one in dimension `0`, one in dimension `1`, none above. -/
def circleCell : ℕ → Type
  | 0 => Unit
  | 1 => Unit
  | _ + 2 => PEmpty

/-- The characteristic maps of `S¹ = e⁰ ∪ e¹`: the point `1`, and `circleCellMap`. -/
noncomputable def circleMap : (n : ℕ) → circleCell n → PartialEquiv (Fin n → ℝ) Circle
  | 0, _ => PartialEquiv.single ![] 1
  | 1, _ => circleCellMap
  | _ + 2, i => PEmpty.elim i

/-- The CW structure `S¹ = e⁰ ∪ e¹` on the unit circle (Mathlib's class, without Hausdorff). -/
@[instance_reducible]
noncomputable def circleCWComplex : _root_.Topology.CWComplex (univ : Set Circle) :=
  _root_.Topology.CWComplex.mkFinite univ circleCell circleMap
    (eventually_isEmpty_cell := Filter.eventually_atTop.2 ⟨2, fun n hn ↦ by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      exact (inferInstance : IsEmpty PEmpty.{1})⟩)
    (finite_cell := fun n ↦ match n with
      | 0 => (inferInstance : Finite Unit)
      | 1 => (inferInstance : Finite Unit)
      | _ + 2 => (inferInstance : Finite PEmpty.{1}))
    (source_eq := fun n i ↦ match n, i with
      | 0, _ => by simp [circleMap, ball, Matrix.empty_eq, eq_univ_iff_forall]
      | 1, _ => rfl
      | _ + 2, i => PEmpty.elim i)
    (continuousOn := fun n i ↦ match n, i with
      | 0, _ => continuousOn_const
      | 1, _ => by
        refine Continuous.continuousOn (continuous_induced_rng.2 ?_)
        show Continuous fun x : Fin 1 → ℝ ↦ -Complex.exp (↑(π * x 0) * Complex.I)
        fun_prop
      | _ + 2, i => PEmpty.elim i)
    (continuousOn_symm := fun n i ↦ match n, i with
      | 0, _ => continuousOn_const
      | 1, _ => by
        intro y hy
        have hy : y ≠ 1 := hy
        refine ContinuousAt.continuousWithinAt (continuousAt_pi.2 fun _ ↦ ?_)
        show ContinuousAt (fun y : Circle ↦ Complex.arg (-(y : ℂ)) / π) y
        refine ContinuousAt.div_const ?_ _
        refine (Complex.continuousAt_arg ?_).comp continuous_subtype_val.neg.continuousAt
        rw [Complex.mem_slitPlane_iff_arg]
        exact ⟨arg_neg_ne_pi hy, neg_ne_zero.2 (Circle.coe_ne_zero y)⟩
      | _ + 2, i => PEmpty.elim i)
    (pairwiseDisjoint' := by
      rintro ⟨n, i⟩ - ⟨m, j⟩ - hne
      rcases n with _ | _ | n <;> rcases m with _ | _ | m
      · obtain ⟨⟩ := i; obtain ⟨⟩ := j; exact (hne rfl).elim
      · rw [Function.onFun, Set.disjoint_left]
        rintro _ ⟨a, -, rfl⟩ ⟨b, hb, hba⟩
        have h : circleCellMap b ≠ 1 := circleCellMap.map_source hb
        exact h hba
      · exact PEmpty.elim j
      · rw [Function.onFun, Set.disjoint_left]
        rintro _ ⟨b, hb, rfl⟩ ⟨a, -, hab⟩
        have h : circleCellMap b ≠ 1 := circleCellMap.map_source hb
        exact h hab.symm
      · obtain ⟨⟩ := i; obtain ⟨⟩ := j; exact (hne rfl).elim
      · exact PEmpty.elim j
      all_goals exact PEmpty.elim i)
    (mapsTo_iff_image_subset := fun n i ↦ match n, i with
      | 0, _ => by simp [sphere_eq_empty_of_subsingleton one_ne_zero]
      | 1, _ => by
        intro x hx
        have hx' : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 hx
        have h1 : |x 0| = 1 := le_antisymm
          (mem_closedBall_fin_one.1 (mem_closedBall_zero_iff.2 hx'.le))
          (not_lt.1 fun h ↦ (mem_ball_zero_iff.1 (mem_ball_fin_one.2 h)).ne hx')
        simp only [mem_iUnion, mem_image]
        refine ⟨0, zero_lt_one, (show circleCell 0 from ()), ![], mem_zero_closedBall, ?_⟩
        exact (circleCellMap_of_abs_eq_one h1).symm
      | _ + 2, i => PEmpty.elim i)
    (union' := by
      refine eq_univ_of_forall fun y ↦ ?_
      simp only [mem_iUnion, mem_image]
      by_cases hy : y = 1
      · exact ⟨0, (show circleCell 0 from ()), ![], mem_zero_closedBall, hy.symm⟩
      · exact ⟨1, (show circleCell 1 from ()), circleCellMap.symm y,
          ball_subset_closedBall (circleCellMap.map_target hy), circleCellMap.right_inv hy⟩)

/-- The circle `S¹ = e⁰ ∪ e¹` is a CW complex: one 0-cell `1`, one 1-cell attached along the
constant map `S⁰ → {1}`. Milnor–Stasheff, Characteristic Classes, §6 (the sphere `Sⁿ` with one
0-cell and one `n`-cell, `n = 1`). -/
@[instance_reducible]
noncomputable def circleCWSpace : _root_.Topology.CWSpace Circle where
  toT2Space := inferInstance
  toCWComplex := circleCWComplex

attribute [local instance] circleCWSpace

/-- The deck group `2πℤ` of `Circle.exp : ℝ → S¹` is infinite cyclic. -/
noncomputable def zmultiplesTwoPiEquivInt : AddSubgroup.zmultiples (2 * π) ≃+ ℤ :=
  ((AddMonoidHom.ofInjective (f := zmultiplesHom ℝ (2 * π)) fun m n h => by
      simpa [zmultiplesHom_apply, Real.pi_ne_zero] using h).trans
    (AddEquiv.addSubgroupCongr (AddSubgroup.range_zmultiplesHom (2 * π)))).symm

/-- `π₁(S¹, 1) ≅ ℤ`, via the monodromy of the universal cover `Circle.exp : ℝ → S¹` (deck group
`2πℤ`), with `π₁` read as Mathlib's first homotopy group `π_ 1`. -/
noncomputable def homotopyGroupOneCircleEquiv :
    HomotopyGroup (Fin 1) Circle 1 ≃* Multiplicative ℤ :=
  let e : Circle.exp ⁻¹' {1} := ⟨0, Circle.exp_zero⟩
  HomotopyGroup.pi1MulEquivFundamentalGroup.trans
    ((Circle.isAddQuotientCoveringMap_exp.fundamentalGroupEquiv e).trans
      (MulOpposite.opMulEquiv.symm.trans (AddEquiv.toMultiplicative zmultiplesTwoPiEquivInt)))

/-- The contraction `(t, y) ↦ t • y` of the cube `I^N` to its corner `0`. -/
def cubeContract (N : Type) : C(I × (N → I), N → I) where
  toFun p k := ⟨(p.1 : ℝ) * p.2 k, unitInterval.mul_mem p.1.2 (p.2 k).2⟩
  continuous_toFun := continuous_pi fun k =>
    ((continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp ((continuous_apply k).comp continuous_snd))).subtype_mk _

/-- A map `γ : I^N → S¹` with `γ 0 = 1` lifts through `Circle.exp : ℝ → S¹`: lift the homotopy
`(t, y) ↦ γ (t • y)` from the constant map `1`. -/
theorem exists_lift_cube {N : Type} (γ : C(N → I, Circle)) (h0 : γ 0 = 1) :
    ∃ F : C(N → I, ℝ), ∀ y, Circle.exp (F y) = γ y := by
  let H : C(I × (N → I), Circle) := γ.comp (cubeContract N)
  have H_0 : ∀ a, H (0, a) = Circle.exp ((ContinuousMap.const (N → I) (0 : ℝ)) a) := by
    intro a
    have : cubeContract N (0, a) = 0 := funext fun k => Subtype.ext (zero_mul _)
    simp only [H, ContinuousMap.comp_apply, this, h0, ContinuousMap.const_apply,
      Circle.exp_zero]
  let G := Circle.isCoveringMap_exp.liftHomotopy H _ H_0
  refine ⟨G.comp ((ContinuousMap.const _ (1 : I)).prodMk (ContinuousMap.id _)), fun y => ?_⟩
  have h := congr_fun (Circle.isCoveringMap_exp.liftHomotopy_lifts H _ H_0) (1, y)
  have hc : cubeContract N (1, y) = y := funext fun k => Subtype.ext (one_mul _)
  rw [Function.comp_apply] at h
  calc Circle.exp (G (1, y)) = H (1, y) := h
    _ = γ y := by simp only [H, ContinuousMap.comp_apply, hc]

/-- A lift `F` of a loop `γ ∈ Ω^N(S¹, 1)` is constant on each face `{y | y k = c}`, `c ∈ {0, 1}`,
of the cube: the face is connected and `F` takes values in the discrete fibre over `1`. -/
theorem lift_face_const {N : Type} [DecidableEq N] (γ : Ω^ N Circle 1) (F : C(N → I, ℝ))
    (hF : ∀ y, Circle.exp (F y) = γ y) (k : N) {c : I} (hc : c = 0 ∨ c = 1) (z z' : N → I) :
    F (Function.update z k c) = F (Function.update z' k c) := by
  refine Circle.isCoveringMap_exp.const_of_comp (g := fun z => F (Function.update z k c))
    (F.continuous.comp (continuous_id.update k continuous_const)) (fun a a' => ?_) z z'
  rw [hF, hF, GenLoop.boundary γ _ ⟨k, by simpa using hc⟩,
    GenLoop.boundary γ _ ⟨k, by simpa using hc⟩]

/-- If `N` has two distinct elements, a lift `F` of a loop `γ ∈ Ω^N(S¹, 1)` is constant on the
boundary `∂I^N`: every boundary point lies on a face, which meets a face through the corner `0`. -/
theorem lift_boundary_const {N : Type} [DecidableEq N] (γ : Ω^ N Circle 1) (F : C(N → I, ℝ))
    (hF : ∀ y, Circle.exp (F y) = γ y) {i j : N} (hij : i ≠ j) :
    ∀ y ∈ Cube.boundary N, F y = F 0 := by
  rintro y ⟨k, hk⟩
  obtain ⟨l, hl⟩ : ∃ l, l ≠ k := by
    by_cases h : k = i
    · exact ⟨j, h ▸ hij.symm⟩
    · exact ⟨i, Ne.symm h⟩
  have hc : y k = 0 ∨ y k = 1 := hk
  set w : N → I := Function.update 0 k (y k)
  have hw : Function.update w l 0 = w := by
    rw [Function.update_eq_self_iff]
    exact (Function.update_of_ne hl (y k) (0 : N → I)).symm
  calc F y = F (Function.update y k (y k)) := by rw [Function.update_eq_self]
    _ = F w := lift_face_const γ F hF k hc y 0
    _ = F (Function.update w l 0) := by rw [hw]
    _ = F (Function.update 0 l 0) := lift_face_const γ F hF l (Or.inl rfl) w 0
    _ = F 0 := by rw [show Function.update (0 : N → I) l 0 = 0 from
        Function.update_eq_self_iff.2 rfl]

/-- If `N` has two distinct elements, every `γ ∈ Ω^N(S¹, 1)` is homotopic rel `∂I^N` to the
constant loop: `exp` of the straight-line homotopy from a lift `F` to the constant `F 0`. -/
theorem genLoop_homotopic_const {N : Type} [DecidableEq N] (γ : Ω^ N Circle 1) {i j : N}
    (hij : i ≠ j) : GenLoop.Homotopic γ GenLoop.const := by
  have hγ0 : γ 0 = 1 := GenLoop.boundary γ 0 ⟨i, Or.inl rfl⟩
  obtain ⟨F, hF'⟩ := exists_lift_cube γ.1 hγ0
  have hF : ∀ y, Circle.exp (F y) = γ y := hF'
  have hb := lift_boundary_const γ F hF hij
  have hF0 : Circle.exp (F 0) = 1 := (hF 0).trans hγ0
  exact ⟨{
    toFun := fun p => Circle.exp ((1 - (p.1 : ℝ)) * F p.2 + (p.1 : ℝ) * F 0)
    continuous_toFun := Circle.exp.continuous.comp
      (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (F.continuous.comp continuous_snd)).add
        ((continuous_subtype_val.comp continuous_fst).mul continuous_const))
    map_zero_left := fun y => by simpa using hF y
    map_one_left := fun y => by simpa using hF0
    prop' := fun t y hy => by
      show Circle.exp ((1 - (t : ℝ)) * F y + (t : ℝ) * F 0) = γ y
      rw [hb y hy, ← add_mul, sub_add_cancel, one_mul, hF0]
      exact (GenLoop.boundary γ y hy).symm }⟩

/-- `πᵢ(S¹, 1)` is trivial for `i ≠ 1`: `S¹` is path-connected, and aspherical by the lifting
argument above. -/
theorem subsingleton_homotopyGroup_circle (i : ℕ) (hi : i ≠ 1) :
    Subsingleton (HomotopyGroup (Fin i) Circle 1) := by
  match i, hi with
  | 0, _ => exact HomotopyGroup.pi0EquivZerothHomotopy.subsingleton
  | k + 2, _ =>
    exact ⟨fun a b => Quotient.inductionOn₂ a b fun p q => Quotient.sound
      ((genLoop_homotopic_const p (i := 0) (j := 1) (by simp)).trans
        (genLoop_homotopic_const q (i := 0) (j := 1) (by simp)).symm)⟩

/-- The circle `S¹ = e⁰ ∪ e¹`, based at its unique `0`-cell `1`, is a CW model of `K(ℤ, 1)`:
`π₁(S¹, 1) ≅ ℤ` (monodromy of the universal cover `ℝ → S¹`), `πᵢ(S¹, 1) = 0` for `i ≠ 1`, and the
`0`-skeleton is the basepoint. This is Hatcher's construction for `n = 1`, `G = ℤ = ⟨a | ⟩`: the
presentation complex of Corollary 1.28 is the wedge of one circle, already aspherical.
See more: Friedl, Algebraic Topology I–VI, §120.1, Definition (2) and example (2) (k = 1) (the
construction; `S¹` is a `K(ℤ, 1)`).
Catalogue: ht-con-construction-of-a-cw-model-for-k-g-n. -/
noncomputable def circleEilenbergMacLaneCWModel :
    EilenbergMacLaneCWModel (Multiplicative ℤ) 1 Circle 1 where
  iso := homotopyGroupOneCircleEquiv
  subsingleton := subsingleton_homotopyGroup_circle
  openCell_subset m hm j := by
    obtain rfl : m = 0 := by omega
    rintro _ ⟨x, -, rfl⟩
    rfl

end HT.Witnesses.AlgebraicTopology.EilenbergMacLane.Representability
