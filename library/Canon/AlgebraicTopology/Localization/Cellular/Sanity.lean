import Canon.AlgebraicTopology.Localization.Cellular
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Covering.Quotient
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.CWComplex.Classical.Finite

universe u

open CategoryTheory Limits unitInterval HomotopicalAlgebra

noncomputable section

namespace PointedTopCat

/-- The one-point based space. -/
def unitSpace : PointedTopCat.{u} := of PUnit.{u + 1} PUnit.unit

instance : Subsingleton unitSpace.{u}.right := inferInstanceAs (Subsingleton PUnit)

instance subsingleton_reducedCone_unitSpace :
    Subsingleton (reducedCone.obj unitSpace.{u}).right := by
  change Subsingleton (Quot _)
  refine ⟨fun a b ↦ ?_⟩
  induction a using Quot.ind
  induction b using Quot.ind
  exact Quot.sound ⟨.inl (Subsingleton.elim _ _), .inl (Subsingleton.elim _ _)⟩

instance subsingleton_loop_unitSpace : Subsingleton (loop.obj unitSpace.{u}).right :=
  ⟨fun _ _ ↦ Path.ext (funext fun _ ↦ Subsingleton.elim (α := unitSpace.{u}.right) _ _)⟩

/-- The based map to the one-point space. -/
def toUnitSpace (X : PointedTopCat.{u}) : X ⟶ unitSpace.{u} :=
  Under.homMk (TopCat.ofHom (ContinuousMap.const _ PUnit.unit)) (by ext ⟨⟩; rfl)

/-- The based map out of the one-point space. -/
def fromUnitSpace (Y : PointedTopCat.{u}) : unitSpace.{u} ⟶ Y :=
  Under.homMk (TopCat.ofHom (ContinuousMap.const _ Y.pt)) (by ext ⟨⟩; rfl)

theorem hom_ext_of_subsingleton {X Y : PointedTopCat.{u}} [Subsingleton Y.right] (f g : X ⟶ Y) :
    f = g := by
  ext x
  exact Subsingleton.elim _ _

theorem hom_ext_of_subsingleton_left {X Y : PointedTopCat.{u}} [Subsingleton X.right]
    (f g : X ⟶ Y) : f = g := by
  ext x
  rw [Subsingleton.elim x X.pt]
  exact (ConcreteCategory.congr_hom (Under.w f) PUnit.unit).trans
    (ConcreteCategory.congr_hom (Under.w g) PUnit.unit).symm

theorem basedHomotopic_of_subsingleton {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [Subsingleton Y] (f g : C(X, Y)) (x₀ : X) (y₀ : Y) :
    ContinuousMap.BasedHomotopic f g x₀ y₀ := by
  obtain rfl : f = g := ContinuousMap.ext fun _ ↦ Subsingleton.elim _ _
  exact ContinuousMap.HomotopicWith.refl f fun _ _ ↦ Set.mem_singleton_iff.2 (Subsingleton.elim _ _)

/-- Any two based subsingleton spaces are based homotopy equivalent. -/
def basedHomotopyEquivOfSubsingleton {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [Subsingleton X] [Subsingleton Y] (x₀ : X) (y₀ : Y) :
    ContinuousMap.BasedHomotopyEquiv x₀ y₀ where
  toFun := ⟨ContinuousMap.const _ y₀, rfl⟩
  invFun := ⟨ContinuousMap.const _ x₀, rfl⟩
  left_inv := basedHomotopic_of_subsingleton _ _ _ _
  right_inv := basedHomotopic_of_subsingleton _ _ _ _

theorem isTLocalSpace_of_subsingleton (T : Set ℕ) {Z : Type u} [TopologicalSpace Z]
    [Subsingleton Z] (z₀ : Z) : IsTLocalSpace T z₀ := by
  intro X Y _ _ _ _ _ _ _ _ x₀ y₀ ξ _
  exact ⟨fun g ↦ ⟨⟨ContinuousMap.const Y z₀, rfl⟩, basedHomotopic_of_subsingleton _ _ _ _⟩,
    fun _ _ _ ↦ basedHomotopic_of_subsingleton _ _ _ _⟩

/-- A based space isomorphic to a one-point space is a one-point space. -/
theorem subsingleton_right_of_iso {A B : PointedTopCat.{u}} (e : A ≅ B) [Subsingleton B.right] :
    Subsingleton A.right := by
  have : Subsingleton ((Under.forget (TopCat.of PUnit.{u + 1})).obj B) := ‹_›
  exact (TopCat.homeoOfIso ((Under.forget _).mapIso e)).injective.subsingleton

instance : Subsingleton (Under.mk (𝟙 (TopCat.of PUnit.{u + 1}))).right :=
  inferInstanceAs (Subsingleton PUnit)

/-- The one-point space `unitSpace` is the initial based space `Under.mk (𝟙 ∗)`. -/
def isoPoint : unitSpace.{u} ≅ Under.mk (𝟙 (TopCat.of PUnit.{u + 1})) where
  hom := Under.homMk (TopCat.ofHom (ContinuousMap.const _ PUnit.unit)) (by ext ⟨⟩; rfl)
  inv := Under.homMk (TopCat.ofHom (ContinuousMap.const _ PUnit.unit)) (by ext ⟨⟩; rfl)
  hom_inv_id := hom_ext_of_subsingleton _ _
  inv_hom_id := hom_ext_of_subsingleton _ _

/-- The empty wedge, with the one-point space as cofan point. -/
def emptyCofanIsColimit {ι : Type*} [IsEmpty ι] (Z : ι → PointedTopCat.{u}) :
    IsColimit (Cofan.mk unitSpace.{u} fun i : ι ↦ (isEmptyElim i : Z i ⟶ unitSpace)) :=
  Cofan.IsColimit.mk _ (fun t ↦ fromUnitSpace t.pt) (fun _ i ↦ isEmptyElim i)
    fun _ _ _ ↦ hom_ext_of_subsingleton_left (X := unitSpace) _ _

/-- Attaching no cells along an isomorphism `f`. -/
def emptyAttachCells {α : Type*} {A B : α → PointedTopCat.{u}} (g : ∀ a, A a ⟶ B a)
    {Y₁ Y₂ : PointedTopCat.{u}} (f : Y₁ ⟶ Y₂) (hf : IsIso f) : AttachCells.{u} g f where
  ι := PEmpty
  π i := i.elim
  cofan₁ := Cofan.mk unitSpace fun i ↦ isEmptyElim i
  cofan₂ := Cofan.mk unitSpace fun i ↦ isEmptyElim i
  isColimit₁ := emptyCofanIsColimit _
  isColimit₂ := emptyCofanIsColimit _
  m := 𝟙 _
  hm i := i.elim
  g₁ := fromUnitSpace Y₁
  g₂ := fromUnitSpace Y₂
  isPushout := IsPushout.of_vert_isIso ⟨hom_ext_of_subsingleton_left (X := unitSpace) _ _⟩

/-- The identity of `ULift S¹` and `S¹` is a based homotopy equivalence. -/
def uliftCircleEquiv :
    ContinuousMap.BasedHomotopyEquiv (ULift.up 1 : ULift.{u} Circle) (1 : Circle) where
  toFun := ⟨⟨Homeomorph.ulift, Homeomorph.ulift.continuous⟩, rfl⟩
  invFun := ⟨⟨Homeomorph.ulift.symm, Homeomorph.ulift.symm.continuous⟩, rfl⟩
  left_inv := by
    refine ContinuousMap.HomotopicWith.refl _ ?_
    rintro x rfl
    rfl
  right_inv := by
    refine ContinuousMap.HomotopicWith.refl _ ?_
    rintro x rfl
    rfl

/-- The reduced suspension of a path connected space is path connected. -/
theorem pathConnectedSpace_suspension (X : PointedTopCat.{u}) [PathConnectedSpace X.right] :
    PathConnectedSpace (suspension.obj X).right :=
  haveI : PathConnectedSpace I := isPathConnected_iff_pathConnectedSpace.1
    ((convex_Icc (0 : ℝ) 1).isPathConnected (Set.nonempty_Icc.2 zero_le_one))
  Function.Surjective.pathConnectedSpace (fun q ↦ Quot.exists_rep q) continuous_quot_mk

/-- Iterated reduced suspensions of a path connected space are path connected. -/
theorem pathConnectedSpace_iteratedSuspension (X : PointedTopCat.{u}) [PathConnectedSpace X.right] :
    ∀ n, PathConnectedSpace ((iteratedSuspension n).obj X).right
  | 0 => inferInstanceAs (PathConnectedSpace X.right)
  | n + 1 =>
    haveI := pathConnectedSpace_iteratedSuspension X n
    pathConnectedSpace_suspension ((iteratedSuspension n).obj X)

open Set Metric Real in
/-- `arg (exp (θ i)) = θ` for `θ ∈ (-π, π)`. -/
theorem arg_exp_mul_I_of_mem {θ : ℝ} (h₁ : -π < θ) (h₂ : θ < π) :
    Complex.arg (Complex.exp (θ * Complex.I)) = θ := by
  rw [Complex.arg_exp_mul_I, toIocMod_eq_self]
  exact ⟨h₁, by linarith⟩

open Set Metric Real in
/-- On the unit circle, `exp (arg y · i) = y`. -/
theorem exp_arg_mul_I_circle (y : Circle) :
    Complex.exp (Complex.arg (y : ℂ) * Complex.I) = y := by
  simpa [Circle.norm_coe] using Complex.norm_mul_exp_arg_mul_I (y : ℂ)

open Set Metric Real in
/-- A point `x` of `ℝ¹ = Fin 1 → ℝ` lies in the open unit ball iff `|x 0| < 1`. -/
theorem mem_ball_fin_one {x : Fin 1 → ℝ} : x ∈ ball (0 : Fin 1 → ℝ) 1 ↔ |x 0| < 1 := by
  rw [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one, Fin.forall_fin_one, Real.norm_eq_abs]

open Set Metric Real in
/-- A point `x` of `ℝ¹ = Fin 1 → ℝ` lies in the closed unit ball iff `|x 0| ≤ 1`. -/
theorem mem_closedBall_fin_one {x : Fin 1 → ℝ} :
    x ∈ closedBall (0 : Fin 1 → ℝ) 1 ↔ |x 0| ≤ 1 := by
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one, Fin.forall_fin_one,
    Real.norm_eq_abs]

open Set Metric Real in
/-- For `y ≠ 1` on the circle, `arg (-y) ≠ π`: `-y` avoids the branch cut of `arg`. -/
theorem arg_neg_ne_pi {y : Circle} (hy : y ≠ 1) : Complex.arg (-(y : ℂ)) ≠ π := fun h ↦ hy <| by
  have := exp_arg_mul_I_circle (-y)
  rw [Circle.coe_neg, h, Complex.exp_pi_mul_I] at this
  exact Circle.ext (by simpa using this.symm)

open Set Metric Real in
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

open Set Metric Real in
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

open Set Metric Real in
/-- The unique point of `ℝ⁰` lies in the open unit ball. -/
theorem mem_zero_ball : ![] ∈ ball (0 : Fin 0 → ℝ) 1 := by
  rw [Subsingleton.elim ![] 0]
  exact mem_ball_self zero_lt_one

open Set Metric Real in
/-- The unique point of `ℝ⁰` lies in the closed unit ball. -/
theorem mem_zero_closedBall : ![] ∈ closedBall (0 : Fin 0 → ℝ) 1 :=
  ball_subset_closedBall mem_zero_ball

open Set Metric Real in
/-- The cells of `S¹ = e⁰ ∪ e¹`: one in dimension `0`, one in dimension `1`, none above. -/
def circleCell : ℕ → Type
  | 0 => Unit
  | 1 => Unit
  | _ + 2 => PEmpty

open Set Metric Real in
/-- The characteristic maps of `S¹ = e⁰ ∪ e¹`: the point `1`, and `circleCellMap`. -/
noncomputable def circleMap : (n : ℕ) → circleCell n → PartialEquiv (Fin n → ℝ) Circle
  | 0, _ => PartialEquiv.single ![] 1
  | 1, _ => circleCellMap
  | _ + 2, i => PEmpty.elim i

open Set Metric Real in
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

/-- The CW structure `S¹ = e⁰ ∪ e¹` on the unit circle. -/
@[instance_reducible]
noncomputable def circleCWSpace : _root_.Topology.CWSpace Circle where
  toT2Space := inferInstance
  toCWComplex := circleCWComplex

open Function in
/-- Contraction of the cube to the corner `0`: `(t, y) ↦ t • y`. -/
def cubeScale {N : Type*} : C(I × (N → I), N → I) where
  toFun ty k := ⟨ty.1.1 * (ty.2 k).1, unitInterval.mul_mem ty.1.2 (ty.2 k).2⟩
  continuous_toFun := continuous_pi fun k ↦ Continuous.subtype_mk
    ((continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp ((continuous_apply k).comp continuous_snd))) _

open Function in
/-- If `ℝ` covers `X`, every generalized loop `(Iᴺ, ∂Iᴺ) → (X, x)` with `|N| ≥ 2` is homotopic
rel `∂Iᴺ` to the constant loop. -/
theorem genLoop_homotopic_const {N : Type*} [DecidableEq N] {X : Type*} [TopologicalSpace X]
    {p : ℝ → X} {x : X} (hp : IsCoveringMap p) {i j : N} (hij : i ≠ j) {e₀ : ℝ}
    (he₀ : p e₀ = x) (γ : GenLoop N X x) : GenLoop.Homotopic γ GenLoop.const := by
  have h0 : (fun _ ↦ 0 : N → I) ∈ Cube.boundary N := ⟨i, Or.inl rfl⟩
  let H : C(I × (N → I), X) := (γ : C(N → I, X)).comp cubeScale
  have H0 : ∀ y, H (0, y) = p (ContinuousMap.const (N → I) e₀ y) := fun y ↦ by
    have hy : cubeScale ((0 : I), y) = fun _ ↦ 0 := funext fun k ↦ Subtype.ext (zero_mul _)
    simp only [H, ContinuousMap.comp_apply, hy, ContinuousMap.const_apply, he₀]
    exact γ.2 _ h0
  let L := hp.liftHomotopy H (ContinuousMap.const _ e₀) H0
  let Γ : C(N → I, ℝ) := L.comp ((ContinuousMap.const _ (1 : I)).prodMk (ContinuousMap.id _))
  have hΓ : ∀ y, p (Γ y) = γ y := fun y ↦ by
    have h := congr_fun (hp.liftHomotopy_lifts H _ H0) ((1 : I), y)
    have hy : cubeScale ((1 : I), y) = y := funext fun k ↦ Subtype.ext (one_mul _)
    simp only [comp_apply] at h
    change p (L ((1 : I), y)) = γ y
    rw [h]
    simp only [H, ContinuousMap.comp_apply, hy]
    rfl
  have hfib : ∀ y ∈ Cube.boundary N, Γ y ∈ p ⁻¹' {x} := fun y hy ↦ by
    simp only [Set.mem_preimage, Set.mem_singleton_iff, hΓ]
    exact γ.2 y hy
  have hdisc : _root_.IsDiscrete (p ⁻¹' {x}) :=
    isDiscrete_iff_discreteTopology.2 (hp x).discreteTopology_fiber
  have face : ∀ (k : N) (a : I), (a = 0 ∨ a = 1) → ∀ y z : N → I, y k = a → z k = a →
      Γ y = Γ z := by
    intro k a ha y z hy hz
    have hS : _root_.IsPreconnected (Set.range fun w : N → I ↦ update w k a) :=
      isPreconnected_range (continuous_id.update k continuous_const)
    refine hS.constant_of_mapsTo hdisc Γ.continuous.continuousOn ?_ ⟨y, ?_⟩ ⟨z, ?_⟩
    · rintro _ ⟨w, rfl⟩
      exact hfib _ ⟨k, by simpa using ha⟩
    · simp [← hy]
    · simp [← hz]
  let c := Γ fun _ ↦ 0
  have hc : ∀ y ∈ Cube.boundary N, Γ y = c := by
    rintro y ⟨k, hk⟩
    obtain ⟨k', hk'⟩ : ∃ k', k' ≠ k := if h : i = k then ⟨j, h ▸ hij.symm⟩ else ⟨i, h⟩
    have h1 := face k (y k) hk y (update (fun _ ↦ 0) k (y k)) rfl (by simp)
    have h2 := face k' 0 (Or.inl rfl) (update (fun _ ↦ 0) k (y k)) (fun _ ↦ 0)
      (by simp [hk']) rfl
    exact h1.trans h2
  have hpc : p c = x := by
    have := hfib _ h0
    simpa using this
  refine ⟨{ toFun := fun ty ↦ p ((1 - ty.1.1) * Γ ty.2 + ty.1.1 * c)
            continuous_toFun := hp.continuous.comp (by fun_prop)
            map_zero_left := fun y ↦ by simpa using hΓ y
            map_one_left := fun y ↦ by simpa using hpc
            prop' := fun t y hy ↦ by
              simp only [ContinuousMap.coe_mk, hc y hy]
              rw [show (1 - (t : ℝ)) * c + t * c = c by ring, hpc]
              exact (γ.2 y hy).symm }⟩

open Function in
/-- If `ℝ` covers `X`, then `π_N(X, x)` is trivial for `|N| ≥ 2`. -/
theorem subsingleton_homotopyGroup {N : Type*} [DecidableEq N] {X : Type*}
    [TopologicalSpace X] {p : ℝ → X} {x : X} (hp : IsCoveringMap p) {i j : N} (hij : i ≠ j) {e₀ : ℝ}
    (he₀ : p e₀ = x) : Subsingleton (HomotopyGroup N X x) :=
  ⟨fun a b ↦ Quotient.inductionOn₂ a b fun γ δ ↦ Quotient.sound <|
    GenLoop.Homotopic.equiv.trans (genLoop_homotopic_const hp hij he₀ γ)
      (GenLoop.Homotopic.equiv.symm (genLoop_homotopic_const hp hij he₀ δ))⟩

open Function in
/-- `ℝ → S¹`, `t ↦ e^{it}`, into `ULift Circle`. -/
def expU (t : ℝ) : ULift.{u} Circle := ULift.up (Circle.exp t)

theorem isAddQuotientCoveringMap_expU :
    IsAddQuotientCoveringMap expU.{u} (AddSubgroup.zmultiples (2 * Real.pi)) :=
  Circle.isAddQuotientCoveringMap_exp.homeomorph_comp Homeomorph.ulift.symm

theorem expU_zero : expU.{u} 0 = ULift.up 1 := by simp [expU]

open Function in
/-- A group with an injective homomorphism into a commutative group is commutative. -/
theorem mul_comm_of_injective {G H : Type*} {_ : Group G} [CommGroup H] (f : G →* H)
    (hf : Injective f) (a b : G) : a * b = b * a :=
  hf (by rw [map_mul, map_mul, mul_comm])

open Function in
/-- `π₁(S¹) ≃* (2πℤ)ᵐᵒᵖ`, the deck group of `exp : ℝ → S¹`. -/
def fgEquiv : FundamentalGroup (ULift.{u} Circle) (ULift.up 1) ≃*
    (Multiplicative (AddSubgroup.zmultiples (2 * Real.pi)))ᵐᵒᵖ :=
  isAddQuotientCoveringMap_expU.fundamentalGroupEquiv ⟨0, expU_zero⟩

open Function in
/-- `π₁ ≃* FundamentalGroup`, for the group law `HomotopyGroup.Pi 1` carries. -/
def piOneEquiv : HomotopyGroup.Pi 1 (ULift.{u} Circle) (ULift.up 1) ≃*
    FundamentalGroup (ULift.{u} Circle) (ULift.up 1) where
  toEquiv := homotopyGroupEquivFundamentalGroupOfUnique (Fin 1)
  map_mul' a b := Quotient.inductionOn₂ a b fun p q ↦ by
    simp only [HomotopyGroup.mul_spec (i := default)]
    apply Quotient.sound
    rw [HomotopyGroup.genLoopEquivOfUnique_transAt (Fin 1) p q]

open Function in
/-- `π₁(S¹)` is abelian. -/
theorem mul_comm_pi_one (a b : HomotopyGroup.Pi 1 (ULift.{u} Circle) (ULift.up 1)) :
    a * b = b * a :=
  mul_comm_of_injective (piOneEquiv.{u}.trans fgEquiv.{u}).toMonoidHom (MulEquiv.injective _) a b

open Function in
/-- The set `T` of all primes. -/
def allPrimes : Set ℕ := {p | p.Prime}

open Function in
/-- At `T` = all primes, `ℤ_T = ℤ`: every bijection is a localization at `T`. -/
theorem isLocalizedModule_of_bijective {M M' : Type*} [AddCommGroup M] [AddCommGroup M']
    (f : M →ₗ[ℤ] M') (hf : Bijective f) : IsLocalizedModule (Int.primeToSubmonoid allPrimes) f where
  map_units s := by
    obtain ⟨-, h⟩ := Int.mem_primeToSubmonoid.1 s.2
    have : IsUnit (s : ℤ) := by
      rw [Int.isUnit_iff_natAbs_eq]
      by_contra h1
      obtain ⟨q, hq, hdvd⟩ := Nat.exists_prime_and_dvd h1
      exact h q hq hq (Int.natCast_dvd.2 hdvd)
    exact this.map (algebraMap ℤ _)
  surj y := by
    obtain ⟨x, rfl⟩ := hf.2 y
    exact ⟨(x, 1), one_smul _ _⟩
  exists_of_eq h := ⟨1, by simpa using hf.1 h⟩

open Function in
/-- `φ_* = id` on `π₁(S¹)^{ab}`. -/
theorem mapHom_bijective :
    Bijective (MonoidHom.toAdditive (Abelianization.map (HomotopyGroup.mapHom
      (ContinuousMap.id (ULift.{u} Circle)) (x₀ := ULift.up 1) rfl 0))).toIntLinearMap := by
  have h : HomotopyGroup.mapHom (ContinuousMap.id (ULift.{u} Circle)) (x₀ := ULift.up 1) rfl 0 =
      MonoidHom.id _ := by
    ext a
    induction a using Quotient.inductionOn
    rfl
  simp only [h]
  erw [Abelianization.map_id]
  exact Function.bijective_id

instance : PathConnectedSpace (ULift.{u} Circle) :=
  isAddQuotientCoveringMap_expU.toIsQuotientMap.surjective.pathConnectedSpace
    isAddQuotientCoveringMap_expU.continuous

open Function in
/-- `πₙ(S¹) = 0` for `n ≥ 2`. -/
theorem subsingleton_pi_circle (n : ℕ) (hn : 2 ≤ n) :
    Subsingleton (HomotopyGroup.Pi n (ULift.{u} Circle) (ULift.up 1)) :=
  subsingleton_homotopyGroup isAddQuotientCoveringMap_expU.isCoveringMap
    (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) (by simp [Fin.ext_iff]) expU_zero

namespace OneCell

variable (Z : PointedTopCat.{u})

/-- `∗ ∪_Z CZ`, the pushout of `Z → ∗` along `Z → CZ`. -/
abbrev space : PointedTopCat.{u} := pushout (toUnitSpace Z) (reducedConeIncl.app Z)

/-- The stages: `∗` at stages `0` and `1`, then `∗ ∪_Z CZ`. -/
def stage : ℕ → PointedTopCat.{u}
  | 0 | 1 => unitSpace
  | _ + 2 => space Z

/-- The stage maps. -/
def stageMap : ∀ n, stage Z n ⟶ stage Z (n + 1)
  | 0 => 𝟙 _
  | 1 => pushout.inl _ _
  | _ + 2 => 𝟙 _

/-- The sequence of stages. -/
abbrev F : ℕ ⥤ PointedTopCat.{u} := Functor.ofSequence (stageMap Z)

theorem F_map_succ (n : ℕ) : (F Z).map (homOfLE (Order.le_succ n)) = stageMap Z n :=
  Functor.ofSequence_map_homOfLE_succ _ n

/-- The maps to the colimit. -/
def inclApp : ∀ n, stage Z n ⟶ space Z
  | 0 | 1 => fromUnitSpace _
  | _ + 2 => 𝟙 _

/-- The cocone `Xₙ → ∗ ∪_Z CZ`. -/
def incl : F Z ⟶ (Functor.const ℕ).obj (space Z) :=
  NatTrans.ofSequence (inclApp Z) fun n ↦ by
    match n with
    | 0 | 1 => exact hom_ext_of_subsingleton_left (X := unitSpace) _ _
    | n + 2 =>
      rw [Functor.ofSequence_map_homOfLE_succ]
      rfl

theorem ι_app_add_two (s : Cocone (F Z)) (n : ℕ) : s.ι.app (n + 2) = s.ι.app 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← ih, ← s.w (homOfLE (Nat.le_add_right (n + 2) 1)), Functor.ofSequence_map_homOfLE_succ]
    exact (Category.id_comp _).symm

/-- `∗ ∪_Z CZ` is the colimit of its stages. -/
def isColimit : IsColimit (Cocone.mk (space Z) (incl Z)) where
  desc s := s.ι.app 2
  fac s n := by
    match n with
    | 0 | 1 => exact hom_ext_of_subsingleton_left (X := unitSpace) _ _
    | n + 2 => exact (Category.id_comp _).trans (ι_app_add_two Z s n).symm
  uniq s m hm := (Category.id_comp _).symm.trans (hm 2)

/-- The single cell `CZ`, attached at stage `1` along `Z → ∗`; no cells at other stages. -/
def attachCells {J : ObjectProperty PointedTopCat.{u}} (hZ : J Z) :
    ∀ n, AttachCells.{u} (fun (Z' : Subtype J) ↦ reducedConeIncl.app Z'.1)
      ((F Z).map (homOfLE (Order.le_succ n)))
  | 0 => emptyAttachCells _ _ (by rw [F_map_succ]; exact inferInstanceAs (IsIso (𝟙 _)))
  | 1 =>
    { ι := PUnit
      π _ := ⟨Z, hZ⟩
      cofan₁ := Cofan.mk Z fun _ ↦ 𝟙 Z
      cofan₂ := Cofan.mk (reducedCone.obj Z) fun _ ↦ 𝟙 _
      isColimit₁ := Cofan.IsColimit.mk _ (fun t ↦ t.inj PUnit.unit)
        (fun _ _ ↦ Category.id_comp _) fun _ _ hm ↦ (Category.id_comp _).symm.trans (hm _)
      isColimit₂ := Cofan.IsColimit.mk _ (fun t ↦ t.inj PUnit.unit)
        (fun _ _ ↦ Category.id_comp _) fun _ _ hm ↦ (Category.id_comp _).symm.trans (hm _)
      m := reducedConeIncl.app Z
      hm _ := by simp
      g₁ := toUnitSpace Z
      g₂ := pushout.inr _ _
      isPushout := by
        rw [F_map_succ]
        exact IsPushout.of_hasPushout _ _ }
  | n + 2 => emptyAttachCells _ _ (by rw [F_map_succ]; exact inferInstanceAs (IsIso (𝟙 _)))

end OneCell

/-- The `J`-cell complex `∗ ∪_Z CZ` with the single cell `CZ`, attached at stage `1` along
`Z → ∗`. -/
def oneCellComplex (J : ObjectProperty PointedTopCat.{u}) (Z : PointedTopCat.{u}) (hZ : J Z) :
    JCellComplex J (OneCell.space Z) where
  F := OneCell.F Z
  isoBot := isoPoint
  incl := OneCell.incl Z
  isColimit := OneCell.isColimit Z
  fac := hom_ext_of_subsingleton_left _ _
  attachCells n _ := OneCell.attachCells Z hZ n

/-- The spheres `Sⁿ⁺¹ = Σⁿ S¹`, `n ≥ 0`. -/
def spheres : ObjectProperty PointedTopCat.{u} :=
  fun Y ↦ ∃ n, Nonempty (Y ≅ circleSphere n)

/-- `S² = CS¹/S¹` as a `J`-cell complex for `J` the spheres: one cell `CS¹`, attached to the
point along `S¹ → ∗`.
Catalogue: ht-def-j-cell-complex-cell-attaching-map. -/
def sphereTwoCellComplex : JCellComplex spheres.{u} (OneCell.space circle.{u}) :=
  oneCellComplex spheres circle ⟨0, ⟨Iso.refl _⟩⟩

/-- The one-point `J`-cell complex: every stage is `∗`, with no cells. -/
def pointCellComplex (J : ObjectProperty PointedTopCat.{u}) : JCellComplex J unitSpace.{u} where
  F := (Functor.const ℕ).obj unitSpace
  isoBot := isoPoint
  incl := 𝟙 _
  isColimit :=
    { desc s := fromUnitSpace s.pt
      fac _ _ := hom_ext_of_subsingleton_left (X := unitSpace) _ _
      uniq _ _ _ := hom_ext_of_subsingleton_left (X := unitSpace) _ _ }
  fac := hom_ext_of_subsingleton (Y := unitSpace) _ _
  attachCells _ _ := emptyAttachCells _ _ (inferInstanceAs (IsIso (𝟙 unitSpace)))

/-- The one-point complex for the collection of all based spaces. -/
def pointCellComplexTrue : JCellComplex (fun _ ↦ True) unitSpace.{u} := pointCellComplex _

/-- The one-point T-CW complex over a model `L`: no cells. -/
def pointTCWComplex {T : Set ℕ} (L : CircleLocalization.{u} T) : TCWComplex L unitSpace.{u} where
  toRelativeCellComplex := pointCellComplex _
  summand_iso _ k := (k : PEmpty).elim

/-- `S²_T = CS¹_T/S¹_T` as a T-CW complex over any model `L`: one 2-cell, a cone on `S¹_T`,
attached at stage `1` along `S¹_T → ∗`.
Catalogue: ht-def-t-local-cw-complex. -/
def sphereTwoTCWComplex {T : Set ℕ} (L : CircleLocalization.{u} T) :
    TCWComplex L (OneCell.space L.obj) where
  toRelativeCellComplex := oneCellComplex _ L.obj (Or.inr ⟨Iso.refl _⟩)
  summand_iso n k := by
    match n, k with
    | 1, _ => exact ⟨le_rfl, ⟨Iso.refl _⟩⟩
    | 0, k | _ + 2, k => exact (k : PEmpty).elim

/-- `S¹_T = S¹` for `T` the set of all primes: `ℤ_T = ℤ`, and `φ = id : S¹ → S¹` induces the
localization `ℤ → ℤ`; `S¹ = K(ℤ, 1)` by the covering `exp : ℝ → S¹`, and `S¹ = e⁰ ∪ e¹` is a
CW complex. This is the identity localization.
Catalogue: ht-con-cellular-construction-of-localized-spheres-s-i-t. -/
def integralCircle : CircleLocalization.{u} allPrimes where
  carrier := ULift.{u} Circle
  pt := ULift.up 1
  toFun := ContinuousMap.id _
  map_one := rfl
  pathConnectedSpace := inferInstance
  subsingleton_homotopyGroup := subsingleton_pi_circle
  mul_comm := mul_comm_pi_one
  isLocalizedModule := isLocalizedModule_of_bijective _ mapHom_bijective
  isCWType := ⟨Circle, inferInstance, circleCWSpace, 1, ⟨uliftCircleEquiv⟩⟩

/-- `S²_T = CS¹_T/S¹_T` over the identity localization `S¹_T = S¹` (`T` all primes): one
2-cell at stage `1`.
Catalogue: ht-def-t-local-cw-complex. -/
def integralSphereTwoTCWComplex :
    TCWComplex integralCircle.{u} (OneCell.space integralCircle.obj) :=
  sphereTwoTCWComplex integralCircle

namespace JCellComplex

variable {J : ObjectProperty PointedTopCat.{u}} {X : PointedTopCat.{u}} (K : JCellComplex J X)

/-- `X₀ = ∗`: every point of `X₀` goes to the basepoint of `X`. Fails if `X₀` is arbitrary (a
relative cell complex on some `X₀ ≠ ∗`). Catalogue: ht-def-j-cell-complex-cell-attaching-map. -/
theorem incl_zero_apply (x : (K.F.obj 0).right) : (K.incl.app 0).right.hom x = X.pt := by
  haveI : Subsingleton (K.F.obj 0).right := subsingleton_right_of_iso K.isoBot
  rw [Subsingleton.elim x (K.F.obj 0).pt]
  exact ConcreteCategory.congr_hom (Under.w (K.incl.app 0)) PUnit.unit

/-- The base of each cell is its attaching map: `Z → CZ → X` is `Z → X_j → X`. Fails if the cell
or the attaching map is not the restriction of the pushout data (a constant map, the wrong stage).
Catalogue: ht-def-j-cell-complex-cell-attaching-map. -/
theorem cell_comp_base (γ : K.Cells) :
    reducedConeIncl.app γ.i.1 ≫ K.cell γ = K.attachingMap γ ≫ K.incl.app γ.j := by
  obtain ⟨j, hj, k⟩ := γ
  have hn : K.F.map (homOfLE (Order.le_succ j)) ≫ K.incl.app (Order.succ j) = K.incl.app j := by
    simpa using K.incl.naturality (homOfLE (Order.le_succ j))
  have hm := (K.attachCells j hj).hm k
  have hw := (K.attachCells j hj).isPushout.w
  have e1 : (K.attachCells j hj).cofan₁.inj k ≫ (K.attachCells j hj).g₁ ≫
      K.F.map (homOfLE (Order.le_succ j)) = reducedConeIncl.app ((K.attachCells j hj).π k).1 ≫
        (K.attachCells j hj).cofan₂.inj k ≫ (K.attachCells j hj).g₂ := by
    rw [hw, ← Category.assoc, hm, Category.assoc]
  calc _ = ((K.attachCells j hj).cofan₁.inj k ≫ (K.attachCells j hj).g₁ ≫
        K.F.map (homOfLE (Order.le_succ j))) ≫ K.incl.app (Order.succ j) := by
        rw [e1]; simp only [Category.assoc]; try rfl
    _ = _ := by
      rw [← hn]; simp only [attachingMap, Category.assoc]
      exact (Category.assoc _ _ _).symm

/-- A cell of a `J`-cell complex is Mathlib's cell `RelativeCellComplex.Cells.ι` of the
underlying relative cell complex. Fails if the cell is not the restriction of `CJ_j → X`.
Catalogue: ht-def-j-cell-complex-cell-attaching-map. -/
theorem cell_eq_cells_ι (γ : K.Cells) :
    K.cell γ = HomotopicalAlgebra.RelativeCellComplex.Cells.ι γ :=
  rfl

end JCellComplex

/-- `S¹` is based at `1`. Fails for a circle based elsewhere (`-1`, or the angle `0` of `ℝ/ℤ`
read through the wrong chart).
Catalogue: ht-con-cellular-construction-of-localized-spheres-s-i-t. -/
theorem circle_pt : circle.{u}.pt = ULift.up 1 := rfl

/-- `S¹` is not a point: `-1 = e^{iπ}` is not the basepoint `1`. Fails for a degenerate circle
(a point, `S⁰` based at the wrong point).
Catalogue: ht-con-cellular-construction-of-localized-spheres-s-i-t. -/
theorem circle_exp_pi_ne_pt : (ULift.up (Circle.exp Real.pi) : circle.{u}.right) ≠ circle.pt := by
  intro h
  have h' : ((Circle.exp Real.pi : Circle) : ℂ) = ((1 : Circle) : ℂ) :=
    congrArg (fun x : ULift.{u} Circle ↦ ((x.down : Circle) : ℂ)) h
  rw [Circle.coe_exp, Circle.coe_one, Complex.exp_pi_mul_I] at h'
  norm_num at h'

/-- The first sphere of the construction is the circle: `S¹ = Σ⁰ S¹` (index shifted by one).
Fails if the index is read as the dimension (`Σ⁰ S¹` would then have to be `S⁰`).
Catalogue: ht-con-cellular-construction-of-localized-spheres-s-i-t. -/
theorem circleSphere_zero : circleSphere.{u} 0 = circle := rfl

/-- Every sphere `S^{n+1}` of the construction is path connected. Fails for an unshifted index
(`S⁰`) or a circle that is not path connected.
Catalogue: ht-con-cellular-construction-of-localized-spheres-s-i-t. -/
theorem pathConnectedSpace_circleSphere (n : ℕ) : PathConnectedSpace (circleSphere.{u} n).right :=
  haveI : PathConnectedSpace circle.{u}.right :=
    inferInstanceAs (PathConnectedSpace (ULift.{u} Circle))
  pathConnectedSpace_iteratedSuspension circle n

namespace CircleLocalization

variable {T : Set ℕ} (L : CircleLocalization.{u} T)

/-- `π₁(S¹_T)` is `T`-local: for every prime `q ∉ T`, multiplication by `q` is bijective on it.
Fails if `φ_*` localizes at the wrong primes (`ℤ[T⁻¹]` for `ℤ_T`).
Catalogue: ht-con-cellular-construction-of-localized-spheres-s-i-t. -/
theorem isLocalAt_homotopyGroup :
    AddCommGroup.IsLocalAt T
      (Additive (Abelianization (HomotopyGroup.Pi (0 + 1) L.carrier L.pt))) := by
  intro q hq hqT
  have hmem : (q : ℤ) ∈ Int.primeToSubmonoid T := by
    refine Int.mem_primeToSubmonoid.2 ⟨by exact_mod_cast hq.ne_zero, fun p hp hpT hdvd ↦ hqT ?_⟩
    have hpq : p ∣ q := by exact_mod_cast hdvd
    rwa [← (Nat.prime_dvd_prime_iff_eq hp hq).mp hpq]
  have hu := (Module.End.isUnit_iff _).1 (L.isLocalizedModule.1 ⟨q, hmem⟩)
  convert hu using 1
  funext b
  rw [Module.algebraMap_end_apply]
  exact (natCast_zsmul b q).symm

/-- The based space `S¹_T` is based at the model's basepoint. Fails if it is based at `φ` of some
other point. Catalogue: ht-con-cellular-construction-of-localized-spheres-s-i-t. -/
theorem obj_pt : L.obj.pt = L.pt := rfl

/-- `S¹_T` is path connected. Fails if the based space forgets the model's carrier.
Catalogue: ht-con-cellular-construction-of-localized-spheres-s-i-t. -/
theorem pathConnectedSpace_obj : PathConnectedSpace L.obj.right := L.pathConnectedSpace

/-- The lowest localized sphere is the model: `S¹_T = Σ⁰ S¹_T`. Fails for an unshifted index.
Catalogue: ht-con-cellular-construction-of-localized-spheres-s-i-t. -/
theorem localizedSphere_zero : L.localizedSphere 0 = L.obj := rfl

/-- Every localized sphere `S^{n+1}_T` is path connected. Fails for an unshifted index (`S⁰_T`)
or a suspension that is not reduced at the model's basepoint.
Catalogue: ht-con-cellular-construction-of-localized-spheres-s-i-t. -/
theorem pathConnectedSpace_localizedSphere (n : ℕ) :
    PathConnectedSpace (L.localizedSphere n).right :=
  have := L.pathConnectedSpace_obj
  pathConnectedSpace_iteratedSuspension L.obj n

/-- The localization `S¹ → S¹_T` of the construction is `φ` itself, pointwise. Fails if `Σ⁰ φ` is
not `φ` (a constant map, an unshifted index).
Catalogue: ht-con-cellular-construction-of-localized-spheres-s-i-t. -/
theorem toLocalizedSphere_zero_apply (x : ULift.{u} Circle) :
    (L.toLocalizedSphere 0).right.hom x = L.toFun x := rfl

/-- `φ : S^{n+2} → S^{n+2}_T` is the suspension of `φ : S^{n+1} → S^{n+1}_T`. Fails if the maps
are not built by suspension. Catalogue: ht-con-cellular-construction-of-localized-spheres-s-i-t. -/
theorem toLocalizedSphere_succ (n : ℕ) :
    L.toLocalizedSphere (n + 1) = suspension.map (L.toLocalizedSphere n) := rfl

/-- `φ` is the map of `ULift Circle` underlying the based map. Fails if the based map forgets `φ`
(a constant map). Catalogue: ht-con-cellular-construction-of-localized-spheres-s-i-t. -/
theorem map_right_apply (x : ULift.{u} Circle) : L.map.right.hom x = L.toFun x := rfl

/-- `φ` as a based map is Mathlib's `Under.homMk` of the continuous map `φ`. Fails for any other
based map. Catalogue: ht-con-cellular-construction-of-localized-spheres-s-i-t. -/
theorem map_eq_homMk : L.map = Under.homMk (TopCat.ofHom L.toFun) (by ext ⟨⟩; exact L.map_one) :=
  rfl

/-- `S²_T` lies in `J_{S²_T}`. Fails if the collection starts at the wrong sphere (`S³_T`) or is
empty. Catalogue: ht-def-t-local-cw-complex. -/
theorem sphereCollection_localizedSphere_one : L.sphereCollection (L.localizedSphere 1) :=
  ⟨1, le_rfl, ⟨Iso.refl _⟩⟩

/-- `J_{S²_T}` is closed under suspension, as Definition 3.3.3 requires of `J`. Fails if the
collection is a single sphere. Catalogue: ht-def-t-local-cw-complex. -/
theorem sphereCollection_suspension {Z : PointedTopCat.{u}} (hZ : L.sphereCollection Z) :
    L.sphereCollection (suspension.obj Z) := by
  unfold sphereCollection at hZ ⊢
  obtain ⟨n, hn, ⟨e⟩⟩ := hZ
  exact ⟨n + 1, by omega, ⟨suspension.mapIso e⟩⟩

end CircleLocalization

/-- For the identity localization (`T` all primes) `S¹_T` is `S¹`. Fails if `S¹_T` is based
elsewhere or is not the model's carrier.
Catalogue: ht-con-cellular-construction-of-localized-spheres-s-i-t. -/
theorem integralCircle_obj : integralCircle.{u}.obj = circle := rfl

/-- For the identity localization the localized spheres are the spheres: `S^{n+1}_T = S^{n+1}`.
Fails for a localized sphere that is not `Σⁿ S¹_T`.
Catalogue: ht-con-cellular-construction-of-localized-spheres-s-i-t. -/
theorem integralCircle_localizedSphere (n : ℕ) :
    integralCircle.{u}.localizedSphere n = circleSphere n := rfl

/-- For the identity localization `φ : S¹ → S¹_T` is the identity. Fails if the based map forgets
`φ` (a constant map).
Catalogue: ht-con-cellular-construction-of-localized-spheres-s-i-t. -/
theorem integralCircle_map : integralCircle.{u}.map = 𝟙 circle := by
  ext x
  rfl

/-- For the identity localization `φ = Σⁿ id : S^{n+1} → S^{n+1}_T` is the identity. Fails if the
maps are not the suspensions of `φ` (a constant map).
Catalogue: ht-con-cellular-construction-of-localized-spheres-s-i-t. -/
theorem integralCircle_toLocalizedSphere (n : ℕ) :
    integralCircle.{u}.toLocalizedSphere n = 𝟙 (circleSphere n) := by
  unfold CircleLocalization.toLocalizedSphere
  rw [integralCircle_map]
  exact (iteratedSuspension n).map_id _

namespace TCWComplex

variable {T : Set ℕ} {L : CircleLocalization.{u} T} {X : PointedTopCat.{u}} (K : TCWComplex L X)

/-- A T-CW complex attaches no cells at stage `0`: `X₁ = ∗`. Fails if 1-cells are attached along
`S⁰_T`. Catalogue: ht-def-t-local-cw-complex. -/
theorem isEmpty_cells_zero : IsEmpty (K.attachCells 0 (not_isMax 0)).ι :=
  ⟨fun k ↦ absurd (K.summand_iso 0 k).1 (by omega)⟩

/-- The 1-skeleton `X₁` of a T-CW complex is the point. Fails if cells are attached at stage `0`.
Catalogue: ht-def-t-local-cw-complex. -/
theorem subsingleton_stage_one : Subsingleton (K.F.obj 1).right := by
  haveI : Subsingleton (K.F.obj 0).right := subsingleton_right_of_iso K.isoBot
  let c := K.attachCells 0 (not_isMax 0)
  haveI : IsEmpty c.ι := K.isEmpty_cells_zero
  haveI : IsIso c.m :=
    ⟨⟨Cofan.IsColimit.desc c.isColimit₂ fun i ↦ isEmptyElim i,
      Cofan.IsColimit.hom_ext c.isColimit₁ _ _ fun i ↦ isEmptyElim i,
      Cofan.IsColimit.hom_ext c.isColimit₂ _ _ fun i ↦ isEmptyElim i⟩⟩
  haveI := c.isPushout.isIso_inl_of_isIso
  exact subsingleton_right_of_iso (asIso (K.F.map (homOfLE (Order.le_succ 0)))).symm

/-- The 2-cells are attached along the constant map `S¹_T → ∗ = X₁`. Fails if stage-`1` cells
are attached to a nontrivial `X₁`. Catalogue: ht-def-t-local-cw-complex. -/
theorem attachingMap_apply_of_j_eq_one (γ : K.Cells) (hγ : γ.j = 1) (x : γ.i.1.right) :
    (JCellComplex.attachingMap K.toRelativeCellComplex γ).right.hom x = (K.F.obj γ.j).pt := by
  rcases γ with ⟨j, hj, k⟩
  subst hγ
  haveI := K.subsingleton_stage_one
  exact Subsingleton.elim _ _

/-- The summand of a 2-cell is `S¹_T`: `X₂` is a wedge of `S²_T = CS¹_T/S¹_T`. Fails if stage-`1`
cells are cones on another space. Catalogue: ht-def-t-local-cw-complex. -/
theorem nonempty_iso_obj_of_j_eq_one (γ : K.Cells) (hγ : γ.j = 1) : Nonempty (γ.i.1 ≅ L.obj) := by
  rcases γ with ⟨j, hj, k⟩
  subst hγ
  exact (K.summand_iso 1 k).2

/-- There are T-CW complexes with 2-cells (`S²_T`, one cell at stage `1`). Fails under the literal
`J_{S²_T}` reading, in which the first cells are 3-cells. Catalogue: ht-def-t-local-cw-complex. -/
theorem exists_twoCell (L : CircleLocalization.{u} T) :
    ∃ (Y : PointedTopCat.{u}) (K : TCWComplex L Y), Nonempty (K.attachCells 1 (not_isMax 1)).ι :=
  ⟨_, { toRelativeCellComplex := oneCellComplex _ L.obj (Or.inr ⟨Iso.refl _⟩)
        summand_iso := fun n k ↦ by
          match n, k with
          | 1, _ => exact ⟨le_rfl, ⟨Iso.refl _⟩⟩
          | 0, k | _ + 2, k => exact (k : PEmpty).elim }, ⟨PUnit.unit⟩⟩

/-- `Y^{-1} = ∅`. Fails if the skeleton index is off by one (`Y^q` for `Y^{q-1}`).
Catalogue: ht-def-cellular-chain-complex-4. -/
theorem skeletonLT_zero : K.skeletonLT 0 = ∅ := by
  simp [skeletonLT]

/-- `Y⁰`, the image of `X₀`, is the basepoint. Fails if the skeleton index is off by one, or if
`X₀` is not `∗`. Catalogue: ht-def-cellular-chain-complex-4. -/
theorem skeletonLT_one : K.skeletonLT 1 = {X.pt} := by
  apply Set.Subset.antisymm
  · intro y hy
    simp only [skeletonLT, Set.mem_iUnion, Set.mem_range] at hy
    obtain ⟨m, hm, x, rfl⟩ := hy
    obtain rfl : m = 0 := by omega
    exact JCellComplex.incl_zero_apply K.toRelativeCellComplex x
  · rintro y rfl
    simp only [skeletonLT, Set.mem_iUnion, Set.mem_range]
    exact ⟨0, Nat.zero_lt_one, (K.F.obj 0).pt,
      JCellComplex.incl_zero_apply K.toRelativeCellComplex _⟩

/-- The skeleta increase: `Y^{q-1} ⊆ Y^q`. Fails for a filtration that is not exhaustive in order.
Catalogue: ht-def-cellular-chain-complex-4. -/
theorem skeletonLT_subset_succ (q : ℕ) : K.skeletonLT q ⊆ K.skeletonLT (q + 1) :=
  Set.biUnion_subset_biUnion_left fun _ hm ↦ Nat.lt_succ_of_lt hm

/-- The inclusion `Y^{q-1} → Y^q` is the identity on points of `Y`. Fails for any other map.
Catalogue: ht-def-cellular-chain-complex-4. -/
theorem skeletonIncl_apply (q : ℕ) (y : K.skeletonLT q) :
    Subtype.val (K.skeletonIncl q y) = Subtype.val y :=
  rfl

/-- The inclusion of skeleta is Mathlib's `TopCat.ofHom` of `Set.inclusion`. Fails for any other
map. Catalogue: ht-def-cellular-chain-complex-4. -/
theorem skeletonIncl_eq_ofHom (q : ℕ) :
    K.skeletonIncl q =
      TopCat.ofHom ⟨Set.inclusion (K.skeletonLT_subset_succ q), continuous_inclusion _⟩ :=
  rfl

/-- The inclusion of skeleta `Y^{q-1} → Y^q` is injective. Fails for a map that collapses the
skeleton (a constant map). Catalogue: ht-def-cellular-chain-complex-4. -/
theorem skeletonIncl_injective (q : ℕ) : Function.Injective (K.skeletonIncl q) :=
  fun _ _ h ↦ Subtype.ext (by have e := congrArg Subtype.val h; exact e)

/-- The chain map `S_*(Y^{q-1}; ℤ_T) → S_*(Y^q; ℤ_T)` is a monomorphism, so the cokernel computes
relative homology. Fails for a non-injective map of skeleta.
Catalogue: ht-def-cellular-chain-complex-4. -/
theorem chainsIncl_mono (q : ℕ) : Mono (K.chainsIncl q) :=
  haveI : Mono (K.skeletonIncl q) := (TopCat.mono_iff_injective _).2 (K.skeletonIncl_injective q)
  Functor.map_mono _ _

/-- Exactness at `H_{q+1}(Y^{q+1})`: `H_{q+1}(Y^{q+1}) → H_{q+1}(Y^{q+1}, Y^q) → H_q(Y^q)` is
zero. Fails for a connecting map that is not the one of the pair.
Catalogue: ht-def-cellular-chain-complex-4. -/
theorem homologyMap_π_comp_connecting (q : ℕ) :
    HomologicalComplex.homologyMap (cokernel.π (K.chainsIncl (q + 1))) (q + 1) ≫
      K.connecting q = 0 := by
  unfold connecting
  exact ShortComplex.ShortExact.comp_δ
    (S := ShortComplex.mk _ _ (cokernel.condition (K.chainsIncl (q + 1)))) _ _ _ _

/-- The cellular differential is `H_{q+1}(Y^{q+1}, Y^q) → H_q(Y^q) → H_q(Y^q, Y^{q-1})`. Fails for
the zero differential. Catalogue: ht-def-cellular-chain-complex-4. -/
theorem cellularChains_d (q : ℕ) :
    K.cellularChains.d (q + 1) q =
      K.connecting q ≫ HomologicalComplex.homologyMap (cokernel.π (K.chainsIncl q)) q := by
  unfold cellularChains
  exact ChainComplex.of_d (fun q ↦ (cokernel (K.chainsIncl q)).homology q)
    (fun q ↦ K.connecting q ≫ HomologicalComplex.homologyMap (cokernel.π (K.chainsIncl q)) q) q

/-- The cellular chains are Mathlib's `ChainComplex.of` with groups `H_q(Y^q, Y^{q-1})` and the
connecting maps of the triples. Fails for the zero differential.
Catalogue: ht-def-cellular-chain-complex-4. -/
theorem cellularChains_eq_of :
    K.cellularChains = ChainComplex.of (fun q ↦ (cokernel (K.chainsIncl q)).homology q)
      (fun q ↦ K.connecting q ≫ HomologicalComplex.homologyMap (cokernel.π (K.chainsIncl q)) q)
      (fun q ↦ by
        have h := K.cellularChains.d_comp_d (q + 1 + 1) (q + 1) q
        rwa [cellularChains_d, cellularChains_d] at h) :=
  rfl

end TCWComplex

/-- For the one-point T-CW complex the inclusions of skeleta `Y^{q-1} → Y^q`, `q ≥ 1`, are
homeomorphisms (both are the point). Fails if the skeleta are indexed so that `Y^{q-1}` is empty
for `q ≥ 1`. Catalogue: ht-def-cellular-chain-complex-4. -/
theorem isIso_skeletonIncl_point {T : Set ℕ} (L : CircleLocalization.{u} T) {q : ℕ} (hq : 1 ≤ q) :
    IsIso ((pointTCWComplex L).skeletonIncl q) := by
  have hmem : unitSpace.{u}.pt ∈ (pointTCWComplex L).skeletonLT q := by
    simp only [TCWComplex.skeletonLT, Set.mem_iUnion, Set.mem_range]
    exact ⟨0, hq, unitSpace.pt, Subsingleton.elim _ _⟩
  refine ⟨TopCat.ofHom ⟨fun _ ↦ ⟨unitSpace.pt, hmem⟩, continuous_const⟩, ?_, ?_⟩ <;>
    ext x <;> exact Subsingleton.elim (α := unitSpace.{u}.right) _ _

/-- For the one-point T-CW complex the singular chain map `S_*(Y^{q-1}) → S_*(Y^q)`, `q ≥ 1`, is
an isomorphism. Fails for a chain map that is not induced by the inclusion of skeleta.
Catalogue: ht-def-cellular-chain-complex-4. -/
theorem isIso_chainsIncl_point {T : Set ℕ} (L : CircleLocalization.{u} T) {q : ℕ} (hq : 1 ≤ q) :
    IsIso ((pointTCWComplex L).chainsIncl q) :=
  haveI := isIso_skeletonIncl_point L hq
  Functor.map_isIso _ _

/-- The cellular chains of the point vanish in degrees `q ≥ 1`: `C_q(∗) = H_q(∗, ∗; ℤ_T) = 0`.
Fails if `C_q` is the absolute homology `H_q(Y^q)` or the skeleta are off by one.
Catalogue: ht-def-cellular-chain-complex-4. -/
theorem isZero_cellularChains_X_point {T : Set ℕ} (L : CircleLocalization.{u} T) {q : ℕ}
    (hq : 1 ≤ q) : IsZero ((pointTCWComplex L).cellularChains.X q) :=
  haveI := isIso_chainsIncl_point L hq
  (HomologicalComplex.homologyFunctor _ _ q).map_isZero (isZero_cokernel_of_epi _)

variable {T : Set ℕ} {L : CircleLocalization.{u} T} {Z : Type u} [TopologicalSpace Z] {z₀ : Z}

/-- A finite T-local space is T-local. Fails if the T-local conjunct is dropped.
Catalogue: ht-def-finite-t-local-space. -/
theorem IsFiniteTLocal.isTLocalSpace (h : IsFiniteTLocal L z₀) : IsTLocalSpace T z₀ := h.1

/-- A finite T-local space is based homotopy equivalent to a T-CW complex with no cells above
some stage. Fails if "finite" is read as finitely many cells in each dimension.
Catalogue: ht-def-finite-t-local-space. -/
theorem IsFiniteTLocal.exists_cells_eventually_empty (h : IsFiniteTLocal L z₀) :
    ∃ (Y : PointedTopCat.{u}) (K : TCWComplex L Y), (∃ N, ∀ γ : K.Cells, γ.j ≤ N) ∧
      Nonempty (ContinuousMap.BasedHomotopyEquiv z₀ Y.pt) := by
  obtain ⟨-, Y, K, hfin, he⟩ := h
  obtain ⟨N, hN⟩ := (Set.finite_range fun γ : K.Cells ↦ γ.j).bddAbove
  exact ⟨Y, K, ⟨N, fun γ ↦ hN ⟨γ, rfl⟩⟩, he⟩

/-- The point is a finite T-local space, over every model `L` (the T-CW complex with no cells).
Fails if the empty complex is excluded or finiteness asks for cells.
Catalogue: ht-def-finite-t-local-space. -/
theorem isFiniteTLocal_punit (L : CircleLocalization.{u} T) :
    IsFiniteTLocal L PUnit.unit.{u + 1} := by
  have : IsEmpty (pointTCWComplex L).Cells := ⟨fun γ ↦ (γ.k : PEmpty).elim⟩
  exact ⟨isTLocalSpace_of_subsingleton T _, unitSpace, pointTCWComplex L, inferInstance,
    ⟨basedHomotopyEquivOfSubsingleton _ _⟩⟩

/-- A finite T-local loop space is a finite T-local space. Fails if the finiteness conjunct is
dropped. Catalogue: ht-def-finite-t-local-loop-space. -/
theorem IsFiniteTLocalLoopSpace.isFiniteTLocal (h : IsFiniteTLocalLoopSpace L z₀) :
    IsFiniteTLocal L z₀ := h.1

/-- A finite T-local loop space is `ΩB` for a T-local `B`. Fails if `B` is not required to be
T-local. Catalogue: ht-def-finite-t-local-loop-space. -/
theorem IsFiniteTLocalLoopSpace.exists_tLocal_deloop (h : IsFiniteTLocalLoopSpace L z₀) :
    ∃ B : PointedTopCat.{u}, IsTLocalSpace T B.pt ∧
      Nonempty (ContinuousMap.BasedHomotopyEquiv z₀ (loop.obj B).pt) := h.2

/-- The point is a finite T-local loop space, `∗ = Ω∗`. Fails if the delooping is asked to be
something the point is not (a nontrivial `B`, an unbased equivalence to a non-subsingleton).
Catalogue: ht-def-finite-t-local-loop-space. -/
theorem isFiniteTLocalLoopSpace_punit (L : CircleLocalization.{u} T) :
    IsFiniteTLocalLoopSpace L PUnit.unit.{u + 1} :=
  ⟨isFiniteTLocal_punit L, unitSpace, isTLocalSpace_of_subsingleton T _,
    ⟨basedHomotopyEquivOfSubsingleton _ _⟩⟩

/-- The loop space `ΩB` of a T-local based space `B` is a finite T-local loop space as soon as it
is finite T-local: the identity of `ΩB` is the required based homotopy equivalence. Fails if the
equivalence is asked to be with the loop space of a space other than `B` (a double delooping, an
unbased or free loop space). Catalogue: ht-def-finite-t-local-loop-space. -/
theorem isFiniteTLocalLoopSpace_loop (B : PointedTopCat.{u}) (hB : IsTLocalSpace T B.pt)
    (h : IsFiniteTLocal L (loop.obj B).pt) : IsFiniteTLocalLoopSpace L (loop.obj B).pt :=
  ⟨h, B, hB, ⟨{ toFun := ⟨ContinuousMap.id _, rfl⟩
                invFun := ⟨ContinuousMap.id _, rfl⟩
                left_inv := by
                  refine ContinuousMap.HomotopicWith.refl _ ?_
                  rintro x rfl
                  rfl
                right_inv := by
                  refine ContinuousMap.HomotopicWith.refl _ ?_
                  rintro x rfl
                  rfl }⟩⟩

end PointedTopCat

end

