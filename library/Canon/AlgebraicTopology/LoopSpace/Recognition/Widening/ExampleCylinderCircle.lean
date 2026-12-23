import Canon.AlgebraicTopology.LoopSpace.Recognition
import Canon.Models.CircleOneType

universe u

open Topology unitInterval

namespace WeakHomotopyEquivExamples

/-- For every space `Y`, the projection `Y × ℝ → Y` is a weak homotopy equivalence. On path
components it is a bijection because `ℝ` is path-connected. On `πₙ(Y × ℝ, (y, t))` it is onto,
since a based map `q` into `Y` lifts to `v ↦ (q v, t)`, and it is injective: a based homotopy `H`
between the images of `α` and `β` in `Y` lifts to the based homotopy
`(s, v) ↦ (H(s, v), (1 - s)·α₂(v) + s·β₂(v))` between `α` and `β`, which stays at `(y, t)` on the
boundary of the cube. -/
theorem isWeakHomotopyEquiv_fst_prod_real (Y : Type u) [TopologicalSpace Y] :
    (ContinuousMap.fst : C(Y × ℝ, Y)).IsWeakHomotopyEquiv := by
  refine ⟨⟨fun a b hab => ?_, fun a => ?_⟩, fun n x => ⟨fun a b hab => ?_, fun a => ?_⟩⟩
  · obtain ⟨a, rfl⟩ := ZerothHomotopy.mk_surjective a
    obtain ⟨b, rfl⟩ := ZerothHomotopy.mk_surjective b
    have h : ZerothHomotopy.mk a.1 = ZerothHomotopy.mk b.1 := hab
    have hj : Joined a.1 b.1 := Quotient.exact h
    exact ZerothHomotopy.sound (hj.somePath.prod (PathConnectedSpace.somePath a.2 b.2))
  · obtain ⟨y, rfl⟩ := ZerothHomotopy.mk_surjective a
    exact ⟨.mk (y, 0), rfl⟩
  · revert hab
    refine Quotient.inductionOn₂ (s₁ := GenLoop.Homotopic.setoid (Fin n) x)
      (s₂ := GenLoop.Homotopic.setoid (Fin n) x) a b fun α β h => ?_
    obtain ⟨H⟩ := Quotient.exact h
    refine Quotient.sound (⟨{
      toFun := fun p => (H p, (1 - (p.1 : ℝ)) * (α.1 p.2).2 + (p.1 : ℝ) * (β.1 p.2).2)
      continuous_toFun := by fun_prop
      map_zero_left := fun v => Prod.ext (H.apply_zero v) (by simp)
      map_one_left := fun v => Prod.ext (H.apply_one v) (by simp)
      prop' := fun t v hv => ?_ }⟩ : GenLoop.Homotopic α β)
    have hα : α.1 v = x := α.2 v hv
    have hβ : β.1 v = x := β.2 v hv
    refine Prod.ext (H.eq_fst t hv) ?_
    show (1 - (t : ℝ)) * (α.1 v).2 + t * (β.1 v).2 = (α.1 v).2
    rw [hα, hβ]
    ring
  · refine Quotient.inductionOn (s := GenLoop.Homotopic.setoid (Fin n) x.1) a fun q => ?_
    refine ⟨Quotient.mk (GenLoop.Homotopic.setoid (Fin n) x)
      ⟨q.1.prodMk (ContinuousMap.const _ x.2), fun v hv => Prod.ext (q.2 v hv) rfl⟩, ?_⟩
    exact congrArg (Quotient.mk (GenLoop.Homotopic.setoid (Fin n) x.1))
      (Subtype.ext (ContinuousMap.ext fun _ => rfl))

/-- The cylinder `S¹ × ℝ → S¹` over the circle is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquiv_circle_cylinder :
    (ContinuousMap.fst : C(Circle × ℝ, Circle)).IsWeakHomotopyEquiv :=
  isWeakHomotopyEquiv_fst_prod_real Circle

/-- The cylinder projection `S¹ × ℝ → S¹` is not injective, so not a homeomorphism: `(1, 0)` and
`(1, 1)` both go to `1`. -/
theorem circle_cylinder_not_injective :
    ¬ Function.Injective (ContinuousMap.fst : C(Circle × ℝ, Circle)) := fun h =>
  zero_ne_one (congrArg Prod.snd (h (a₁ := ((1 : Circle), (0 : ℝ))) (a₂ := (1, 1)) rfl))

/-- The fundamental group of the cylinder `S¹ × ℝ` at `(1, 0)` is infinite: the projection onto
`S¹` maps it onto `π₁(S¹, 1)`, which is infinite. So the bijection on `π₁` in the example above is
one between infinite groups. -/
theorem infinite_pi_one_circle_cylinder : Infinite (π_ 1 (Circle × ℝ) ((1 : Circle), (0 : ℝ))) :=
  @Infinite.of_surjective _ _ CircleOneType.infinite_pi_one_circle _
    (isWeakHomotopyEquiv_circle_cylinder.2 1 ((1 : Circle), (0 : ℝ))).2

/-- The projection `{true, false} × ℝ → {true, false}` of two parallel lines onto the discrete
two-point space is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquiv_bool_lines :
    (ContinuousMap.fst : C(Bool × ℝ, Bool)).IsWeakHomotopyEquiv :=
  isWeakHomotopyEquiv_fst_prod_real Bool

/-- The lines `{true} × ℝ` and `{false} × ℝ` lie in different path components of `Bool × ℝ`: a
path between them would give a continuous map from `[0, 1]` to the discrete space
`{true, false}` taking both values. So the bijection on path components in the example above is
between sets with at least two elements (exactly two, not proved here). -/
theorem bool_lines_pathComponents_ne :
    ZerothHomotopy.mk ((true, 0) : Bool × ℝ) ≠ ZerothHomotopy.mk (false, 0) := fun h => by
  obtain ⟨γ⟩ : Joined ((true, 0) : Bool × ℝ) (false, 0) := Quotient.exact h
  have := PreconnectedSpace.constant (inferInstance : PreconnectedSpace I)
    (continuous_fst.comp γ.continuous) (x := 0) (y := 1)
  simp at this

/-- The inclusion of a point into the circle `S¹`, at `1`. -/
noncomputable def pointToCircle : C(Unit, Circle) :=
  ContinuousMap.const Unit 1

/-- The inclusion of a point into `S¹` is a bijection on path components: both spaces have exactly
one path component. -/
theorem pointToCircle_bijective_pi_zero :
    Function.Bijective (ZerothHomotopy.lift (ZerothHomotopy.mk ∘ pointToCircle)
      fun _ _ p => ZerothHomotopy.sound (p.map pointToCircle.continuous)) := by
  refine ⟨fun a b _ => ?_, fun z => ?_⟩
  · obtain ⟨a, rfl⟩ := ZerothHomotopy.mk_surjective a
    obtain ⟨b, rfl⟩ := ZerothHomotopy.mk_surjective b
    rfl
  · obtain ⟨z, rfl⟩ := ZerothHomotopy.mk_surjective z
    exact ⟨.mk (), ZerothHomotopy.sound (PathConnectedSpace.somePath _ z)⟩

/-- The inclusion of a point into `S¹` is not a weak homotopy equivalence: the fundamental group
of a point has one element, that of `S¹` at `1` is infinite, so the map on `π₁` is not onto. -/
theorem not_isWeakHomotopyEquiv_pointToCircle : ¬ pointToCircle.IsWeakHomotopyEquiv := by
  intro h
  have : Subsingleton (π_ 1 Unit ()) :=
    ⟨fun a b => Quotient.inductionOn₂ (s₁ := GenLoop.Homotopic.setoid (Fin 1) ())
      (s₂ := GenLoop.Homotopic.setoid (Fin 1) ()) a b fun _ _ =>
        congrArg _ (Subtype.ext (ContinuousMap.ext fun _ => Subsingleton.elim _ _))⟩
  have hinf : Infinite (π_ 1 Unit ()) :=
    @Infinite.of_surjective _ _ CircleOneType.infinite_pi_one_circle _ (h.2 1 ()).2
  exact not_finite (π_ 1 Unit ())

end WeakHomotopyEquivExamples
