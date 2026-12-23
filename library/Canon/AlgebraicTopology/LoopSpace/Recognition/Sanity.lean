/-
Tests for weak homotopy equivalences.
-/
import Canon.AlgebraicTopology.LoopSpace.Recognition
import Canon.AlgebraicTopology.LoopSpace.Recognition.Widening.ExampleCylinderCircle
import Canon.AlgebraicTopology.LoopSpace.Recognition.Widening.ExampleCirclePuncturedPlane
import Canon.Lemmas.HomotopyGroup.Sphere

/-!
# Tests for `ContinuousMap.IsWeakHomotopyEquiv`

A continuous map is a weak homotopy equivalence when it induces a bijection on path components
and on every homotopy group at every base point.

* `iff_bijective`, `iff_forall_pos`: the definition in terms of the induced maps
  `zerothHomotopyMap` and `homotopyGroupMap`; the condition in dimension `0` follows from the one
  on path components, so only the homotopy groups `π_n` with `n ≥ 1` matter.
* `homotopyGroupMap_mul`, `exists_mulEquiv`, `nonempty_mulEquiv_fundamentalGroup`: the induced
  maps are group homomorphisms, so a weak homotopy equivalence induces isomorphisms of homotopy
  groups and of fundamental groups.
* `id`, `homeomorph`, `comp`, `of_comp_left`, `of_deformationRetract`: closure properties.
* Examples: the projection `Y × ℝ → Y`, the inclusion of the circle in the punctured plane.
* Non-examples: the empty space in a point, a point in the circle, the circle onto a point, the
  `2`-sphere onto a point, a point in a two-point discrete space and the latter onto a point, the
  circle in the plane.
-/

namespace WeakHomotopyEquivSanity

open Topology unitInterval Topology.Homotopy

universe u v w

variable {X : Type u} {Y : Type v} {Z : Type w} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z]

/-! ### The induced maps -/

/-- The map that a continuous map `f` induces on path components. -/
def zerothHomotopyMap (f : C(X, Y)) : ZerothHomotopy X → ZerothHomotopy Y :=
  ZerothHomotopy.lift (ZerothHomotopy.mk ∘ f) fun _ _ p => ZerothHomotopy.sound (p.map f.continuous)

/-- The map that a continuous map `f` induces on the `n`-th homotopy group at `x`: the class of
a generalized loop `p` goes to the class of `f ∘ p`. -/
def homotopyGroupMap (f : C(X, Y)) (n : ℕ) (x : X) : π_ n X x → π_ n Y (f x) :=
  Quotient.map' (s₁ := GenLoop.Homotopic.setoid (Fin n) x)
    (s₂ := GenLoop.Homotopic.setoid (Fin n) (f x)) (GenLoop.map f) fun _ _ h => h.map f

/-- A continuous map is a weak homotopy equivalence exactly when the maps it induces on path
components and on all homotopy groups at all base points are bijections. -/
theorem iff_bijective (f : C(X, Y)) :
    f.IsWeakHomotopyEquiv ↔ Function.Bijective (zerothHomotopyMap f) ∧
      ∀ (n : ℕ) (x : X), Function.Bijective (homotopyGroupMap f n x) :=
  Iff.rfl

/-- In dimension `0` the induced map on `π_0 (X, x)` is the induced map on path components. -/
theorem pi0Equiv_homotopyGroupMap (f : C(X, Y)) (x : X) (a : π_ 0 X x) :
    HomotopyGroup.pi0EquivZerothHomotopy (homotopyGroupMap f 0 x a) =
      zerothHomotopyMap f (HomotopyGroup.pi0EquivZerothHomotopy a) :=
  Quotient.inductionOn (s := GenLoop.Homotopic.setoid (Fin 0) x) a fun _ => rfl

/-- The condition on `π_0 (X, x)` follows from the condition on path components: a continuous map
is a weak homotopy equivalence exactly when it induces a bijection on path components and on the
homotopy groups `π_n (X, x)` for all `n ≥ 1` and all base points `x`. -/
theorem iff_forall_pos (f : C(X, Y)) :
    f.IsWeakHomotopyEquiv ↔ Function.Bijective (zerothHomotopyMap f) ∧
      ∀ (n : ℕ) (x : X), 1 ≤ n → Function.Bijective (homotopyGroupMap f n x) := by
  rw [iff_bijective]
  refine ⟨fun h => ⟨h.1, fun n x _ => h.2 n x⟩, fun h => ⟨h.1, fun n x => ?_⟩⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hcomp : homotopyGroupMap f 0 x =
        (HomotopyGroup.pi0EquivZerothHomotopy (X := Y) (x := f x)).symm ∘ zerothHomotopyMap f ∘
          (HomotopyGroup.pi0EquivZerothHomotopy (X := X) (x := x)) := by
      funext a
      rw [Function.comp_apply, Function.comp_apply, Equiv.eq_symm_apply]
      exact pi0Equiv_homotopyGroupMap f x a
    rw [hcomp]
    exact (Equiv.bijective _).comp (h.1.comp (Equiv.bijective _))
  · exact h.2 n x hn

/-! ### The induced maps are homomorphisms -/

/-- The induced map on generalized loops commutes with concatenation. -/
theorem map_transAt (f : C(X, Y)) {n : ℕ} {x : X} (i : Fin n) (p q : Ω^ (Fin n) X x) :
    GenLoop.map f (GenLoop.transAt i p q) = GenLoop.transAt i (GenLoop.map f p) (GenLoop.map f q) := by
  refine GenLoop.ext _ _ fun t => ?_
  simp only [GenLoop.map_apply, GenLoop.transAt, GenLoop.coe_copy]
  split_ifs <;> rfl

/-- The map induced on a homotopy group of positive dimension preserves products. -/
theorem homotopyGroupMap_mul (f : C(X, Y)) (n : ℕ) (x : X) (a b : π_ (n + 1) X x) :
    homotopyGroupMap f (n + 1) x (a * b) =
      homotopyGroupMap f (n + 1) x a * homotopyGroupMap f (n + 1) x b := by
  refine Quotient.inductionOn₂ (s₁ := GenLoop.Homotopic.setoid (Fin (n + 1)) x)
    (s₂ := GenLoop.Homotopic.setoid (Fin (n + 1)) x) a b fun p q => ?_
  have h1 := HomotopyGroup.mul_spec (i := (0 : Fin (n + 1))) (p := p) (q := q)
  have h2 := HomotopyGroup.mul_spec (i := (0 : Fin (n + 1))) (p := GenLoop.map f p)
    (q := GenLoop.map f q)
  have h3 : homotopyGroupMap f (n + 1) x
      (Quotient.mk (GenLoop.Homotopic.setoid (Fin (n + 1)) x) (GenLoop.transAt 0 q p)) =
      Quotient.mk (GenLoop.Homotopic.setoid (Fin (n + 1)) (f x))
        (GenLoop.transAt 0 (GenLoop.map f q) (GenLoop.map f p)) :=
    congrArg (Quotient.mk _) (map_transAt f 0 q p)
  exact (congrArg (homotopyGroupMap f (n + 1) x) h1).trans (h3.trans h2.symm)

/-- A weak homotopy equivalence induces isomorphisms of groups on the homotopy groups of positive
dimension. -/
theorem exists_mulEquiv {f : C(X, Y)} (hf : f.IsWeakHomotopyEquiv) (n : ℕ) (x : X) :
    ∃ e : π_ (n + 1) X x ≃* π_ (n + 1) Y (f x), ⇑e = homotopyGroupMap f (n + 1) x :=
  ⟨{ Equiv.ofBijective _ (hf.2 (n + 1) x) with map_mul' := homotopyGroupMap_mul f n x }, rfl⟩

/-- A weak homotopy equivalence induces isomorphisms of fundamental groups. -/
theorem nonempty_mulEquiv_fundamentalGroup {f : C(X, Y)} (hf : f.IsWeakHomotopyEquiv) (x : X) :
    Nonempty (FundamentalGroup X x ≃* FundamentalGroup Y (f x)) := by
  obtain ⟨e, -⟩ := exists_mulEquiv hf 0 x
  exact ⟨(HomotopyGroup.pi1MulEquivFundamentalGroup.symm.trans e).trans
    HomotopyGroup.pi1MulEquivFundamentalGroup⟩

/-- A weak homotopy equivalence preserves and reflects path-connectedness. -/
theorem pathConnectedSpace_iff {f : C(X, Y)} (hf : f.IsWeakHomotopyEquiv) :
    PathConnectedSpace X ↔ PathConnectedSpace Y := by
  have e := Equiv.ofBijective _ hf.1
  rw [pathConnectedSpace_iff_zerothHomotopy, pathConnectedSpace_iff_zerothHomotopy,
    e.nonempty_congr, e.subsingleton_congr]

/-! ### Closure properties -/

theorem zerothHomotopyMap_comp (g : C(Y, Z)) (f : C(X, Y)) :
    zerothHomotopyMap (g.comp f) = zerothHomotopyMap g ∘ zerothHomotopyMap f :=
  funext fun a => Quotient.inductionOn a fun _ => rfl

theorem homotopyGroupMap_comp (g : C(Y, Z)) (f : C(X, Y)) (n : ℕ) (x : X) :
    homotopyGroupMap (g.comp f) n x = homotopyGroupMap g n (f x) ∘ homotopyGroupMap f n x :=
  funext fun a => Quotient.inductionOn (s := GenLoop.Homotopic.setoid (Fin n) x) a fun _ => rfl

/-- A composition of weak homotopy equivalences is a weak homotopy equivalence. -/
theorem comp {g : C(Y, Z)} {f : C(X, Y)} (hg : g.IsWeakHomotopyEquiv)
    (hf : f.IsWeakHomotopyEquiv) : (g.comp f).IsWeakHomotopyEquiv := by
  rw [iff_bijective] at hg hf ⊢
  refine ⟨?_, fun n x => ?_⟩
  · rw [zerothHomotopyMap_comp]
    exact hg.1.comp hf.1
  · rw [homotopyGroupMap_comp]
    exact (hg.2 n (f x)).comp (hf.2 n x)

/-- If `g` and `g ∘ f` are weak homotopy equivalences then so is `f`. -/
theorem of_comp_left {g : C(Y, Z)} {f : C(X, Y)} (hg : g.IsWeakHomotopyEquiv)
    (hgf : (g.comp f).IsWeakHomotopyEquiv) : f.IsWeakHomotopyEquiv := by
  rw [iff_bijective] at hg hgf ⊢
  refine ⟨?_, fun n x => ?_⟩
  · have h := hgf.1
    rw [zerothHomotopyMap_comp] at h
    exact (Function.Bijective.of_comp_iff' hg.1 _).1 h
  · have h := hgf.2 n x
    rw [homotopyGroupMap_comp] at h
    exact (Function.Bijective.of_comp_iff' (hg.2 n (f x)) _).1 h

/-- The inclusion of a strong deformation retract is a weak homotopy equivalence. -/
theorem of_deformationRetract (f : C(X, Y)) (r : C(Y, X)) (hrf : ∀ x, r (f x) = x)
    (H : ContinuousMap.Homotopy (ContinuousMap.id Y) (f.comp r)) (hH : ∀ t x, H (t, f x) = f x) :
    f.IsWeakHomotopyEquiv :=
  WeakHomotopyEquivRetractExamples.isWeakHomotopyEquiv_of_deformationRetract f r hrf H hH

/-- A homeomorphism is a weak homotopy equivalence. -/
theorem homeomorph (e : X ≃ₜ Y) : (e : C(X, Y)).IsWeakHomotopyEquiv :=
  of_deformationRetract (e : C(X, Y)) (e.symm : C(Y, X)) (fun x => e.symm_apply_apply x)
    ((ContinuousMap.Homotopy.refl (ContinuousMap.id Y)).cast rfl
      (ContinuousMap.ext fun y => (e.apply_symm_apply y).symm))
    (fun _ _ => rfl)

/-- The identity map is a weak homotopy equivalence. -/
theorem id : (ContinuousMap.id X).IsWeakHomotopyEquiv :=
  homeomorph (Homeomorph.refl X)

/-! ### Examples -/

/-- The projection `Y × ℝ → Y` is a weak homotopy equivalence, for every space `Y`. -/
theorem fst_prod_real (Y : Type u) [TopologicalSpace Y] :
    (ContinuousMap.fst : C(Y × ℝ, Y)).IsWeakHomotopyEquiv :=
  WeakHomotopyEquivExamples.isWeakHomotopyEquiv_fst_prod_real Y

/-- The projection of the cylinder `S¹ × ℝ` onto the circle is a weak homotopy equivalence; it
is not injective. -/
theorem fst_circle_prod_real :
    (ContinuousMap.fst : C(Circle × ℝ, Circle)).IsWeakHomotopyEquiv ∧
      ¬ Function.Injective (ContinuousMap.fst : C(Circle × ℝ, Circle)) :=
  ⟨fst_prod_real Circle, WeakHomotopyEquivExamples.circle_cylinder_not_injective⟩

/-- The inclusion of the unit circle in the punctured plane is a weak homotopy equivalence; it
is not onto. -/
theorem circleToPunctured :
    WeakHomotopyEquivRetractExamples.circleToPunctured.IsWeakHomotopyEquiv ∧
      ¬ Function.Surjective WeakHomotopyEquivRetractExamples.circleToPunctured :=
  ⟨WeakHomotopyEquivRetractExamples.isWeakHomotopyEquiv_circleToPunctured,
    WeakHomotopyEquivRetractExamples.circleToPunctured_not_surjective⟩

/-! ### Non-examples -/

/-- The homotopy groups of a one-point space are trivial. -/
theorem subsingleton_homotopyGroup_unit (n : ℕ) : Subsingleton (π_ n Unit ()) :=
  ⟨fun a b => Quotient.inductionOn₂ (s₁ := GenLoop.Homotopic.setoid (Fin n) ())
    (s₂ := GenLoop.Homotopic.setoid (Fin n) ()) a b fun _ _ =>
      congrArg _ (Subtype.ext (ContinuousMap.ext fun _ => Subsingleton.elim _ _))⟩

/-- The two points of the discrete space `Bool` lie in different path components. -/
theorem mk_true_ne_mk_false : ZerothHomotopy.mk true ≠ ZerothHomotopy.mk false := fun h => by
  obtain ⟨γ⟩ : Joined true false := Quotient.exact h
  have := PreconnectedSpace.constant (inferInstance : PreconnectedSpace I) γ.continuous
    (x := 0) (y := 1)
  simp at this

/-- The map from the empty space to a point is not a weak homotopy equivalence, although the
condition on homotopy groups holds for it, there being no base point: it is not onto on path
components. -/
theorem not_const_empty : ¬ (ContinuousMap.const Empty ()).IsWeakHomotopyEquiv := fun h => by
  obtain ⟨a, -⟩ := h.1.2 (ZerothHomotopy.mk ())
  obtain ⟨x, -⟩ := ZerothHomotopy.mk_surjective a
  exact x.elim

/-- The inclusion of a point in the circle is not a weak homotopy equivalence, although it is a
bijection on path components and injective on all homotopy groups: it is not onto on `π_1`. -/
theorem not_const_unit_circle : ¬ (ContinuousMap.const Unit (1 : Circle)).IsWeakHomotopyEquiv :=
  WeakHomotopyEquivExamples.not_isWeakHomotopyEquiv_pointToCircle

/-- The map from the circle to a point is not a weak homotopy equivalence, although it is a
bijection on path components and onto on all homotopy groups: it is not injective on `π_1`. -/
theorem not_const_circle_unit : ¬ (ContinuousMap.const Circle ()).IsWeakHomotopyEquiv := fun h => by
  have hinf : Infinite (π_ 1 Unit ()) :=
    @Infinite.of_injective _ _ CircleOneType.infinite_pi_one_circle _ (h.2 1 1).1
  exact @not_finite _ hinf (@Finite.of_subsingleton _ (subsingleton_homotopyGroup_unit 1))

/-- The map from the `2`-sphere to a point is not a weak homotopy equivalence, although it is a
bijection on path components and on fundamental groups: it is not injective on `π_2`. -/
theorem not_const_sphere_unit :
    ¬ (ContinuousMap.const (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ()).IsWeakHomotopyEquiv :=
  fun h => EuclideanSpace.not_subsingleton_homotopyGroup_sphere (k := 2) two_pos
    (@Function.Injective.subsingleton _ _ _ (h.2 2 _).1 (subsingleton_homotopyGroup_unit 2))

/-- The map from a two-point discrete space to a point is not a weak homotopy equivalence: it is
not injective on path components. -/
theorem not_const_bool_unit : ¬ (ContinuousMap.const Bool ()).IsWeakHomotopyEquiv := fun h =>
  mk_true_ne_mk_false (h.1.1 rfl)

/-- The inclusion of a point in a two-point discrete space is not a weak homotopy equivalence: it
is not onto on path components. -/
theorem not_const_unit_bool : ¬ (ContinuousMap.const Unit true).IsWeakHomotopyEquiv := fun h => by
  obtain ⟨a, ha⟩ := h.1.2 (ZerothHomotopy.mk false)
  obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective a
  exact mk_true_ne_mk_false ha

/-- The inclusion of the unit circle in the plane is not a weak homotopy equivalence. -/
theorem not_circleToPlane :
    ¬ WeakHomotopyEquivRetractExamples.circleToPlane.IsWeakHomotopyEquiv :=
  WeakHomotopyEquivRetractExamples.not_isWeakHomotopyEquiv_circleToPlane

end WeakHomotopyEquivSanity
