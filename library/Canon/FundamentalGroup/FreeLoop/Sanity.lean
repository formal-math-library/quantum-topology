/-
Tests for the conjugacy class of the fundamental group determined by a free loop.
-/
import Canon.FundamentalGroup.FreeLoop
import Canon.Goldman.LoopBracket
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy
import Canon.Lemmas.FundamentalGroup.FreeLoopBased
import Canon.Lemmas.FundamentalGroup.CircleFreeLoop
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Free loops and the fundamental group: tests

Tests for `FundamentalGroup.RepresentsLoop`: the circle, where the representatives of a self-map
are the elements whose winding number is its degree; loops in another path component; and the
properties that single out the conjugacy class of a free loop (conjugation, change of base point,
free homotopy, naturality, reversal, triviality).
-/

namespace FundamentalGroup

namespace FreeLoopSanity

open Topology unitInterval

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-! ### The loop around a circle map -/

/-- Value. A quarter of the way along, the loop around the identity map of the circle is at the
point `i`: the circle is run through counterclockwise, once over the unit interval. -/
theorem circleLoop_id_quarter :
    ((circleLoop (ContinuousMap.id Circle) ⟨1 / 4, by norm_num, by norm_num⟩ : Circle) : ℂ) =
      Complex.I := by
  show ((Circle.exp (2 * Real.pi * (1 / 4 : ℝ)) : Circle) : ℂ) = Complex.I
  rw [Circle.coe_exp]
  have h : ((2 * Real.pi * (1 / 4 : ℝ) : ℝ) : ℂ) * Complex.I = (Real.pi / 2 : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_mul_I, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  ring

/-- Value. Half of the way along, the loop around the identity map of the circle is at `-1`. -/
theorem circleLoop_id_half :
    ((circleLoop (ContinuousMap.id Circle) ⟨1 / 2, by norm_num, by norm_num⟩ : Circle) : ℂ) =
      -1 := by
  show ((Circle.exp (2 * Real.pi * (1 / 2 : ℝ)) : Circle) : ℂ) = -1
  rw [Circle.coe_exp]
  have h : ((2 * Real.pi * (1 / 2 : ℝ) : ℝ) : ℂ) * Complex.I = (Real.pi : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_pi_mul_I]

/-! ### The circle -/

/-- Example. On the circle, the free loop given by the identity map is represented exactly by the
elements of winding number `1`, at every base point. -/
theorem representsLoop_id_circle_iff {z : Circle} (g : FundamentalGroup Circle z) :
    RepresentsLoop g (ContinuousMap.id Circle) ↔
      Circle.fundamentalGroupEquiv z g = Multiplicative.ofAdd 1 := by
  rw [Circle.representsLoop_iff, Circle.degree_id]

/-- Example. The class of the loop `t ↦ exp (2πit)` represents the identity map of the circle. -/
theorem representsLoop_loop_id :
    RepresentsLoop (fromPath (Path.Homotopic.Quotient.mk (Circle.loop 0 1)))
      (ContinuousMap.id Circle) := by
  rw [representsLoop_id_circle_iff, Circle.fundamentalGroupEquiv_loop]

/-- Value. The power map `z ↦ z ^ n` of the circle is represented exactly by the elements of
winding number `n`. -/
theorem representsLoop_zpow_circle_iff (n : ℤ) {z : Circle} (g : FundamentalGroup Circle z) :
    RepresentsLoop g (Circle.zpowMap n) ↔
      Circle.fundamentalGroupEquiv z g = Multiplicative.ofAdd n := by
  rw [Circle.representsLoop_iff]
  have h : Circle.degree (Circle.zpowMap n) = n := Circle.degree_zpow n
  rw [h]

/-- Non-example. The trivial element does not represent the identity map of the circle. -/
theorem not_representsLoop_one_id_circle (z : Circle) :
    ¬ RepresentsLoop (1 : FundamentalGroup Circle z) (ContinuousMap.id Circle) := by
  rw [representsLoop_id_circle_iff, map_one]
  intro h
  have : (0 : ℤ) = 1 := congrArg Multiplicative.toAdd h
  exact absurd this (by decide)

/-- Non-example. The orientation of the loop matters: the inverse of a representative of the
identity map of the circle does not represent it. -/
theorem not_representsLoop_inv_id_circle {z : Circle} {g : FundamentalGroup Circle z}
    (h : RepresentsLoop g (ContinuousMap.id Circle)) :
    ¬ RepresentsLoop g⁻¹ (ContinuousMap.id Circle) := by
  rw [representsLoop_id_circle_iff] at h ⊢
  rw [map_inv, h]
  intro h'
  have : (-1 : ℤ) = 1 := congrArg Multiplicative.toAdd h'
  exact absurd this (by decide)

/-- Value. The inverse of a representative of the identity map of the circle represents the
inversion `z ↦ z⁻¹`, the circle run through clockwise. -/
theorem representsLoop_inv_zpow_neg_one {z : Circle} {g : FundamentalGroup Circle z}
    (h : RepresentsLoop g (ContinuousMap.id Circle)) :
    RepresentsLoop g⁻¹ (Circle.zpowMap (-1)) := by
  rw [representsLoop_id_circle_iff] at h
  rw [representsLoop_zpow_circle_iff, map_inv, h]
  rfl

/-! ### Other path components -/

/-- Non-example. A free loop that cannot be joined to the base point by a path has no
representative. -/
theorem not_representsLoop_of_not_joined {x₀ : X} {γ : C(Circle, X)} (h : ¬ Joined x₀ (γ 1))
    (g : FundamentalGroup X x₀) : ¬ RepresentsLoop g γ := by
  rintro ⟨q, -⟩
  exact h ⟨q⟩

/-- Non-example. In the two-point discrete space the constant loop at one point is not
represented by any element of the fundamental group at the other point. -/
theorem not_representsLoop_bool (g : FundamentalGroup Bool false) :
    ¬ RepresentsLoop g (ContinuousMap.const Circle true) := by
  apply not_representsLoop_of_not_joined
  rintro ⟨q⟩
  have h1 : IsPreconnected (Set.range q) := isPreconnected_range q.continuous
  have h2 := h1.subsingleton ⟨0, q.source⟩ ⟨1, q.target⟩
  exact absurd h2 (by decide)

/-! ### Properties -/

/-- Property. A constant loop is represented exactly by the trivial element, and only at base
points that can be joined to its point. -/
theorem representsLoop_const_iff {x₀ : X} (c : X) (g : FundamentalGroup X x₀) :
    RepresentsLoop g (ContinuousMap.const Circle c) ↔ Joined x₀ c ∧ g = 1 :=
  FundamentalGroup.representsLoop_const_iff c

/-- Property. The class of the loop `t ↦ γ (exp (2πit))` at the base point `γ 1` represents the
free loop `γ`. -/
theorem representsLoop_fromPath_circleLoop (γ : C(Circle, X)) :
    RepresentsLoop (fromPath (Path.Homotopic.Quotient.mk (circleLoop γ))) γ :=
  representsLoop_circleClass γ

/-- Property. In a path-connected space every free loop is represented at every base point. -/
theorem exists_representsLoop_of_pathConnected [PathConnectedSpace X] (x₀ : X)
    (γ : C(Circle, X)) : ∃ g : FundamentalGroup X x₀, RepresentsLoop g γ :=
  exists_representsLoop x₀ γ

/-- Property. The representatives of a free loop form a full conjugacy class: given one
representative `g`, the representatives are exactly the conjugates of `g`. -/
theorem representsLoop_iff_isConj {x₀ : X} {g g' : FundamentalGroup X x₀} {γ : C(Circle, X)}
    (h : RepresentsLoop g γ) : RepresentsLoop g' γ ↔ IsConj g g' :=
  h.iff_isConj

/-- Property. Conjugate elements represent the same free loops. -/
theorem representsLoop_conj_iff {x₀ : X} (a g : FundamentalGroup X x₀) (γ : C(Circle, X)) :
    RepresentsLoop (a * g * a⁻¹) γ ↔ RepresentsLoop g γ := by
  refine ⟨fun h => ?_, fun h => h.conj a⟩
  have := h.conj a⁻¹
  rwa [show a⁻¹ * (a * g * a⁻¹) * a⁻¹⁻¹ = g by group] at this

/-- Property. The change of base point along a path preserves the relation. -/
theorem representsLoop_basePoint_iff {x₀ x₁ : X} (p : Path x₀ x₁) (g : FundamentalGroup X x₀)
    (γ : C(Circle, X)) :
    RepresentsLoop (fundamentalGroupMulEquivOfPath p g) γ ↔ RepresentsLoop g γ :=
  representsLoop_mulEquivOfPath_iff p

/-- Property. A continuous map carries a representative of a free loop to a representative of
the image loop. -/
theorem representsLoop_map {x₀ : X} {g : FundamentalGroup X x₀} {γ : C(Circle, X)}
    (h : RepresentsLoop g γ) (f : C(X, Y)) :
    RepresentsLoop (FundamentalGroup.map f x₀ g) (f.comp γ) :=
  h.map f

/-- Property. Freely homotopic loops have the same representatives. -/
theorem representsLoop_iff_of_homotopic {x₀ : X} (g : FundamentalGroup X x₀) {γ γ' : C(Circle, X)}
    (hγ : γ.Homotopic γ') : RepresentsLoop g γ ↔ RepresentsLoop g γ' :=
  representsLoop_congr hγ

/-- Property. The class of a based loop `p` represents every circle map that runs along `p`. -/
theorem representsLoop_fromPath_of_forall {x : X} (p : Path x x) (c : C(Circle, X))
    (hc : ∀ t : I, c (Circle.exp (2 * Real.pi * t)) = p t) :
    RepresentsLoop (fromPath (Path.Homotopic.Quotient.mk p)) c :=
  representsLoop_fromPath p c hc

/-- Property. A representative of a free loop is trivial exactly when the loop is freely
homotopic to a constant map. -/
theorem representsLoop_eq_one_iff {x₀ : X} {g : FundamentalGroup X x₀} {γ : C(Circle, X)}
    (h : RepresentsLoop g γ) : g = 1 ↔ γ.Nullhomotopic :=
  h.eq_one_iff_nullhomotopic

/-- Property. The inverse of a representative represents the loop run backwards. -/
theorem representsLoop_inv {x₀ : X} {g : FundamentalGroup X x₀} {γ γ' : C(Circle, X)}
    (h : RepresentsLoop g γ) (hγ' : ∀ z, γ' z = γ z⁻¹) : RepresentsLoop g⁻¹ γ' :=
  h.inv hγ'

/-! ### Further values on the circle and the torus -/

/-- Non-example. The class of the clockwise loop `t ↦ exp (-2πit)` does not represent the
identity map of the circle. -/
theorem not_representsLoop_clockwise_id_circle :
    ¬ RepresentsLoop (fromPath (Path.Homotopic.Quotient.mk (Circle.loop 0 (-1))))
      (ContinuousMap.id Circle) := by
  rw [representsLoop_id_circle_iff, Circle.fundamentalGroupEquiv_loop]
  intro h
  have h' : (-1 : ℤ) = 1 := congrArg Multiplicative.toAdd h
  exact absurd h' (by decide)

/-- Non-example. The class of the loop running twice around the circle does not represent the
identity map. -/
theorem not_representsLoop_double_id_circle :
    ¬ RepresentsLoop (fromPath (Path.Homotopic.Quotient.mk (Circle.loop 0 2)))
      (ContinuousMap.id Circle) := by
  rw [representsLoop_id_circle_iff, Circle.fundamentalGroupEquiv_loop]
  intro h
  have h' : (2 : ℤ) = 1 := congrArg Multiplicative.toAdd h
  exact absurd h' (by decide)

/-- Value. On the circle, whose fundamental group is commutative, every free loop has exactly
one representative at each base point. -/
theorem existsUnique_representsLoop_circle (z : Circle) (γ : C(Circle, Circle)) :
    ∃! g : FundamentalGroup Circle z, RepresentsLoop g γ := by
  refine ⟨(Circle.fundamentalGroupEquiv z).symm (Multiplicative.ofAdd (Circle.degree γ)), ?_, ?_⟩
  · show RepresentsLoop _ γ
    rw [Circle.representsLoop_iff, MulEquiv.apply_symm_apply]
  · intro g hg
    rw [Circle.representsLoop_iff] at hg
    rw [← hg, MulEquiv.symm_apply_apply]

/-- Non-example. On the torus, no element of the fundamental group represents both the meridian
`z ↦ (z, 1)` and the longitude `z ↦ (1, z)`. -/
theorem not_representsLoop_meridian_and_longitude {x₀ : Circle × Circle}
    (g : FundamentalGroup (Circle × Circle) x₀) :
    ¬ (RepresentsLoop g (⟨fun z => (z, 1), by fun_prop⟩ : C(Circle, Circle × Circle)) ∧
      RepresentsLoop g (⟨fun z => (1, z), by fun_prop⟩ : C(Circle, Circle × Circle))) := by
  rintro ⟨h1, h2⟩
  have e1 := (Circle.representsLoop_iff _ _).1 (h1.map ContinuousMap.fst)
  have e2 := (Circle.representsLoop_iff _ _).1 (h2.map ContinuousMap.fst)
  have d1 : Circle.degree (ContinuousMap.fst.comp
      (⟨fun z => (z, 1), by fun_prop⟩ : C(Circle, Circle × Circle))) = 1 := Circle.degree_id
  have d2 : Circle.degree (ContinuousMap.fst.comp
      (⟨fun z => (1, z), by fun_prop⟩ : C(Circle, Circle × Circle))) = 0 := Circle.degree_const 1
  rw [d1] at e1
  rw [d2, e1] at e2
  have h' : (1 : ℤ) = 0 := congrArg Multiplicative.toAdd e2
  exact absurd h' (by decide)

/-- Property. The trivial element represents exactly the null-homotopic loops that can be joined
to the base point. -/
theorem representsLoop_one_iff_nullhomotopic {x₀ : X} (γ : C(Circle, X)) :
    RepresentsLoop (1 : FundamentalGroup X x₀) γ ↔ Joined x₀ (γ 1) ∧ γ.Nullhomotopic :=
  representsLoop_one_iff

/-- Property. In a simply connected space, for instance a contractible one, the only element
of the fundamental group represents every free loop. -/
theorem representsLoop_of_simplyConnected [SimplyConnectedSpace X] {x₀ : X}
    (g : FundamentalGroup X x₀) (γ : C(Circle, X)) : RepresentsLoop g γ := by
  obtain ⟨g', hg'⟩ := exists_representsLoop x₀ γ
  rwa [Subsingleton.elim g g']

/-- The free homotopy form of the relation: `g` represents the closed curve `γ` exactly when `g`
is the class of a loop `p` at the base point that, as a closed curve `ℓ`, is freely homotopic to
`γ`. -/
theorem representsLoop_iff_freely_homotopic {x₀ : X} {g : FundamentalGroup X x₀}
    {γ : C(Circle, X)} :
    RepresentsLoop g γ ↔ ∃ (p : Path x₀ x₀) (ℓ : C(Circle, X)),
      g = fromPath (Path.Homotopic.Quotient.mk p) ∧ (∀ t, p t = circleLoop ℓ t) ∧
        ℓ.Homotopic γ :=
  representsLoop_iff_exists_homotopic

/-- Every element of the fundamental group represents some closed curve: every conjugacy class
is the class of a free loop. -/
theorem exists_representsLoop_of_element {x₀ : X} (g : FundamentalGroup X x₀) :
    ∃ γ : C(Circle, X), RepresentsLoop g γ := by
  induction g using Quotient.inductionOn with
  | _ p =>
    obtain ⟨c, hc⟩ := exists_circleMap p
    exact ⟨c, representsLoop_fromPath p c hc⟩

/-- Two closed curves represented by one element of the fundamental group are freely homotopic:
a conjugacy class determines the free homotopy class. -/
theorem homotopic_of_representsLoop {x₀ : X} {g : FundamentalGroup X x₀} {γ γ' : C(Circle, X)}
    (h : RepresentsLoop g γ) (h' : RepresentsLoop g γ') : γ.Homotopic γ' := by
  obtain ⟨p, ℓ, hg, hp, hℓγ⟩ := representsLoop_iff_exists_homotopic.1 h
  obtain ⟨p', ℓ', hg', hp', hℓγ'⟩ := representsLoop_iff_exists_homotopic.1 h'
  have hpath : p.Homotopic p' := Quotient.exact (hg.symm.trans hg')
  have hℓℓ' : ℓ.Homotopic ℓ' :=
    homotopic_of_path_homotopic hpath (fun t => (hp t).symm) (fun t => (hp' t).symm)
  exact hℓγ.symm.trans (hℓℓ'.trans hℓγ')

/-- The point of the closed curve at which the loop starts does not matter: rotating the
parametrisation does not change the elements that represent the curve. -/
theorem representsLoop_comp_rotation_iff {x₀ : X} (g : FundamentalGroup X x₀) (γ : C(Circle, X))
    (a : ℝ) :
    RepresentsLoop g (γ.comp ⟨fun z => Circle.exp a * z, by fun_prop⟩) ↔ RepresentsLoop g γ := by
  refine representsLoop_congr ?_
  refine ⟨{ toFun := fun p => γ (Circle.exp ((1 - (p.1 : ℝ)) * a) * p.2)
            continuous_toFun := by fun_prop
            map_zero_left := fun z => by simp
            map_one_left := fun z => by simp }⟩

/-! ### Free homotopy classes -/

/-- **Free homotopy classes are conjugacy classes.** In a path-connected space the conjugacy classes
of the fundamental group correspond to the free homotopy classes of closed curves, those that enter
Goldman's bracket, and the class of `g` belongs to the class of `γ` exactly if `g` represents `γ`.
-/
theorem exists_conjClasses_equiv_freeLoopClass [PathConnectedSpace X] (x₀ : X) :
    ∃ e : ConjClasses (FundamentalGroup X x₀) ≃ Goldman.FreeLoopClass X,
      ∀ (g : FundamentalGroup X x₀) (γ : C(Circle, X)),
        e (ConjClasses.mk g) = Goldman.FreeLoopClass.mk γ ↔ RepresentsLoop g γ := by
  choose c hc using exists_representsLoop_of_element (x₀ := x₀)
  let φ : ConjClasses (FundamentalGroup X x₀) → Goldman.FreeLoopClass X :=
    Quotient.lift (fun g => Goldman.FreeLoopClass.mk (c g)) fun g g' h =>
      Quotient.sound (homotopic_of_representsLoop ((representsLoop_iff_isConj (hc g)).2 h) (hc g'))
  have key (g : FundamentalGroup X x₀) (γ : C(Circle, X)) :
      φ (ConjClasses.mk g) = Goldman.FreeLoopClass.mk γ ↔ RepresentsLoop g γ :=
    ⟨fun h => (representsLoop_iff_of_homotopic g (Quotient.exact h)).1 (hc g),
      fun h => Quotient.sound (homotopic_of_representsLoop (hc g) h)⟩
  refine ⟨Equiv.ofBijective φ ⟨fun a b h => ?_, fun z => ?_⟩, key⟩
  · obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective a
    obtain ⟨g', rfl⟩ := ConjClasses.mk_surjective b
    exact ConjClasses.mk_eq_mk_iff_isConj.2
      ((representsLoop_iff_isConj ((key g (c g')).1 h)).1 (hc g'))
  · induction z using Quotient.inductionOn with
    | _ γ =>
      obtain ⟨g, hg⟩ := exists_representsLoop_of_pathConnected x₀ γ
      exact ⟨ConjClasses.mk g, (key g γ).2 hg⟩

/-! ### Products of loops -/

/-- Example. For two loops `a` and `b` at a point, the product of their classes represents the
closed curve that runs along `a` and then along `b`, and also the one that runs along `b` and
then along `a`: the two curves are freely homotopic, and the two products are conjugate. -/
theorem representsLoop_mul_of_forall {x : X} (a b : Path x x) (c c' : C(Circle, X))
    (hc : ∀ t : I, c (Circle.exp (2 * Real.pi * t)) = (a.trans b) t)
    (hc' : ∀ t : I, c' (Circle.exp (2 * Real.pi * t)) = (b.trans a) t) :
    RepresentsLoop (fromPath (Path.Homotopic.Quotient.mk a) *
        fromPath (Path.Homotopic.Quotient.mk b)) c ∧
      RepresentsLoop (fromPath (Path.Homotopic.Quotient.mk a) *
        fromPath (Path.Homotopic.Quotient.mk b)) c' := by
  have h1 : fromPath (Path.Homotopic.Quotient.mk a) * fromPath (Path.Homotopic.Quotient.mk b) =
      fromPath (Path.Homotopic.Quotient.mk (b.trans a)) := rfl
  have h2 : fromPath (Path.Homotopic.Quotient.mk b) * fromPath (Path.Homotopic.Quotient.mk a) =
      fromPath (Path.Homotopic.Quotient.mk (a.trans b)) := rfl
  refine ⟨?_, ?_⟩
  · have h := (representsLoop_fromPath (a.trans b) c hc).conj
      (fromPath (Path.Homotopic.Quotient.mk a))
    rw [← h2, ← mul_assoc, mul_inv_cancel_right] at h
    exact h
  · rw [h1]
    exact representsLoop_fromPath (b.trans a) c' hc'

/-- Example. For two loops `a` and `b` at a point, the class of `a` times the inverse of the
class of `b` represents the closed curve that runs along `a` and then backwards along `b`. -/
theorem representsLoop_mul_inv_of_forall {x : X} (a b : Path x x) (c : C(Circle, X))
    (hc : ∀ t : I, c (Circle.exp (2 * Real.pi * t)) = (a.trans b.symm) t) :
    RepresentsLoop (fromPath (Path.Homotopic.Quotient.mk a) *
      (fromPath (Path.Homotopic.Quotient.mk b))⁻¹) c := by
  have h2 : (fromPath (Path.Homotopic.Quotient.mk b))⁻¹ *
      fromPath (Path.Homotopic.Quotient.mk a) =
      fromPath (Path.Homotopic.Quotient.mk (a.trans b.symm)) := rfl
  have h := (representsLoop_fromPath (a.trans b.symm) c hc).conj
    (fromPath (Path.Homotopic.Quotient.mk a))
  rw [← h2, ← mul_assoc, mul_inv_cancel_right] at h
  exact h

/-! ### Traces of representations on free loops -/

/-- Property. The trace of a representation on a closed curve is well defined: for a homomorphism
`ρ` from the fundamental group to `SL(2, ℂ)`, two elements that represent the same free loop have
the same trace under `ρ`, because they are conjugate and the trace is invariant under
conjugation. -/
theorem trace_eq_of_representsLoop {x₀ : X}
    (ρ : FundamentalGroup X x₀ →* Matrix.SpecialLinearGroup (Fin 2) ℂ)
    {g g' : FundamentalGroup X x₀} {γ : C(Circle, X)} (h : RepresentsLoop g γ)
    (h' : RepresentsLoop g' γ) :
    Matrix.trace (ρ g : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.trace (ρ g' : Matrix (Fin 2) (Fin 2) ℂ) := by
  obtain ⟨c, hc⟩ := isConj_iff.1 ((h.iff_isConj).1 h')
  rw [← hc, map_mul, map_mul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    ← Matrix.SpecialLinearGroup.coe_mul, ← map_mul, inv_mul_cancel, map_one,
    Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]

/-- Property. The trace of a representation does not see the direction of a closed curve: for a
homomorphism `ρ` from the fundamental group to `SL(2, ℂ)`, an element that represents the loop
run backwards has the same trace under `ρ` as an element that represents the loop, because
`tr A = tr A⁻¹` in `SL(2, ℂ)`. -/
theorem trace_eq_of_representsLoop_reverse {x₀ : X}
    (ρ : FundamentalGroup X x₀ →* Matrix.SpecialLinearGroup (Fin 2) ℂ)
    {g g' : FundamentalGroup X x₀} {γ γ' : C(Circle, X)} (h : RepresentsLoop g γ)
    (hγ' : ∀ z, γ' z = γ z⁻¹) (h' : RepresentsLoop g' γ') :
    Matrix.trace (ρ g' : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.trace (ρ g : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [← trace_eq_of_representsLoop ρ (h.inv hγ') h', map_inv,
    Matrix.SpecialLinearGroup.coe_inv, Matrix.trace_fin_two, Matrix.trace_fin_two,
    Matrix.adjugate_fin_two]
  simp [add_comm]

end FreeLoopSanity

end FundamentalGroup
