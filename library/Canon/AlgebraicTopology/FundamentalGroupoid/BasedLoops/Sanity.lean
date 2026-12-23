import Canon.AlgebraicTopology.FundamentalGroupoid.BasedLoops
import Canon.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.FundamentalGroup.Heisenberg
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.FundamentalGroup.Torus
import Mathlib.Analysis.Convex.Contractible

/-!
# Tests for the fundamental group at a base point

The group `Topology.fundamentalGroupAt X x` is compared with Mathlib's `FundamentalGroup X x`, of
which it is the opposite, with `FundamentalGroup.Concat` and with the fundamental group of a
path-connected space without base point.  Its product is checked against the formula for the
concatenation of loops, and the group is computed for the circle, the torus, convex sets and
spheres; the Heisenberg nilmanifold shows that it need not be commutative.
-/

namespace Topology

universe u

open unitInterval

variable {X : Type u} [TopologicalSpace X] {x : X}

/-- Every element of the fundamental group is the class of a loop. -/
theorem fundamentalGroupAt_exists_mk (a : fundamentalGroupAt X x) :
    ∃ f : Path x x, a = BasedLoopClass.mk f := by
  induction a using Quotient.inductionOn with | h f => exact ⟨f, rfl⟩

/-- Two loops have the same class in the fundamental group exactly when they are homotopic with
fixed end points: if `a` is the class of `f` and `b` the class of `g`, then `a = b` exactly when
`f` and `g` are homotopic. -/
theorem fundamentalGroupAt_mk_eq_mk_iff (f g : Path x x) (a b : fundamentalGroupAt X x)
    (ha : a = BasedLoopClass.mk f) (hb : b = BasedLoopClass.mk g) : a = b ↔ f.Homotopic g := by
  subst ha hb
  exact Path.Homotopic.Quotient.eq

/-- The product of the classes of `f` and `g` is the class of the concatenation of `f` followed
by `g`: if `a` is the class of `f` and `b` the class of `g`, then `a * b` is the class of
`f.trans g`. -/
theorem fundamentalGroupAt_mk_mul_mk (f g : Path x x) (a b : fundamentalGroupAt X x)
    (ha : a = BasedLoopClass.mk f) (hb : b = BasedLoopClass.mk g) :
    a * b = BasedLoopClass.mk (f.trans g) := by
  subst ha hb
  rfl

/-- The product of the classes of `f` and `g` is the class of a loop `h` with `h s = f (2 s)` for
`s ≤ 1 / 2` and `h s = g (2 s - 1)` for `1 / 2 ≤ s`. -/
theorem fundamentalGroupAt_mk_mul_mk_apply (f g : Path x x) (a b : fundamentalGroupAt X x)
    (ha : a = BasedLoopClass.mk f) (hb : b = BasedLoopClass.mk g) :
    ∃ h : Path x x, a * b = BasedLoopClass.mk h ∧
      (∀ s : I, (s : ℝ) ≤ 1 / 2 → ∀ hs : 2 * (s : ℝ) ∈ I, h s = f ⟨2 * s, hs⟩) ∧
      ∀ s : I, 1 / 2 ≤ (s : ℝ) → ∀ hs : 2 * (s : ℝ) - 1 ∈ I, h s = g ⟨2 * s - 1, hs⟩ := by
  subst ha hb
  refine ⟨f.trans g, rfl, fun s hs hs' => ?_, fun s hs hs' => ?_⟩
  · rw [Path.trans_apply, dif_pos hs]
  · rw [Path.trans_apply]
    split_ifs with h
    · have h2 : (s : ℝ) = 1 / 2 := le_antisymm h hs
      have e1 : ∀ p : 2 * (s : ℝ) ∈ I, (⟨2 * (s : ℝ), p⟩ : I) = 1 := fun p =>
        Subtype.ext (show 2 * (s : ℝ) = 1 by rw [h2]; norm_num)
      have e2 : (⟨2 * (s : ℝ) - 1, hs'⟩ : I) = 0 :=
        Subtype.ext (show 2 * (s : ℝ) - 1 = 0 by rw [h2]; norm_num)
      rw [e1, e2, f.target, g.source]
    · rfl

/-- The unit of the fundamental group is the class of the constant loop. -/
theorem fundamentalGroupAt_one :
    (1 : fundamentalGroupAt X x) = BasedLoopClass.mk (Path.refl x) :=
  rfl

/-- The inverse of the class of a loop is the class of the reversed loop. -/
theorem fundamentalGroupAt_inv_mk (f : Path x x) (a : fundamentalGroupAt X x)
    (ha : a = BasedLoopClass.mk f) : a⁻¹ = BasedLoopClass.mk f.symm := by
  subst ha
  rfl

/-- The fundamental group is isomorphic to `FundamentalGroup.Concat X x`, the opposite of
Mathlib's fundamental group, by the map that keeps the class of every loop. -/
theorem fundamentalGroupAt_exists_mulEquiv_concat (x : X) :
    ∃ e : fundamentalGroupAt X x ≃* FundamentalGroup.Concat X x,
      ∀ f : Path x x, e (BasedLoopClass.mk f) = FundamentalGroup.Concat.mk f :=
  ⟨{ toFun := fun a => MulOpposite.op (FundamentalGroup.fromPath a)
     invFun := fun b => FundamentalGroup.toPath b.unop
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl
     map_mul' := fun _ _ => rfl }, fun _ => rfl⟩

/-- The classes of loops are the elements of Mathlib's fundamental group, and the product of
Mathlib's group is the product of the fundamental group in the other order. -/
theorem fundamentalGroupAt_exists_equiv_mathlib (x : X) :
    ∃ e : fundamentalGroupAt X x ≃ FundamentalGroup X x,
      (∀ f : Path x x,
        e (BasedLoopClass.mk f) = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk f)) ∧
      ∀ a b, e (a * b) = e b * e a :=
  ⟨{ toFun := fun a => FundamentalGroup.fromPath a
     invFun := fun b => FundamentalGroup.toPath b
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl }, fun _ => rfl, fun _ _ => rfl⟩

/-- If Mathlib's fundamental group is isomorphic to a commutative group, so is the fundamental
group defined by concatenation. -/
theorem fundamentalGroupAt_nonempty_mulEquiv_of_comm {H : Type*} [CommGroup H]
    (e : FundamentalGroup X x ≃* H) : Nonempty (fundamentalGroupAt X x ≃* H) := by
  obtain ⟨c, -⟩ := fundamentalGroupAt_exists_mulEquiv_concat x
  exact ⟨c.trans ((MulEquiv.op e).trans MulOpposite.opMulEquiv.symm)⟩

/-- For a path-connected space, the fundamental group at any base point is isomorphic to the
fundamental group without base point. -/
theorem fundamentalGroupAt_nonempty_mulEquiv_pathConnected [PathConnectedSpace X] (x : X) :
    Nonempty (PathConnectedSpace.FundamentalGroup X ≃* fundamentalGroupAt X x) := by
  obtain ⟨c, -⟩ := fundamentalGroupAt_exists_mulEquiv_concat x
  exact ⟨(PathConnectedSpace.fundamentalGroupMulEquiv X x).trans c.symm⟩

/-- A path `h` from `x` to `y` gives an isomorphism of the fundamental groups at `x` and at `y`,
which sends the class of a loop `f` to the class of `h⁻¹ · (f · h)`. -/
theorem fundamentalGroupAt_exists_mulEquiv_of_path {y : X} (h : Path x y) :
    ∃ e : fundamentalGroupAt X x ≃* fundamentalGroupAt X y,
      ∀ f : Path x x, e (BasedLoopClass.mk f) = BasedLoopClass.mk (h.symm.trans (f.trans h)) := by
  obtain ⟨c, hc⟩ := fundamentalGroupAt_exists_mulEquiv_concat x
  obtain ⟨d, hd⟩ := fundamentalGroupAt_exists_mulEquiv_concat y
  refine ⟨c.trans ((FundamentalGroup.Concat.basepointChange h).trans d.symm), fun f => ?_⟩
  change d.symm (FundamentalGroup.Concat.basepointChange h (c (BasedLoopClass.mk f))) = _
  rw [hc, MulEquiv.symm_apply_eq, hd]
  rfl

/-- A continuous map induces a homomorphism of fundamental groups, which sends the class of a
loop to the class of its image. -/
theorem fundamentalGroupAt_exists_map {Y : Type u} [TopologicalSpace Y] (φ : C(X, Y)) (x : X) :
    ∃ m : fundamentalGroupAt X x →* fundamentalGroupAt Y (φ x),
      ∀ f : Path x x, m (BasedLoopClass.mk f) = BasedLoopClass.mk (f.map φ.continuous) :=
  ⟨{ toFun := fun a => Path.Homotopic.Quotient.map a φ
     map_one' := rfl
     map_mul' := fun a b => by
       induction a using Quotient.inductionOn with | h f => ?_
       induction b using Quotient.inductionOn with | h g => ?_
       exact congrArg BasedLoopClass.mk (Path.map_trans f g φ.continuous) }, fun _ => rfl⟩

/-- The fundamental group of a simply connected space is trivial. -/
theorem subsingleton_fundamentalGroupAt_of_simplyConnectedSpace [SimplyConnectedSpace X]
    (x : X) : Subsingleton (fundamentalGroupAt X x) :=
  inferInstanceAs (Subsingleton (Path.Homotopic.Quotient x x))

/-- The fundamental group of the circle, at any base point, is infinite cyclic. -/
theorem fundamentalGroupAt_circle (z : Circle) :
    Nonempty (fundamentalGroupAt Circle z ≃* Multiplicative ℤ) :=
  fundamentalGroupAt_nonempty_mulEquiv_of_comm (Circle.fundamentalGroupEquiv z)

/-- The fundamental group of the circle is not trivial. -/
theorem not_subsingleton_fundamentalGroupAt_circle (z : Circle) :
    ¬ Subsingleton (fundamentalGroupAt Circle z) := by
  intro h
  obtain ⟨e⟩ := fundamentalGroupAt_circle z
  have h1 : e.symm (Multiplicative.ofAdd 1) = e.symm (Multiplicative.ofAdd 0) :=
    Subsingleton.elim _ _
  have h2 := e.symm.injective h1
  exact one_ne_zero (Multiplicative.ofAdd.injective h2)

/-- The fundamental group of the torus is the product of two infinite cyclic groups. -/
theorem fundamentalGroupAt_torus (z w : Circle) :
    Nonempty (fundamentalGroupAt (Circle × Circle) (z, w) ≃*
      Multiplicative ℤ × Multiplicative ℤ) :=
  fundamentalGroupAt_nonempty_mulEquiv_of_comm (FundamentalGroup.torusEquiv z w)

/-- The fundamental group of a convex subset of a real normed space is trivial, at every base
point. -/
theorem subsingleton_fundamentalGroupAt_of_convex {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {s : Set E} (hs : Convex ℝ s) (x : s) :
    Subsingleton (fundamentalGroupAt s x) := by
  have := hs.contractibleSpace ⟨x, x.2⟩
  exact subsingleton_fundamentalGroupAt_of_simplyConnectedSpace x

/-- The fundamental group of the sphere `S^n` is trivial for `n ≥ 2`. -/
theorem subsingleton_fundamentalGroupAt_sphere {n : ℕ} (hn : 2 ≤ n)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    Subsingleton (fundamentalGroupAt (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) x) := by
  have := EuclideanSpace.simplyConnectedSpace_sphere hn
  exact subsingleton_fundamentalGroupAt_of_simplyConnectedSpace x

/-- The fundamental group need not be commutative: that of the Heisenberg nilmanifold, the
quotient of `ℝ³` by the integral Heisenberg group, is not. -/
theorem not_commutative_fundamentalGroupAt_heisenberg :
    ¬ ∀ a b : fundamentalGroupAt HeisenbergNilmanifold HeisenbergNilmanifold.base,
      a * b = b * a := by
  intro h
  obtain ⟨c, -⟩ := fundamentalGroupAt_exists_mulEquiv_concat HeisenbergNilmanifold.base
  let E : fundamentalGroupAt HeisenbergNilmanifold HeisenbergNilmanifold.base ≃* HeisenbergInt :=
    c.trans ((MulEquiv.op HeisenbergNilmanifold.fundamentalGroupEquiv).trans
      (MulEquiv.opOp HeisenbergInt).symm)
  have key : ∀ g k : HeisenbergInt, g * k = k * g := fun g k => by
    have := congrArg E (h (E.symm g) (E.symm k))
    rwa [map_mul, map_mul, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply] at this
  have hc := congrArg HeisenbergInt.c (key ⟨1, 0, 0⟩ ⟨0, 1, 0⟩)
  rw [HeisenbergInt.mul_c, HeisenbergInt.mul_c] at hc
  norm_num at hc

end Topology
