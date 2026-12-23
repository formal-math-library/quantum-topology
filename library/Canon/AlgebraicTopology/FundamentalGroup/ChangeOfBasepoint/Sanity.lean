/-
Tests for the change-of-basepoint isomorphism of the fundamental group.
-/
import Canon.AlgebraicTopology.FundamentalGroup.ChangeOfBasepoint
import Canon.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup.Core
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.Topology.CircleClass

/-!
# Tests for the change of basepoint

Values: on a representing loop `f` the isomorphism gives the class of `a⁻¹`, `f`, `a` run in this
order; along a constant path it is the identity; along a loop `a` based at `x` it is conjugation
`p ↦ [a] * p * [a]⁻¹`; on the circle it keeps the winding number. Properties: independence of the
homotopy class of the path, `γ[b·a] = γ[b] ∘ γ[a]`, and the inverse of `γ[a]` is `γ[a⁻¹]`.
Example: for a homotopy `H` from `f` to `g`, the path traced by a point `x` changes `f_*` into
`g_*`. Non-examples on the circle: the change of basepoint along a constant path does not invert
the generator and does not send it to the unit. Link: the library's `Concat.basepointChange`.
-/

noncomputable section

namespace FundamentalGroup

namespace ChangeOfBasepointSanity

variable {X : Type*} [TopologicalSpace X] {x y z : X}

/-! ### Values and links -/

/-- On the class of a loop `f` the isomorphism gives the class of the loop `a⁻¹`, then `f`, then
`a`. -/
theorem changeOfBasepoint_mk (a : Path x y) (f : Path x x) :
    changeOfBasepoint a (fromPath (Path.Homotopic.Quotient.mk f)) =
      fromPath (Path.Homotopic.Quotient.mk (a.symm.trans (f.trans a))) :=
  rfl

/-- On a class `p` of loops the isomorphism gives the class `[a⁻¹]`, then `p`, then `[a]`. -/
theorem changeOfBasepoint_apply (a : Path x y) (p : FundamentalGroup X x) :
    changeOfBasepoint a p = fromPath ((Path.Homotopic.Quotient.mk a.symm).trans
      ((toPath p).trans (Path.Homotopic.Quotient.mk a))) :=
  rfl

/-- In the concatenation order of the library the same map is `Concat.basepointChange`. -/
theorem op_changeOfBasepoint (a : Path x y) (p : FundamentalGroup X x) :
    MulOpposite.op (changeOfBasepoint a p) = Concat.basepointChange a (MulOpposite.op p) :=
  rfl

/-- Along the constant path the change of basepoint is the identity. -/
theorem changeOfBasepoint_refl :
    changeOfBasepoint (Path.refl x) = MulEquiv.refl (FundamentalGroup X x) := by
  ext p
  simp [changeOfBasepoint_apply, Path.Homotopic.Quotient.mk_refl]

/-- Along a loop `a` based at `x` the change of basepoint is conjugation by the class of `a`. -/
theorem changeOfBasepoint_loop (a : Path x x) (p : FundamentalGroup X x) :
    changeOfBasepoint a p =
      fromPath (Path.Homotopic.Quotient.mk a) * p *
        (fromPath (Path.Homotopic.Quotient.mk a))⁻¹ := by
  induction p using Quotient.inductionOn with
  | _ f => rfl

/-! ### Properties -/

/-- Homotopic paths give the same change of basepoint. -/
theorem changeOfBasepoint_congr {a b : Path x y} (h : a.Homotopic b) :
    changeOfBasepoint a = changeOfBasepoint b := by
  ext p
  have hab : Path.Homotopic.Quotient.mk a = Path.Homotopic.Quotient.mk b :=
    Path.Homotopic.Quotient.eq.mpr h
  have hab' : Path.Homotopic.Quotient.mk a.symm = Path.Homotopic.Quotient.mk b.symm :=
    Path.Homotopic.Quotient.eq.mpr h.symm₂
  simp only [changeOfBasepoint_apply, hab, hab']

/-- Going along `a` and then along `b` changes the basepoint as `γ[b] ∘ γ[a]` does. -/
theorem changeOfBasepoint_trans (a : Path x y) (b : Path y z) :
    changeOfBasepoint (a.trans b) = (changeOfBasepoint a).trans (changeOfBasepoint b) := by
  ext p
  simp [changeOfBasepoint_apply, Path.trans_symm, Path.Homotopic.Quotient.mk_trans]

/-- The inverse of the change of basepoint along `a` is the change of basepoint along the
reversed path. -/
theorem changeOfBasepoint_symm (a : Path x y) :
    (changeOfBasepoint a).symm = changeOfBasepoint a.symm := by
  ext q
  rw [MulEquiv.symm_apply_eq]
  simp only [changeOfBasepoint_apply, Path.symm_symm, toPath, fromPath, toArrow, fromArrow,
    Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl]
  rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans]

/-! ### The path traced by a homotopy -/

/-- For a homotopy `H` from `f` to `g` and a point `x`, the change of basepoint along the path
`t ↦ H (t, x)` from `f x` to `g x` carries the map induced by `f` to the map induced by `g`. -/
theorem changeOfBasepoint_evalAt_map {Y : Type*} [TopologicalSpace Y] {f g : C(X, Y)}
    (H : ContinuousMap.Homotopy f g) (x : X) (p : FundamentalGroup X x) :
    changeOfBasepoint (H.evalAt x) (map f x p) = map g x p :=
  (map_eq_mulEquivOfPath_of_homotopy H x p).symm

/-! ### The circle -/

/-- On the circle the change of basepoint along any path keeps the winding number. -/
theorem circle_fundamentalGroupEquiv_changeOfBasepoint {z w : Circle} (q : Path z w)
    (α : FundamentalGroup Circle z) :
    Circle.fundamentalGroupEquiv w (changeOfBasepoint q α) = Circle.fundamentalGroupEquiv z α :=
  Circle.fundamentalGroupEquiv_mulEquivOfPath q α

/-- The change of basepoint along a path of the circle starting at `exp a` takes the class of the
loop that runs `k` times around the circle to a class of winding number `k`. -/
theorem circle_changeOfBasepoint_loop (a : ℝ) (k : ℤ) {w : Circle} (q : Path (Circle.exp a) w) :
    Circle.fundamentalGroupEquiv w (changeOfBasepoint q
      (fromPath (Path.Homotopic.Quotient.mk (Circle.loop a k)))) = Multiplicative.ofAdd k := by
  rw [circle_fundamentalGroupEquiv_changeOfBasepoint, Circle.fundamentalGroupEquiv_loop]

/-- Non-example: the change of basepoint along the constant path of the circle does not invert
the class of the loop that runs once around. -/
theorem circle_changeOfBasepoint_refl_ne_inv :
    changeOfBasepoint (Path.refl (Circle.exp 0))
        (fromPath (Path.Homotopic.Quotient.mk (Circle.loop 0 1))) ≠
      (fromPath (Path.Homotopic.Quotient.mk (Circle.loop 0 1)))⁻¹ := by
  intro h
  have h1 := congrArg (Circle.fundamentalGroupEquiv (Circle.exp 0)) h
  rw [circle_changeOfBasepoint_loop, map_inv, Circle.fundamentalGroupEquiv_loop] at h1
  have h2 : (1 : ℤ) = -1 := congrArg Multiplicative.toAdd h1
  exact absurd h2 (by decide)

/-- Non-example: the change of basepoint along the constant path of the circle does not send
the class of the loop that runs once around to the unit. -/
theorem circle_changeOfBasepoint_refl_ne_one :
    changeOfBasepoint (Path.refl (Circle.exp 0))
        (fromPath (Path.Homotopic.Quotient.mk (Circle.loop 0 1))) ≠ 1 := by
  intro h
  have h1 := congrArg (Circle.fundamentalGroupEquiv (Circle.exp 0)) h
  rw [circle_changeOfBasepoint_loop, map_one (Circle.fundamentalGroupEquiv (Circle.exp 0))] at h1
  have h2 : (1 : ℤ) = 0 := congrArg Multiplicative.toAdd h1
  exact absurd h2 (by decide)

end ChangeOfBasepointSanity

end FundamentalGroup

end
