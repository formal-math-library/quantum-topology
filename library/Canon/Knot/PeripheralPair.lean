/-
Meridians and longitudes as elements of the group of a link; peripheral pairs of knots.
-/
import Canon.Knot.Framing
import Canon.Manifold3.OrientedSurgery
import Canon.Manifold.Orientation.Sphere
import Canon.Lemmas.Knot.TubeComplement

/-!
# Meridians and longitudes in the group of a link

The group of a link `L` in a 3-manifold `M` is the fundamental group of the complement
`L.complement`.  A tube `T : Knot.Tube L` places a torus around each component; the loops traced on
this torus give elements of the group at the base point `T i (0, 1)`.

## Main definitions

* `Knot.Tube.meridianClass`, `Knot.Tube.parallelClass`: helpers, the classes of the meridian and
  of the parallel of a tube in the group of the link.
* `Knot.Link.IsMeridian`: the meridians of a component of a link in the 3-sphere, as elements of
  the group at any base point.
* `Knot.IsPeripheralPair`: the pairs (meridian, longitude) of a knot in the 3-sphere.
-/

open scoped Manifold
open Metric

namespace Knot

namespace Tube

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ} {L : Link (𝓡 3) M n}

/-- The point `T i (0, 1)` of the `i`-th boundary torus of a tube, as a point of the complement
of the link: the base point for the loops on that torus. -/
def basePoint (T : Tube L) (i : Fin n) : L.complement :=
  ⟨T i (0, 1), T.mem_complement i 0 one_ne_zero⟩

/-- The loop `s ↦ T i (2π q s, e^{2π i p s})`, `s ∈ [0, 1]`, on the `i`-th boundary torus of a
tube, in the complement of the link: it winds `p` times around the meridian direction and `q`
times along the component. -/
noncomputable def torusLoop (T : Tube L) (i : Fin n) (p q : ℤ) :
    Path (T.basePoint i) (T.basePoint i) where
  toFun s := ⟨T i (q * (2 * Real.pi * s), Complex.exp (p * (2 * Real.pi * s) * Complex.I)),
    T.mem_complement i _ (Complex.exp_ne_zero _)⟩
  continuous_toFun :=
    Continuous.subtype_mk ((T.contMDiff i).continuous.comp (by fun_prop)) _
  source' := by
    apply Subtype.ext
    simp [basePoint]
  target' := by
    apply Subtype.ext
    have h1 : Function.Periodic (fun t : ℝ => T i (t, 1)) (2 * Real.pi) := fun t => T.periodic i t 1
    have h2 := (h1.int_mul q) 0
    have h3 : Complex.exp ((p : ℂ) * (2 * Real.pi * (1 : ℝ)) * Complex.I) = 1 := by
      have := Complex.exp_int_mul_two_pi_mul_I p
      rw [← this]
      congr 1
      push_cast
      ring
    simp only [zero_add] at h2
    simp only [Set.Icc.coe_one, basePoint]
    rw [h3]
    simpa using h2

/-- The meridian of the `i`-th component of a link as an element of the group of the link: the
class, in the fundamental group of the complement at the base point `T i (0, 1)`, of the loop
`s ↦ T i (0, e^{2π i s})` that runs once around the disc of the tube `T` over the parameter `0`
of the component.  The class depends on the tube: it lives at the base point of the tube, and
the loop turns counterclockwise in the disc coordinate of `T`; no orientation of the ambient
manifold enters.  For a link of the 3-sphere the tube preserves orientation exactly when each
of these loops has linking number `+1` with its component, the direction of the right-hand
rule: these are the tubes that `Knot.Link.IsMeridian` uses. -/
noncomputable def meridianClass (T : Tube L) (i : Fin n) :
    FundamentalGroup L.complement (T.basePoint i) :=
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (T.torusLoop i 1 0))

/-- The parallel of the `i`-th component of a link as an element of the group of the link: the
class, in the fundamental group of the complement at the base point `T i (0, 1)`, of the loop
`s ↦ T i (2π s, 1)` that runs once along the component on the boundary torus of the tube `T`.
It is a longitude of the component; which one depends on the tube.  The class lives at the base
point of the tube, and the parallel runs in the direction of the component.  For a knot it is
null-homologous in the complement, as the preferred longitude of a knot of the 3-sphere is,
exactly when the tube is zero-framed: these are the tubes that `Knot.IsPeripheralPair` uses. -/
noncomputable def parallelClass (T : Tube L) (i : Fin n) :
    FundamentalGroup L.complement (T.basePoint i) :=
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (T.torusLoop i 0 1))

end Tube

variable {n : ℕ}

/-- An element `g` of the group of a link `L` in the 3-sphere, at a base point `x`, is a meridian
of the `i`-th component if it is obtained from the meridian class of some tube of `L` that
preserves orientation by moving the base point to `x` along a path in the complement.  The
3-sphere carries its standard orientation, as the boundary of the unit ball of `ℝ⁴`.  Every
conjugate of a meridian is again a meridian of the same component.

See more: clay-rolfsen-ordered-groups p.61
See more: purcell-hyperbolic-knot-theory p.239
Convention: the meridian is oriented by the right-hand rule with respect to the component (tubes that preserve orientation), and is taken at an arbitrary base point of the complement. -/
def Link.IsMeridian (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (i : Fin n)
    {x : L.complement} (g : FundamentalGroup L.complement x) : Prop :=
  ∃ T : Tube L, T.PreservesOrientation (Manifold.sphereOrientation 3) ∧
    ∃ γ : Path (T.basePoint i) x,
      FundamentalGroup.fundamentalGroupMulEquivOfPath γ (T.meridianClass i) = g

/-- A pair `(μ, ℓ)` of elements of the group of a knot `K` in the 3-sphere, at a base point `x`,
is a peripheral pair (a meridian together with the longitude) if there are a zero-framed tube `T`
of `K` that preserves orientation and a path in the complement from the base point of `T` to `x`
that carries the meridian class of `T` to `μ` and the parallel class of `T` to `ℓ`.  The 3-sphere
carries its standard orientation, as the boundary of the unit ball of `ℝ⁴`.  The same path is
used for both elements: they commute, and conjugating both by one element of the group gives a
peripheral pair again.

See more: clay-rolfsen-ordered-groups p.61
See more: purcell-hyperbolic-knot-theory p.239
Convention: the longitude is the preferred one (null-homologous in the complement, read through zero-framed tubes) and runs in the direction of the knot; the meridian is oriented by the right-hand rule (tubes that preserve orientation). -/
def IsPeripheralPair (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    {x : K.complement} (μ ℓ : FundamentalGroup K.complement x) : Prop :=
  ∃ T : Tube K, T.IsZeroFramed ∧ T.PreservesOrientation (Manifold.sphereOrientation 3) ∧
    ∃ γ : Path (T.basePoint 0) x,
      FundamentalGroup.fundamentalGroupMulEquivOfPath γ (T.meridianClass 0) = μ ∧
        FundamentalGroup.fundamentalGroupMulEquivOfPath γ (T.parallelClass 0) = ℓ

end Knot
