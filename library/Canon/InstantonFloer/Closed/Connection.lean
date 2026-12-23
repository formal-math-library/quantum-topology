/-
Connections on the trivial SU(2) bundle over an oriented 3-manifold, written in an oriented
orthonormal frame: curvature, gauge transformations, holonomy and the extended Hessian.
-/
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.Quaternion
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Instances.Real
import Canon.Manifold.FrameCalculus
import Canon.Manifold.Orientation

/-!
# Connections on the trivial `SU(2)` bundle over a closed 3-manifold, in a frame

A Riemannian metric on an oriented 3-manifold `M` is given by a positively oriented orthonormal
frame `e`.  The group `SU(2)` is the group of unit quaternions and its Lie algebra the imaginary
quaternions, so a connection on the trivial bundle is a triple of functions `A a = A (e a)` with
imaginary quaternion values, and a two-form is given by its values on `(e (a+1), e (a+2))`, which
are also the components of its Hodge star.

## Main definitions

* `InstantonFloer.Closed.OrientedFrame o`: a positively oriented smooth global frame.
* `InstantonFloer.Closed.IsConnection A`, `InstantonFloer.Closed.gaugeGroup M`: connections and
  gauge transformations.
* `InstantonFloer.Closed.starCurvature e A`: the Hodge dual `*F_A` of the curvature.
* `InstantonFloer.Closed.gaugeTransform e g A`: the connection `g · A`.
* `InstantonFloer.Closed.IsIrreducible e A`: the stabiliser of `A` is `{1, -1}`.
* `InstantonFloer.Closed.extendedHessian e A`: the operator
  `(γ, b) ↦ (d_A^* b, d_A γ + * d_A b)`.
* `InstantonFloer.Closed.holonomy e A c`: the holonomy around a closed curve.
-/

open scoped Manifold ContDiff Quaternion
open Set

noncomputable section

namespace InstantonFloer.Closed

/-- A 1-form with values in the quaternions, given by its components in a frame.

See more: standard textbooks
Convention: the values are all quaternions and no smoothness is asked; the connections are those that satisfy `InstantonFloer.Closed.IsConnection`. -/
abbrev Form (M : Type*) : Type _ := Fin 3 → M → ℍ[ℝ]

/-- A pair of a function and a 1-form with values in the quaternions: the space on which the
extended Hessian acts.

See more: standard textbooks
Convention: the values are all quaternions and no smoothness is asked; smoothness and imaginary values are asked where a pair is used. -/
abbrev Pair (M : Type*) : Type _ := (M → ℍ[ℝ]) × Form M

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- A positively oriented parallelisation of the oriented 3-manifold `M`: three smooth vector
fields whose values at every point form a basis of the orientation `o`.  It stands for the
Riemannian metric in which it is orthonormal.  That every metric on a closed oriented 3-manifold
has such a frame is Stiefel's theorem that the tangent bundle is trivial; it is not proved here.

See more: standard ; kuperberg-noninvolutory-hopf p.4
Convention: a framing by smooth vector fields, no chain or homotopy class; a Riemannian metric enters through one positively oriented orthonormal frame; manifolds without boundary only, as the theory is that of closed 3-manifolds. -/
structure OrientedFrame (o : Manifold.Orientation (𝓡 3) M) where
  /-- The fields of the frame. -/
  toFun : Fin 3 → (x : M) → TangentSpace (𝓡 3) x
  /-- The fields are smooth and form a basis at every point. -/
  isFrame : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ toFun univ
  /-- The basis is positive. -/
  positive : ∀ x, ((isFrame.toBasisAt (mem_univ x)).reindex
    (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x

variable {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)

/-- The derivative of a quaternion valued function along the `a`-th field of the frame. -/
def OrientedFrame.deriv (a : Fin 3) (f : M → ℍ[ℝ]) (x : M) : ℍ[ℝ] :=
  Manifold.frameDeriv e.toFun a f x

/-- A connection on the trivial `SU(2)` bundle over `M`: a smooth 1-form with values in the
imaginary quaternions, given by its components in a frame.

See more: poudel-lescop-s-invariant p.3 ; standard
Convention: `SU(2)` is the unit quaternions and `su(2)` the imaginary quaternions. -/
def IsConnection (A : Form M) : Prop :=
  ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (A a) ∧ ∀ x, (A a x).re = 0

variable (M) in
/-- The gauge group of the trivial `SU(2)` bundle `M × SU(2)` over a 3-manifold `M`: the smooth
maps from `M` to the unit quaternions, a group under pointwise multiplication, the inverse of `g`
being `x ↦ (g x)⁻¹`.

See more: standard textbooks
Convention: `SU(2)` is the group of unit quaternions; only the trivial bundle, as in the theory of integral homology spheres, no other `SU(2)`, `SO(3)` or `U(2)` bundle; gauge transformations are smooth, given as a submonoid of the maps to the quaternions, which is closed under inverses. -/
def gaugeGroup : Submonoid (M → ℍ[ℝ]) where
  carrier := {g | ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g ∧ ∀ x, ‖g x‖ = 1}
  one_mem' := ⟨contMDiff_const, fun _ => norm_one⟩
  mul_mem' {g h} hg hh :=
    ⟨contDiff_mul.comp_contMDiff (hg.1.prodMk_space hh.1), fun x => by simp [hg.2 x, hh.2 x]⟩

/-- The Hodge dual `*F_A` of the curvature `F_A = dA + A ∧ A` for the metric of the frame: its
`a`-th component is `F_A (e (a+1), e (a+2))`.

See more: kronheimer-mrowka-dehn-surgery-fundamental p.3 ; standard
Convention: `SU(2)` connections on the trivial bundle; the metric is, by definition, the one in which the positively oriented frame `e` is orthonormal, so the star sends `e (a+1) ∧ e (a+2)` to `e a`. -/
def starCurvature (A : Form M) (a : Fin 3) (x : M) : ℍ[ℝ] :=
  e.deriv (a + 1) (A (a + 2)) x - e.deriv (a + 2) (A (a + 1)) x -
    ∑ k, Manifold.structureFunction e.isFrame (a + 1) (a + 2) k x • A k x +
    ⁅A (a + 1) x, A (a + 2) x⁆

/-- The transform `g · A` with components `g⁻¹ A_a g + g⁻¹ e_a g` of the connection form `A` by a
gauge transformation `g`.

See more: standard textbooks
Convention: `g · A = g⁻¹ A g + g⁻¹ dg`, as in `Gauge.GaugeTransformation.Carries`; the formula is taken for every function. -/
def gaugeTransform (g : M → ℍ[ℝ]) (A : Form M) (a : Fin 3) (x : M) : ℍ[ℝ] :=
  (g x)⁻¹ * A a x * g x + (g x)⁻¹ * e.deriv a g x

/-- The connection `A` is irreducible: the only gauge transformations that fix it are the
constants `1` and `-1`, the centre of `SU(2)`.

See more: standard textbooks
Convention: meant for connected `M`, where `H⁰` of `d_A` vanishes exactly for these connections; connectedness is not part of the definition, and on a manifold that is not connected the default is that no connection is irreducible, the locally constant signs fixing every one. -/
def IsIrreducible (A : Form M) : Prop :=
  ∀ g ∈ gaugeGroup M, gaugeTransform e g A = A → g = 1 ∨ g = -1

/-- The covariant derivative `d_A γ` of a function with values in the Lie algebra. -/
def covDeriv (A : Form M) (γ : M → ℍ[ℝ]) (a : Fin 3) (x : M) : ℍ[ℝ] :=
  e.deriv a γ x + ⁅A a x, γ x⁆

/-- The Hodge dual `* d_A b` of the covariant exterior derivative of a 1-form `b` with values in
the Lie algebra. -/
def starCovCurl (A b : Form M) (a : Fin 3) (x : M) : ℍ[ℝ] :=
  e.deriv (a + 1) (b (a + 2)) x - e.deriv (a + 2) (b (a + 1)) x -
    ∑ k, Manifold.structureFunction e.isFrame (a + 1) (a + 2) k x • b k x +
    ⁅A (a + 1) x, b (a + 2) x⁆ - ⁅A (a + 2) x, b (a + 1) x⁆

/-- The formal adjoint `d_A^* b` of the covariant derivative, on 1-forms with values in the Lie
algebra, for the volume of the frame. -/
def covAdjoint (A b : Form M) (x : M) : ℍ[ℝ] :=
  -∑ a, (e.deriv a (b a) x + Manifold.frameDivergence e.isFrame a x • b a x + ⁅A a x, b a x⁆)

/-- The extended Hessian of the Chern-Simons functional at the connection `A`: the operator
`(γ, b) ↦ (d_A^* b, d_A γ + * d_A b)` on pairs of a 0-form and a 1-form with values in the Lie
algebra, for the metric of the frame.  A perturbation adds the derivative of its gradient to the
second component.

See more: poudel-lescop-s-invariant p.3 ; standard
Convention: signs `(γ, b) ↦ (d_A^* b, d_A γ + * d_A b)`, `d_A^*` the formal adjoint for the volume of the frame; meant for smooth imaginary pairs, where it is formally self-adjoint; on other pairs a derivative that does not exist counts as zero. -/
def extendedHessian (A : Form M) (u : Pair M) : Pair M :=
  (covAdjoint e A u.2, fun a x => covDeriv e A u.1 a x + starCovCurl e A u.2 a x)

/-- The value of the connection form `A` on the velocity of the curve `c` at the time `τ`. -/
def alongCurve (A : Form M) (c : ℝ → M) (τ : ℝ) : ℍ[ℝ] :=
  ∑ a, e.isFrame.coeff a (c τ) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c τ (1 : ℝ)) • A a (c τ)

/-- The function `u` is the parallel transport of `A` along the curve `c` over `[0, 2π]`. -/
def IsTransport (A : Form M) (c : ℝ → M) (u : ℝ → ℍ[ℝ]) : Prop :=
  u 0 = 1 ∧ ∀ τ ∈ Icc 0 (2 * Real.pi),
    HasDerivWithinAt u (-(alongCurve e A c τ) * u τ) (Icc 0 (2 * Real.pi)) τ

open Classical in
/-- The holonomy of the connection `A` around the closed curve `c : [0, 2π] → M` from the point
`c 0`: the value at `2π` of the solution of `u' = -A (c') u` with `u 0 = 1`.  It is `1` unless all
solutions exist with one value at `2π`, which can fail only where `A (c')` is discontinuous.

See more: standard textbooks
Convention: curves are `2π`-periodic; the default `1` is never met by smooth connections and continuously differentiable curves; under `g · A = g⁻¹ A g + g⁻¹ dg` the holonomy becomes `g (c 0)⁻¹ hol g (c 0)`. -/
def holonomy (A : Form M) (c : ℝ → M) : ℍ[ℝ] :=
  if h : ∃! w, ∃ u, IsTransport e A c u ∧ u (2 * Real.pi) = w then h.choose else 1

end InstantonFloer.Closed
