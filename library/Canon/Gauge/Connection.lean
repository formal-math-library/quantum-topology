/-
Connections on the trivial principal bundle over a manifold, for a matrix group: Lie-algebra-valued
one-forms, curvature, flatness.
-/
import Mathlib.Analysis.Normed.Algebra.Exponential
import Canon.Lemmas.Manifold.DifferentialForm.Basic

/-!
# Connections on the trivial bundle

Let `M` be a smooth manifold modelled on `I : ModelWithCorners ℝ E H`.  The structure group is a
group of matrices, or more generally a multiplicative submonoid `G` of a real normed algebra `𝔸`
(for `SU(n)` the algebra of complex `n × n` matrices).  Its Lie algebra is a set of elements of
`𝔸`, and a connection on the trivial principal `G`-bundle over `M` is a smooth one-form on `M`
with values in this Lie algebra.  Products of forms are taken with the multiplication of `𝔸`.

## Main definitions

* `Gauge.lieAlgebra G`: the elements of `𝔸` whose one-parameter group lies in `G`.
* `Gauge.Connection I M G`: smooth one-forms on `M` with values in the Lie algebra of `G`.
* `Gauge.Connection.curvature A`: the curvature `F = dA + A ∧ A`, an `𝔸`-valued two-form.
* `Gauge.Connection.IsFlat A`: the curvature of `A` vanishes.
* `Gauge.Connection.trivial I M G`: the trivial connection, whose form is zero.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Gauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- The Lie algebra of a group `G` of matrices, or of a multiplicative submonoid `G` of a real
normed algebra `𝔸`: the set of all `X` in `𝔸` such that `exp (t X)` lies in `G` for every real
number `t`.

See more: standard textbooks
Convention: `𝔸` need not be complete; `exp` is Mathlib's `NormedSpace.exp`, the sum of the exponential series, which is zero where the series does not converge; in a complete algebra, such as an algebra of matrices, the series always converges. -/
def lieAlgebra (G : Submonoid 𝔸) : Set 𝔸 :=
  {X | ∀ t : ℝ, NormedSpace.exp (t • X) ∈ G}

/-- A connection on the trivial principal `G`-bundle over the manifold `M`, where `G` is a group
of matrices (a submonoid of the normed algebra `𝔸`): a smooth differential one-form on `M` with
values in `𝔸`, all of whose values lie in the Lie algebra of `G`.

See more: freed-remarks-chern-simons p.5 ; ohtsuki-problems-invariants p.99 -/
structure Connection (G : Submonoid 𝔸) where
  /-- The connection form: an `𝔸`-valued linear form on each tangent space. -/
  toFun : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] 𝔸
  /-- The connection form is smooth. -/
  smooth' : Manifold.IsSmoothForm I toFun
  /-- The connection form takes its values in the Lie algebra of `G`. -/
  mem_lieAlgebra' : ∀ (x : M) (v : Fin 1 → TangentSpace I x), toFun x v ∈ lieAlgebra G

variable {I M}
variable {G : Submonoid 𝔸}

instance : CoeFun (Connection I M G) fun _ => (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] 𝔸 :=
  ⟨Connection.toFun⟩

/-- The curvature `F = dA + A ∧ A` of the connection `A`, a two-form with values in `𝔸`; the wedge
product is taken with the multiplication of `𝔸`, so that on tangent vectors `u`, `v` it is
`dA (u, v) + A u * A v - A v * A u`. -/
def Connection.curvature (A : Connection I M G) :
    (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] 𝔸 :=
  Manifold.extDeriv I A.toFun + Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ 𝔸) A.toFun A.toFun

/-- The connection `A` is flat: its curvature vanishes at every point.

See more: freed-remarks-chern-simons p.6 ; ohtsuki-problems-invariants p.103 -/
def Connection.IsFlat (A : Connection I M G) : Prop :=
  ∀ x : M, A.curvature x = 0

variable (I M G) in
/-- The trivial connection on the trivial principal `G`-bundle over `M`: the connection whose
form is zero. -/
def Connection.trivial : Connection I M G where
  toFun := 0
  smooth' := Manifold.isSmoothForm_zero
  mem_lieAlgebra' := fun _ _ => by
    simp [lieAlgebra, NormedSpace.exp_zero]

end Gauge
