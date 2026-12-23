import Canon.Geometry.Manifold.FlatConnection.SUTwo
import Canon.Geometry.Manifold.ChernSimons.Functional
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.RingTheory.MvPolynomial.Homogeneous

open Set
open scoped Manifold ContDiff Real

noncomputable section

namespace LieGroup

section Loops

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (G : Type*) [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]

/-- The free loop group `LG` of a Lie group `G`: the smooth loops `S¹ → G` with the pointwise
product. A loop is given as a smooth function on `ℝ` of period `1`.

See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §4.2 (p. 45).
Catalogue: qt-con-free-loop-group. -/
def loopGroup : Subgroup (ℝ → G) where
  carrier := {γ | ContMDiff 𝓘(ℝ, ℝ) I ∞ γ ∧ Function.Periodic γ 1}
  one_mem' := ⟨contMDiff_const, fun _ ↦ rfl⟩
  mul_mem' ha hb := ⟨ha.1.mul hb.1, fun x ↦ by simp only [Pi.mul_apply, ha.2 x, hb.2 x]⟩
  inv_mem' ha := ⟨ha.1.inv, fun x ↦ by simp only [Pi.inv_apply, ha.2 x]⟩

/-- The based loops: the loops `γ` in `LG` with `γ 0 = 1`. The source writes `LG/G` for them, since
they correspond to the classes of loops modulo the constant ones
(`LieGroup.loopQuotientEquivBased`): every loop is in exactly one way a based loop times a constant
loop (`LieGroup.existsUnique_based_mul_const`). The line bundle on this space, which the source
describes too, is not defined here.

See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §4.2 (p. 45).
Catalogue: qt-con-free-loop-group. -/
def basedLoopGroup : Subgroup (ℝ → G) where
  carrier := {γ | γ ∈ loopGroup I G ∧ γ 0 = 1}
  one_mem' := ⟨(loopGroup I G).one_mem, rfl⟩
  mul_mem' ha hb := ⟨(loopGroup I G).mul_mem ha.1 hb.1, by rw [Pi.mul_apply, ha.2, hb.2, mul_one]⟩
  inv_mem' ha := ⟨(loopGroup I G).inv_mem ha.1, by rw [Pi.inv_apply, ha.2, inv_one]⟩

end Loops
end LieGroup

namespace LieAlgebra

variable {K L ι : Type*} [Field K] [LieRing L] [LieAlgebra K L] [Fintype ι]

/-- The multiplicity of `m` among the exponents of the Lie algebra `L` (and of a Lie group with this
Lie algebra): the number of basic invariant polynomials of degree `m + 1`. This is the dimension of
the part of degree `m + 1` of `R₊/R₊²`, where `R₊` are the invariant polynomials on `L` without
constant term, in the coordinates of the basis `b`. The rotation algebra `so(3)` has the one
exponent `1`, since its basic invariant `x² + y² + z²` has degree `2`.

The source uses the word in (1.19), where the Hitchin component is a sum of spaces of holomorphic
`dᵢ`-differentials. The `dᵢ` in that formula are the degrees of the basic invariants, so each of
them is an exponent plus one: for `PGL_n` the formula needs `2, …, n`, while the page prints
`2, …, n - 1`, and the exponents are `1, …, n - 1`.

The source has a split real semisimple group. Here `L` is any finite-dimensional Lie algebra over a
field of characteristic `0`; if it is not reductive, the value is still the dimension of that part
of `R₊/R₊²`, but it counts no exponents.

See more: fock-goncharov-moduli-local-systems, §1, eq. (1.19).
Catalogue: qt-def-exponents-of-a-lie-group. -/
def exponentMultiplicity [CharZero K] (b : Module.Basis ι K L) (m : ℕ) : ℕ :=
  let Rp : Submodule K (MvPolynomial ι K) := (⨅ x : L, LinearMap.ker
      (MvPolynomial.mkDerivation K fun i ↦ ∑ j, MvPolynomial.C (-b.coord i ⁅x, b j⁆) *
        MvPolynomial.X j : Derivation K (MvPolynomial ι K) (MvPolynomial ι K)).toLinearMap) ⊓
    LinearMap.ker (MvPolynomial.lcoeff K (0 : ι →₀ ℕ))
  let V := MvPolynomial.homogeneousSubmodule ι K (m + 1) ⊓ Rp
  Module.finrank K V - Module.finrank K ↥(V ⊓ Rp * Rp)

end LieAlgebra
