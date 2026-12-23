/-
Odd symplectic graded vector spaces, their Laplacian, and their half-densities.
-/
import Canon.FieldTheory.BVBFV.FormalFunctional
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Odd symplectic graded vector spaces

A finite-dimensional graded vector space `V`, given by the parts `V g` on which the coordinate
has degree `g`, is odd symplectic for a graded symmetric bilinear form `b` which pairs `V g`
perfectly with `V (-1 - g)` and is zero otherwise.  It is the linear case of an odd symplectic
manifold of degree `-1`, and the residual fields of a field theory in the BV formalism form one.

On half-densities of constant coefficients times formal functions the canonical BV Laplacian is
`½ ∑ ∂_w ∂_v` over a basis `v` with its dual basis `w`; the other factor `B`, the space of
boundary fields, is a parameter space.

## Main definitions

* `BVBFV.GradedSpace.ofDegrees V`, `BVBFV.GradedSpace.prod W W'`: a graded space with one part in
  each degree, and the product of two graded spaces.
* `BVBFV.IsOddSymplectic b`: the form `b` makes `V` odd symplectic.
* `BVBFV.laplacian b f`: the BV Laplacian of a formal function.
* `BVBFV.berezinian e e'`: the Berezinian of a change of graded basis.
* `BVBFV.IsHalfDensity Ψ`: a function of graded bases that transforms as a half-density.
-/

open Module

universe u w

noncomputable section

namespace BVBFV

/-- The graded space with the part `V g` in degree `g`.

See more: cmr-perturbative-quantum-gauge p.15
See more: standard textbooks
Convention: `g` is the degree of the coordinate. -/
def GradedSpace.ofDegrees (V : ℤ → Type u) [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)] :
    GradedSpace.{u} where
  Index := ULift.{u} ℤ
  space g := V g.down
  degree g := g.down

/-- The product of two graded spaces: its homogeneous parts are those of the factors.

See more: cmr-perturbative-quantum-gauge p.18
See more: standard textbooks
Convention: a homogeneous vector of the product lies in one of the factors. -/
def GradedSpace.prod (W W' : GradedSpace.{u}) : GradedSpace.{u} where
  Index := W.Index ⊕ W'.Index
  space
    | Sum.inl i => W.space i
    | Sum.inr i => W'.space i
  addCommGroup
    | Sum.inl i => W.addCommGroup i
    | Sum.inr i => W'.addCommGroup i
  module
    | Sum.inl i => W.module i
    | Sum.inr i => W'.module i
  degree := Sum.elim W.degree W'.degree

variable {V : ℤ → Type u} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]

/-- The homogeneous vector `v` of `V g` as a vector of the product of `V` with another graded
space. -/
def leftPoint (B : GradedSpace.{u}) {g : ℤ} (v : V g) :
    ((GradedSpace.ofDegrees V).prod B).Point :=
  ⟨Sum.inl ⟨g⟩, v⟩

/-- The bilinear form `b` makes the graded space `V` **odd symplectic** of degree `-1`:

* every `V g` is finite dimensional and only finitely many are non-zero;
* `b` is zero on `V g × V h` unless `g + h = -1`, and is symmetric;
* it is nondegenerate.

See more: cmr-perturbative-quantum-gauge p.15
See more: standard textbooks
Convention: the linear case with constant coefficients; `g` is the degree of the coordinate; graded symmetric means symmetric, as two degrees with sum `-1` have even product. -/
def IsOddSymplectic (b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ) : Prop :=
  (∀ g, FiniteDimensional ℝ (V g)) ∧ {g | Nontrivial (V g)}.Finite ∧
    (∀ g h, g + h ≠ -1 → b g h = 0) ∧ (∀ g h v w, b g h v w = b h g w v) ∧
    ∀ g v, (∀ h w, b g h v w = 0) → v = 0

/-- The vector of `V (-1 - g)` that represents a linear form `φ` on `V g` by the form `b`; it
exists and is unique when `b` is odd symplectic. -/
def dualVector (b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ) (g : ℤ) (φ : V g →ₗ[ℝ] ℝ) : V (-1 - g) :=
  Classical.epsilon fun w => ∀ v, b g (-1 - g) v w = φ v

/-- The canonical BV Laplacian `Δ` of the odd symplectic space `(V, b)` on formal functions on the
product of `V` with a parameter space `B`: on a list `l`, half the sum, over the degrees `g` and
over a basis `vᵢ` of `V g` with dual vectors `wᵢ` in `V (-1 - g)`, `b (vᵢ, wⱼ) = δᵢⱼ`, of the
value of the function on `wᵢ :: vᵢ :: l`, that is, of its derivatives along `wᵢ` and `vᵢ`.

See more: cmr-perturbative-quantum-gauge p.35
See more: cmr-perturbative-quantum-gauge p.15
Convention: meant for a formal function `f`, as its Taylor coefficients on lists, and a symmetric odd symplectic form `b` with the source's signs, where the value is basis independent, elsewhere a default; derivatives act from the left; each pair of conjugate coordinates appears twice, hence the half; `b` is the pairing with which the coordinates are dual; on half-densities it acts on the coefficient in linear coordinates. -/
def laplacian {B : GradedSpace.{u}} {R : Type w} [CommRing R] [Algebra ℝ R]
    (b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ)
    (f : List ((GradedSpace.ofDegrees V).prod B).Point → R) :
    List ((GradedSpace.ofDegrees V).prod B).Point → R := fun l =>
  (2⁻¹ : ℝ) • ∑ᶠ g : ℤ, ∑ᶠ i : Basis.ofVectorSpaceIndex ℝ (V g),
    f (leftPoint B (dualVector b g ((Basis.ofVectorSpace ℝ (V g)).coord i)) ::
      leftPoint B (Basis.ofVectorSpace ℝ (V g) i) :: l)

/-- A graded basis of `V`: a basis of every part.

See more: cmr-perturbative-quantum-gauge p.38
See more: standard textbooks
Convention: indexed by an initial segment of the natural numbers in each degree, so meant for finite-dimensional parts. -/
abbrev GradedBasis (V : ℤ → Type u) [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)] : Type u :=
  ∀ g, Basis (Fin (finrank ℝ (V g))) ℝ (V g)

/-- The Berezinian of the change from the graded basis `e` to the graded basis `e'`: the product
over the degrees `g` of the determinant of `e'` in the basis `e`, raised to the power
`(-1) ^ g`.

See more: cmr-perturbative-quantum-gauge p.38
See more: standard textbooks
Convention: the parity is that of the coordinate, so coordinates of even degree count with exponent one; the source's spaces are finite dimensional, and where infinitely many of the determinants differ from one the value is one by default. -/
def berezinian (e e' : GradedBasis V) : ℝ :=
  ∏ᶠ g : ℤ, (e g).det (e' g) ^ ((g.negOnePow : ℤˣ) : ℤ)

/-- A function `Ψ` of graded bases with values in a real vector space is a **half-density** on
`V` when it is multiplied by `|Ber θ| ^ (1/2)` under a change `θ` of basis.

See more: cmr-perturbative-quantum-gauge p.15
See more: standard textbooks
Convention: constant in the point, the dependence on the point lying in the values, and taken without sign, as the source's are up to sign; the source's spaces are finite dimensional, and on a space with infinitely many non-zero parts only zero is a half-density. -/
def IsHalfDensity {X : Type w} [AddCommGroup X] [Module ℝ X] (Ψ : GradedBasis V → X) : Prop :=
  ∀ e e' : GradedBasis V, Ψ e' = |berezinian e e'| ^ (1 / 2 : ℝ) • Ψ e

end BVBFV
