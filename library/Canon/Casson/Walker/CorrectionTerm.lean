/-
Walker's correction term at an abelian representation of a Heegaard splitting.
-/
import Canon.Casson.Heegaard
import Canon.Lemmas.Gauge.TorusSU2
import Canon.SU2Rep.SymplecticVolume
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.UnitInterval

/-!
# Walker's correction term

Let `F` be the fundamental group of a surface of genus `g` with one boundary circle, a free group
with a basis `a 0, b 0, …, a (g - 1), b (g - 1)` in which the boundary is the product of the
commutators `⁅a i, b i⁆`.  The two handlebodies of a Heegaard splitting along the closed surface
give two subsets `Q₁`, `Q₂` of the space of representations of `F` in `SU(2)`: those that extend to
the first and to the second handlebody.  Walker counts the irreducible classes that the two have in
common, after a perturbation of `Q₁`, and adds a correction term for each abelian one.

## The correction term

An abelian representation is conjugate to `diag (χ, χ⁻¹)` for a character `χ` of `F`.  The space
of representations is a manifold there, and its tangent vectors normal to the abelian
representations are the crossed homomorphisms of `F` into `ℂ`, on which `F` acts through `χ²`.  The
cup product makes them a hermitian space with `g` positive and `g` negative directions, for every
`χ`.  The vectors tangent to `Q₁` and those tangent to `Q₂` are Lagrangian subspaces of it.  Let `P`
be a maximal positive subspace and `P'` its orthogonal complement.  A Lagrangian subspace is the
graph of an isometry of `P` with `P'`, up to sign, and its determinant is a vector of length one in
the determinant line `Hom (Λᵍ P, Λᵍ P')`.

Let `χ` lie in `Q₁` and in `Q₂`.  There are an arc of characters in `Q₁` from the trivial one to
`χ`, with logarithm `v₁`, and one in `Q₂`, with logarithm `v₂`.  The characters
`exp (2πi (s v₁ - t v₂))`, `0 ≤ s, t ≤ 1`, form a square whose boundary consists of the two arcs and
their inverses; in the space of classes, in which `χ` and `χ⁻¹` are one point, half of the square is
a 2-chain bounded by the two arcs.  The Lagrangian subspaces along the boundary give a section of
the line bundle of the determinant lines.  The correction term is half of the difference between the
relative first Chern number of this bundle on the square and the integral over the square of the
invariant 2-form that represents its first Chern class.  The relative Chern number is the Maslov
index of the Lagrangian subspaces round the boundary.  The 2-form is eight times the intersection
form, so the integral is `-8 v₁ · v₂`.

## Main definitions

* `ComparisonTheorems.Walker.normalVectors Q χ`: the normal parts of the tangent vectors of `Q` at `χ`.
* `ComparisonTheorems.Walker.MeetCleanly Q Q' χ`: at `χ` these sets have only the direction of
  conjugation in common.
* `ComparisonTheorems.Walker.hermitianForm a b χ`: the hermitian form of the cup product.
* `ComparisonTheorems.Walker.IsChernNumber a b Q₁ Q₂ v₁ v₂ N`: the relative first Chern number is `N`.
* `ComparisonTheorems.Walker.IsCorrectionTerm c Q₁ Q₂ χ r`: the correction term of `χ` is `r`.
-/

open Matrix Set unitInterval
open scoped ComplexConjugate Real

noncomputable section

namespace ComparisonTheorems.Walker

variable {g : ℕ} {F : Type*} [Group F]

/-- The character `γ ↦ exp (2πi v(γ))` of `F` with logarithm `v`, a homomorphism from `F` to the
real numbers. -/
def character (v : Additive F →+ ℝ) : F →* Circle where
  toFun γ := Circle.exp (2 * π * v (Additive.ofMul γ))
  map_one' := by simp
  map_mul' γ δ := by simp [mul_add, Circle.exp_add]

/-- The abelian representation `γ ↦ diag (χ γ, (χ γ)⁻¹)` of `F` in `SU(2)`. -/
def abelianRep (χ : F →* Circle) : F →* specialUnitaryGroup (Fin 2) ℂ :=
  Gauge.torusSU2.comp χ

/-- The intersection form `∑ᵢ v(aᵢ) w(bᵢ) - v(bᵢ) w(aᵢ)` of two homomorphisms `v`, `w` from `F` to
the real numbers, which are classes in the first cohomology of the surface. -/
def intersectionForm (a b : Fin g → F) (v w : Additive F →+ ℝ) : ℝ :=
  ∑ i, (v (Additive.ofMul (a i)) * w (Additive.ofMul (b i)) -
    v (Additive.ofMul (b i)) * w (Additive.ofMul (a i)))

/-- The normal parts of the tangent vectors to a set `Q` of representations of `F` in `SU(2)` at the
abelian representation of `χ`.  A curve `ρ` in `Q` through this representation has the velocity
`X γ`, the derivative of `ρ t γ * (ρ 0 γ)⁻¹` at `t = 0`; its normal part is the function that gives
the upper right entry of `X γ` at `γ`.  The diagonal entries are the velocity of the character. -/
def normalVectors (Q : Set (F →* specialUnitaryGroup (Fin 2) ℂ)) (χ : F →* Circle) :
    Set (F → ℂ) :=
  {z | ∃ (ρ : ℝ → F →* specialUnitaryGroup (Fin 2) ℂ) (X : F → Matrix (Fin 2) (Fin 2) ℂ),
    (∀ t, ρ t ∈ Q) ∧ ρ 0 = abelianRep χ ∧
    (∀ γ i j, HasDerivAt (fun t => ((ρ t γ).1 * (ρ 0 γ)⁻¹.1) i j) (X γ i j) 0) ∧
    ∀ γ, z γ = X γ 0 1}

/-- Two sets of representations meet cleanly at the abelian representation of `χ`, in the normal
directions: the only common normal tangent vectors are the multiples of `γ ↦ χ(γ)² - 1`, the
velocities of the conjugates of this representation. -/
def MeetCleanly (Q Q' : Set (F →* specialUnitaryGroup (Fin 2) ℂ)) (χ : F →* Circle) : Prop :=
  normalVectors Q χ ∩ normalVectors Q' χ = range fun (c : ℂ) γ => c * ((χ γ : ℂ) ^ 2 - 1)

/-- The crossed homomorphisms of `F` into `ℂ`, on which `F` acts through `χ²`. -/
def IsCrossed (χ : F →* Circle) (z : F → ℂ) : Prop :=
  ∀ γ δ, z (γ * δ) = z γ + (χ γ : ℂ) ^ 2 * z δ

/-- The cup product `(γ, δ) ↦ z(γ) conj (χ(γ)² w(δ))` of `z` and the complex conjugate of `w`. -/
def cup (χ : F →* Circle) (z w : F → ℂ) (γ δ : F) : ℂ :=
  z γ * conj ((χ γ : ℂ) ^ 2 * w δ)

/-- The cup product of `z` and the complex conjugate of `w` on the surface: its value on the chain
`∑ᵢ (∂R/∂aᵢ, aᵢ) + (∂R/∂bᵢ, bᵢ)` of the Fox derivatives of the product `R` of the commutators
`⁅a i, b i⁆`, as in `SU2Rep.goldmanForm`. -/
def cupForm (a b : Fin g → F) (χ : F →* Circle) (z w : F → ℂ) : ℂ :=
  ∑ i : Fin g,
    (cup χ z w (SU2Rep.commutatorProd a b i) (a i)
      - cup χ z w (SU2Rep.commutatorProd a b i * a i * b i * (a i)⁻¹) (a i)
      + cup χ z w (SU2Rep.commutatorProd a b i * a i) (b i)
      - cup χ z w (SU2Rep.commutatorProd a b i * (a i * b i * (a i)⁻¹ * (b i)⁻¹)) (b i))

/-- The hermitian form `(i / 2) (B(z, w) - conj B(w, z))` of the cup product `B`. -/
def hermitianForm (a b : Fin g → F) (χ : F →* Circle) (z w : F → ℂ) : ℂ :=
  Complex.I / 2 * (cupForm a b χ z w - conj (cupForm a b χ w z))

/-- A unitary frame of the normal space at the character `χ`: crossed homomorphisms `e k` that are
orthogonal for the hermitian form, which is `1` on the first `g` and `-1` on the last `g`. -/
def IsUnitaryFrame (a b : Fin g → F) (χ : F →* Circle) (e : Fin g ⊕ Fin g → F → ℂ) : Prop :=
  (∀ k, IsCrossed χ (e k)) ∧
    Matrix.of (fun k l => hermitianForm a b χ (e k) (e l)) = fromBlocks 1 0 0 (-1)

/-- The set `L` is the graph of the unitary matrix `U` in the frame `e`: it consists of the
combinations of the `e k` with coefficients `y` on the first `g` and `U y` on the last `g`.  In a
unitary frame these graphs are the Lagrangian subspaces. -/
def IsGraph (e : Fin g ⊕ Fin g → F → ℂ) (U : unitaryGroup (Fin g) ℂ) (L : Set (F → ℂ)) : Prop :=
  L = range fun y : Fin g → ℂ => ∑ k, (y k • e (Sum.inl k) + (U.1 *ᵥ y) k • e (Sum.inr k))

/-- The relative first Chern number of the bundle of the determinant lines of the normal spaces is
`N`, on the square of the characters `exp (2πi (s v₁ - t v₂))`, `0 ≤ s, t ≤ 1`, for the section that
the Lagrangian subspaces give on the boundary: for `t = 0` and `t = 1` those of `Q₁`, which moves
from time `0` at the trivial character to time `1` at the other two corners, and for `s = 0` and
`s = 1` those of `Q₂`.

The normal spaces have a unitary frame `e` over the square in which the Lagrangian subspaces of `Q₂`
are constant, the graph of `1`.  Those of `Q₁` are then the graphs of unitary matrices, `U₀ s` for
`t = 0` and `U₁ s` for `t = 1`.  At the corners the subspaces of `Q₁` and `Q₂` are orthogonal up to
their intersection, so these matrices are involutions.  The Chern number is the number of turns that
`det (U₀ s) / det (U₁ s)` makes for `0 ≤ s ≤ 1`. -/
def IsChernNumber (a b : Fin g → F) (Q₁ : ℝ → Set (F →* specialUnitaryGroup (Fin 2) ℂ))
    (Q₂ : Set (F →* specialUnitaryGroup (Fin 2) ℂ)) (v₁ v₂ : Additive F →+ ℝ) (N : ℤ) : Prop :=
  let χ : I → I → F →* Circle := fun s t => character ((s : ℝ) • v₁ - (t : ℝ) • v₂)
  ∃ (e : C(I × I, Fin g ⊕ Fin g → F → ℂ)) (U₀ U₁ : C(I, unitaryGroup (Fin g) ℂ)) (θ : C(I, ℝ)),
    (∀ s t, IsUnitaryFrame a b (χ s t) (e (s, t))) ∧
    (∀ t, IsGraph (e (0, t)) 1 (normalVectors Q₂ (χ 0 t)) ∧
      IsGraph (e (1, t)) 1 (normalVectors Q₂ (χ 1 t))) ∧
    (∀ s, IsGraph (e (s, 0)) (U₀ s) (normalVectors (Q₁ s) (χ s 0)) ∧
      IsGraph (e (s, 1)) (U₁ s) (normalVectors (Q₁ (1 - s)) (χ s 1))) ∧
    (U₀ 0 ^ 2 = 1 ∧ U₀ 1 ^ 2 = 1 ∧ U₁ 0 ^ 2 = 1 ∧ U₁ 1 ^ 2 = 1) ∧
    (∀ s, (U₀ s).1.det = Circle.exp (2 * π * θ s) * (U₁ s).1.det) ∧
    N = θ 1 - θ 0

/-- **Walker's correction term** at the abelian representation of `χ` is `r`.  Here `Q₁` and `Q₂`
are the sets of the representations of the free group `F` that extend to the two handlebodies of a
Heegaard splitting, `Q₁ 0` the first of them and `Q₁ s` the same set moved, up to time `1`, by a
perturbation that keeps the abelian representations fixed.

The character `χ` has a logarithm `v₁` all of whose multiples are logarithms of characters in `Q₁`,
and a logarithm `v₂` of the same kind for `Q₂`.  With the relative first Chern number `N` of the
square that they span and their intersection number `v₁ · v₂`, the correction term is
`r = (N + 8 v₁ · v₂) / 2`.

See more: Walker, An extension of Casson's invariant to rational homology spheres (Bull. AMS 22, 1990),
definition of λ
Convention: the surface is oriented as the boundary of the first handlebody, with `aᵢ · bᵢ = 1`; the arcs are one-parameter groups; the 2-chain between them is half of the square, and `Q₁` is the set that moves; `N` is the Chern number of the determinant lines, `-8 v₁ · v₂` the integral of the Chern form. -/
def IsCorrectionTerm (c : FreeGroupBasis (Fin (2 * g)) F)
    (Q₁ : ℝ → Set (F →* specialUnitaryGroup (Fin 2) ℂ))
    (Q₂ : Set (F →* specialUnitaryGroup (Fin 2) ℂ)) (χ : F →* Circle) (r : ℝ) : Prop :=
  let a := Casson.IsCassonOrientation.evenTerms c
  let b := Casson.IsCassonOrientation.oddTerms c
  ∃ (v₁ v₂ : Additive F →+ ℝ) (N : ℤ),
    (∀ s : ℝ, abelianRep (character (s • v₁)) ∈ Q₁ 0) ∧ character v₁ = χ ∧
    (∀ t : ℝ, abelianRep (character (t • v₂)) ∈ Q₂) ∧ character v₂ = χ ∧
    IsChernNumber a b Q₁ Q₂ v₁ v₂ N ∧
    r = (N + 8 * intersectionForm a b v₁ v₂) / 2

end ComparisonTheorems.Walker
