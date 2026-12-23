import Canon.Algebra.Vertex.Conformal.Basic
import Canon.AlgebraicTopology.TQFT.SymmetryType.Minkowski
import Canon.LinearAlgebra.CliffordAlgebra.Lorentz
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

open Complex
open scoped Matrix SchwartzMap InnerProductSpace

namespace Minkowski

/-- The complex Lorentz group `SO_n(ℂ)` as a group of matrices: the unimodular complex matrices
whose linear map lies in the library's `SO_n(ℂ)`, `Lorentz.complexSpecialOrthogonalGroup n`, i.e.
preserves the complex-bilinear Minkowski form `Lorentz.complexMinkowskiForm n` on `V_ℂ`.
See more: freed-hopkins-reflection-positivity-invertible-phases, §A.3, equations (A.28)–(A.29).
Catalogue: qt-def-backward-tube. -/
noncomputable def complexLorentzGroup (n : ℕ) : Subgroup (Matrix.SpecialLinearGroup (Fin n) ℂ) :=
  (Lorentz.complexSpecialOrthogonalGroup n).comap Matrix.SpecialLinearGroup.toLin'

/-- The backward tube `T = V - iV₊ ⊂ V_ℂ`: the points `ξ - iη` with `ξ ∈ V` and `η` in the forward
cone `V₊ = Lorentz.futureCone n`, i.e. whose imaginary part lies in the backward cone `-V₊`.
See more: freed-hopkins-reflection-positivity-invertible-phases, §A.3, equations (A.28)–(A.29).
Catalogue: qt-def-backward-tube. -/
def backwardTube (n : ℕ) : Set (Fin n → ℂ) :=
  {ζ | ∃ ξ η : Fin n → ℝ, η ∈ Lorentz.futureCone n ∧ ζ = fun i => (ξ i : ℂ) - I * η i}

/-- The domain `D = SO_n(ℂ)(T) ∪ -SO_n(ℂ)(T) ⊂ V_ℂ` of the holomorphic 2-point function: the
images of the backward tube under complex Lorentz transformations, and their negatives.
See more: freed-hopkins-reflection-positivity-invertible-phases, §A.3, equations (A.28)–(A.29).
Catalogue: qt-def-backward-tube. -/
def extendedTube (n : ℕ) : Set (Fin n → ℂ) :=
  {ζ | ∃ A ∈ complexLorentzGroup n, ∃ w ∈ backwardTube n,
    ζ = (A : Matrix (Fin n) (Fin n) ℂ) *ᵥ w ∨ -ζ = (A : Matrix (Fin n) (Fin n) ℂ) *ᵥ w}

/-- The Jost points of the 2-point function: the real spacelike vectors `ξ ∈ V ⊂ V_ℂ`, which in the
signature `(1, n-1)` of `V` means `⟨ξ, ξ⟩ = Lorentz.minkowskiForm n ξ < 0`.
See more: freed-hopkins-reflection-positivity-invertible-phases, §A.3, p. 114, footnote 52.
Catalogue: qt-def-jost-points. -/
def jostPoints (n : ℕ) : Set (Fin n → ℝ) :=
  {ξ | Lorentz.minkowskiForm n ξ < 0}

end Minkowski

namespace Wightman

open Minkowski

/-- The kind of the fields of a relativistic quantum field theory on the Minkowski spacetime with
translations `V = ℝⁿ` and forward cone `V₊` given by `o`: the Lorentz symmetry group `G`, its
homomorphism `ρ` to the orthochronous Lorentz group, whose image contains the identity component,
and its representation `σ` on the space `E` of the values of test functions, the dual of the space
of the values of the fields. A central element `k₀` of `G` with `k₀² = 1` and `ρ(k₀) = 1` gives the
grading: `σ(k₀)` is `1` on the even (bosonic) and `-1` on the odd (fermionic) part of `E`.

See more: freed-hopkins-reflection-positivity-invertible-phases p.113
Convention: `G` is a topological group. That it is a Lie group, that the kernel of `ρ` is compact and that `E` has finite dimension is not asked. `k₀` may be any such element; in the source it is the image of `-1` of the spin group, as the spin-statistics theorem says. -/
structure FieldType {n : ℕ} (o : TimeOrientation n) (G : Type*) [Group G] [TopologicalSpace G]
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- The homomorphism `ρ` to the orthochronous Lorentz group. -/
  lorentz : G →* orthochronousGroup o
  continuous_lorentz : Continuous lorentz
  /-- Every Lorentz transformation in the identity component comes from a symmetry. -/
  connectedComponent_le : Subgroup.connectedComponentOfOne (lorentzGroup n) ≤
    lorentz.range.map (orthochronousGroup o).subtype
  /-- The representation `σ` on the values of test functions. -/
  values : G →* (E ≃L[ℝ] E)
  continuous_values : ∀ e, Continuous fun g => values g e
  /-- The element `k₀`, which gives the grading. -/
  parity : G
  parity_comm : ∀ g, Commute parity g
  parity_mul_self : parity * parity = 1
  lorentz_parity : lorentz parity = 1

variable {n : ℕ} {o : TimeOrientation n} {G E : Type*} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A test function is even when its values are even. -/
def FieldType.IsEven (T : FieldType o G E) (f : 𝓢(Space n, E)) : Prop :=
  ∀ x, T.values T.parity (f x) = f x

/-- A test function is odd when its values are odd. -/
def FieldType.IsOdd (T : FieldType o G E) (f : 𝓢(Space n, E)) : Prop :=
  ∀ x, T.values T.parity (f x) = -f x

/-- Two functions have spacelike separated supports when `x - y` is spacelike for all `x` in the
support of the first and `y` in the support of the second. -/
def SpacelikeSeparated (f g : 𝓢(Space n, E)) : Prop :=
  ∀ x ∈ tsupport f, ∀ y ∈ tsupport g, x - y ∈ jostPoints n

/-- A quantum field of the type `T` in the sense of Wightman, smeared with test functions:

* a Hilbert space `H` of states with a dense domain, and in it the vacuum `Ω`, a unit vector;
* the field operators `Φ(f)` on the domain, real-linear in the test function `f`, Hermitian, and
  with matrix coefficients continuous in `f`, so that they are operator-valued distributions;
* a strongly continuous unitary representation `U` of the affine extension of the symmetry group,
  given on translations and on the symmetries `g`, that preserves the domain and fixes `Ω`, and
  under which `Φ` is covariant: `U Φ(f) = Φ(f') U`, where `f'` is `f` moved by the symmetry;
* positive energy: the momenta lie in the closed forward cone;
* locality: field operators of test functions with spacelike separated supports commute, and
  anticommute when both are odd;
* up to a factor `Ω` is the only vector that all translations fix, and the vectors
  `Φ(f₁) ⋯ Φ(f_k) Ω` span a dense subspace.

See more: freed-hopkins-reflection-positivity-invertible-phases p.113
Convention: the affine spacetime is identified with its space of translations by the choice of an origin. -/
structure QuantumField (T : FieldType o G E) (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] where
  /-- The common invariant domain of the field operators. -/
  domain : Submodule ℂ H
  dense_domain : Dense (domain : Set H)
  /-- The vacuum vector `Ω`. -/
  vacuum : domain
  norm_vacuum : ‖vacuum‖ = 1
  /-- The field operator `Φ(f)` smeared with the test function `f`. -/
  field : 𝓢(Space n, E) →ₗ[ℝ] Module.End ℂ domain
  field_symm : ∀ f (u v : domain), ⟪(field f u : H), v⟫_ℂ = ⟪(u : H), field f v⟫_ℂ
  continuous_coeff : ∀ u v : domain, Continuous fun f => ⟪(u : H), field f v⟫_ℂ
  /-- The translations of spacetime as unitary operators. -/
  translation : Multiplicative (Space n) →* unitary (H →L[ℂ] H)
  /-- The Lorentz symmetries as unitary operators. -/
  symmetry : G →* unitary (H →L[ℂ] H)
  continuous_translation : ∀ v, Continuous fun a : Space n => (translation (.ofAdd a) : H →L[ℂ] H) v
  continuous_symmetry : ∀ v, Continuous fun g => (symmetry g : H →L[ℂ] H) v
  symmetry_mul_translation : ∀ g (a : Space n), symmetry g * translation (.ofAdd a) =
    translation (.ofAdd ((T.lorentz g : lorentzGroup n) • a)) * symmetry g
  translation_mem : ∀ a, ∀ v ∈ domain, (translation a : H →L[ℂ] H) v ∈ domain
  symmetry_mem : ∀ g, ∀ v ∈ domain, (symmetry g : H →L[ℂ] H) v ∈ domain
  translation_vacuum : ∀ a, (translation a : H →L[ℂ] H) vacuum = vacuum
  symmetry_vacuum : ∀ g, (symmetry g : H →L[ℂ] H) vacuum = vacuum
  translation_field : ∀ a f v, (translation a : H →L[ℂ] H) (field f v) =
    field (f.compSubConstCLM ℝ a.toAdd) ⟨(translation a : H →L[ℂ] H) v, translation_mem a v v.2⟩
  symmetry_field : ∀ g f f', (∀ x, f' ((T.lorentz g : lorentzGroup n) • x) = T.values g (f x)) →
    ∀ v, (symmetry g : H →L[ℂ] H) (field f v) =
      field f' ⟨(symmetry g : H →L[ℂ] H) v, symmetry_mem g v v.2⟩
  positive_energy : IsPositiveEnergy o translation
  commute : ∀ f g, T.IsEven f ∨ T.IsEven g → SpacelikeSeparated f g → Commute (field f) (field g)
  anticommute : ∀ f g, T.IsOdd f → T.IsOdd g → SpacelikeSeparated f g →
    field f * field g = -(field g * field f)
  vacuum_unique : ∀ v : H, (∀ a, (translation a : H →L[ℂ] H) v = v) → ∃ c : ℂ, v = c • (vacuum : H)
  vacuum_cyclic : ∀ D : Submodule ℂ domain, vacuum ∈ D → (∀ f, ∀ v ∈ D, field f v ∈ D) →
    Dense (D.map domain.subtype : Set H)

variable {T : FieldType o G E} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

/-- The Wightman 2-point function of a quantum field: the vacuum expectation value
`⟨Φ(f₁)Φ(f₂)⟩ = ⟨Ω, Φ(f₁)Φ(f₂)Ω⟩` of the product of the smeared field operators, a complex
distribution in the pair of test functions `(f₁, f₂)`.

See more: freed-hopkins-reflection-positivity-invertible-phases p.113 -/
noncomputable def QuantumField.twoPointFunction (Q : QuantumField T H)
    (f₁ f₂ : 𝓢(Space n, E)) : ℂ :=
  ⟪(Q.vacuum : H), Q.field f₁ (Q.field f₂ Q.vacuum)⟫_ℂ

end Wightman
