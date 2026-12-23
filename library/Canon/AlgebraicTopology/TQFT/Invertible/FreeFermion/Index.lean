import Canon.Geometry.Manifold.Bordism.HnStructure
import Canon.LinearAlgebra.CliffordAlgebra.TenfoldWay
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Topology.Homotopy.Basic

universe u v

open Bundle CliffordAlgebra CategoryTheory TenfoldWay MulOpposite
open scoped Manifold ContDiff TensorProduct

noncomputable section

namespace ContinuousLinearMap
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- `H` is gapped with ground energy `E₀` and gap `Δ > 0`: `H` is self-adjoint, `E₀` is an
eigenvalue of finite multiplicity, and every other point of the spectrum has real part `≥ E₀ + Δ`
(so `E₀` is the minimum of the spectrum and an isolated point of it).
Not claimed: the sources' Hamiltonian is only assumed bounded below, here `H` is a bounded
operator; the quantum field theory reading (the spectrum of the representation of the translation
group of Minkowski spacetime) is not given.
Regime: the source assumes a Hamiltonian only bounded below; here `H` is a bounded operator on all
of `E`; recovered by no specialisation: unbounded Hamiltonians are not covered.
See more: freed-hopkins-reflection-positivity-invertible-phases, §1, footnote 2.
See more: freed-teleman-gapped-boundary-3d, §4, p.28, unnumbered.
See more: johnson-freyd-classification-topological-orders, §III.B, unnumbered.
Catalogue: qt-def-gapped-quantum-system. -/
def IsGappedWith (H : E →L[ℂ] E) (E₀ Δ : ℝ) : Prop :=
  IsSelfAdjoint H ∧ 0 < Δ ∧ Module.End.HasEigenvalue (H : E →ₗ[ℂ] E) (E₀ : ℂ) ∧
    FiniteDimensional ℂ (Module.End.eigenspace (H : E →ₗ[ℂ] E) (E₀ : ℂ)) ∧
    ∀ z : ℂ, z ∈ spectrum ℂ H → z = E₀ ∨ E₀ + Δ ≤ z.re

/-- A gapped quantum mechanical system: a Hamiltonian gapped for some ground energy and gap.
Not claimed: as for `IsGappedWith`, `H` is a bounded operator and the quantum field theory reading
is not given.
Regime: the source assumes a Hamiltonian only bounded below; here `H` is a bounded operator on all
of `E`; recovered by no specialisation: unbounded Hamiltonians are not covered.
See more: freed-hopkins-reflection-positivity-invertible-phases, §1, footnote 2.
See more: freed-teleman-gapped-boundary-3d, §4, p.28, unnumbered.
See more: johnson-freyd-classification-topological-orders, §III.B, unnumbered.
Catalogue: qt-def-gapped-quantum-system. -/
def IsGapped (H : E →L[ℂ] E) : Prop :=
  ∃ E₀ Δ : ℝ, H.IsGappedWith E₀ Δ

variable {ι : Type*} {F : ι → Type*} [∀ L : ι, NormedAddCommGroup (F L)]
  [∀ L : ι, InnerProductSpace ℂ (F L)] [∀ L : ι, CompleteSpace (F L)]

/-- A gapped lattice system: a family of Hamiltonians indexed by lattice sizes `L`, gapped with a
gap `Δ` independent of `L`; the ground energy may depend on `L`.
Not claimed: `L` ranges over an arbitrary index type (no lattice is recorded), and each `H L` is a
bounded operator.
Regime: the source assumes Hamiltonians only bounded below; here each `H L` is a bounded operator
on all of `F L`; recovered by no specialisation: unbounded Hamiltonians are not covered.
See more: freed-hopkins-reflection-positivity-invertible-phases, §1, footnote 2.
See more: freed-teleman-gapped-boundary-3d, §4, p.28, unnumbered.
See more: johnson-freyd-classification-topological-orders, §III.B, unnumbered.
Catalogue: qt-def-gapped-quantum-system. -/
def IsUniformlyGapped (H : ∀ L : ι, F L →L[ℂ] F L) : Prop :=
  ∃ Δ : ℝ, ∀ L : ι, ∃ E₀ : ℝ, (H L).IsGappedWith E₀ Δ

/-- Auxiliary, used by no declaration of this module: one Hamiltonian `H Y` for each
index `Y`, each gapped with a unique ground state,
the gap allowed to depend on `Y`. This is not the printed notion of an invertible lattice model:
the source defines it by the invertibility of the long-range effective topological field theory,
and asks of a lattice system a gap bounded below independent of the lattice size, which this
predicate, with no lattice size, cannot say; see `HasUniqueGroundStates`.
See more: freed-hopkins-reflection-positivity-invertible-phases, §1, unnumbered (prose and footnote)
(auxiliary; the printed notion is an invertible (short-range entangled) lattice model).
Catalogue: qt-def-short-range-entangled-phase. -/
def IsPointwiseUniquelyGapped (H : ∀ Y : ι, F Y →L[ℂ] F Y) : Prop :=
  ∀ Y : ι, ∃ E₀ Δ : ℝ, (H Y).IsGappedWith E₀ Δ ∧
    Module.finrank ℂ (Module.End.eigenspace (H Y : F Y →ₗ[ℂ] F Y) (E₀ : ℂ)) = 1

/-- A lattice model with unique gapped ground states, given by its Hamiltonians `H Y L` on the
compact spatial manifolds `Y` at the lattice sizes `L`: on every `Y` the family `L ↦ H Y L` is
gapped with a gap `Δ` bounded below independent of `L`, and each `H Y L` has a one-dimensional
ground-state eigenspace. This is what the source states of an invertible (short-range entangled)
lattice model in particular: a unique ground state on any compact manifold, a lattice system
being gapped when its spectral gap is bounded below independent of the lattice size.
Not claimed: the source's definition, which asks for a certain associated theory to be
invertible, is not formed (no effective field theory is in the library): this predicate is its
stated consequence, not the notion. `Y` and `L` range over arbitrary index types (no manifold and
no lattice is recorded), each `H Y L` is a bounded operator, and the gap may depend on `Y`;
for empty Λ or ι the predicate holds vacuously, Δ unconstrained.
See more: freed-hopkins-reflection-positivity-invertible-phases, §1, unnumbered (prose and footnote).
Catalogue: qt-def-short-range-entangled-phase. -/
def HasUniqueGroundStates {Λ : Type*} {G : ι → Λ → Type*} [∀ Y L, NormedAddCommGroup (G Y L)]
    [∀ Y L, InnerProductSpace ℂ (G Y L)] [∀ Y L, CompleteSpace (G Y L)]
    (H : ∀ Y L, G Y L →L[ℂ] G Y L) : Prop :=
  ∀ Y : ι, ∃ Δ : ℝ, ∀ L : Λ, ∃ E₀ : ℝ, (H Y L).IsGappedWith E₀ Δ ∧
    Module.finrank ℂ (Module.End.eigenspace (H Y L : G Y L →ₗ[ℂ] G Y L) (E₀ : ℂ)) = 1
end ContinuousLinearMap

namespace CategoryTheory.Functor
variable {K : Type v} [Field K] {𝓒 : Type*} [Category 𝓒] [MonoidalCategory 𝓒]
  [SymmetricCategory 𝓒] {𝓑 : Type*} [Category 𝓑]
/-- A field theory `F` on bordisms with background fields (metrics, ...), `U` forgetting the
continuously varying ones, is topological if it factors through `U`: `F ≅ U ⋙ Z` for a
symmetric monoidal `Z : 𝓒 ⥤ ModuleCat K` on a symmetric monoidal bordism category `𝓒` of
topological structure (orientation, spin, pin±, `Hₙ(s)`: e.g. `HnBordismCategory ρ` with
`DisjointUnionMonoidal.toSymmetricCategory`).
Not claimed: `𝓑`, `𝓒` and `U` are arbitrary (nothing makes `U` a forgetful functor; for `U = 𝟭`
every symmetric monoidal `Z` is topological), and neither `F` nor the isomorphism is required to
be monoidal. The codomain is `K`-modules in the universe of `K` with the unsigned symmetry, the
codomain `Vect` of the source's Definition 2.33; theories with fermionic states, which the source
places in super vector spaces (§5.2), e.g. the Arf theory, are not covered. The source's allowance
of a topological theory tensored with a non-topological invertible theory (§5.4) is not included.
See more: freed-hopkins-reflection-positivity-invertible-phases, §1, footnote 3.
Catalogue: qt-def-topological-quantum-field-theory. -/
def IsTopological (U : 𝓑 ⥤ 𝓒) (F : 𝓑 ⥤ ModuleCat.{v} K) : Prop :=
  ∃ (Z : 𝓒 ⥤ ModuleCat.{v} K) (_ : Z.Braided), Nonempty (F ≅ U ⋙ Z)
end CategoryTheory.Functor

namespace CliffordAlgebra
variable {R V D : Type*} [CommRing R] [AddCommGroup V] [Module R V] [Ring D] [Algebra R D]
  (Q : QuadraticForm R V) (𝒟 : ZMod 2 → Submodule R D) [GradedAlgebra 𝒟]
/-- The Clifford vector `v ↦ ι v ⊗ 1` of `V` in `Cliff(Q) ⊗̂ D`.
See more: freed-hopkins-reflection-positivity-invertible-phases, §9.2.2, unnumbered (eq. 9.41-9.42).
Catalogue: qt-con-the-universal-spinor-bundle-and-the-twisted-atiyah-bott-shap. -/
def ιTensor : V →ₗ[R] evenOdd Q ᵍ⊗[R] 𝒟 :=
  (GradedTensorProduct.includeLeft (evenOdd Q) 𝒟).toLinearMap ∘ₗ ι Q

/-- Left Clifford multiplication `v ↦ (x ↦ (ι v ⊗ 1) x)` on `Cliff(Q) ⊗̂ D`: the family of odd
endomorphisms, invertible for `Q v` invertible, commuting with the right module structure.
See more: freed-hopkins-reflection-positivity-invertible-phases, §9.2.2, unnumbered (eq. 9.41-9.42).
Catalogue: qt-con-the-universal-spinor-bundle-and-the-twisted-atiyah-bott-shap. -/
def cliffordSymbol : V →ₗ[R] Module.End R (evenOdd Q ᵍ⊗[R] 𝒟) :=
  LinearMap.mul R _ ∘ₗ ιTensor Q 𝒟
end CliffordAlgebra

namespace PrincipalBundle
variable {G : Type*} [Group G] [TopologicalSpace G] {B : Type*} [TopologicalSpace B]
  {A : Type*} [Monoid A]
/-- The total space, as a bare type, of the spinor bundle `P ×_G A` of `ι : G → Aˣ`, `G` acting on
`A` by left multiplication: `[p·g, a] = [p, ι(g) a]`. For an `Hₙ(s)`-structure `P → X` and
`A = Aₙ(s)` it is `S₁ = P ×_{Hₙ(s)} Aₙ(s)` of (9.45). For `P = EHₙ(s)` it is the bundle with
fibre `Aₙ(s)`, the alternative to FH's choice in footnote 39, not
`S = EHₙ(s) ×_{Hₙ(s)} Aₙ(s)ᵒᵖ` of (9.41): FH's `ᵒᵖ` is the super opposite,
`Aₙ(s)ᵒᵖ ~ Cliff_{-(n+s)}` while `Aₙ(s) ~ Cliff_{+(n+s)}` (9.39), and the two differ. The symbol
`TenfoldWay.twistedABSSymbol` is that of (9.41), on `Aₙ(s)ᵒᵖ`; on the fibre `Aₙ(s)` left Clifford
multiplication is `CliffordAlgebra.cliffordSymbol`.
Not claimed: no projection to `B`, topology, grading or module structure is declared on this type,
and `ι` is any homomorphism (the embedding (9.28) is not constructed).
See more: freed-hopkins-reflection-positivity-invertible-phases, §9.2.2, unnumbered (eq. 9.41-9.42).
Catalogue: qt-con-the-universal-spinor-bundle-and-the-twisted-atiyah-bott-shap. -/
def SpinorBundle (ι : G →* Aˣ) (P : PrincipalBundle.{u} G B) : Type _ :=
  letI := MulAction.compHom A ι; P.Associated A

/-- The class `[p, a]` in the spinor bundle `P ×_G A`.
Regime: the source assumes the universal bundle `EHₙ(s)`, the group `Hₙ(s)` and the algebra
`Aₙ(s)ᵒᵖ`; here `G`, `A`, `P` and `ι` are arbitrary; recovered by specialising `G`, `A`, `P` and
`ι` to those (not done here: `Hₙ(s)` and the embedding (9.28) are not constructed).
See more: freed-hopkins-reflection-positivity-invertible-phases, §9.2.2, unnumbered (eq. 9.41-9.42).
Catalogue: qt-con-the-universal-spinor-bundle-and-the-twisted-atiyah-bott-shap. -/
def SpinorBundle.mk (ι : G →* Aˣ) (P : PrincipalBundle.{u} G B) (x : P.E × A) : P.SpinorBundle ι :=
  letI := MulAction.compHom A ι; Associated.mk P x
end PrincipalBundle

namespace TenfoldWay
/-- Left Clifford multiplication (9.29) by `v ∈ ℝⁿ` on the fibre `Aₙ(s)ᵒᵖ` of (9.41), the super
opposite of `Aₙ(s) = Cliff_{+n} ⊗̂ D(s)`, written on the underlying space of `Aₙ(s)`:
`x ↦ (-1)^{|x|} x (ι v ⊗ 1)`, the sign `(-1)^{|x|}` taken by the tensor grading. It squares to
`-Q(v)`, `Q = signedForm n`, is odd, and graded-commutes with left `Aₙ(s)`-multiplication. It is `-|v|²` where
`signedForm n v = |v|²`; no definiteness of `signedForm n` enters the body or that statement.
Not claimed: the bundle `S`, `φ : MH(s) → Σ^s KO` (9.42) and the class in
`KO^{n+s}(Thom(BHₙ(s); Vₙ))` are not formed, and no relation of this symbol to `φ` is asserted;
skew-adjointness is not stated (no inner product is declared on `Aₙ(s)`).
See more: freed-hopkins-reflection-positivity-invertible-phases, §9.2.2, unnumbered (eq. 9.41-9.42).
Catalogue: qt-con-the-universal-spinor-bundle-and-the-twisted-atiyah-bott-shap. -/
def twistedABSSymbol (n : ℕ) (s : ZMod 8) : (Fin (n : ℤ).natAbs → ℝ) →ₗ[ℝ]
    Module.End ℝ (evenOdd (signedForm n) ᵍ⊗[ℝ] (divisionAlgebra s).grading) :=
  LinearMap.lcomp ℝ _ (GradedAlgebra.proj (tensorGrading (evenOdd (signedForm n))
      (divisionAlgebra s).grading) 0 - GradedAlgebra.proj (tensorGrading (evenOdd (signedForm n))
      (divisionAlgebra s).grading) 1) ∘ₗ
    (LinearMap.mul ℝ _).flip ∘ₗ ιTensor (signedForm n) (divisionAlgebra s).grading

/-- Left Clifford multiplication by `v ∈ ℝⁿ` in `Cliff_{-n} ⊗̂ D(-s)`, squaring to `-|v|²`: this
module's symbol for the tangential rewriting (9.43) of (9.42). The fibre is the module's reading
of the perp maneuver after (7.6), `s ↦ -s` together with `Cliff_{+n} ↦ Cliff_{-n}`, applied to
left multiplication `cliffordSymbol` on `Aₙ(s)`; FH print only that it exchanges `Pin⁺` and
`Pin⁻`, i.e. `s ↔ -s`.
Not claimed: `φ : MTH(s) → Σ^{-s} KO` (9.43) is not formed, and that this symbol represents it is
not asserted.
See more: freed-hopkins-reflection-positivity-invertible-phases, §9.2.2, unnumbered (eq. 9.43).
Catalogue: qt-con-generalized-atiyah-bott-shapiro-map-mth-s-s-ko. -/
def tangentialABSSymbol (n : ℕ) (s : ZMod 8) : (Fin n → ℝ) →ₗ[ℝ] Module.End ℝ
    (evenOdd (QuadraticMap.weightedSumSquares ℝ fun _ : Fin n => (-1 : ℝ)) ᵍ⊗[ℝ]
      (divisionAlgebra (-s)).grading) :=
  cliffordSymbol (QuadraticMap.weightedSumSquares ℝ fun _ : Fin n => (-1 : ℝ))
    (divisionAlgebra (-s)).grading

/-- The complex generalized ABS symbol: left multiplication by `v ∈ ℂⁿ` in `ℂl_{-n} ⊗̂ ℂl_s`,
`ℂl_s = D_ℂ(s)` the superalgebra `TenfoldWay.ComplexDivisionAlgebra s`,
squaring to `-∑ vᵢ²` (complex bilinear, so not invertible at isotropic `v ≠ 0`).
Not claimed: `φ : MTHc(s) → Σ^{-s} K` (9.44) is not formed, and that this symbol represents it is
not asserted; the source's symbol is on real vectors, here `ℝⁿ ⊂ ℂⁿ`.
See more: freed-hopkins-reflection-positivity-invertible-phases, §9.2.2, unnumbered (eq. 9.44).
Catalogue: qt-con-generalized-atiyah-bott-shapiro-map-in-the-complex-case-mthc. -/
def complexABSSymbol (n : ℕ) (s : ZMod 2) : (Fin n → ℂ) →ₗ[ℂ] Module.End ℂ
    (evenOdd (QuadraticMap.weightedSumSquares ℂ fun _ : Fin n => (-1 : ℂ)) ᵍ⊗[ℂ]
      (ComplexDivisionAlgebra s).grading) :=
  cliffordSymbol (QuadraticMap.weightedSumSquares ℂ fun _ : Fin n => (-1 : ℂ))
    (ComplexDivisionAlgebra s).grading

/-- A free fermionic field of type `s` in dimension `n - 1 = d + 1`: a real spinor
representation, an ungraded module `S` over `B_{n-1}(s)⁰`.
Not claimed: the action of `H_{1,n-2}(s)` through (9.48) is not part of the data (the embedding is
built only at `s = 0`, `TenfoldWay.lorentzEmbedding`); the carrier of `S` lies in `Type`.
See more: freed-hopkins-reflection-positivity-invertible-phases, §9.2.4, unnumbered, p. 84.
Catalogue: qt-def-free-fermionic-field-and-spinor-field-on-minkowski-spacetime. -/
abbrev FreeFermionicField (d : ℕ) (s : ZMod 8) : Type 1 := ModuleCat.{0} (lorentzEvenPart d s)

/-- Spinor fields `ψ : M^{d+1} → S` on Minkowski spacetime `ℝ^{d,1}`: all functions
`(Fin (d + 1) → ℝ) → S`, as in the source (no regularity).
Not claimed: the form `pqForm d 1` and the affine structure of `M^{d+1}` are not recorded in the
type.
See more: freed-hopkins-reflection-positivity-invertible-phases, §9.2.4, unnumbered, p. 84.
Catalogue: qt-def-free-fermionic-field-and-spinor-field-on-minkowski-spacetime. -/
abbrev SpinorField {d : ℕ} {s : ZMod 8} (S : FreeFermionicField d s) : Type := (Fin (d + 1) → ℝ) → S
end TenfoldWay

namespace ContinuousLinearMap
variable (𝓗 : Type*) [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗]
/-- A graded real Hilbert `Cliff_{-k}`-module: a self-adjoint involution `γ` and skew-adjoint odd
anticommuting `eᵢ` with `eᵢ² = -1`.
See more: freed-hopkins-reflection-positivity-invertible-phases, §9.2.3, unnumbered, p. 84.
Catalogue: qt-con-topological-index. -/
structure CliffordGrading (k : ℕ) where
  /-- The grading involution `γ`: `+1` on the even part, `-1` on the odd part. -/
  γ : 𝓗 →L[ℝ] 𝓗
  /-- The Clifford generators `e₀, …, e_{k-1}` of `Cliff_{-k}`. -/
  e : Fin k → 𝓗 →L[ℝ] 𝓗
  γ_mul_self : γ * γ = 1
  star_γ : star γ = γ
  e_mul_self : ∀ i : Fin k, e i * e i = -1
  star_e : ∀ i : Fin k, star (e i) = -e i
  e_anticomm : ∀ i j : Fin k, i ≠ j → e i * e j = -(e j * e i)
  e_odd : ∀ i : Fin k, e i * γ = -(γ * e i)
variable {𝓗}
/-- The operator `A` is **essentially positive**: its quadratic form is nonnegative on a subspace of
finite codimension. For a self-adjoint Fredholm operator this says that the negative part of its
spectrum consists of finitely many eigenvalues of finite multiplicity.
See more: freed-hopkins-reflection-positivity-invertible-phases, §9.2.3, unnumbered, p. 84 (the space
of Fredholm operators of Atiyah and Singer).
Catalogue: qt-con-topological-index. -/
def IsEssentiallyPositive (A : 𝓗 →L[ℝ] 𝓗) : Prop :=
  ∃ V : Submodule ℝ 𝓗, Module.Finite ℝ (𝓗 ⧸ V) ∧ ∀ x ∈ V, 0 ≤ inner ℝ (A x) x

/-- `Fred_k`: odd skew-adjoint Fredholm operators graded-commuting with `Cliff_{-k}`
(anticommuting with `γ` and with every `eᵢ`), with the norm topology. For `k ≡ 3` mod 4 the operator
`e₀ ⋯ e_{k-1} D γ` is self-adjoint, and those `D` for which it is essentially positive or
essentially negative are left out: they form two contractible components, which Atiyah and Singer
remove in these degrees.
Not claimed: `𝓗` is not assumed ample.
See more: freed-hopkins-reflection-positivity-invertible-phases, §9.2.3, unnumbered, p. 84.
Catalogue: qt-con-topological-index. -/
def cliffordFredholm {k : ℕ} (c : CliffordGrading 𝓗 k) : Set (𝓗 →L[ℝ] 𝓗) :=
  {D | D.IsFredholm ∧ star D = -D ∧ D * c.γ = -(c.γ * D) ∧
    (∀ i : Fin k, D * c.e i = -(c.e i * D)) ∧
    (k % 4 = 3 → ¬ IsEssentiallyPositive ((List.ofFn c.e).prod * D * c.γ) ∧
      ¬ IsEssentiallyPositive (-((List.ofFn c.e).prod * D * c.γ)))}

/-- The topological index of a family over `S` in `Fred_k` (for twisted Dirac operators,
`k ≡ n + s` mod 8): its homotopy class in `[S, Fred_k]`. `𝓗` is not assumed ample, so this is not
`KO^{-k}(S)` in general (for finite-dimensional `𝓗` and `k ≢ 3` mod 4, `Fred_k` is convex and the
index constant).
See more: freed-hopkins-reflection-positivity-invertible-phases, §9.2.3, unnumbered, p. 84.
Catalogue: qt-con-topological-index. -/
def topologicalIndex {S : Type*} [TopologicalSpace S] {k : ℕ} {c : CliffordGrading 𝓗 k}
    (D : C(S, cliffordFredholm c)) : Quot (α := C(S, cliffordFredholm c)) ContinuousMap.Homotopic :=
  Quot.mk _ D
end ContinuousLinearMap
