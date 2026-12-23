import Canon.AlgebraicGeometry.CharacterVariety.Goldman
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Geometry.Manifold.GroupLieAlgebra
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Trace

open scoped Manifold ContDiff

noncomputable section

namespace LieGroup

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (G : Type*) [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]

/-- An invariant function on the Lie group `G`: a `C¹` function `f : G → ℝ` invariant under inner
automorphisms, `f (P A P⁻¹) = f A` for all `A, P ∈ G`; the prototype is the character
`A ↦ tr ρ(A)` of a representation `ρ : G → GL(n, ℝ)`.
See more: goldman-invariant-functions, 1.1, p. 268.
Catalogue: qt-def-invariant-class-function-on-a-lie-group. -/
structure InvariantFunction where
  /-- The underlying function `f : G → ℝ`. -/
  toFun : G → ℝ
  /-- `f` is `C¹`. -/
  contMDiff_toFun : ContMDiff I 𝓘(ℝ) 1 toFun
  /-- `f (P A P⁻¹) = f A`. -/
  apply_conj : ∀ P A : G, toFun (P * A * P⁻¹) = toFun A

variable {I G}

/-- An invariant function is applied as the function `f : G → ℝ`.
See more: goldman-invariant-functions, 1.1, p. 268.
Catalogue: qt-def-invariant-class-function-on-a-lie-group. -/
instance : CoeFun (InvariantFunction I G) fun _ => G → ℝ := ⟨InvariantFunction.toFun⟩

variable (I) in
/-- The adjoint representation `Ad P : 𝔤 → 𝔤` of `G`, the differential at `1` of the inner
automorphism `A ↦ P A P⁻¹`.
See more: goldman-invariant-functions, 1.3, p. 269.
Catalogue: qt-def-ad-invariant-nondegenerate-symmetric-bilinear-form-on-a-lie. -/
def adjointRep (P : G) : GroupLieAlgebra I G →L[ℝ] GroupLieAlgebra I G :=
  mfderiv I I (fun A : G => P * A * P⁻¹) 1

variable (I G) in
/-- An orthogonal structure on `G`: a nondegenerate symmetric bilinear form `m` on `𝔤` invariant
under the adjoint representation of `G`, `m (Ad P X) (Ad P Y) = m X Y` (the Killing form of a
semisimple group, the trace form of a reductive matrix group).
See more: goldman-invariant-functions, 1.3, p. 269.
Catalogue: qt-def-ad-invariant-nondegenerate-symmetric-bilinear-form-on-a-lie. -/
structure OrthogonalStructure where
  /-- The form `m : 𝔤 × 𝔤 → ℝ`. -/
  form : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)
  /-- `m` is nondegenerate. -/
  nondegenerate : form.Nondegenerate
  /-- `m` is symmetric. -/
  isSymm : form.IsSymm
  /-- `m (Ad P X) (Ad P Y) = m X Y`. -/
  adjoint_invariant : ∀ (P : G) (X Y : GroupLieAlgebra I G),
    form (adjointRep I P X) (adjointRep I P Y) = form X Y

/-- The equivariant differential `F̃ : G → 𝔤*` of an invariant function `f`: `F̃(A)` is `df(A)`
extended to a left-invariant 1-form, `F̃(A) X = d/dt|₀ f(A exp tX)`, i.e. the differential at `1`
of `B ↦ f(A B)`; it satisfies `F̃(P A P⁻¹) = F̃(A) ∘ Ad(P)⁻¹`.
See more: goldman-invariant-functions, 1.2, p. 269.
Catalogue: qt-def-equivariant-differential-of-an-invariant-function. -/
def InvariantFunction.equivariantDifferential (f : InvariantFunction I G) (A : G) :
    GroupLieAlgebra I G →L[ℝ] ℝ :=
  mfderiv I 𝓘(ℝ) (fun B : G => f (A * B)) 1

/-- The variation `F = m⁻¹ ∘ F̃ : G → 𝔤` of `f` with respect to the orthogonal structure `m`:
`F(A)` is the unique vector with `m (F A) X = F̃(A) X = d/dt|₀ f(A exp tX)` for all `X ∈ 𝔤`.
See more: goldman-invariant-functions, 1.3, p. 269.
Catalogue: qt-def-variation-of-an-invariant-function. -/
def OrthogonalStructure.variation [FiniteDimensional ℝ E] (m : OrthogonalStructure I G)
    (f : InvariantFunction I G) (A : G) : GroupLieAlgebra I G :=
  haveI : FiniteDimensional ℝ (GroupLieAlgebra I G) := inferInstanceAs (FiniteDimensional ℝ E)
  (m.form.toDual m.nondegenerate).symm (f.equivariantDifferential A).toLinearMap

/-- `F_α : Hom(π, G) → 𝔤`, `F_α(φ) = F(φ α)`, for `α ∈ π` and `F` the variation of `f` with
respect to `m`.
See more: goldman-invariant-functions, p. 265, prose.
Catalogue: qt-def-the-map-f-alpha-hom-pi-g-g. -/
def OrthogonalStructure.variationMap [FiniteDimensional ℝ E] (m : OrthogonalStructure I G)
    (f : InvariantFunction I G) {π : Type*} [Group π] (α : π) (φ : π →* G) : GroupLieAlgebra I G :=
  m.variation f (φ α)

end LieGroup

namespace CharacterVariety

variable (π G : Type*) [Group π] [Group G] [TopologicalSpace G]

/-- The compact-open topology on `Hom(π, G)` for the discrete group `π`: the topology of pointwise
convergence, induced from `G^π`.
See more: goldman-invariant-functions, p. 264, prose.
See more: goldman-symplectic-nature, Introduction, unnumbered, p. 200, prose.
See more: goldman-symplectic-nature, Introduction, p. 200; §1.1, p. 202-203.
Catalogue: qt-def-conjugation-quotient-hom-g-g-of-the-representation-variety. -/
@[instance_reducible]
def homTopology : TopologicalSpace (π →* G) :=
  TopologicalSpace.induced (fun φ : π →* G => (φ : π → G)) inferInstance

/-- `Hom(π, G)/G` carries the quotient topology of `homTopology π G` under `φ ↦ [φ]`.
See more: goldman-invariant-functions, p. 264, prose.
See more: goldman-symplectic-nature, Introduction, unnumbered, p. 200, prose.
See more: goldman-symplectic-nature, Introduction, p. 200; §1.1, p. 202-203.
Catalogue: qt-def-conjugation-quotient-hom-g-g-of-the-representation-variety. -/
instance HomQuotient.instTopologicalSpace : TopologicalSpace (HomQuotient π G) :=
  TopologicalSpace.coinduced repClass (homTopology π G)

end CharacterVariety

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `f(A) = 2 Re tr A` on `GL(n, ℂ)`: the character of the standard embedding of `GL(n, ℂ)` in
`GL(2n, ℝ)` as the centralizer of the complex structure on `ℝ²ⁿ = ℂⁿ`.
See more: goldman-invariant-functions, p. 266, prose.
Catalogue: qt-def-real-and-imaginary-trace-functions-for-the-standard-embeddin. -/
def GeneralLinearGroup.realTraceFunction (A : GL n ℂ) : ℝ :=
  2 * (trace (A : Matrix n n ℂ)).re

/-- `l(A) = 2 Im tr A` on `GL(n, ℂ)`.
See more: goldman-invariant-functions, p. 266, prose.
Catalogue: qt-def-real-and-imaginary-trace-functions-for-the-standard-embeddin. -/
def GeneralLinearGroup.imTraceFunction (A : GL n ℂ) : ℝ :=
  2 * (trace (A : Matrix n n ℂ)).im

/-- `m(X, Y) = 2 Re tr(XY)` on `gl(n, ℂ)`, the trace form of the standard embedding of `GL(n, ℂ)`
in `GL(2n, ℝ)`, as a real bilinear form.
See more: goldman-invariant-functions, p. 266, prose.
Catalogue: qt-def-real-and-imaginary-trace-functions-for-the-standard-embeddin. -/
def realTraceForm : LinearMap.BilinForm ℝ (Matrix n n ℂ) :=
  (2 : ℝ) • (LinearMap.mul ℝ (Matrix n n ℂ)).compr₂ (Complex.reLm ∘ₗ traceLinearMap n ℝ ℂ)

end Matrix
