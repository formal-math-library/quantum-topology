import Canon.Geometry.Manifold.ChernSimons.Connection
import Canon.LinearAlgebra.ExteriorPower.DetLine
import Mathlib.Analysis.Normed.Module.Alternating.Uncurry.Fin
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.UnitInterval

open Set Filter Topology
open scoped Manifold ContDiff TensorProduct

noncomputable section

namespace LieGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I (minSmoothness ℝ 3) G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H')
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]

variable (G) in
/-- The Lie bracket of `𝔤 = T_1G` as a continuous bilinear map on the model space `E`.
See more: ohtsuki-problems-invariants, §7.2, unnumbered.
Catalogue: qt-con-de-rham-complex-twisted-by-a-flat-connection. -/
def lieBracketL : E →L[ℝ] E →L[ℝ] E :=
  let b : GroupLieAlgebra I G →ₗ[ℝ] GroupLieAlgebra I G →ₗ[ℝ] GroupLieAlgebra I G :=
    LinearMap.mk₂ ℝ (fun a b : GroupLieAlgebra I G ↦ ⁅a, b⁆) add_lie smul_lie lie_add
      lie_smul
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ
    (b : E →ₗ[ℝ] E →ₗ[ℝ] E))

/-- The expression `y ↦ σ_{φ⁻¹ y} ∘ (dφ⁻¹_y)^{⊗k}` of a `k`-form in the chart
`φ = extChartAt I' x`.
See more: ohtsuki-problems-invariants, §7.2, unnumbered.
Catalogue: qt-con-de-rham-complex-twisted-by-a-flat-connection. -/
def formInChartFin {k : ℕ} (σ : M → E' [⋀^Fin k]→L[ℝ] E) (x : M) (y : E') :
    E' [⋀^Fin k]→L[ℝ] E :=
  (σ ((extChartAt I' x).symm y)).compContinuousLinearMap
    (mfderivWithin 𝓘(ℝ, E') I' (extChartAt I' x).symm (range I') y : E' →L[ℝ] E')

/-- The exterior derivative `dσ` of a `𝔤`-valued `k`-form on the smooth manifold `M`, computed
at `x` in the chart at `x`.
See more: ohtsuki-problems-invariants, §7.2, unnumbered.
Catalogue: qt-con-de-rham-complex-twisted-by-a-flat-connection. -/
def extDerivForm [IsManifold I' ∞ M] {k : ℕ} (σ : M → E' [⋀^Fin k]→L[ℝ] E) (x : M) :
    E' [⋀^Fin (k + 1)]→L[ℝ] E :=
  extDerivWithin (formInChartFin I' σ x) (range I') (extChartAt I' x x)

/-- `[A ∧ σ](v₀, …, v_k) = ∑ᵢ (-1)^i ⁅A vᵢ, σ(v₀, …, v̂ᵢ, …, v_k)⁆` for a
`𝔤`-valued 1-form `A`.
See more: ohtsuki-problems-invariants, §7.2, unnumbered.
Catalogue: qt-con-de-rham-complex-twisted-by-a-flat-connection. -/
def lieWedge {k : ℕ} (A : ∀ x : M, TangentSpace I' x →L[ℝ] GroupLieAlgebra I G)
    (σ : M → E' [⋀^Fin k]→L[ℝ] E) (x : M) : E' [⋀^Fin (k + 1)]→L[ℝ] E :=
  ContinuousAlternatingMap.alternatizeUncurryFin
    ((ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E' E E (Fin k)).flip (σ x) ∘L
      lieBracketL I G ∘L (A x : E' →L[ℝ] E))

/-- The covariant derivative `d_A σ = dσ + [A ∧ σ]` on `Ω^k(M; 𝔤)` of the smooth manifold
`M`, for a connection `A` on the trivial bundle; on 0-forms, `df + [A, f]`.
See more: ohtsuki-problems-invariants, §7.2, unnumbered.
Catalogue: qt-con-de-rham-complex-twisted-by-a-flat-connection. -/
def twistedDiff [IsManifold I' ∞ M] {k : ℕ}
    (A : ∀ x : M, TangentSpace I' x →L[ℝ] GroupLieAlgebra I G)
    (σ : M → E' [⋀^Fin k]→L[ℝ] E) (x : M) : E' [⋀^Fin (k + 1)]→L[ℝ] E :=
  extDerivForm I' σ x + lieWedge I I' A σ x

/-- A form on the smooth manifold `M` is smooth: its expression in the chart at every point is
`C^∞` on the chart's target.
See more: ohtsuki-problems-invariants, §7.2, unnumbered.
Catalogue: qt-con-de-rham-complex-twisted-by-a-flat-connection. -/
def IsSmoothForm [IsManifold I' ∞ M] {k : ℕ} (σ : M → E' [⋀^Fin k]→L[ℝ] E) : Prop :=
  ∀ x : M, ContDiffOn ℝ ∞ (formInChartFin I' σ x) (extChartAt I' x).target

variable [IsManifold I' ∞ M] (A : ∀ x : M, TangentSpace I' x →L[ℝ] GroupLieAlgebra I G)

/-- The `d_A`-closed smooth `k`-forms (spanned, so a submodule for any `A`). The construction is
total in `A`: it is the space of cocycles of the complex `(Ω^*(M; 𝔤), d_A)` only when
`A` is flat (smooth, with zero `curvatureForm`). For a non-flat `A`, `d_A ∘ d_A ≠ 0` in
general, so `d_A` is not a differential, and this is just the kernel of `d_A` on smooth
`k`-forms.
See more: ohtsuki-problems-invariants, §7.2, unnumbered.
Catalogue: qt-con-de-rham-complex-twisted-by-a-flat-connection. -/
def twistedCocycles (k : ℕ) : Submodule ℝ (M → E' [⋀^Fin k]→L[ℝ] E) :=
  Submodule.span ℝ {σ | IsSmoothForm I' σ ∧ twistedDiff I I' A σ = 0}

/-- The `d_A`-exact `k`-forms `d_A η`, `η` smooth; none in degree 0.
See more: ohtsuki-problems-invariants, §7.2, unnumbered.
Catalogue: qt-con-de-rham-complex-twisted-by-a-flat-connection. -/
def twistedCoboundaries : (k : ℕ) → Submodule ℝ (M → E' [⋀^Fin k]→L[ℝ] E)
  | 0 => ⊥
  | _ + 1 => Submodule.span ℝ (twistedDiff I I' A '' {η | IsSmoothForm I' η})

/-- The twisted de Rham cohomology `H^k(M, d_A)` of a smooth flat connection `A` on the trivial
`G`-bundle, a `𝔤`-valued 1-form: the real vector space of the smooth `𝔤`-valued `k`-forms `η`
with `d_A η = 0` modulo the forms `d_A ζ`, `ζ` smooth of degree `k - 1`, where
`d_A η = dη + [A ∧ η]`.

See more: ohtsuki-problems-invariants p.103
Convention: `A` is any family of linear maps `T_x M → 𝔤`: the source's notion at smooth flat `A`, elsewhere a stated default, the closed forms modulo those exact forms that are closed; `G` is a finite-dimensional Lie group; `d` and the bracket carry no factorial factors.
Catalogue: qt-con-de-rham-complex-twisted-by-a-flat-connection. -/
abbrev twistedCohomology (k : ℕ) : Type _ :=
  twistedCocycles I I' A k ⧸
    (twistedCoboundaries I I' A k).comap (twistedCocycles I I' A k).subtype

/-- The line `⨂_{i ≤ dim M} (det H^i(M, d_A))^{(-1)^i}` in which `τ_M(A)` lives, for compact
`M`, with `det V = Module.detLine ℝ V = ⋀^{dim V} V` (`dim = h^i_A`), exponent `-1` the
dual. The torsion `τ_M(A)` itself, its square root and the Poincaré-duality form
`det H^0^{⊗2} ⊗ (det H^1)^*` are not defined here: they need the determinant line of a based
complex and cellular cochains with local coefficients.
See more: ohtsuki-problems-invariants, §7.2, unnumbered.
Catalogue: qt-con-reidemeister-torsion. -/
def torsionLine [CompactSpace M] : Type _ :=
  (⨂[ℝ] i : {i : Fin (Module.finrank ℝ E' + 1) // Even (i : ℕ)},
    Module.detLine ℝ (twistedCohomology I I' A i.1)) ⊗[ℝ]
  Module.Dual ℝ (⨂[ℝ] i : {i : Fin (Module.finrank ℝ E' + 1) // ¬ Even (i : ℕ)},
    Module.detLine ℝ (twistedCohomology I I' A i.1))

/-- The additive group of the torsion line, from that of the tensor product.
See more: ohtsuki-problems-invariants, §7.2, unnumbered.
Catalogue: qt-con-reidemeister-torsion. -/
instance [CompactSpace M] : AddCommGroup (torsionLine I I' A) :=
  @TensorProduct.addCommGroup ℝ _ _ _ PiTensorProduct.instAddCommGroup _ _ _

/-- The real vector space structure of the torsion line, from that of the tensor product.
See more: ohtsuki-problems-invariants, §7.2, unnumbered.
Catalogue: qt-con-reidemeister-torsion. -/
instance [CompactSpace M] : Module ℝ (torsionLine I I' A) :=
  inferInstanceAs (Module ℝ (_ ⊗[ℝ] _))

/-- A path `A_t` of connections from the trivial connection `A_0 = 0` to a flat connection
`A_1 = A`: each `A_t` is a smooth 1-form, and `t ↦ A_t` is continuous, jointly in `(t, y)` in
every chart. The spectral-flow invariant `I_A` of the odd signature operator along such a path
is not defined here (no Hodge star or `L²` completion of forms).
See more: ohtsuki-problems-invariants, §7.2, unnumbered.
Catalogue: qt-con-spectral-flow. -/
structure ConnectionPath [LieGroup I ∞ G] where
  /-- The connection `A_t`. -/
  toFun : unitInterval → ∀ x : M, TangentSpace I' x →L[ℝ] GroupLieAlgebra I G
  source : toFun 0 = 0
  target : toFun 1 = A
  isSmoothForm (t : unitInterval) : IsSmoothForm I' fun x ↦
    ContinuousAlternatingMap.ofSubsingleton ℝ E' E (0 : Fin 1) (toFun t x : E' →L[ℝ] E)
  continuousOn (x : M) : ContinuousOn (fun p : unitInterval × E' ↦ formInChartFin I'
      (fun y ↦ ContinuousAlternatingMap.ofSubsingleton ℝ E' E (0 : Fin 1)
        (toFun p.1 y : E' →L[ℝ] E)) x p.2)
    (univ ×ˢ (extChartAt I' x).target)
  isFlatConnection_target : IsSmoothForm I' (fun x ↦
      ContinuousAlternatingMap.ofSubsingleton ℝ E' E (0 : Fin 1) (A x : E' →L[ℝ] E)) ∧
    ∀ x v w, curvatureForm I I' A x v w = 0

end LieGroup
