import Canon.Gauge.ChernSimonsActionAtLevel
import Canon.Gauge.HolonomyRepresentation
import Canon.Geometry.Manifold.ChernSimons.Action
import Canon.Skein.FramedLinks
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Probability.Kernel.Defs

open MeasureTheory Complex
open scoped Manifold ContDiff Real Matrix.Norms.L2Operator

noncomputable section
universe u

namespace ChernSimons
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- Path-integral measures on the fields `F` of `X` conditioned on the boundary value `r A = α`:
`DA α` lives on `F_X(α) = r⁻¹{α}`.
Abstract form, as for a general path integral: `F`, `Fb` and `r` are free (any measurable spaces,
any map), and no manifold `X` appears.
`DA` is data. Against `DA α` a non-integrable
integrand gives the value `0` in `relativePathIntegral`. `kernel` is a `Kernel`, a measurable
family of measures on `F` indexed by `Fb`; it is not asked to be a probability kernel.
The source constructs no measure (p. 6). Measurability in α is this library's addition.
The zero kernel is a term.
See more: freed-remarks-chern-simons, §2, printed p. 8, unnumbered (the abstraction of (2.4))
Catalogue: qt-con-chern-simons-path-integral-on-a-manifold-with-boundary-as-a. -/
structure BoundaryPathMeasure {F Fb : Type*} [MeasurableSpace F] [MeasurableSpace Fb]
    (r : F → Fb) where
  kernel : ProbabilityTheory.Kernel Fb F
  support (α : Fb) : kernel α (r ⁻¹' {α})ᶜ = 0

/-- The relative path integral `F_k(X)(α) = ∫_{F_X(α)} e^{ikS(A)} dA`, a function of the boundary
value `α ∈ F_∂X`, for the action `S` on the fields of `X`.
Abstract form, as for a general path integral: `F`, `Fb`, `r` and `S` are free (any measurable
spaces, any map, any `S : F → ℂ`), and no manifold `X` appears.
`DA` is data. Where `A ↦ e^{ikS(A)}` is not integrable against `DA α` the value is `0` (the
Bochner integral's convention, not a value the source prints).
The source constructs no measure (p. 6). Measurability in α is this library's addition.
The zero kernel is a term.
See more: freed-remarks-chern-simons, §2, printed p. 8, unnumbered (the abstraction of (2.4))
Catalogue: qt-con-chern-simons-path-integral-on-a-manifold-with-boundary-as-a. -/
def relativePathIntegral {F Fb : Type*} [MeasurableSpace F] [MeasurableSpace Fb] (r : F → Fb)
    (S : F → ℂ) (k : ℤ) (DA : BoundaryPathMeasure r) (α : Fb) : ℂ :=
  ∫ A, exp (I * k * S A) ∂DA.kernel α

variable (M) in
/-- A framed oriented link in the three-manifold `M`: a link of `r` smooth closed curves, each
oriented by its parametrisation of period `1`, with a framing given as a band along every curve.
The bands are an embedding of `r` annuli `S¹ × [0, 1]` that extends to an embedding of solid
tori, and the point `(e^{2πit}, 1/2)` of the `i`-th annulus is the point at time `t` of the
`i`-th curve, so that the curves are the cores of their bands.

See more: freed-remarks-chern-simons p.7
Convention: the framing of the normal bundle is given by bands with the curves as cores, continuous and extending to solid tori; the band is data, so two framed links with equal curves and isotopic bands are different terms; `M` is any smooth three-manifold. -/
structure FramedLink [IsManifold (𝓡 3) ∞ M] (r : ℕ) extends Link M r where
  /-- The framing annuli. -/
  annuli : Canon.Skein.FramedLink M (∅ : Set M)
  /-- There is one annulus for each component. -/
  card_eq : annuli.n = r
  /-- The core of the `i`-th annulus is the `i`-th component. -/
  core_eq (i : Fin r) (t : ℝ) : annuli.toFun (Fin.cast card_eq.symm i, Circle.exp (2 * π * t),
    (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval)) = (component i).toFun t

/-- The complex number `w` is the integrand `e^{ikS(A)} ∏ᵢ χᵢ(Hol_{Cᵢ} A)` of Witten's formal
path integral `F_k(M, L)` at the connection `A` on the trivial `SU(n)`-bundle over the closed
oriented three-manifold `M`, for the framed link `L` with components `Cᵢ` and the integer level
`k`.  Here `S(A) = (1 / (4π)) ∫_M trace (A ∧ dA + (2/3) A ∧ A ∧ A)`, the trace being that of
`n × n` matrices, the holonomy `g i` of `A` around `Cᵢ` is `P exp ∮ A`
once around the oriented curve, and `χᵢ` is the character of the representation `ρ i` of
`SU(n)`, attached to the `i`-th component.

The path integral itself, the integral of this integrand over the gauge classes of connections,
is not defined: no measure on them is constructed, and none is taken here.  The integrand does
not depend on the framing of `L`.

See more: freed-remarks-chern-simons p.7
Convention: this is the integrand only, not the formal integral; holonomy `P exp ∮ A`, so `k' = k A(C')`; representations are homomorphisms into matrices, continuity not asked; any `n`, the group being trivial for `n ≤ 1`; framing unused. -/
def FramedLink.IsWittenIntegrand [CompactSpace M] [T2Space M] (o : Manifold.Orientation (𝓡 3) M)
    (k : ℤ) {r n : ℕ} (L : FramedLink M r) {d : Fin r → ℕ}
    (ρ : ∀ i, Matrix.specialUnitaryGroup (Fin n) ℂ →* Matrix (Fin (d i)) (Fin (d i)) ℂ)
    (A : Gauge.Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin n) ℂ)) (w : ℂ) : Prop :=
  ∃ g : Fin r → Matrix.specialUnitaryGroup (Fin n) ℂ,
    (∀ i, A.HasHolonomyAlong (L.component i).toFun (g i : Matrix (Fin n) (Fin n) ℂ)) ∧
      w = exp (I * k * Gauge.chernSimonsActionAtLevel o 1 A) * ∏ i, (ρ i (g i)).trace

end ChernSimons
