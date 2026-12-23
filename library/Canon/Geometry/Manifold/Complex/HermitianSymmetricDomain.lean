import Canon.Geometry.Manifold.Complex.SymmetricDomain
import Canon.Geometry.Manifold.Hermitian.Basic
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Hausdorff

open Bundle Set MeasureTheory TopologicalSpace ComplexManifold
open scoped Manifold ContDiff ComplexConjugate

universe u v

section Domain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-- A *domain* in `E ≅ ℂⁿ`: a nonempty, open and connected subset `D ⊆ E`.
See more: Clay Math. Proc. 4 (Harmonic Analysis, the Trace Formula and Shimura Varieties), p. 271,
prose.
Original citation: Milne, Modular Functions and Modular Forms.
See more: Viviani, A tour on Hermitian symmetric manifolds, arXiv:1310.3665, Definition 2.23; Theorem
2.30; Gallier, The Classification Theorem for Compact Surfaces And A Detour On Fractals,
arXiv:0805.0562.
Catalogue: nt-def-domain-in-c-n. -/
def IsComplexDomain (D : Set E) : Prop :=
  IsOpen D ∧ IsConnected D

end Domain

section Hermitian

variable (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  (M : Type v) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

/-- An *irreducible hermitian symmetric space*: a hermitian symmetric space `M` of positive
dimension that does not split as a product, i.e. there is no biholomorphism `h : M ≃ M₁ × M₂`
onto a product of hermitian symmetric spaces of positive dimensions `n₁ + n₂ = dim M` carrying
`g` to `g₁ ⊕ g₂`.
See more: Clay Math. Proc. 4 (Harmonic Analysis, the Trace Formula and Shimura Varieties), p. 271,
prose.
See more: Milne, Introduction to Shimura varieties, p. 10, prose.
Catalogue: nt-def-irreducible-hermitian-symmetric-space. -/
def IsIrreducibleHermitianSymmetricSpace : Prop :=
  0 < Module.finrank ℂ E ∧ IsHermitianSymmetricSpace E M ∧
    ¬ ∃ (E₁ E₂ : Type u) (_ : NormedAddCommGroup E₁) (_ : NormedAddCommGroup E₂)
      (_ : NormedSpace ℂ E₁) (_ : NormedSpace ℂ E₂) (_ : FiniteDimensional ℂ E₁)
      (_ : FiniteDimensional ℂ E₂) (M₁ M₂ : Type v) (_ : TopologicalSpace M₁)
      (_ : TopologicalSpace M₂) (_ : ChartedSpace E₁ M₁) (_ : ChartedSpace E₂ M₂)
      (_ : IsManifold 𝓘(ℝ, E₁) ∞ M₁) (_ : IsManifold 𝓘(ℝ, E₂) ∞ M₂)
      (_ : RiemannianBundle (fun x : M₁ ↦ TangentSpace 𝓘(ℝ, E₁) x))
      (_ : RiemannianBundle (fun x : M₂ ↦ TangentSpace 𝓘(ℝ, E₂) x)) (h : M ≃ M₁ × M₂),
      0 < Module.finrank ℂ E₁ ∧ 0 < Module.finrank ℂ E₂ ∧
      Module.finrank ℂ E₁ + Module.finrank ℂ E₂ = Module.finrank ℂ E ∧
      IsHermitianSymmetricSpace E₁ M₁ ∧ IsHermitianSymmetricSpace E₂ M₂ ∧
      MDifferentiable 𝓘(ℂ, E) (𝓘(ℂ, E₁).prod 𝓘(ℂ, E₂)) h ∧
      MDifferentiable (𝓘(ℂ, E₁).prod 𝓘(ℂ, E₂)) 𝓘(ℂ, E) h.symm ∧
      ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
        (RiemannianBundle.g (E := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)).inner x v w =
          (RiemannianBundle.g (E := fun y : M₁ ↦ TangentSpace 𝓘(ℝ, E₁) y)).inner (h x).1
              (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E₁) (fun y ↦ (h y).1) x v)
              (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E₁) (fun y ↦ (h y).1) x w) +
            (RiemannianBundle.g (E := fun y : M₂ ↦ TangentSpace 𝓘(ℝ, E₂) y)).inner (h x).2
              (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E₂) (fun y ↦ (h y).2) x v)
              (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E₂) (fun y ↦ (h y).2) x w)

/-- A *hermitian symmetric domain*: a hermitian symmetric space `(M, g)` of noncompact type,
realised as one whose complex manifold is biholomorphic to a bounded symmetric domain `D ⊆ E`: a
homeomorphism `e : M ≅ D` with `e` and `e⁻¹` holomorphic. For example `ℍ₁`, which the Cayley
transform carries to the unit disc, and the Siegel upper half space `ℍ_g`.
See more: Clay Math. Proc. 4 (Harmonic Analysis, the Trace Formula and Shimura Varieties), p. 271,
prose.
See more: Milne, Introduction to Shimura varieties, p. 10, prose.
Original citation: Milne, Modular Functions and Modular Forms.
See more: Viviani, A tour on Hermitian symmetric manifolds, arXiv:1310.3665, Definition 2.23; Theorem
2.30; Gallier, The Classification Theorem for Compact Surfaces And A Detour On Fractals,
arXiv:0805.0562.
Catalogue: nt-def-hermitian-symmetric-domain. -/
def IsHermitianSymmetricDomain : Prop :=
  IsHermitianSymmetricSpace E M ∧ ∃ e : OpenPartialHomeomorph M E, e.source = univ ∧
    MDifferentiableOn 𝓘(ℂ, E) 𝓘(ℂ, E) e univ ∧ MDifferentiableOn 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm e.target ∧
    IsBoundedSymmetricDomain e.target

end Hermitian

section Bergman

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [MeasurableSpace E]

/-- `K` is a *Bergman kernel* of `D ⊆ E` for the measure `μ` (`dv`): with `H(D)` the space of
holomorphic `f : D → ℂ` that are square-integrable, `(f|g) = ∫_D f ḡ dv`, (a) `z ↦ K(z, ζ)` lies
in `H(D)` for each `ζ ∈ D`, (b) a conjugate-symmetry condition relates `K(z, ζ)` and
`K(ζ, z)`, and (c) `K` has the reproducing property, expressing `f(z)` as an inner product of
`f` with `K(·, z)`, for all `f ∈ H(D)` and `z ∈ D`. Only the values on `D × D` are constrained.
See more: Clay Math. Proc. 4 (Harmonic Analysis, the Trace Formula and Shimura Varieties),
p. 271-272, within proof of Theorem 1.3.
Catalogue: nt-con-bergman-kernel. -/
structure IsBergmanKernel (μ : Measure E) (D : Set E) (K : E → E → ℂ) : Prop where
  /-- (a) `z ↦ K(z, ζ)` is holomorphic on `D`. -/
  differentiableOn_left : ∀ ζ ∈ D, DifferentiableOn ℂ (fun z ↦ K z ζ) D
  /-- (a) `z ↦ K(z, ζ)` is square-integrable on `D`. -/
  memLp_left : ∀ ζ ∈ D, MemLp (fun z ↦ K z ζ) 2 (μ.restrict D)
  /-- (b) `K(z, ζ) = conj K(ζ, z)`. -/
  eq_conj : ∀ z ∈ D, ∀ ζ ∈ D, K z ζ = conj (K ζ z)
  /-- (c) the reproducing property on `H(D)`. -/
  reproducing : ∀ f : E → ℂ, DifferentiableOn ℂ f D → MemLp f 2 (μ.restrict D) →
    ∀ z ∈ D, f z = ∫ ζ in D, K z ζ * f ζ ∂μ

/-- The *Bergman kernel* `K : D × D → ℂ` of `D` for the measure `μ`: the unique function with
properties (a)–(c) of `IsBergmanKernel`, equal to `Σ_m e_m(z) conj(e_m(ζ))` for a complete
orthonormal set `(e_m)` of `H(D)`. It is `0` when no such function exists.
See more: Clay Math. Proc. 4 (Harmonic Analysis, the Trace Formula and Shimura Varieties), p. 271-272,
within proof of Theorem 1.3.
Catalogue: nt-con-bergman-kernel. -/
noncomputable def bergmanKernel (μ : Measure E) (D : Set E) : E → E → ℂ :=
  open Classical in if h : ∃ K, IsBergmanKernel μ D K then h.choose else 0

end Bergman

namespace Manifold

/-- `Γ\M` *has finite volume*, for a group `Γ` of permutations of a riemannian manifold `M` of
dimension `d` (a discrete group of holomorphic isometries of a hermitian symmetric domain in the
sources): some fundamental domain `F` of `Γ` has finite volume `∫_F Ω < ∞`, the volume being the
Hausdorff measure `μH[d]` of the riemannian distance.
See more: Clay Math. Proc. 4 (Harmonic Analysis, the Trace Formula and Shimura Varieties), §3,
Subgroups of finite covolume, unnumbered, p. 287.
See more: Milne, Introduction to Shimura varieties, p. 32-33, prose, unnumbered.
Catalogue: nt-def-d-has-finite-volume. -/
def HasFiniteVolumeQuotient {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [EMetricSpace M] [ChartedSpace H M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
    (Γ : Subgroup (Equiv.Perm M)) : Prop :=
  ∃ F : Set M, IsFundamentalDomain Γ F μH[Module.finrank ℝ E] ∧ μH[Module.finrank ℝ E] F < ⊤

end Manifold
