/-
The formulas of Kirk and Klassen for Chern–Simons invariants along paths of representations of
knot exteriors.
-/
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Canon.Analysis.PiecewiseContDiff
import Canon.Gauge.ChernSimonsInvariantOfRepresentation
import Canon.Gauge.KirkKlassen.NormalForm
import Canon.GukovManolescu.KnotSurgery
import Canon.Knot.Framing
import Canon.Knot.Tube
import Canon.Manifold.Orientation.Sphere
import Canon.Manifold3.OrientedSurgery

/-!
# The Chern–Simons formulas of Kirk and Klassen

For a knot exterior `X`, oriented from the ambient manifold, the boundary torus carries the
boundary orientation, outward normal first.  For a tube `T` of the knot that preserves orientation
the meridian `θ ↦ T (0, e^{iθ})` and the *reversed* parallel `t ↦ T (-t, 1)` then have
intersection number `+1` on the boundary torus: the pair `(meridian, parallel)` is positive on
the boundary of the solid torus and negative on that of the exterior.  These two curves are
`μ` and `λ` below, written `m` and `l`.

* `Gauge.chernSimonsInvariant_sub_eq_neg_two_integral`: the path formula for `SU(2)`
  representations that kill the meridian at the ends;
* `Gauge.chernSimons_sub_eq_integral_of_normalForm`: the variation formula for paths of flat
  `SL(2, ℂ)` connections in normal form near the boundary of a knot exterior;
* `Gauge.chernSimonsInvariant_eq_of_dehnFilling`: the invariants of Dehn fillings.
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator

open Set

noncomputable section

namespace Gauge

/-- **The path formula of Kirk and Klassen for `SU(2)`.**  Let `Y` be a closed connected oriented
3-manifold, `K` a knot in it, `T` a tube of `K` that preserves orientation, `M = T.exterior`, and
`m`, `l` the loops `s ↦ T (0, e^{2πis})` and `s ↦ T (-2πs, 1)` at `x₀ = T (0, 1)`: a meridian and
a longitude of intersection number `+1` for the boundary orientation.  Then

* `M` and the closed solid torus of `T` make up `Y`, and a homomorphism of `π₁(M)` to `SU(2)`
  that kills `m` factors through `π₁(Y)`;
* every representation of `π₁(Y)` in `SU(2)` has exactly one Chern–Simons invariant in `ℝ / ℤ`;
* if `ρ t`, `t ∈ [0, 1]`, is a continuous family of representations of `π₁(M)`, `α` and `β` are
  piecewise `C¹`, at each `t` one element of `SU(2)` conjugates `ρ t m` and `ρ t l` to the diagonal
  matrices with the upper entries `e^{2πiα(t)}` and `e^{2πiβ(t)}`, and `ρ 0`, `ρ 1` kill `m`, then
  the invariants of the representations of `π₁(Y)` they define satisfy
  `cs(ρ 1) - cs(ρ 0) = -2 ∫ β α'` in `ℝ / ℤ`.

Catalogue: qt-thm-w-kirkklassen-path-formula-for-su-2-chernsimons-in

Convention: every pair `(μ, λ)` of the source is, up to isotopy, that of some tube, with any framing; the derivative `α'` is taken with `deriv`, defined outside the finitely many points of division.
First proved or stated (we believe): Kirk–Klassen (1990), Chern–Simons invariants of 3-manifolds and representation spaces of knot groups. -/
theorem chernSimonsInvariant_sub_eq_neg_two_integral
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    (oY : Manifold.Orientation (𝓡 3) Y) (K : Knot.Link (𝓡 3) Y 1) (T : Knot.Tube K)
    (hT : T.PreservesOrientation oY) (x₀ : T.exterior) (hx₀ : (x₀ : Y) = T 0 (0, 1))
    (m l : Path x₀ x₀)
    (hm : ∀ s : unitInterval,
      (m s : Y) = T 0 (0, Complex.exp (2 * Real.pi * (s : ℝ) * Complex.I)))
    (hl : ∀ s : unitInterval, (l s : Y) = T 0 (-(2 * Real.pi * (s : ℝ)), 1))
    (incl : C(T.exterior, Y)) (hincl : ∀ x, incl x = x) :
    T.exterior ∪ T 0 '' (univ ×ˢ Metric.closedBall (0 : ℂ) 1) = univ ∧
    (∀ σ : FundamentalGroup T.exterior x₀ →* Matrix.specialUnitaryGroup (Fin 2) ℂ,
      σ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk m)) = 1 →
        ∃ σY : FundamentalGroup Y (incl x₀) →* Matrix.specialUnitaryGroup (Fin 2) ℂ,
          σY.comp (FundamentalGroup.map incl x₀) = σ) ∧
    (∀ σY : FundamentalGroup Y (incl x₀) →* Matrix.specialUnitaryGroup (Fin 2) ℂ,
      ∃! c, IsChernSimonsInvariant oY σY c) ∧
    ∀ (ρ : ℝ → FundamentalGroup T.exterior x₀ →* Matrix.specialUnitaryGroup (Fin 2) ℂ)
      (α β : ℝ → ℝ),
      (∀ γ, ContinuousOn (fun t => ρ t γ) (Icc 0 1)) →
      IsPiecewiseContDiffOn α 0 1 → IsPiecewiseContDiffOn β 0 1 →
      (∀ t ∈ Icc (0 : ℝ) 1, ∃ g : Matrix.specialUnitaryGroup (Fin 2) ℂ,
        ((g * ρ t (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk m)) * g⁻¹ :
            Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
          Matrix.diagonal ![Complex.exp (2 * Real.pi * Complex.I * α t),
            Complex.exp (-(2 * Real.pi * Complex.I * α t))] ∧
        ((g * ρ t (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) * g⁻¹ :
            Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
          Matrix.diagonal ![Complex.exp (2 * Real.pi * Complex.I * β t),
            Complex.exp (-(2 * Real.pi * Complex.I * β t))]) →
      ρ 0 (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk m)) = 1 →
      ρ 1 (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk m)) = 1 →
      ∀ (ρ₀ ρ₁ : FundamentalGroup Y (incl x₀) →* Matrix.specialUnitaryGroup (Fin 2) ℂ)
        (c₀ c₁ : AddCircle (1 : ℝ)),
        ρ₀.comp (FundamentalGroup.map incl x₀) = ρ 0 →
        ρ₁.comp (FundamentalGroup.map incl x₀) = ρ 1 →
        IsChernSimonsInvariant oY ρ₀ c₀ → IsChernSimonsInvariant oY ρ₁ c₁ →
          c₁ - c₀ = ((-2 * ∫ t in (0 : ℝ)..1, β t * deriv α t : ℝ) : AddCircle (1 : ℝ)) :=
  sorry

/-- **The variation formula of Kirk and Klassen.**  Let `T` be an orientation-preserving tube of a
knot `K` in `S³`, `ι` a smooth embedding of the manifold with boundary `M` onto the exterior,
orientation-preserving, and `c` collar coordinates `(x, y, r)` of the boundary in which the
meridian `μ` is the `x`-circle and the longitude `λ`, of intersection number `+1` with it, the
`y`-circle.  Let `A t`, `t ∈ [0, 1]`, be a smooth family of flat `SL(2, ℂ)` connections on `M`,
each in normal form with parameters `(α(t), β(t))`, for smooth complex functions `α`, `β`.  Then

* the holonomies of `A t` around `μ`, `λ` and the reversed longitude `-λ`, which runs along the
  knot, are together conjugate to the diagonal matrices with upper entries `m = e^{2πiα(t)}`,
  `e^{2πiβ(t)}` and `l = e^{-2πiβ(t)}`;
* `CS(A 1) - CS(A 0) = -2 ∫ β α' + α(1) β(1) - α(0) β(0)`, which is `-2 ∫ β α'` when
  `α(0) β(0) = α(1) β(1)`.

The change of the volume is a theorem of its own, `volume_sub_eq_integral_of_normalForm`.

Catalogue: qt-thm-w-kirkklassen-variation-formula-for-paths-of-flat

First proved or stated (we believe): Kirk–Klassen (1993), Chern–Simons invariants of 3-manifolds decomposed along tori and the circle bundle over the representation space of T².
See more: gukov-a-polynomial p.39

Convention: any framing of the longitude; `dx ∧ dy` is positive, as `μ · λ = +1`; a smooth family is a smooth one-form on `[0, 1] × M`. -/
theorem chernSimons_sub_eq_integral_of_normalForm
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (T : Knot.Tube K)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3))
    {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (oM : Manifold.Orientation (𝓡∂ 3) M)
    (ι : M → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hι : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ ι) (hιe : Topology.IsEmbedding ι)
    (hιr : Set.range ι = T.exterior) (hιo : oM.Preserves (Manifold.sphereOrientation 3) ι)
    (c : (ℝ × ℝ) × Icc (0 : ℝ) 1 → M) (hcollar : T.IsPeripheralCollar (𝓡∂ 3) ι c)
    (α β : ℝ → ℂ) (hα : ContDiffOn ℝ ∞ α (Icc 0 1)) (hβ : ContDiffOn ℝ ∞ β (Icc 0 1))
    (A : Icc (0 : ℝ) 1 →
      Connection (𝓡∂ 3) M (MonoidHom.mker (Matrix.detMonoidHom : Matrix (Fin 2) (Fin 2) ℂ →* ℂ)))
    (hA : Manifold.IsSmoothForm ((𝓡∂ 1).prod (𝓡∂ 3))
      (fun p : Icc (0 : ℝ) 1 × M => (A p.1 p.2).compContinuousLinearMap
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 3)))))
    (hflat : ∀ t, (A t).IsFlat)
    (hnormal : ∀ t : Icc (0 : ℝ) 1, (A t).IsInNormalForm c (α t) (β t)) :
    let diag : ℂ → Matrix (Fin 2) (Fin 2) ℂ :=
      fun z => Matrix.diagonal ![Complex.exp z, Complex.exp (-z)]
    (∀ t : Icc (0 : ℝ) 1, ∃ g : GL (Fin 2) ℂ,
      (A t).HasHolonomyAlong (fun s => c ((s, 0), 0))
        (g.1 * diag (2 * Real.pi * Complex.I * α t) * g⁻¹.1) ∧
      (A t).HasHolonomyAlong (fun s => c ((0, s), 0))
        (g.1 * diag (2 * Real.pi * Complex.I * β t) * g⁻¹.1)) ∧
    (∀ x₀ : M, ∃ ρ : Icc (0 : ℝ) 1 → FundamentalGroup M x₀ →*
        MonoidHom.mker (Matrix.detMonoidHom : Matrix (Fin 2) (Fin 2) ℂ →* ℂ),
      (∀ t, (A t).HasHolonomy x₀ (ρ t)) ∧ ∀ γ, Continuous fun t => ρ t γ) ∧
    chernSimons oM (A 1) - chernSimons oM (A 0) =
      -2 * (∫ t in (0 : ℝ)..1, β t * deriv α t) + α 1 * β 1 - α 0 * β 0 ∧
    (α 0 * β 0 = α 1 * β 1 → chernSimons oM (A 1) - chernSimons oM (A 0) =
      -2 * ∫ t in (0 : ℝ)..1, β t * deriv α t) :=
  sorry

/-- **The formula of Kirk and Klassen for Dehn fillings.**  Let `T` be an orientation-preserving,
zero-framed tube of a knot `K` in `S³`, with exterior `X`, meridian `μ` and Seifert longitude `λ`
of intersection number `+1` for the boundary orientation, so `λ` is the reversed parallel.  Let
`p`, `q`, `r`, `s` be integers with `ps - qr = 1` and `j : X → M` the inclusion of `X` into the
closed oriented manifold `M` in which `p μ + q λ` bounds a meridian disc of the filling torus.
Then `π₁(M)` is the quotient of `π₁(X)` by the normal closure of `μ^p λ^q`; every representation
of `π₁(M)` in `SU(2)` has exactly one Chern–Simons invariant; and if `ρ t` is a continuous path of
representations of `π₁(X)` from the trivial one, diagonalised on `μ`, `λ` by a continuous path in
`SU(2)` with angles `α`, `β` piecewise `C¹` that vanish at `0`, and `ρ 1` kills `μ^p λ^q`, then
`p α(1) + q β(1)` is an integer, `ρ 1` induces a representation of `π₁(M)`, and its invariant is
`-2 ∫ β α' + α(1) β(1) - (p α(1) + q β(1)) (r α(1) + s β(1))` modulo `ℤ`, the last two terms
being `-pr α(1)² - 2qr α(1) β(1) - qs β(1)²`.

Catalogue: qt-thm-w-kirkklassen-formula-for-chernsimons-invariants-o

Convention: in the usual coefficients, in which meridian and parallel link positively, the filling is the surgery `-p/q` (`GukovManolescu.IsKnotSurgery` with `p` and `-q`), since the boundary orientation of the exterior reverses the longitude.
First proved or stated (we believe): Kirk, Klassen (1990), Chern–Simons invariants of 3-manifolds and representation spaces of knot groups; Andersen, Hansen (2006), Asymptotics of the quantum invariants for surgeries on the figure 8 knot (source for the sign). -/
theorem chernSimonsInvariant_eq_of_dehnFilling
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (T : Knot.Tube K)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) (hT₀ : T.IsZeroFramed)
    (x₀ : T.exterior)
    (hx₀ : (x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = T 0 (0, 1))
    (m l : Path x₀ x₀)
    (hm : ∀ u : unitInterval, (m u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      T 0 (0, Complex.exp (2 * Real.pi * (u : ℝ) * Complex.I)))
    (hl : ∀ u : unitInterval, (l u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      T 0 (-(2 * Real.pi * (u : ℝ)), 1))
    (p q r s : ℤ) (hpq : p * s - q * r = 1)
    {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (oM : Manifold.Orientation (𝓡 3) M) (ψ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M)
    (hψ : GukovManolescu.IsKnotSurgery K p (-q) oM ψ)
    (j : C(T.exterior, M)) (hj : ∀ x, j x = ψ x) :
    (Function.Surjective (FundamentalGroup.map j x₀) ∧
      (FundamentalGroup.map j x₀).ker = Subgroup.normalClosure
        {FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk m) ^ p *
          FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l) ^ q}) ∧
    (∀ σ : FundamentalGroup M (j x₀) →* Matrix.specialUnitaryGroup (Fin 2) ℂ,
      ∃! c, IsChernSimonsInvariant oM σ c) ∧
    ∀ (ρ : ℝ → FundamentalGroup T.exterior x₀ →* Matrix.specialUnitaryGroup (Fin 2) ℂ)
      (α β : ℝ → ℝ) (g : ℝ → Matrix.specialUnitaryGroup (Fin 2) ℂ),
      (∀ γ, ContinuousOn (fun t => ρ t γ) (Icc 0 1)) → ρ 0 = 1 → ContinuousOn g (Icc 0 1) →
      IsPiecewiseContDiffOn α 0 1 → IsPiecewiseContDiffOn β 0 1 → α 0 = 0 → β 0 = 0 →
      (∀ t ∈ Icc (0 : ℝ) 1,
        ((g t * ρ t (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk m)) * (g t)⁻¹ :
            Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
          Matrix.diagonal ![Complex.exp (2 * Real.pi * Complex.I * α t),
            Complex.exp (-(2 * Real.pi * Complex.I * α t))] ∧
        ((g t * ρ t (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) * (g t)⁻¹ :
            Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
          Matrix.diagonal ![Complex.exp (2 * Real.pi * Complex.I * β t),
            Complex.exp (-(2 * Real.pi * Complex.I * β t))]) →
      ρ 1 (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk m)) ^ p *
        ρ 1 (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) ^ q = 1 →
      (∃ k : ℤ, p * α 1 + q * β 1 = k) ∧
      α 1 * β 1 - (p * α 1 + q * β 1) * (r * α 1 + s * β 1) =
        -(p * r * α 1 ^ 2) - 2 * q * r * α 1 * β 1 - q * s * β 1 ^ 2 ∧
      ∃ ρ' : FundamentalGroup M (j x₀) →* Matrix.specialUnitaryGroup (Fin 2) ℂ,
        ρ'.comp (FundamentalGroup.map j x₀) = ρ 1 ∧
        ∀ c, IsChernSimonsInvariant oM ρ' c →
          c = (((-2 * ∫ t in (0 : ℝ)..1, β t * deriv α t) + α 1 * β 1 -
            (p * α 1 + q * β 1) * (r * α 1 + s * β 1) : ℝ) : AddCircle (1 : ℝ)) :=
  sorry

end Gauge
