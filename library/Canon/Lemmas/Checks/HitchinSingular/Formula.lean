/-
Hitchin's explicit formula on the irreducible locus of a moduli space.
-/
import Canon.QuantumRep.SUn.Representation

/-!
# Hitchin's formula on the irreducible locus

The irreducible locus of a moduli space is a manifold with Kähler structures, also where the moduli
space has singular points.  Hitchin's explicit formula has a meaning on it, except that its
potentials are not normalised by their averages: they are functions with the given Ricci forms, and
the formula changes by numbers if constants are added to them.

## Main definitions and results

* `HitchinSingular.SolvesRicciEquation`: the equation of the potentials.
* `HitchinSingular.IsFormulaOperator`: the operators `u_{G(v)}` for given metrics and potentials.
* `HitchinSingular.hasExplicitFormula_iff_isFormulaOperator`: these are the operators of Hitchin's
  explicit formula if the potentials have average zero.
* `HitchinSingular.HasFormula`: the operators `u_{G(v)}` on the irreducible locus.
-/

open Bundle FlatConnection MeasureTheory QuantumRep.SUn
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace HitchinSingular

section Potential

variable {D : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin D)) M]
  [IsManifold (𝓡 D) ∞ M]
  (γ : ContMDiffRiemannianMetric (𝓡 D) ∞ (EuclideanSpace ℝ (Fin D))
    (fun x : M => TangentSpace (𝓡 D) x))

/-- The smooth function `F` satisfies `Ric = 2nη + 2√-1∂∂̄F` on the Kähler manifold `(M, J, η)` with
the metric `γ`.  On a compact manifold the solution of average zero is the Ricci potential; in
general only the constants can be added to a solution. -/
def SolvesRicciEquation (J : Π x : M, TangentSpace (𝓡 D) x →L[ℝ] TangentSpace (𝓡 D) x)
    (η : M → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ) (n : ℕ) (F : M → ℝ) : Prop :=
  ContMDiff (𝓡 D) 𝓘(ℝ) ∞ F ∧ ∀ x X Y, η x X Y = γ.inner x X (J x Y) ∧
    Riemannian.ricciTensor γ x X (J x Y) = 2 * n * η x X Y + Manifold.extDeriv (𝓡 D)
      (fun y => ContinuousAlternatingMap.ofSubsingleton ℝ _ ℝ (0 : Fin 1)
        (-(mfderiv (𝓡 D) 𝓘(ℝ) F y).comp (J y))) x ![X, Y]

/-- The Ricci potential is the solution of average zero. -/
theorem isKahlerPotential_iff_solvesRicciEquation [MeasurableSpace M] [BorelSpace M]
    {J : Π x : M, TangentSpace (𝓡 D) x →L[ℝ] TangentSpace (𝓡 D) x}
    {η : M → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ} {n : ℕ} {F : M → ℝ} :
    IsKahlerPotential γ J η n F ↔ SolvesRicciEquation γ J η n F ∧
      Integrable F (Riemannian.volumeMeasure γ) ∧ ∫ x, F x ∂(Riemannian.volumeMeasure γ) = 0 :=
  ⟨fun h => ⟨⟨h.1, h.2.2.2⟩, h.2.1, h.2.2.1⟩, fun h => ⟨h.1.1, h.2.1, h.2.2, h.1.2⟩⟩

end Potential

variable {g n : ℕ} {d : ZMod n} (Q : QuantumModuli g n d)

/-- The operators `u(v)` on the sections of the `k`-th power of the line bundle are `u_{G(v)}` with

`u_G = (Δ_G - 2∇_{G∂F} + √-1 κ f_G) / 2(κ + n)`

over the irreducible locus, for the metrics `γ` and the potentials `F`: along every path `u(v)` is
given on the smooth sections by this formula, with `v[I] = G(v)ω` for `G(v) = ∑ X_r ⊗ X_r` and
`f_G = -√-1 v[F]`. -/
def IsFormulaOperator (k : ℕ+)
    (γ : letI := Q.charted
      letI := Q.isManifold
      (SurfaceGroupExtension g →* SL(2, ℝ)) → ContMDiffRiemannianMetric (𝓡 (moduliDim g n)) ∞
        (EuclideanSpace ℝ (Fin (moduliDim g n)))
        (fun m : irreducibleModuli g n d => TangentSpace (𝓡 (moduliDim g n)) m))
    (F : (SurfaceGroupExtension g →* SL(2, ℝ)) → irreducibleModuli g n d → ℝ) (κ : ℕ)
    (u : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
      (Q.CircleBundle → ℂ) →ₗ[ℂ] (Q.CircleBundle → ℂ)) : Prop :=
  letI := Q.charted
  letI := Q.isManifold
  ∀ c, ∀ hc : IsSmoothMarkingCurve c, ∀ t : ℝ, ∃ (R : ℕ)
      (X : Fin R → irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n)))
      (f : irreducibleModuli g n d → ℂ),
    (∀ r, ContMDiff (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n)).tangent ∞
      fun m => (⟨m, X r m⟩ : TangentBundle (𝓡 (moduliDim g n)) (irreducibleModuli g n d))) ∧
    (∀ m, IsContractionOfSquares (Q.hitchinForm m) (Q.complexStructure (c t) (hc.1 t) m)
      (Q.complexStructureVariation c hc t m) fun r => X r m) ∧
    IsPotentialVariation IsSmoothMarkingCurve
      (fun c hc t => Q.complexStructure (c t) (hc.1 t)) Q.complexStructureVariation F c hc t f ∧
    ∀ s ∈ Q.smoothSections k, ∀ p, u (c t) (markingVelocity c t) s p =
      hitchinOperatorValue (Q.complexStructure (c t) (hc.1 t)) (divergence (γ (c t))) Q.projIrr
        (Q.covAlong k) κ n X (Q.dFunction (F (c t))) f s p

variable {Q} {k : ℕ+} {u : (SurfaceGroupExtension g →* SL(2, ℝ)) →
  (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) → (Q.CircleBundle → ℂ) →ₗ[ℂ] (Q.CircleBundle → ℂ)}

/-- Hitchin's explicit formula is the formula for the Ricci potentials. -/
theorem hasExplicitFormula_iff_isFormulaOperator :
    letI := Q.charted
    letI := Q.isManifold
    letI : MeasurableSpace (irreducibleModuli g n d) := borel _
    haveI : BorelSpace (irreducibleModuli g n d) := ⟨rfl⟩
    Q.HasExplicitFormula k u ↔ ∃ γ F κ, Q.HasLevel k κ ∧
      (∀ h hh, IsKahlerPotential (γ h) (Q.J h hh) Q.hitchinForm n (F h)) ∧
        IsFormulaOperator Q k γ F κ u :=
  Iff.rfl

variable (Q k u)

/-- **Hitchin's operators on the irreducible locus**: the operators `u(v)` are `u_{G(v)}`, given by
Hitchin's formula for functions `F` with `Ric = 2nω + 2√-1∂∂̄F`.  The functions are determined up to
constants, and so are the operators up to numbers. -/
def HasFormula : Prop :=
  letI := Q.charted
  letI := Q.isManifold
  ∃ γ F κ, Q.HasLevel k κ ∧
    (∀ h hh, SolvesRicciEquation (γ h) (Q.J h hh) Q.hitchinForm n (F h)) ∧
      IsFormulaOperator Q k γ F κ u

variable {Q k u}

/-- The operators of Hitchin's explicit formula are his operators on the irreducible locus. -/
theorem hasFormula_of_hasExplicitFormula (hu : Q.HasExplicitFormula k u) : HasFormula Q k u := by
  let := Q.charted
  have := Q.isManifold
  let : MeasurableSpace (irreducibleModuli g n d) := borel _
  have : BorelSpace (irreducibleModuli g n d) := ⟨rfl⟩
  obtain ⟨γ, F, κ, hκ, hF, hu⟩ := hasExplicitFormula_iff_isFormulaOperator.1 hu
  exact ⟨γ, F, κ, hκ, fun h hh =>
    ((isKahlerPotential_iff_solvesRicciEquation (γ h)).1 (hF h hh)).1, hu⟩

end HitchinSingular

end
