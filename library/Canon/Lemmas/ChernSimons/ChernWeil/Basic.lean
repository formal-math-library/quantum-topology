/-
The Chern–Weil homomorphism in degree four.
-/
import Canon.ChernSimons.Classical.UniversalData

/-!
# The Chern–Weil homomorphism in degree four

The Chern–Weil homomorphism takes an invariant quadratic form `⟨ ⟩` on the Lie algebra of a compact
Lie group `G` to the class in `H⁴(BG; ℝ)` whose pull-back to every bundle with connection is the de
Rham class of `⟨F ∧ F⟩`.

## Main definitions

* `ChernSimons.IsChernWeilClass`: the class of an invariant form.
-/

open Bundle MulOpposite AlgebraicTopology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (G : Type) [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] (ξ : EG → BG)

/-- **The Chern–Weil homomorphism in degree four.** The class `w ∈ H⁴(BG; ℝ)` is its value on the
invariant quadratic form `pol = ⟨ ⟩`: for every connection `Θ` on a smooth principal `G`-bundle
over a manifold `X` of any dimension and every classifying map `γ : X → BG` of the bundle, the form
`Ω` on `X` that pulls back to `⟨F ∧ F⟩` represents `γ^* w`. By de Rham's theorem this says that the
integral of `Ω` over every smooth singular cycle `z` is the value of `w` on `γ_* z`. This is the
homomorphism of Hopkins and Singer, section 3.3. -/
def IsChernWeilClass (pol : LieGroup.InvariantQuadraticForm I G)
    (w : singularCohomologyB ℝ BG ℝ 4) : Prop :=
  ∀ {EX HX : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [FiniteDimensional ℝ EX]
    [TopologicalSpace HX] (IX : ModelWithCorners ℝ EX HX) {X : Type} [TopologicalSpace X]
    [T2Space X] [SecondCountableTopology X] [ChartedSpace HX X] [IsManifold IX ∞ X]
    {EP HP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
    (IP : ModelWithCorners ℝ EP HP) (P : PrincipalBundle.{0} G X) [ChartedSpace HP P.E]
    [IsManifold IP ∞ P.E] (hP : P.IsSmooth IX I IP)
    (Θ : ∀ p : P.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G),
    P.IsConnection I IP hP Θ →
    ∀ Ω : (x : X) → TangentSpace IX x [⋀^Fin 4]→L[ℝ] ℝ,
      Manifold.pullback IP IX P.proj Ω = LieGroup.invariantForms.chernWeilForm I IP pol Θ →
    ∀ γ : C(X, BG),
      letI : MulAction G P.E := MulAction.compHom P.E (MulEquiv.inv' G).toMonoidHom
      IsPrincipalBundle.IsClassifyingMap G ξ P.proj γ →
    ∀ α : singularCocyclesB ℝ BG ℝ 4,
      (Submodule.Quotient.mk α : singularCohomologyB ℝ BG ℝ 4) = w →
    ∀ z : SmoothSimplex IX X 4 →₀ ℤ, chainBoundary 3 z = 0 →
      chainIntegral IX Ω z =
        z.sum fun σ m => (m : ℝ) * singularCochainMap ℝ ℝ 4 γ α.1 σ.toSingular

end ChernSimons

end
