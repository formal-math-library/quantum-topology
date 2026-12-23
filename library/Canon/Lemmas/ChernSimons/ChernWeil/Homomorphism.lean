/-
The Chern–Weil homomorphism of a compact Lie group in degree four.
-/
import Canon.Lemmas.ChernSimons.ChernWeil.Level
import Canon.Lemmas.ChernSimons.ChernWeil.Uniqueness

/-!
# The Chern–Weil homomorphism of a compact Lie group

Every invariant quadratic form on the Lie algebra of a compact Lie group `G` has exactly one
Chern–Weil class in `H⁴(BG; ℝ)`, and the class is linear in the form.  The form of a level
`λ ∈ H⁴(BG; ℤ)` is the one that this homomorphism takes to the real image of `λ`.

## Main definitions

* `ChernSimons.chernWeilClass`: the homomorphism.

## Main results

* `ChernSimons.chernWeilClass_eq_iff`: its values are the Chern–Weil classes.
* `ChernSimons.chainIntegral_eq_chernWeilClass`: they pull back to the classes of `⟨F ∧ F⟩`.
* `ChernSimons.isFormOfLevel_iff_chernWeilClass_eq`: the form of a level.
-/

open Bundle MulOpposite AlgebraicTopology Manifold ChernSimons.Universal
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {pol pol' : LieGroup.InvariantQuadraticForm I G} {w w' : singularCohomologyB ℝ BG ℝ 4}

/-- The values of a pulled back real cocycle on a smooth cycle depend on the class only. -/
theorem linearCombination_pullback_eq {EX HX : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX]
    [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX} {X : Type} [TopologicalSpace X]
    [ChartedSpace HX X] [IsManifold IX ∞ X] (γ : C(X, BG)) {α β : singularCocyclesB ℝ BG ℝ 4}
    (h : (Submodule.Quotient.mk α : singularCohomologyB ℝ BG ℝ 4) = Submodule.Quotient.mk β)
    {z : SmoothSimplex IX X 4 →₀ ℤ} (hz : chainBoundary 3 z = 0) :
    Finsupp.linearCombination ℤ (singularCochainMap ℝ ℝ 4 γ α.1) (toSingularChain 4 z) =
      Finsupp.linearCombination ℤ (singularCochainMap ℝ ℝ 4 γ β.1) (toSingularChain 4 z) :=
  linearCombination_eq_of_mk_eq (α := singularCocycleMap ℝ ℝ 4 γ α)
    (β := singularCocycleMap ℝ ℝ 4 γ β)
    (by rw [← singularCohomologyB.map_mk, ← singularCohomologyB.map_mk, h])
    (by rw [singularChainBoundary_toSingularChain, hz, map_zero])

/-- The sum of the classes of two forms is the class of their sum. -/
theorem IsChernWeilClass.add (h : IsChernWeilClass I G ξ pol w)
    (h' : IsChernWeilClass I G ξ pol' w') : IsChernWeilClass I G ξ (pol + pol') (w + w') := by
  obtain ⟨α, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  obtain ⟨α', rfl⟩ := Submodule.Quotient.mk_surjective _ w'
  intro EX HX _ _ _ _ IX X _ _ _ _ _ EP HP _ _ _ IP P _ _ hP Θ hΘ Ω hΩ γ hγ β hβ z hz
  obtain ⟨Ω₁, hs₁, h₁⟩ := hΘ.exists_baseForm pol
  obtain ⟨Ω₂, hs₂, h₂⟩ := hΘ.exists_baseForm pol'
  obtain rfl : Ω = Ω₁ + Ω₂ := eq_of_pullback_proj_eq hP
    (by rw [hΩ, pullback_add, h₁, h₂, LieGroup.chernWeilForm_add])
  rw [chainIntegral_add hs₁ hs₂, h IX IP P hP Θ hΘ Ω₁ h₁ γ hγ α rfl z hz,
    h' IX IP P hP Θ hΘ Ω₂ h₂ γ hγ α' rfl z hz, sum_singularCochainMap, sum_singularCochainMap,
    sum_singularCochainMap, linearCombination_pullback_eq (β := α + α') γ hβ hz]
  simp [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_add_distrib]

/-- A multiple of the class of a form is the class of the multiple. -/
theorem IsChernWeilClass.smul (r : ℝ) (h : IsChernWeilClass I G ξ pol w) :
    IsChernWeilClass I G ξ (r • pol) (r • w) := by
  obtain ⟨α, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  intro EX HX _ _ _ _ IX X _ _ _ _ _ EP HP _ _ _ IP P _ _ hP Θ hΘ Ω hΩ γ hγ β hβ z hz
  obtain ⟨Ω₁, -, h₁⟩ := hΘ.exists_baseForm pol
  obtain rfl : Ω = r • Ω₁ := eq_of_pullback_proj_eq hP
    (by rw [hΩ, pullback_smul, h₁, LieGroup.chernWeilForm_smul])
  rw [chainIntegral_const_smul, h IX IP P hP Θ hΘ Ω₁ h₁ γ hγ α rfl z hz, sum_singularCochainMap,
    sum_singularCochainMap, linearCombination_pullback_eq (β := r • α) γ hβ hz]
  simp [Finsupp.linearCombination_apply, Finsupp.sum, Finset.mul_sum, mul_left_comm]

variable [CompactSpace G] [T2Space G]

/-- **The Chern–Weil homomorphism in degree four** takes an invariant quadratic form to its
Chern–Weil class. -/
def chernWeilClass (hξ : IsUniversalPrincipalBundle G ξ) :
    LieGroup.InvariantQuadraticForm I G →ₗ[ℝ] singularCohomologyB ℝ BG ℝ 4 where
  toFun pol := (exists_isChernWeilClass hξ pol).choose
  map_add' p q := IsChernWeilClass.unique hξ (exists_isChernWeilClass hξ (p + q)).choose_spec
    (IsChernWeilClass.add (exists_isChernWeilClass hξ p).choose_spec
      (exists_isChernWeilClass hξ q).choose_spec)
  map_smul' r p := IsChernWeilClass.unique hξ (exists_isChernWeilClass hξ (r • p)).choose_spec
    (IsChernWeilClass.smul r (exists_isChernWeilClass hξ p).choose_spec)

/-- The homomorphism takes a form to `w` exactly when `w` is its Chern–Weil class. -/
theorem chernWeilClass_eq_iff (hξ : IsUniversalPrincipalBundle G ξ) :
    chernWeilClass hξ pol = w ↔ IsChernWeilClass I G ξ pol w :=
  ⟨fun h => h ▸ (exists_isChernWeilClass hξ pol).choose_spec,
    IsChernWeilClass.unique hξ (exists_isChernWeilClass hξ pol).choose_spec⟩

/-- **The property of the Chern–Weil homomorphism.** A map of bundles `f` over `γ` pulls the class
of the form `⟨ ⟩` on `BG` back to the class of `⟨F ∧ F⟩`, for every connection `Θ` on a smooth
principal `G`-bundle `P` over a manifold `X`: the form `Ω` on `X` with the pull-back `⟨F ∧ F⟩` has
on every smooth cycle `z` the value of that class on `γ_* z`. -/
theorem chainIntegral_eq_chernWeilClass (hξ : IsUniversalPrincipalBundle G ξ)
    {EX HX : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [FiniteDimensional ℝ EX]
    [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX} {X : Type} [TopologicalSpace X]
    [T2Space X] [SecondCountableTopology X] [ChartedSpace HX X] [IsManifold IX ∞ X]
    {EP HP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
    {IP : ModelWithCorners ℝ EP HP} {P : PrincipalBundle.{0} G X} [ChartedSpace HP P.E]
    [IsManifold IP ∞ P.E] {hP : P.IsSmooth IX I IP}
    {Θ : ∀ p : P.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G} (hΘ : P.IsConnection I IP hP Θ)
    {Ω : (x : X) → TangentSpace IX x [⋀^Fin 4]→L[ℝ] ℝ}
    (hΩ : Manifold.pullback IP IX P.proj Ω = LieGroup.invariantForms.chernWeilForm I IP pol Θ)
    (f : C(P.E, EG)) (γ : C(X, BG)) (hf : ∀ (g : G) p, f (op g⁻¹ • p) = g • f p)
    (hγ : ∀ p, ξ (f p) = γ (P.proj p)) {α : singularCocyclesB ℝ BG ℝ 4}
    (hα : Submodule.Quotient.mk α = chernWeilClass hξ pol)
    {z : SmoothSimplex IX X 4 →₀ ℤ} (hz : chainBoundary 3 z = 0) :
    chainIntegral IX Ω z =
      z.sum fun σ m => (m : ℝ) * singularCochainMap ℝ ℝ 4 γ α.1 σ.toSingular :=
  (chernWeilClass_eq_iff hξ).1 hα.symm IX IP P hP Θ hΘ Ω hΩ γ
    ⟨hξ, P.isPrincipalBundle_inv, f, hf, hγ⟩ α rfl z hz

/-- **The form of a level.** The invariant form `⟨ ⟩` belongs to the integral class `λ` exactly when
the Chern–Weil homomorphism takes it to the real image of `λ`. -/
theorem isFormOfLevel_iff_chernWeilClass_eq (hξ : IsUniversalPrincipalBundle G ξ)
    {lam : singularCohomologyB ℤ BG ℤ 4} :
    IsFormOfLevel I G ξ lam pol ↔
      chernWeilClass hξ pol = coefficientClassMap (Int.castRingHom ℝ) 4 lam :=
  (isFormOfLevel_iff_isChernWeilClass hξ).trans (chernWeilClass_eq_iff hξ).symm

end ChernSimons
