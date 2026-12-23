import Canon.Bridge.Proofs.SpinModular.FrameClasses.StatementCohomology
import Canon.Bridge.Proofs.SpinModular.Link.RefinedInvariant

/-!
# Refined invariants as graded values of classes

The refined values of a generalised spin structure and of a cohomology class exist, are the
graded values of its class of frames, agree under diffeomorphisms and sum to the invariant.

## Main results

* `Canon.SpinModular.exists_isSpinRefinedValue`
* `Canon.SpinModular.isSpinRefinedValue_eq_of_isPullback`
* `Canon.SpinModular.isInvariant_iff_eq_finsum_spinRefinedValue`
* `Canon.SpinModular.exists_isCohomologyRefinedValue`
* `Canon.SpinModular.isCohomologyRefinedValue_eq_of_homeomorph`
* `Canon.SpinModular.isInvariant_iff_eq_finsum_cohomologyRefinedValue`
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits Function
open scoped Manifold ContDiff

universe w v u

namespace Canon.SpinModular

open _root_.SpinModular

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [BraidedCategory C]
  [RibbonCategory C] [IsModularCategory ℂ C] [∀ s : SimpleClass C, HasScalarEnd_o ℂ s.rep]
  [Fintype (SimpleClass C)]
  {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {M' : Type} [TopologicalSpace M'] [T2Space M'] [CompactSpace M'] [ConnectedSpace M']
  [ChartedSpace E3 M'] [IsManifold (𝓡 3) ∞ M'] {o' : Manifold.Orientation (𝓡 3) M'}
  {G : Type w} [CommGroup G] {deg : TensorCat.SimpleClass C → G} {c : G} {D : ℂ}
  (hdeg : IsDegree ℂ (additiveDegree deg))

include hdeg

section Spin

variable {p₀ : Manifold.OrientedFrameBundle o} {p₀' : Manifold.OrientedFrameBundle o'}

omit [∀ s : SimpleClass C, HasScalarEnd_o ℂ s.rep] in
/-- **Every structure has a refined value.** -/
theorem exists_isSpinRefinedValue (hc : c * c = 1)
    (σ : Manifold.GeneralisedSpinStructure o p₀ c) :
    ∃ z, ReshetikhinTuraev.IsSpinRefinedValue ℂ (TensorCat.otherTwist C) deg D σ z := by
  obtain ⟨m, L, T, g, hex, hev⟩ := exists_presentation_evaluation o (TensorCat.otherTwist C) deg
  obtain ⟨F₁, hF₁⟩ := hev 1
  obtain ⟨L₀, v, hv, τ, ψ, ρ, hτ, hg, -, -, hiff⟩ := exists_gluing_of_evaluation hdeg hex hF₁
  obtain ⟨d, ⟨hd, -⟩, -⟩ := existsUnique_surgeryValues (ofMul_add_self hc) (apply_planeTurn σ)
    (F := ⟨L₀.toPeriodOne, v, hv⟩) hτ hg
  obtain ⟨F, hF⟩ := hev (Additive.toMul ∘ d)
  exact ⟨_, m, L, T, g, Additive.toMul ∘ d, F, hex, (hiff hc p₀ σ _).2 hd, hF, rfl⟩

/-- A refined value of a structure is the graded value of its class. -/
theorem isClassGradedValue_of_isSpinRefinedValue
    (hmod : TensorCat.IsModular ℂ (TensorCat.otherTwist C)) (hD : D ^ 2 = sphericalDim ℂ C)
    (hc : c * c = 1) {σ : Manifold.GeneralisedSpinStructure o p₀ c} {z : ℂ}
    (h : ReshetikhinTuraev.IsSpinRefinedValue ℂ (TensorCat.otherTwist C) deg D σ z) :
    IsClassGradedValue D (additiveDegree deg) (Additive.ofMul c) o
      (frameClassEquiv finrank_euclideanSpace_fin p₀ σ.1) z := by
  obtain ⟨m, L, T, g, d, F, hex, hd, hF, rfl⟩ := h
  obtain ⟨L₀, v, hv, τ, ψ, ρ, hτ, hg, hmat, hval, hiff⟩ :=
    exists_gluing_of_evaluation hdeg hex hF
  exact isClassGradedValue_of_evaluation hmod hD hτ hg hmat hval ((hiff hc p₀ σ d).1 hd)

variable [Finite G]

/-- **Corresponding structures have equal refined values.** -/
theorem isSpinRefinedValue_eq_of_isPullback
    (hJ : ∃ J : AddChar (Additive G) ℂ → SimpleClass C,
      (∀ χ, IsBraidingClass (additiveDegree deg) χ (J χ)) ∧
      (∀ χ, additiveDegree deg (J χ) = 0) ∧
      ∀ χ, twistScalar ℂ (J χ).rep = χ (Additive.ofMul c))
    (hmod : TensorCat.IsModular ℂ (TensorCat.otherTwist C)) (hD : D ^ 2 = sphericalDim ℂ C)
    (hc : c * c = 1) (Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M') (hΦ : o.Preserves o' Φ)
    {σ : Manifold.GeneralisedSpinStructure o p₀ c}
    {σ' : Manifold.GeneralisedSpinStructure o' p₀' c} (hσ : σ.IsPullback Φ σ') {z z' : ℂ}
    (hz : ReshetikhinTuraev.IsSpinRefinedValue ℂ (TensorCat.otherTwist C) deg D σ z)
    (hz' : ReshetikhinTuraev.IsSpinRefinedValue ℂ (TensorCat.otherTwist C) deg D σ' z') :
    z = z' := by
  have hΦ' : IsOrientationPreserving o.toOther o'.toOther Φ := (o.preserves_toOther_iff o' Φ).2 hΦ
  have h := isClassGradedValue_of_isSpinRefinedValue hdeg hmod hD hc hz
  rw [pullbackClass_of_isPullback Φ hΦ' hσ] at h
  exact h.eq_pullback hdeg hJ hD (ofMul_add_self hc) Φ hΦ' (apply_planeTurn σ')
    (isClassGradedValue_of_isSpinRefinedValue hdeg hmod hD hc hz')

/-- **The invariant is the sum over the structures, which are finite in number.** -/
theorem isInvariant_iff_eq_finsum_spinRefinedValue
    (hJ : ∃ J : AddChar (Additive G) ℂ → SimpleClass C,
      (∀ χ, IsBraidingClass (additiveDegree deg) χ (J χ)) ∧
      (∀ χ, additiveDegree deg (J χ) = 0) ∧
      ∀ χ, twistScalar ℂ (J χ).rep = χ (Additive.ofMul c))
    (hmod : TensorCat.IsModular ℂ (TensorCat.otherTwist C))
    (hsimple : ∀ X : C, Simple X → IsSimpleObject ℂ X) (hD : D ^ 2 = sphericalDim ℂ C)
    (hc : c * c = 1) :
    Finite (Manifold.GeneralisedSpinStructure o p₀ c) ∧
      ∀ f : Manifold.GeneralisedSpinStructure o p₀ c → ℂ,
        (∀ σ, ReshetikhinTuraev.IsSpinRefinedValue ℂ (TensorCat.otherTwist C) deg D σ (f σ)) →
          ∀ z : ℂ, ReshetikhinTuraev.IsInvariant ℂ (TensorCat.otherTwist C) D M o z ↔
            z = ∑ᶠ σ, f σ := by
  obtain ⟨m, L, T, g, hex, hev⟩ := exists_presentation_evaluation o (TensorCat.otherTwist C) deg
  obtain ⟨F₁, hF₁⟩ := hev 1
  obtain ⟨L₀, v, hv, τ, ψ, ρ, hτ, hg, -, -, -⟩ := exists_gluing_of_evaluation hdeg hex hF₁
  have hval : ∀ σ : Manifold.GeneralisedSpinStructure o p₀ c,
      ∃ z, ReshetikhinTuraev.IsSpinRefinedValue ℂ (TensorCat.otherTwist C) deg D σ z :=
    exists_isSpinRefinedValue hdeg hc
  have key : ∀ f : Manifold.GeneralisedSpinStructure o p₀ c → ℂ,
      (∀ σ, ReshetikhinTuraev.IsSpinRefinedValue ℂ (TensorCat.otherTwist C) deg D σ (f σ)) →
        Finite (Manifold.GeneralisedSpinStructure o p₀ c) ∧
          ∀ z : ℂ, ReshetikhinTuraev.IsInvariant ℂ (TensorCat.otherTwist C) D M o z ↔
            z = ∑ᶠ σ, f σ := fun f hf =>
    isInvariant_iff_eq_finsum hdeg hJ hD (ofMul_add_self hc) hmod hsimple (structureEquiv p₀)
      (F := ⟨L₀.toPeriodOne, v, hv⟩) hτ hg f
      fun σ => isClassGradedValue_of_isSpinRefinedValue hdeg hmod hD hc (hf σ)
  exact ⟨(key _ fun σ => (hval σ).choose_spec).1, fun f hf => (key f hf).2⟩

end Spin

section Cohomology

variable {x₀ : M}

omit [∀ s : SimpleClass C, HasScalarEnd_o ℂ s.rep] in
/-- **Every class has a refined value.** -/
theorem exists_isCohomologyRefinedValue (h : FundamentalGroup M x₀ →* G) :
    ∃ z, ReshetikhinTuraev.IsCohomologyRefinedValue ℂ (TensorCat.otherTwist C) deg D o h z := by
  obtain ⟨m, L, T, g, hex, hev⟩ := exists_presentation_evaluation o (TensorCat.otherTwist C) deg
  obtain ⟨F₁, hF₁⟩ := hev 1
  obtain ⟨L₀, v, hv, hiso, hfr, -, -⟩ := exists_weightedValue_of_isGradedEvaluation hdeg hF₁
  obtain ⟨τ, ψ, ρ, hτ, hg, hiff⟩ := exists_gluing_isMeridianClassValue_iff.{w} hex hiso hfr
  obtain ⟨d, ⟨hd, -⟩, -⟩ := existsUnique_surgeryValues (add_zero (0 : Additive G))
    (cohomologyClass_planeTurn (o := o) h) (F := ⟨L₀.toPeriodOne, v, hv⟩) hτ hg
  obtain ⟨F, hF⟩ := hev (Additive.toMul ∘ d)
  exact ⟨_, m, L, T, g, Additive.toMul ∘ d, F, hex, (hiff x₀ h _).2 hd, hF, rfl⟩

/-- A refined value of a class is the graded value of the class on the feet of the frames. -/
theorem isClassGradedValue_of_isCohomologyRefinedValue
    (hmod : TensorCat.IsModular ℂ (TensorCat.otherTwist C)) (hD : D ^ 2 = sphericalDim ℂ C)
    {h : FundamentalGroup M x₀ →* G} {z : ℂ}
    (hz : ReshetikhinTuraev.IsCohomologyRefinedValue ℂ (TensorCat.otherTwist C) deg D o h z) :
    IsClassGradedValue D (additiveDegree deg) 0 o (cohomologyClass o x₀ h) z := by
  obtain ⟨m, L, T, g, d, F, hex, hd, hF, rfl⟩ := hz
  obtain ⟨L₀, v, hv, hiso, hfr, hmat, hval⟩ := exists_weightedValue_of_isGradedEvaluation hdeg hF
  obtain ⟨τ, ψ, ρ, hτ, hg, hiff⟩ := exists_gluing_isMeridianClassValue_iff.{w} hex hiso hfr
  exact isClassGradedValue_of_evaluation hmod hD hτ hg hmat hval ((hiff x₀ h d).1 hd)

variable [Finite G]

/-- **Classes that correspond under a homeomorphism have equal refined values.** -/
theorem isCohomologyRefinedValue_eq_of_homeomorph
    (hJ : ∃ J : AddChar (Additive G) ℂ → SimpleClass C,
      (∀ χ, IsBraidingClass (additiveDegree deg) χ (J χ)) ∧
      (∀ χ, additiveDegree deg (J χ) = 0) ∧
      ∀ χ, twistScalar ℂ (J χ).rep = χ 0)
    (hmod : TensorCat.IsModular ℂ (TensorCat.otherTwist C)) (hD : D ^ 2 = sphericalDim ℂ C)
    (f : M ≃ₜ M') (hf : o.HomeomorphPreserves o' f) {h : FundamentalGroup M x₀ →* G}
    {h' : FundamentalGroup M' (f x₀) →* G}
    (hh : h'.comp (FundamentalGroup.map (f : C(M, M')) x₀) = h) {z z' : ℂ}
    (hz : ReshetikhinTuraev.IsCohomologyRefinedValue ℂ (TensorCat.otherTwist C) deg D o h z)
    (hz' : ReshetikhinTuraev.IsCohomologyRefinedValue ℂ (TensorCat.otherTwist C) deg D o' h' z') :
    z = z' := by
  obtain ⟨Φ, hΦ, hclass⟩ := exists_diffeomorph_cohomologyClass (G := G) f hf
  have h1 := isClassGradedValue_of_isCohomologyRefinedValue hdeg hmod hD hz
  rw [← hh, ← hclass x₀ h'] at h1
  exact h1.eq_pullback hdeg hJ hD (add_zero 0) Φ hΦ (cohomologyClass_planeTurn (o := o') h')
    (isClassGradedValue_of_isCohomologyRefinedValue hdeg hmod hD hz')

/-- **The invariant is the sum over the classes, which are finite in number.** -/
theorem isInvariant_iff_eq_finsum_cohomologyRefinedValue
    (hJ : ∃ J : AddChar (Additive G) ℂ → SimpleClass C,
      (∀ χ, IsBraidingClass (additiveDegree deg) χ (J χ)) ∧
      (∀ χ, additiveDegree deg (J χ) = 0) ∧
      ∀ χ, twistScalar ℂ (J χ).rep = χ 0)
    (hmod : TensorCat.IsModular ℂ (TensorCat.otherTwist C))
    (hsimple : ∀ X : C, Simple X → IsSimpleObject ℂ X) (hD : D ^ 2 = sphericalDim ℂ C)
    (x₀ : M) :
    Finite (FundamentalGroup M x₀ →* G) ∧
      ∀ f : (FundamentalGroup M x₀ →* G) → ℂ,
        (∀ h, ReshetikhinTuraev.IsCohomologyRefinedValue ℂ (TensorCat.otherTwist C) deg D o h
          (f h)) →
          ∀ z : ℂ, ReshetikhinTuraev.IsInvariant ℂ (TensorCat.otherTwist C) D M o z ↔
            z = ∑ᶠ h, f h := by
  obtain ⟨m, L, T, g, hex, hev⟩ := exists_presentation_evaluation o (TensorCat.otherTwist C) deg
  obtain ⟨F₁, hF₁⟩ := hev 1
  obtain ⟨L₀, v, hv, hiso, hfr, -, -⟩ := exists_weightedValue_of_isGradedEvaluation hdeg hF₁
  obtain ⟨τ, ψ, ρ, hτ, hg, -⟩ := exists_gluing_isMeridianClassValue_iff.{w} hex hiso hfr
  let e : (FundamentalGroup M x₀ →* G) ≃
      {s : singularHomology 1 (PositiveFrames o.toOther 3) →+ Additive G //
        ∀ γ, IsPlaneTurn γ → s (closedCurveClass γ) = 0} :=
    Equiv.ofBijective (fun h => ⟨cohomologyClass o x₀ h, cohomologyClass_planeTurn h⟩)
      (bijective_iff_existsUnique _ |>.2 fun s => by
        obtain ⟨h, hh, huniq⟩ :=
          existsUnique_cohomologyClass (F := ⟨L₀.toPeriodOne, v, hv⟩) hτ hg x₀ s.2
        exact ⟨h, Subtype.ext hh, fun h' hh' => huniq h' (congrArg Subtype.val hh')⟩)
  have key : ∀ f : (FundamentalGroup M x₀ →* G) → ℂ,
      (∀ h, ReshetikhinTuraev.IsCohomologyRefinedValue ℂ (TensorCat.otherTwist C) deg D o h
        (f h)) →
        Finite (FundamentalGroup M x₀ →* G) ∧
          ∀ z : ℂ, ReshetikhinTuraev.IsInvariant ℂ (TensorCat.otherTwist C) D M o z ↔
            z = ∑ᶠ h, f h := fun f hf =>
    isInvariant_iff_eq_finsum hdeg hJ hD (add_zero 0) hmod hsimple e
      (F := ⟨L₀.toPeriodOne, v, hv⟩) hτ hg f
      fun h => isClassGradedValue_of_isCohomologyRefinedValue hdeg hmod hD (hf h)
  exact ⟨(key _ fun h => (exists_isCohomologyRefinedValue hdeg h).choose_spec).1,
    fun f hf => (key f hf).2⟩

end Cohomology

end Canon.SpinModular

end
