/-
Universal data from a universal connection whose Chern–Weil periods are those of the level.
-/
import Canon.ChernSimons.Classical.UniversalData
import Canon.Lemmas.ChernSimons.CircleLevel.Witness
import Canon.Lemmas.ChernSimons.Universal.Classifying
import Canon.Lemmas.ChernSimons.Universal.Descent
import Canon.Lemmas.ChernSimons.Universal.LevelCochain
import Canon.Lemmas.Gauge.ClassifyingCylinder

/-!
# Assembling universal data

Let `Θ` be a connection on a smooth bundle `P → B` of a compact group from which every connection
in dimension at most four is pulled back. If for an invariant form the periods of the Chern–Weil
form of `Θ` are the values of a level, then the same holds on every closed four-manifold, by a map
of bundles and the homotopy of classifying maps, and `P`, `Θ`, the pulled back cocycle and a real
cochain with the difference as coboundary are universal data.

## Main results

* `ChernSimons.Universal.chainIntegral_eq_pulledCochain`: the periods of a pulled back connection.
* `ChernSimons.Universal.nonempty_universalData_of_periods`: the universal data.
-/

open Bundle MulOpposite AlgebraicTopology Manifold
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace ChernSimons.Universal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {EB HB : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} {B : Type} [TopologicalSpace B] [ChartedSpace HB B]
  [IsManifold IB ∞ B]
  {EP HP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} {P : PrincipalBundle.{0} G B} [ChartedSpace HP P.E]
  [IsManifold IP ∞ P.E] {hP : P.IsSmooth IB I IP}
  {Θ : ∀ p : P.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G}
  {EX HX : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX} {X : Type} [TopologicalSpace X] [ChartedSpace HX X]
  [IsManifold IX ∞ X]
  {EQ HQ : Type} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] [TopologicalSpace HQ]
  {IQ : ModelWithCorners ℝ EQ HQ} {Q : PrincipalBundle.{0} G X} [ChartedSpace HQ Q.E]
  [IsManifold IQ ∞ Q.E]
  {A : ∀ q : Q.E, TangentSpace IQ q →L[ℝ] GroupLieAlgebra I G}

omit [IsTopologicalGroup G] in
/-- A map of bundles with connections pulls the Chern–Weil form on the base back to that on the
base. -/
theorem pullback_baseForm_eq (hΘ : P.IsConnection I IP hP Θ) (hQ : Q.IsSmooth IX I IQ)
    {F : Q.E → P.E} (hF : F ∈ PrincipalBundle.connectionMaps Θ A) {f : X → B}
    (hf : ContMDiff IX IB ∞ f) (hfF : ∀ q, f (Q.proj q) = P.proj (F q))
    (pol : LieGroup.invariantForms I G 2) {Ω : (b : B) → TangentSpace IB b [⋀^Fin 4]→L[ℝ] ℝ}
    (hΩ : Manifold.pullback IP IB P.proj Ω = LieGroup.invariantForms.chernWeilForm I IP pol Θ)
    {ΩX : (x : X) → TangentSpace IX x [⋀^Fin 4]→L[ℝ] ℝ}
    (hΩX : Manifold.pullback IQ IX Q.proj ΩX = LieGroup.invariantForms.chernWeilForm I IQ pol A) :
    Manifold.pullback IX IB f Ω = ΩX := by
  have hd := fun p => PrincipalBundle.differentiableWithinAt_formInChart_of_mem_connections
    (hP := hP) (Θ := Θ) hΘ p
  have h1 := LieGroup.chernWeilForm_comp_mfderiv hF.1 pol hd
  rw [funext hF.2.2, ← hΩX, ← hΩ] at h1
  have hc : P.proj ∘ F = f ∘ Q.proj := funext fun q => (hfF q).symm
  rw [← Manifold.pullback_comp (hP.contMDiff_proj.mdifferentiable (by simp))
      (hF.1.mdifferentiable (by simp)), hc,
    Manifold.pullback_comp (hf.mdifferentiable (by simp))
      (hQ.contMDiff_proj.mdifferentiable (by simp))] at h1
  refine sub_eq_zero.1 (Manifold.eq_zero_of_pullback_eq_zero (I := IQ) Q.surjective_proj
    hQ.surjective_mfderiv_proj ?_)
  funext q
  refine ContinuousAlternatingMap.ext fun v => ?_
  have h2 := congrArg (fun T : EQ [⋀^Fin 4]→L[ℝ] ℝ => T v) (congrFun h1 q)
  exact sub_eq_zero.2 h2.symm

/-- **Periods of a pulled back connection.** If the periods of the Chern–Weil form on `B` are the
values of a cocycle on the image under a classifying map, so are those on a manifold with normal
paracompact space, such as a closed one, whose connection is pulled back from `B`. -/
theorem chainIntegral_eq_pulledCochain [NormalSpace X] [ParacompactSpace X]
    (hΘ : P.IsConnection I IP hP Θ) (hQ : Q.IsSmooth IX I IQ)
    {F : Q.E → P.E} (hF : F ∈ PrincipalBundle.connectionMaps Θ A)
    (pol : LieGroup.invariantForms I G 2) {Ω : (b : B) → TangentSpace IB b [⋀^Fin 4]→L[ℝ] ℝ}
    (hΩ : Manifold.pullback IP IB P.proj Ω = LieGroup.invariantForms.chernWeilForm I IP pol Θ)
    {ΩX : (x : X) → TangentSpace IX x [⋀^Fin 4]→L[ℝ] ℝ}
    (hΩX : Manifold.pullback IQ IX Q.proj ΩX = LieGroup.invariantForms.chernWeilForm I IQ pol A)
    {γ : C(B, BG)}
    (hγ : letI : MulAction G P.E := MulAction.compHom P.E (MulEquiv.inv' G).toMonoidHom
      IsPrincipalBundle.IsClassifyingMap G ξ P.proj γ)
    {γX : C(X, BG)}
    (hγX : letI : MulAction G Q.E := MulAction.compHom Q.E (MulEquiv.inv' G).toMonoidHom
      IsPrincipalBundle.IsClassifyingMap G ξ Q.proj γX)
    (α : singularCocyclesB ℤ BG ℤ 4)
    (hper : ∀ z : SmoothSimplex IB B 4 →₀ ℤ, chainBoundary 3 z = 0 →
      chainIntegral IB Ω z = (pulledCochain IB γ α.1 z : ℝ))
    {z : SmoothSimplex IX X 4 →₀ ℤ} (hz : chainBoundary 3 z = 0) :
    chainIntegral IX ΩX z = (pulledCochain IX γX α.1 z : ℝ) := by
  obtain ⟨f, hf, hfF⟩ := hQ.exists_baseMap hP hF.1 hF.2.1
  rw [← pullback_baseForm_eq hΘ hQ hF hf hfF pol hΩ hΩX, ← chainIntegral_pushChain hf,
    hper _ (by rw [chainBoundary_pushChain, hz, map_zero]), pulledCochain_pushChain]
  let _ : MulAction G P.E := MulAction.compHom P.E (MulEquiv.inv' G).toMonoidHom
  let _ : MulAction G Q.E := MulAction.compHom Q.E (MulEquiv.inv' G).toMonoidHom
  have h2 : IsPrincipalBundle.IsClassifyingMap G ξ Q.proj (γ.comp ⟨f, hf.continuous⟩) :=
    hγ.comp Q.isPrincipalBundle_inv ⟨F, hF.1.continuous⟩ (fun g q => hF.2.1 g⁻¹ q)
      ⟨f, hf.continuous⟩ fun q => (hfF q).symm
  exact congrArg Int.cast (pulledCochain_eq_of_homotopic (h2.homotopic hγX) α hz)

/-- **Universal data from periods.** A connection over a Hausdorff base, on a bundle of a compact
group with regular second countable total space, that pulls back every connection in dimension at
most four, with homotopies in dimension at most three, gives universal data at each level whose
values are the periods of one of its Chern–Weil forms. -/
theorem nonempty_universalData_of_periods [CompactSpace G] [T2Space B] [RegularSpace P.E]
    [SecondCountableTopology P.E] (hξ : IsUniversalPrincipalBundle G ξ)
    (lam : singularCohomologyB ℤ BG ℤ 4) (hP : P.IsSmooth IB I IP)
    (hΘ : P.IsConnection I IP hP Θ)
    (hmaps : ∀ {EX HX : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX]
      [FiniteDimensional ℝ EX] [TopologicalSpace HX] (IX : ModelWithCorners ℝ EX HX) {X : Type}
      [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [ChartedSpace HX X]
      [IsManifold IX ∞ X],
      HasDimensionAtMost EX 4 → ∀ {EQ HQ : Type} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ]
      [TopologicalSpace HQ] (IQ : ModelWithCorners ℝ EQ HQ) (Q : PrincipalBundle.{0} G X)
      [ChartedSpace HQ Q.E] [IsManifold IQ ∞ Q.E] (hQ : Q.IsSmooth IX I IQ)
      (A : ∀ q : Q.E, TangentSpace IQ q →L[ℝ] GroupLieAlgebra I G),
        Q.IsConnection I IQ hQ A → (PrincipalBundle.connectionMaps Θ A).Nonempty)
    (hhom : ∀ {EX HX : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX]
      [FiniteDimensional ℝ EX] [TopologicalSpace HX] (IX : ModelWithCorners ℝ EX HX) {X : Type}
      [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [ChartedSpace HX X]
      [IsManifold IX ∞ X],
      HasDimensionAtMost EX 3 → ∀ {EQ HQ : Type} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ]
      [TopologicalSpace HQ] (IQ : ModelWithCorners ℝ EQ HQ) (Q : PrincipalBundle.{0} G X)
      [ChartedSpace HQ Q.E] [IsManifold IQ ∞ Q.E] (hQ : Q.IsSmooth IX I IQ)
      (A : ∀ q : Q.E, TangentSpace IQ q →L[ℝ] GroupLieAlgebra I G),
        Q.IsConnection I IQ hQ A →
        ∀ F₀ ∈ PrincipalBundle.connectionMaps Θ A, ∀ F₁ ∈ PrincipalBundle.connectionMaps Θ A,
          ∃ K : ℝ × Q.E → P.E, PrincipalBundle.IsConnectionFamily 𝓘(ℝ, ℝ) Θ A K ∧
            (∀ q, K (0, q) = F₀ q) ∧ ∀ q, K (1, q) = F₁ q)
    (pol : LieGroup.InvariantQuadraticForm I G)
    (hper : ∀ (Ω : (b : B) → TangentSpace IB b [⋀^Fin 4]→L[ℝ] ℝ), Manifold.IsSmoothForm IB Ω →
      Manifold.pullback IP IB P.proj Ω = LieGroup.invariantForms.chernWeilForm I IP pol Θ →
      ∀ γ : C(B, BG),
        (letI : MulAction G P.E := MulAction.compHom P.E (MulEquiv.inv' G).toMonoidHom
         IsPrincipalBundle.IsClassifyingMap G ξ P.proj γ) →
        ∀ α : singularCocyclesB ℤ BG ℤ 4,
          (Submodule.Quotient.mk α : singularCohomologyB ℤ BG ℤ 4) = lam →
          ∀ z : SmoothSimplex IB B 4 →₀ ℤ, chainBoundary 3 z = 0 →
            chainIntegral IB Ω z = (pulledCochain IB γ α.1 z : ℝ)) :
    Nonempty (UniversalData I G ξ lam) := by
  obtain ⟨Ω, hΩs, hΩ⟩ := hΘ.exists_baseForm pol
  obtain ⟨γ, hγ⟩ := P.exists_isClassifyingMap_inv hξ
  obtain ⟨α, hα⟩ := Submodule.Quotient.mk_surjective _ lam
  have hper' := hper Ω hΩs hΩ γ hγ α hα
  have hlevel : IsFormOfLevel I G ξ lam pol := by
    refine ⟨hξ, ?_⟩
    intro X _ _ _ _ _ o EQ HQ _ _ _ IQ Q _ _ hQ A hA ΩX hΩX γX hγX z hz α' hα'
    have : SecondCountableTopology X :=
      ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 4)) X
    obtain ⟨F, hF⟩ := hmaps (𝓡 4) (show Module.finrank ℝ _ ≤ 4 by simp) IQ Q hQ A hA
    rw [← pulledCochain_apply]
    exact chainIntegral_eq_pulledCochain hΘ hQ hF pol hΩ hΩX hγ hγX α'
      (hper Ω hΩs hΩ γ hγ α' hα') (CircleLevel.chainBoundary_eq_zero_of_isFundamentalCycle hz)
  obtain ⟨h, hh⟩ := exists_cochain_chainBoundary
    ((chainIntegral IB Ω).toAddMonoidHom -
      (Int.castAddHom ℝ).comp (pulledCochain IB γ α.1).toAddMonoidHom)
    (fun z hz => sub_eq_zero.2 (hper' z hz))
  have hB : SecondCountableTopology B :=
    P.isOpenQuotientMap_proj.isQuotientMap.secondCountableTopology
      P.isOpenQuotientMap_proj.isOpenMap
  exact ⟨{
    EB := EB
    HB := HB
    IB := IB
    B := B
    bundle := P
    EP := EP
    HP := HP
    IP := IP
    isSmooth := hP
    connection := Θ
    isConnection := hΘ
    exists_connectionMap := hmaps
    exists_homotopy := hhom
    form := pol
    isFormOfLevel := hlevel
    chernWeilForm := Ω
    isSmoothForm := hΩs
    pullback_chernWeilForm := hΩ
    cocycle := ⟨pulledCochain IB γ α.1, pulledCochain_mem_smoothCocycles γ α⟩
    cocycle_class := ⟨γ, hγ, α, hα, by
      show pulledCochain IB γ α.1 - pulledCochain IB γ α.1 ∈ _
      rw [sub_self]
      exact Submodule.zero_mem _⟩
    cochain := h
    cochain_boundary := fun C => hh C }⟩

end ChernSimons.Universal
