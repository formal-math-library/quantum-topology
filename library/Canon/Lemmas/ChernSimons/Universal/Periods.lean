/-
One invariant form with the periods of a level on the universal base.
-/
import Canon.Lemmas.ChernSimons.Universal.Assembly
import Canon.Lemmas.ChernSimons.Universal.BundleMap
import Canon.Lemmas.ChernSimons.Universal.ChainsToFinite
import Canon.Lemmas.ChernSimons.Universal.PeriodsFrames
import Canon.Lemmas.ChernSimons.Universal.StableForm
import Canon.Lemmas.Gauge.ChernWeilClosed

/-!
# The periods of a level on the universal base

The invariant forms whose Chern–Weil periods on the frames of `ℂ^N` are the values of a level
form nonempty affine spaces that decrease with `N`, so one form serves every `N`.  Cycles of the
orbit space of the frames of `ℓ²` come from finitely many coordinates, so it serves there too.

## Main results

* `ChernSimons.Universal.exists_affineSubspace_periods`: the affine spaces.
* `ChernSimons.Universal.exists_form_periods`: the invariant form on the universal base.
-/

open Bundle MulOpposite AlgebraicTopology Manifold ContinuousLinearMap
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace ChernSimons.Universal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

section Affine

variable {EB HB : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} {B : Type} [TopologicalSpace B] [ChartedSpace HB B]
  [IsManifold IB ∞ B]
  {EP HP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} {P : PrincipalBundle.{0} G B} [ChartedSpace HP P.E]
  [IsManifold IP ∞ P.E] {hP : P.IsSmooth IB I IP}
  {Θ : ∀ p : P.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G}

/-- The invariant forms whose Chern–Weil form has given periods are an affine space. -/
theorem exists_affineSubspace_periods (hΘ : P.IsConnection I IP hP Θ)
    (c : (SmoothSimplex IB B 4 →₀ ℤ) → ℝ) :
    ∃ S : AffineSubspace ℝ (LieGroup.invariantForms I G 2), ∀ pol, pol ∈ S ↔
      ∀ Ω : (b : B) → TangentSpace IB b [⋀^Fin 4]→L[ℝ] ℝ, IsSmoothForm IB Ω →
        Manifold.pullback IP IB P.proj Ω = LieGroup.invariantForms.chernWeilForm I IP pol Θ →
        ∀ z : SmoothSimplex IB B 4 →₀ ℤ, chainBoundary 3 z = 0 →
          chainIntegral IB Ω z = c z := by
  refine ⟨{ carrier := {pol | _}, smul_vsub_vadd_mem' := ?_ }, fun pol => Iff.rfl⟩
  intro r a b x ha hb hx Ω _ hΩ z hz
  obtain ⟨Ωa, hΩas, hΩa⟩ := hΘ.exists_baseForm a
  obtain ⟨Ωb, hΩbs, hΩb⟩ := hΘ.exists_baseForm b
  obtain ⟨Ωx, hΩxs, hΩx⟩ := hΘ.exists_baseForm x
  have hpol : r • (a -ᵥ b) +ᵥ x = r • (a + (-1 : ℝ) • b) + x := by
    rw [vsub_eq_sub, vadd_eq_add, neg_one_smul, sub_eq_add_neg]
  rw [hpol, LieGroup.chernWeilForm_add, LieGroup.chernWeilForm_smul, LieGroup.chernWeilForm_add,
    LieGroup.chernWeilForm_smul, ← hΩa, ← hΩb, ← hΩx, ← pullback_smul, ← pullback_add,
    ← pullback_smul, ← pullback_add] at hΩ
  have heq : Ω = r • (Ωa + (-1 : ℝ) • Ωb) + Ωx := by
    refine sub_eq_zero.1 (eq_zero_of_pullback_eq_zero (I := IP) P.surjective_proj
      hP.surjective_mfderiv_proj ?_)
    funext p
    refine ContinuousAlternatingMap.ext fun v => ?_
    exact sub_eq_zero.2 (congrArg (fun T : EP [⋀^Fin 4]→L[ℝ] ℝ => T v) (congrFun hΩ p))
  rw [heq, chainIntegral_add ((hΩas.add (hΩbs.const_smul _)).const_smul _) hΩxs,
    chainIntegral_const_smul, chainIntegral_add hΩas (hΩbs.const_smul _),
    chainIntegral_const_smul, ha Ωa hΩas hΩa z hz, hb Ωb hΩbs hΩb z hz, hx Ωx hΩxs hΩx z hz]
  ring

/-- The Chern–Weil form on the base is closed. -/
theorem extDeriv_baseForm_eq_zero (hΘ : P.IsConnection I IP hP Θ)
    (pol : LieGroup.invariantForms I G 2) {Ω : (b : B) → TangentSpace IB b [⋀^Fin 4]→L[ℝ] ℝ}
    (hΩs : IsSmoothForm IB Ω)
    (hΩ : Manifold.pullback IP IB P.proj Ω = LieGroup.invariantForms.chernWeilForm I IP pol Θ) :
    extDeriv IB Ω = 0 := by
  refine eq_zero_of_pullback_eq_zero (I := IP) P.surjective_proj hP.surjective_mfderiv_proj ?_
  rw [← extDeriv_pullback hΩs hP.contMDiff_proj, hΩ]
  exact LieGroup.extDeriv_chernWeilForm pol (LieGroup.isSmoothForm_oneForm hΘ.contMDiff)

end Affine

variable [CompactSpace G] (R : FrameRep I G) {EG BG : Type} [TopologicalSpace EG]
  [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {K' : Type} [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] [CompleteSpace K']

/-- The Chern–Weil form of `pol` has on the cycles of the orbit space of the frames of `K` the
values of the cocycle `α` pulled back by `γ`. -/
def HasPeriods (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (pol : LieGroup.invariantForms I G 2) (γ : C(frameBase R K, BG))
    (α : singularCocyclesB ℤ BG ℤ 4) : Prop :=
  ∀ Ω : (b : frameBase R K) → TangentSpace 𝓘(ℝ, frameModel R K) b [⋀^Fin 4]→L[ℝ] ℝ,
    IsSmoothForm 𝓘(ℝ, frameModel R K) Ω →
    Manifold.pullback 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] K) 𝓘(ℝ, frameModel R K)
        (frameBundle R K).proj Ω =
      LieGroup.invariantForms.chernWeilForm I 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] K) pol
        (frameConnection R K) →
    ∀ z : SmoothSimplex 𝓘(ℝ, frameModel R K) (frameBase R K) 4 →₀ ℤ, chainBoundary 3 z = 0 →
      chainIntegral 𝓘(ℝ, frameModel R K) Ω z =
        (pulledCochain 𝓘(ℝ, frameModel R K) γ α.1 z : ℝ)

/-- The map of frames of an isometry is a map of connections. -/
theorem map_mem_connectionMaps {j : K' →L[ℂ] K} (hj : adjoint j ∘L j = 1) :
    FrameSpace.map j hj ∈ PrincipalBundle.connectionMaps (P := frameBundle R K)
      (Q := frameBundle R K') (IP := 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] K))
      (IQ := 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] K'))
      (frameConnection R K) (frameConnection R K') :=
  ⟨FrameSpace.contMDiff_map _ _, fun g F => FrameSpace.map_smul _ _ (op g) F,
    frameConnection_comp_mfderiv_map R _ _⟩

variable [IsTopologicalGroup G]

/-- The periods pass to the frames of a subspace. -/
theorem HasPeriods.of_isometry [NormalSpace (frameBase R K')] [ParacompactSpace (frameBase R K')]
    {j : K' →L[ℂ] K} (hj : adjoint j ∘L j = 1) {pol : LieGroup.invariantForms I G 2}
    {γ : C(frameBase R K, BG)}
    (hγ : letI : MulAction G (frameBundle R K).E :=
        MulAction.compHom _ (MulEquiv.inv' G).toMonoidHom
      IsPrincipalBundle.IsClassifyingMap G ξ (frameBundle R K).proj γ)
    {γ' : C(frameBase R K', BG)}
    (hγ' : letI : MulAction G (frameBundle R K').E :=
        MulAction.compHom _ (MulEquiv.inv' G).toMonoidHom
      IsPrincipalBundle.IsClassifyingMap G ξ (frameBundle R K').proj γ')
    {α : singularCocyclesB ℤ BG ℤ 4} (h : HasPeriods R K pol γ α) :
    HasPeriods R K' pol γ' α := by
  intro Ω _ hΩ z hz
  obtain ⟨Ω', hΩ's, hΩ'⟩ := (isConnection_frameConnection R K).exists_baseForm pol
  exact chainIntegral_eq_pulledCochain (isConnection_frameConnection R K)
    (frameBundle_isSmooth R K') (map_mem_connectionMaps R hj) pol hΩ' hΩ hγ hγ' α
    (h Ω' hΩ's hΩ') hz

/-- One invariant form has, on every finite stage, the periods given by a classifying map and a
cocycle. -/
theorem exists_form_periods_finite (hξ : IsUniversalPrincipalBundle G ξ)
    (α : singularCocyclesB ℤ BG ℤ 4) :
    ∃ pol : LieGroup.invariantForms I G 2, ∀ k : ℕ,
      ∃ γ : C(frameBase R (EuclideanSpace ℂ (Fin (R.n + k))), BG),
        (letI : MulAction G (frameBundle R (EuclideanSpace ℂ (Fin (R.n + k)))).E :=
            MulAction.compHom _ (MulEquiv.inv' G).toMonoidHom
         IsPrincipalBundle.IsClassifyingMap G ξ
           (frameBundle R (EuclideanSpace ℂ (Fin (R.n + k)))).proj γ) ∧
        HasPeriods R (EuclideanSpace ℂ (Fin (R.n + k))) pol γ α := by
  have hmod : ∀ M : ℕ, FiniteDimensional ℝ (frameModel R (EuclideanSpace ℂ (Fin M))) :=
    fun M => finiteDimensional_frameModel R _
  have hlc : ∀ M : ℕ, LocallyCompactSpace (frameBase R (EuclideanSpace ℂ (Fin M))) :=
    fun M => Manifold.locallyCompact_of_finiteDimensional
      𝓘(ℝ, frameModel R (EuclideanSpace ℂ (Fin M)))
  have hreg : ∀ M : ℕ, RegularSpace (frameBundle R (EuclideanSpace ℂ (Fin M))).E :=
    fun M => FrameSpace.isOpenEmbedding_coe.isInducing.regularSpace
  have hγex := fun k : ℕ =>
    (frameBundle R (EuclideanSpace ℂ (Fin (R.n + k)))).exists_isClassifyingMap_inv hξ
  choose γN hγN using hγex
  have hS := fun k : ℕ => exists_affineSubspace_periods
    (isConnection_frameConnection R (EuclideanSpace ℂ (Fin (R.n + k))))
    (fun z => (pulledCochain 𝓘(ℝ, frameModel R (EuclideanSpace ℂ (Fin (R.n + k))))
      (γN k) α.1 z : ℝ))
  choose S hS using hS
  have := LieGroup.finiteDimensional_invariantForms (I := I) (G := G) (p := 2)
  have hanti : Antitone S := fun k l hkl pol hpol =>
    (hS k pol).2 (HasPeriods.of_isometry R
      (adjoint_comp_self_of_isometry (coordIsometry (Fin.castLEEmb (Nat.add_le_add_left hkl R.n))))
      (hγN l) (hγN k) ((hS l pol).1 hpol))
  have hne : ∀ k, (S k : Set (LieGroup.invariantForms I G 2)).Nonempty := fun k => by
    obtain ⟨pol, hpol⟩ := exists_form_periods_frames R hξ (Nat.le_add_right R.n k) (hγN k) α
    exact ⟨pol, (hS k pol).2 hpol⟩
  obtain ⟨pol, hpol⟩ := AffineSubspace.exists_forall_mem_of_antitone S hanti hne
  exact ⟨pol, fun k => ⟨γN k, hγN k, (hS k pol).1 (hpol k)⟩⟩

/-- **One invariant form with the periods of a level on the universal base.** -/
theorem exists_form_periods (hξ : IsUniversalPrincipalBundle G ξ)
    (lam : singularCohomologyB ℤ BG ℤ 4) :
    ∃ pol : LieGroup.InvariantQuadraticForm I G, ∀ γ : C(frameBase R EllTwo, BG),
      (letI : MulAction G (frameBundle R EllTwo).E :=
          MulAction.compHom _ (MulEquiv.inv' G).toMonoidHom
       IsPrincipalBundle.IsClassifyingMap G ξ (frameBundle R EllTwo).proj γ) →
      ∀ α : singularCocyclesB ℤ BG ℤ 4,
        (Submodule.Quotient.mk α : singularCohomologyB ℤ BG ℤ 4) = lam →
        HasPeriods R EllTwo pol γ α := by
  obtain ⟨α₀, hα₀⟩ := Submodule.Quotient.mk_surjective _ lam
  obtain ⟨pol, hpol⟩ := exists_form_periods_finite R hξ α₀
  refine ⟨pol, fun γ hγ α hα Ω hΩs hΩ z hz => ?_⟩
  obtain ⟨N₀, -, hN₀⟩ := exists_cycle_finiteBase R hz
  obtain ⟨z', hz', -, hint, hval⟩ := hN₀ (R.n + N₀) (Nat.le_add_left _ _)
  obtain ⟨γ', hγ', hper⟩ := hpol N₀
  have hjb := contMDiff_frameBaseMap R (coordIncl (R.n + N₀)) (adjoint_coordIncl_comp _)
  obtain ⟨Ω', hΩ's, hΩ'⟩ :=
    (isConnection_frameConnection R (EuclideanSpace ℂ (Fin (R.n + N₀)))).exists_baseForm pol
  rw [← hint Ω hΩs (extDeriv_baseForm_eq_zero (isConnection_frameConnection R EllTwo) pol hΩs hΩ),
    chainIntegral_pushChain hjb,
    pullback_baseForm_eq (isConnection_frameConnection R EllTwo) (frameBundle_isSmooth R _)
      (map_mem_connectionMaps R (adjoint_coordIncl_comp _))
      hjb (fun F => (frameProj_map R _ (adjoint_coordIncl_comp _) F).symm) pol hΩ hΩ',
    hper Ω' hΩ's hΩ' z' hz', ← hval γ α, pulledCochain_pushChain]
  have := finiteDimensional_frameModel R (EuclideanSpace ℂ (Fin (R.n + N₀)))
  have := Manifold.locallyCompact_of_finiteDimensional
    (M := frameBase R (EuclideanSpace ℂ (Fin (R.n + N₀))))
    𝓘(ℝ, frameModel R (EuclideanSpace ℂ (Fin (R.n + N₀))))
  let _ : MulAction G (frameBundle R EllTwo).E :=
    MulAction.compHom _ (MulEquiv.inv' G).toMonoidHom
  let _ : MulAction G (frameBundle R (EuclideanSpace ℂ (Fin (R.n + N₀)))).E :=
    MulAction.compHom _ (MulEquiv.inv' G).toMonoidHom
  have h : IsPrincipalBundle.IsClassifyingMap G ξ
      (frameBundle R (EuclideanSpace ℂ (Fin (R.n + N₀)))).proj
      (γ.comp ⟨frameBaseMap R (coordIncl (R.n + N₀)) (adjoint_coordIncl_comp _), hjb.continuous⟩) :=
    hγ.comp (frameBundle R _).isPrincipalBundle_inv
      ⟨FrameSpace.map (coordIncl (R.n + N₀)) (adjoint_coordIncl_comp _), (FrameSpace.contMDiff_map _ (adjoint_coordIncl_comp _)).continuous⟩
      (fun g F => FrameSpace.map_smul (coordIncl (R.n + N₀)) (adjoint_coordIncl_comp _) (op g⁻¹) F)
      ⟨frameBaseMap R (coordIncl (R.n + N₀)) (adjoint_coordIncl_comp _), hjb.continuous⟩
      fun F => frameProj_map R _ (adjoint_coordIncl_comp _) F
  rw [pulledCochain_eq_of_mk_eq γ' (hα₀.trans hα.symm) hz']
  exact congrArg Int.cast (pulledCochain_eq_of_homotopic (hγ'.homotopic h) α hz')

end ChernSimons.Universal
