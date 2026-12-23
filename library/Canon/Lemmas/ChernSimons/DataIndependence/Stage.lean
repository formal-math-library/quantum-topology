/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ChernSimons.Universal.BundleMap
import Canon.Lemmas.ChernSimons.Universal.ChainsToFinite
import Canon.Lemmas.ChernSimons.Universal.Maps
import Canon.Lemmas.ChernSimons.Universal.PeriodsFrames
import Canon.Lemmas.ChernSimons.Universal.RepresentationExists
import Canon.Lemmas.ChernSimons.Universal.ThreeForms
import Canon.Lemmas.Gauge.BundleProduct
import Canon.Lemmas.Geometry.Manifold.ChainHomotopy
import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-!
# A stage without real third cohomology

The classifying space of a compact Lie group has no real cohomology of degree three.  Here this is
said of finite stages.  The frames of `ℂ^N` map equivariantly to those of `ℂ^(4N)`, and every real
cocycle of degree three on the orbit space of the latter vanishes on the images of the cycles of the
orbit space of the former.  A bundle with a connection over a compact manifold maps to the frames of
some `ℂ^N`, and an embedding of its base in a vector space makes the map injective.

## Main results

* `ChernSimons.Universal.exists_baseMap_of_tower`: the stage of a tower.
* `ChernSimons.Universal.exists_frameBase_map`: the frames of `ℂ^N`.
* `ChernSimons.Universal.exists_injective_bundleMap`: the bundles over compact manifolds.
-/

open MulOpposite Manifold ContinuousLinearMap TopologicalSpace
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace ChernSimons.Universal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G]

section Tower

variable {EB HB : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {EP HP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [FiniteDimensional ℝ EP]
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} [IP.Boundaryless]
  {P : PrincipalBundle.{0} G B} [ChartedSpace HP P.E] [IsManifold IP ∞ P.E]
  {E₂ H₂ : Type} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [TopologicalSpace H₂] {J₂ : ModelWithCorners ℝ E₂ H₂} [J₂.Boundaryless]
  {W₂ : Type} [TopologicalSpace W₂] [ChartedSpace H₂ W₂] [IsManifold J₂ ∞ W₂] [MulAction Gᵐᵒᵖ W₂]
  {E₃ H₃ : Type} [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
  [TopologicalSpace H₃] {J₃ : ModelWithCorners ℝ E₃ H₃}
  {W₃ : Type} [TopologicalSpace W₃] [ChartedSpace H₃ W₃] [IsManifold J₃ ∞ W₃] [MulAction Gᵐᵒᵖ W₃]
  {EB' HB' : Type} [NormedAddCommGroup EB'] [NormedSpace ℝ EB'] [FiniteDimensional ℝ EB']
  [TopologicalSpace HB'] {IB' : ModelWithCorners ℝ EB' HB'} [IB'.Boundaryless]
  {B' : Type} [TopologicalSpace B'] [ChartedSpace HB' B'] [IsManifold IB' ∞ B'] [T2Space B']
  {EP' HP' : Type} [NormedAddCommGroup EP'] [NormedSpace ℝ EP'] [TopologicalSpace HP']
  {IP' : ModelWithCorners ℝ EP' HP'} {P' : PrincipalBundle.{0} G B'} [ChartedSpace HP' P'.E]
  [IsManifold IP' ∞ P'.E]

/-- **A stage of a tower.** A smooth bundle maps equivariantly through two manifolds, by maps that
make closed forms exact, into the part over a relatively compact open set of the base of a bundle.
Then a real cocycle of degree three vanishes on the images of the cycles of its base. -/
theorem exists_baseMap_of_tower {hP : P.IsSmooth IB I IP}
    {Θ : ∀ p : P.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G} (hΘ : P.IsConnection I IP hP Θ)
    (hP' : P'.IsSmooth IB' I IP')
    (h₂ : ContMDiff (J₂.prod I) J₂ ∞ fun z : W₂ × G => op z.2 • z.1)
    {f₁ : P.E → W₂} (hf₁ : ContMDiff IP J₂ ∞ f₁)
    (hf₁g : ∀ (g : G) p, f₁ (op g • p) = op g • f₁ p)
    {f₂ : W₂ → W₃} (hf₂ : ContMDiff J₂ J₃ ∞ f₂)
    (hf₂g : ∀ (g : G) w, f₂ (op g • w) = op g • f₂ w)
    {f₃ : W₃ → P'.E} (hf₃ : ContMDiff J₃ IP' ∞ f₃)
    (hf₃g : ∀ (g : G) w, f₃ (op g • w) = op g • f₃ w)
    {O : Opens B'} (hO : IsCompact (closure (O : Set B'))) (hfO : ∀ w, P'.proj (f₃ w) ∈ O)
    (hex₂ : ∀ ψ : (w : W₃) → TangentSpace J₃ w [⋀^Fin 3]→L[ℝ] ℝ, IsSmoothForm J₃ ψ →
      extDeriv J₃ ψ = 0 → ∃ β : (w : W₂) → TangentSpace J₂ w [⋀^Fin 2]→L[ℝ] ℝ,
        IsSmoothForm J₂ β ∧ extDeriv J₂ β = Manifold.pullback J₂ J₃ f₂ ψ)
    (hex₁ : ∀ ψ : (w : W₂) → TangentSpace J₂ w [⋀^Fin 1]→L[ℝ] ℝ, IsSmoothForm J₂ ψ →
      extDeriv J₂ ψ = 0 → ∃ μ : (p : P.E) → TangentSpace IP p [⋀^Fin 0]→L[ℝ] ℝ,
        IsSmoothForm IP μ ∧ extDeriv IP μ = Manifold.pullback IP J₂ f₁ ψ) :
    ∃ (f : B → B') (hf : ContMDiff IB IB' ∞ f), (∀ p, f (P.proj p) = P'.proj (f₃ (f₂ (f₁ p)))) ∧
      ∀ U : (SmoothSimplex IB' B' 3 →₀ ℤ) →+ ℝ, (∀ b, U (chainBoundary 3 b) = 0) →
        ∀ z : SmoothSimplex IB B 3 →₀ ℤ, chainBoundary 2 z = 0 → U (pushChain hf 3 z) = 0 := by
  have hF : ContMDiff IP IP' ∞ fun p => f₃ (f₂ (f₁ p)) := hf₃.comp (hf₂.comp hf₁)
  have hFg : ∀ (g : G) p, f₃ (f₂ (f₁ (op g • p))) = op g • f₃ (f₂ (f₁ p)) :=
    fun g p => by rw [hf₁g, hf₂g, hf₃g]
  obtain ⟨f, hf, hfF⟩ := hP.exists_baseMap hP' hF hFg
  have hfmem : ∀ b, f b ∈ O := fun b => by
    obtain ⟨p, rfl⟩ := P.surjective_proj b
    rw [hfF]
    exact hfO _
  let fO : B → O := fun b => ⟨f b, hfmem b⟩
  have hfO' : ContMDiff IB IB' ∞ fO := fun b =>
    (ContMDiffWithinAt.subtypeVal_comp_iff (I := IB) (I' := IB') O fO _ b).1 (hf b)
  let π₃ : W₃ → O := fun w => ⟨P'.proj (f₃ w), hfO w⟩
  have hπ₃ : ContMDiff J₃ IB' ∞ π₃ := fun w =>
    (ContMDiffWithinAt.subtypeVal_comp_iff (I := J₃) (I' := IB') O π₃ _ w).1
      ((hP'.contMDiff_proj.comp hf₃) w)
  have hπ₃g : ∀ (g : G) w, π₃ (op g • w) = π₃ w := fun g w => Subtype.ext (by
    show P'.proj (f₃ (op g • w)) = P'.proj (f₃ w)
    rw [hf₃g, P'.proj_smul])
  refine ⟨f, hf, hfF, fun U hU z hz => ?_⟩
  obtain ⟨η, hη, hdη, hper⟩ := PeriodRealisation.exists_closedForm_of_isCompact O hO U hU
  have h := hper (pushChain hfO' 3 z) (by rw [chainBoundary_pushChain, hz, map_zero])
  rw [chainIntegral_pushChain hfO', pushChain_pushChain hfO' contMDiff_subtype_val,
    chainIntegral_threeForm_eq_zero hΘ h₂ hf₁ hf₁g hf₂ hf₂g hπ₃ hπ₃g hfO'
      (fun p => Subtype.ext (hfF p).symm) hex₂ hex₁ hη hdη hz] at h
  exact h.symm

end Tower

section Frames

variable (R : FrameRep I G)

omit [FiniteDimensional ℝ E] [CompactSpace G] in
/-- The normalisation and one step of the tower make closed forms exact. -/
theorem FrameSpace.exists_extDeriv_eq_pullback_tubeStep {N q : ℕ} (hN : R.n ≤ N)
    {η : (F : tube R (EuclideanSpace ℂ (Fin (N + N)))) →
      TangentSpace 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] EuclideanSpace ℂ (Fin (N + N))) F
        [⋀^Fin (q + 1)]→L[ℝ] ℝ}
    (hη : IsSmoothForm _ η) (hd : extDeriv _ η = 0) :
    ∃ β : (F : FrameSpace R (EuclideanSpace ℂ (Fin N))) →
        TangentSpace 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] EuclideanSpace ℂ (Fin N)) F
          [⋀^Fin q]→L[ℝ] ℝ,
      IsSmoothForm _ β ∧ extDeriv _ β =
        Manifold.pullback 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] EuclideanSpace ℂ (Fin N))
          𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] EuclideanSpace ℂ (Fin (N + N)))
          (fun F => tubeStep R N (toTube R F)) η := by
  obtain ⟨β, hβ⟩ := pullback_tubeStep_mem_exactForms hN hη hd
  refine ⟨_, β.2.pullback (contMDiff_toTube R),
    (extDeriv_pullback β.2 (contMDiff_toTube R)).trans ?_⟩
  exact (congrArg _ hβ).trans (pullback_comp (contMDiff_tubeStep.mdifferentiable (by simp))
    ((contMDiff_toTube R).mdifferentiable (by simp)) η).symm

/-- **The frames of `ℂ^N` map to the frames of `ℂ^(4N)`.** The polar normalisation and two steps of
the tower of tubes carry the frames of `ℂ^N` into those of `ℂ^(4N)`.  On the orbit spaces no real
cocycle of degree three has a nonzero value on the image of a cycle. -/
theorem exists_frameBase_map {N : ℕ} (hN : R.n ≤ N) :
    ∃ (F : FrameSpace R (EuclideanSpace ℂ (Fin N)) →
          FrameSpace R (EuclideanSpace ℂ (Fin ((N + N) + (N + N)))))
      (f : frameBase R (EuclideanSpace ℂ (Fin N)) →
          frameBase R (EuclideanSpace ℂ (Fin ((N + N) + (N + N)))))
      (hf : ContMDiff 𝓘(ℝ, frameModel R (EuclideanSpace ℂ (Fin N)))
          𝓘(ℝ, frameModel R (EuclideanSpace ℂ (Fin ((N + N) + (N + N))))) ∞ f),
      ContMDiff 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] EuclideanSpace ℂ (Fin N))
        𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] EuclideanSpace ℂ (Fin ((N + N) + (N + N)))) ∞ F ∧
      (∀ (g : G) p, F (op g • p) = op g • F p) ∧
      (∀ p, f (frameProj R _ p) = frameProj R _ (F p)) ∧
      ∀ U : (SmoothSimplex 𝓘(ℝ, frameModel R (EuclideanSpace ℂ (Fin ((N + N) + (N + N)))))
          (frameBase R (EuclideanSpace ℂ (Fin ((N + N) + (N + N))))) 3 →₀ ℤ) →+ ℝ,
        (∀ b, U (chainBoundary 3 b) = 0) →
        ∀ z : SmoothSimplex 𝓘(ℝ, frameModel R (EuclideanSpace ℂ (Fin N)))
            (frameBase R (EuclideanSpace ℂ (Fin N))) 3 →₀ ℤ,
          chainBoundary 2 z = 0 → U (pushChain hf 3 z) = 0 := by
  have hfin : ∀ M : ℕ, FiniteDimensional ℝ
      (EuclideanSpace ℂ (Fin R.n) →L[ℂ] EuclideanSpace ℂ (Fin M)) :=
    fun M => FiniteDimensional.complexToReal _
  have hmod : ∀ M : ℕ, FiniteDimensional ℝ (frameModel R (EuclideanSpace ℂ (Fin M))) :=
    fun M => finiteDimensional_frameModel R _
  have hN₂ : R.n ≤ N + N := by omega
  let K₄ := EuclideanSpace ℂ (Fin ((N + N) + (N + N)))
  let O : Opens (frameBase R K₄) :=
    ⟨frameProj R K₄ '' FrameSpace.tube R K₄,
      (frameBundle R K₄).isOpenMap_proj _ (FrameSpace.tube R K₄).isOpen⟩
  have hf₁g : ∀ (g : G) (F : FrameSpace R (EuclideanSpace ℂ (Fin N))),
      FrameSpace.tubeStep R N (FrameSpace.toTube R (op g • F)) =
        op g • FrameSpace.tubeStep R N (FrameSpace.toTube R F) := fun g F => by
    rw [FrameSpace.toTube_smul]
    exact Subtype.ext (FrameSpace.tubeStep_smul _ (op g))
  have hf₂g : ∀ (g : G) (F : FrameSpace.tube R (EuclideanSpace ℂ (Fin (N + N)))),
      FrameSpace.tubeStep R (N + N) (op g • F) = op g • FrameSpace.tubeStep R (N + N) F :=
    fun g F => Subtype.ext (FrameSpace.tubeStep_smul F (op g))
  have hf₁ := FrameSpace.contMDiff_tubeStep.comp
    (FrameSpace.contMDiff_toTube R (K := EuclideanSpace ℂ (Fin N)))
  have h := exists_baseMap_of_tower
    (isConnection_frameConnection R (EuclideanSpace ℂ (Fin N))) (frameBundle_isSmooth R K₄)
    (FrameSpace.contMDiff_smul_tube R _)
    (f₁ := fun F => FrameSpace.tubeStep R N (FrameSpace.toTube R F)) hf₁ hf₁g
    (f₂ := FrameSpace.tubeStep R (N + N)) FrameSpace.contMDiff_tubeStep hf₂g
    (f₃ := fun F => F.1) contMDiff_subtype_val (fun g F => rfl) (O := O)
    (FrameSpace.isCompact_closure_image_tube R) (fun F => Set.mem_image_of_mem _ F.2)
    (fun τ hτ hdτ => (FrameSpace.pullback_tubeStep_mem_exactForms hN₂ hτ hdτ).elim
      fun β hβ => ⟨β.1, β.2, hβ⟩)
    fun τ hτ hdτ => FrameSpace.exists_extDeriv_eq_pullback_tubeStep R hN hτ hdτ
  obtain ⟨f, hf, hfF, hU⟩ := h
  exact ⟨fun F => (FrameSpace.tubeStep R (N + N)
      (FrameSpace.tubeStep R N (FrameSpace.toTube R F))).1, f, hf,
    contMDiff_subtype_val.comp (FrameSpace.contMDiff_tubeStep.comp hf₁),
    fun g F => congrArg Subtype.val
      ((congrArg (FrameSpace.tubeStep R (N + N)) (hf₁g g F)).trans (hf₂g g _)), hfF, hU⟩

end Frames

section Product

variable {EX HX : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX} {X : Type} [TopologicalSpace X] [ChartedSpace HX X]
  [IsManifold IX ∞ X]
  {EB HB : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} {B : Type} [TopologicalSpace B] [ChartedSpace HB B]
  [IsManifold IB ∞ B]
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A map to the product of a vector space with a manifold kills the cycles that its second
component kills. -/
theorem apply_pushChain_prodMk_eq_zero {f : X → B} (hf : ContMDiff IX IB ∞ f) {s : X → W}
    (hs : ContMDiff IX 𝓘(ℝ, W) ∞ s)
    (h : ∀ U : (SmoothSimplex IB B 3 →₀ ℤ) →+ ℝ, (∀ b, U (chainBoundary 3 b) = 0) →
      ∀ z : SmoothSimplex IX X 3 →₀ ℤ, chainBoundary 2 z = 0 → U (pushChain hf 3 z) = 0)
    (U : (SmoothSimplex (𝓘(ℝ, W).prod IB) (W × B) 3 →₀ ℤ) →+ ℝ)
    (hU : ∀ b, U (chainBoundary 3 b) = 0) {z : SmoothSimplex IX X 3 →₀ ℤ}
    (hz : chainBoundary 2 z = 0) : U (pushChain (hs.prodMk hf) 3 z) = 0 := by
  have hK : ContMDiff (𝓘(ℝ, ℝ).prod IX) (𝓘(ℝ, W).prod IB) ∞
      fun p : ℝ × X => (p.1 • s p.2, f p.2) :=
    (contMDiff_fst.smul (hs.comp contMDiff_snd)).prodMk (hf.comp contMDiff_snd)
  have h0 : ContMDiff IB (𝓘(ℝ, W).prod IB) ∞ fun b : B => ((0 : W), b) :=
    contMDiff_const.prodMk contMDiff_id
  have h1 := chainBoundary_pushChain_crossOne_three hK z
  rw [hz, map_zero, map_zero, add_zero] at h1
  have h2 := congrArg U h1
  rw [hU, map_sub] at h2
  refine (congrArg U (pushChain_congr _ _ (fun x => by simp) 3 z)).trans
    ((sub_eq_zero.1 h2.symm).trans ?_)
  rw [pushChain_congr _ (h0.comp hf) (fun x => by simp), ← pushChain_pushChain hf h0]
  exact h (U.comp (pushChain h0 3).toAddMonoidHom)
    (fun b => (congrArg U (chainBoundary_pushChain h0 3 b)).symm.trans (hU _)) z hz

end Product

variable {EX HX : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [FiniteDimensional ℝ EX]
  [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX}
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [SecondCountableTopology X]
  [ChartedSpace HX X] [IsManifold IX ∞ X]
  {EQ HQ : Type} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] [TopologicalSpace HQ]
  {IQ : ModelWithCorners ℝ EQ HQ} {Q : PrincipalBundle.{0} G X} [ChartedSpace HQ Q.E]
  [IsManifold IQ ∞ Q.E] {hQ : Q.IsSmooth IX I IQ}
  {A : ∀ q : Q.E, TangentSpace IQ q →L[ℝ] GroupLieAlgebra I G}

/-- A bundle with a connection over a compact manifold maps equivariantly to the frames of finitely
many coordinates. -/
theorem exists_frameMap_finite (R : FrameRep I G) (hA : Q.IsConnection I IQ hQ A) :
    ∃ N, R.n ≤ N ∧ ∃ F : Q.E → FrameSpace R (EuclideanSpace ℂ (Fin N)),
      ContMDiff IQ 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] EuclideanSpace ℂ (Fin N)) ∞ F ∧
      ∀ (g : G) q, F (op g • q) = op g • F q := by
  obtain ⟨F, hF, hFg, -⟩ := connectionMaps_frameBundle_nonempty R hA
  obtain ⟨f, hf, hfF⟩ := hQ.exists_baseMap (frameBundle_isSmooth R EllTwo) hF hFg
  obtain ⟨N, hN⟩ := exists_subset_image_truncatable R (isCompact_range hf.continuous)
  have hFN : ∀ q, F q ∈ truncatable R (max R.n N) := fun q => by
    obtain ⟨F', hF', h⟩ := hN ⟨Q.proj q, hfF q⟩
    obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.1 (Quotient.exact h.symm)
    rw [← hg]
    exact smul_mem_truncatable R (truncatable_mono R (le_max_right _ _) hF') (unop g)
  obtain ⟨r, D, hr, hrG, -⟩ := exists_truncation R (nonempty_truncatable R (le_max_left R.n N))
  exact ⟨_, le_max_left _ _, fun q => r (F q), hr.comp_contMDiff hF hFN,
    fun g q => (congrArg r (hFg g q)).trans (hrG g _ (hFN q))⟩

/-- **A stage without real third cohomology.** A principal bundle with a connection over a compact
manifold has an equivariant map, injective on the bases, to a bundle over a manifold `C` such that
every real cocycle of degree three of `C` vanishes on the images of the cycles of the base. -/
theorem exists_injective_bundleMap [T2Space G] (hA : Q.IsConnection I IQ hQ A) :
    ∃ (EC HC C EV HV : Type) (_ : NormedAddCommGroup EC) (_ : NormedSpace ℝ EC)
      (_ : TopologicalSpace HC) (IC : ModelWithCorners ℝ EC HC) (_ : TopologicalSpace C)
      (_ : ChartedSpace HC C) (_ : IsManifold IC ∞ C) (V : PrincipalBundle.{0} G C)
      (_ : NormedAddCommGroup EV) (_ : NormedSpace ℝ EV) (_ : TopologicalSpace HV)
      (IV : ModelWithCorners ℝ EV HV) (_ : ChartedSpace HV V.E) (_ : IsManifold IV ∞ V.E)
      (φ : X → C) (hφ : ContMDiff IX IC ∞ φ) (Φ : Q.E → V.E),
      V.IsSmooth IC I IV ∧ ContMDiff IQ IV ∞ Φ ∧ Function.Injective φ ∧
      (∀ (g : G) q, Φ (op g • q) = op g • Φ q) ∧ (∀ q, φ (Q.proj q) = V.proj (Φ q)) ∧
      ∀ U : (SmoothSimplex IC C 3 →₀ ℤ) →+ ℝ, (∀ b, U (chainBoundary 3 b) = 0) →
        ∀ z : SmoothSimplex IX X 3 →₀ ℤ, chainBoundary 2 z = 0 → U (pushChain hφ 3 z) = 0 := by
  obtain ⟨R⟩ := exists_frameRep I G
  obtain ⟨N, hN, F₀, hF₀, hF₀g⟩ := exists_frameMap_finite R hA
  obtain ⟨F₁, f₁, hf₁, hF₁, hF₁g, hfF₁, hU⟩ := exists_frameBase_map R hN
  obtain ⟨f₀, hf₀, hfF₀⟩ := hQ.exists_baseMap (frameBundle_isSmooth R _) hF₀ hF₀g
  obtain ⟨m, s, hs, hsi, -⟩ := exists_embedding_euclidean_of_compact (I := IX) (M := X)
  let K₄ := EuclideanSpace ℂ (Fin ((N + N) + (N + N)))
  let W := EuclideanSpace ℝ (Fin m)
  let P := frameBundle R K₄
  let _ := P.prodTotalChartedSpace (H' := EuclideanSpace ℂ (Fin R.n) →L[ℂ] K₄) (HX := W) W
  have := P.isManifold_prodTotal 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] K₄) 𝓘(ℝ, W) W
  refine ⟨_, _, W × frameBase R K₄, _, _, _, _, _, 𝓘(ℝ, W).prod 𝓘(ℝ, frameModel R K₄), _, _,
    inferInstance, P.prod W (Homeomorph.refl _), _, _, _,
    𝓘(ℝ, W).prod 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] K₄), _, this,
    fun x => (s x, f₁ (f₀ x)), hs.prodMk (hf₁.comp hf₀), fun q => (s (Q.proj q), F₁ (F₀ q)),
    (frameBundle_isSmooth R K₄).prod 𝓘(ℝ, W) W, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hs.comp hQ.contMDiff_proj).prodMk (hF₁.comp hF₀)
  · exact fun x y h => hsi.injective (congrArg Prod.fst h)
  · exact fun g q => Prod.ext (congrArg s (Q.proj_smul (op g) q))
      ((congrArg F₁ (hF₀g g q)).trans (hF₁g g _))
  · exact fun q => Prod.ext rfl ((congrArg f₁ (hfF₀ q)).trans (hfF₁ _))
  · refine fun U₀ hU₀ z hz => apply_pushChain_prodMk_eq_zero (hf₁.comp hf₀) hs
      (fun U' hU' z hz => ?_) U₀ hU₀ hz
    rw [← pushChain_pushChain hf₀ hf₁]
    exact hU U' hU' _ (by rw [chainBoundary_pushChain, hz, map_zero])

end ChernSimons.Universal
