/-
The maps of Chern–Simons lines of bundle maps over diffeomorphisms.
-/
import Canon.Lemmas.ChernSimons.ClassicalLine
import Canon.Lemmas.Gauge.BundleMapInverse
import Canon.Lemmas.Manifold.OrientationPreserves

/-!
# Maps of Chern–Simons lines

A bundle map over an orientation-preserving diffeomorphism that pulls a connection back to another
gives a bijection of classifying maps and a map of Chern–Simons lines, and this map is unique.

## Main results

* `PrincipalBundle.bijOn_connectionMaps`
* `ChernSimons.UniversalData.exists_isPushforward`
* `ChernSimons.UniversalData.IsPushforward.unique`
* `ChernSimons.UniversalData.IsPushforward.comp`
-/

open Bundle MulOpposite Manifold
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]

/-- Smooth fundamental cycles with equal chains are equal. -/
theorem SmoothFundamentalCycle.chain_injective [IsManifold I ∞ M] {o : Orientation I M} {n : ℕ} :
    Function.Injective (SmoothFundamentalCycle.chain (o := o) (n := n)) := by
  rintro ⟨y, hy⟩ ⟨y', hy'⟩ (rfl : y = y')
  rfl

variable {N : Type} [TopologicalSpace N] [ChartedSpace H N]

/-- A smooth fundamental cycle is the image of one by an orientation-preserving diffeomorphism. -/
theorem SmoothFundamentalCycle.exists_eq_push [IsManifold I ∞ M] [IsManifold I ∞ N]
    {o : Orientation I M} {o' : Orientation I N} {n : ℕ} (y : SmoothFundamentalCycle o n)
    (φ : N ≃ₘ⟮I, I⟯ M) (hφ : o'.Preserves o φ) :
    ∃ y' : SmoothFundamentalCycle o' n, y'.chain = pushChain φ.symm.contMDiff n y.chain ∧
      y.chain = pushChain φ.contMDiff n y'.chain := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  have : IsManifold I 1 N := IsManifold.of_le (n := ∞) (by decide)
  obtain ⟨y', hy'⟩ := y.exists_push φ.symm (hφ.of_inverse φ.apply_symm_apply
    (φ.contMDiff.mdifferentiable (by simp)) (φ.symm.contMDiff.mdifferentiable (by simp)))
  refine ⟨y', hy', ?_⟩
  rw [hy', pushChain_pushChain, pushChain_eq_self _ φ.apply_symm_apply]

end Manifold

namespace PrincipalBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {EP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP] {HP : Type} [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} {B : Type} [TopologicalSpace B] {P : PrincipalBundle.{0} G B}
  [ChartedSpace HP P.E]
  {EQ : Type} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] {HQ : Type} [TopologicalSpace HQ]
  {IQ : ModelWithCorners ℝ EQ HQ} {Y : Type} [TopologicalSpace Y] {Q : PrincipalBundle.{0} G Y}
  [ChartedSpace HQ Q.E]
  {EQ' : Type} [NormedAddCommGroup EQ'] [NormedSpace ℝ EQ'] {HQ' : Type} [TopologicalSpace HQ']
  {IQ' : ModelWithCorners ℝ EQ' HQ'} {Y' : Type} [TopologicalSpace Y']
  {Q' : PrincipalBundle.{0} G Y'} [ChartedSpace HQ' Q'.E]
  {Θ : ∀ p : P.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G}
  {A : ∀ q : Q.E, TangentSpace IQ q →L[ℝ] GroupLieAlgebra I G}
  {A' : ∀ q : Q'.E, TangentSpace IQ' q →L[ℝ] GroupLieAlgebra I G}

/-- A composite of maps that pull back connections pulls back the connection. -/
theorem comp_mem_connectionMaps {F : Q.E → P.E} (hF : F ∈ connectionMaps Θ A) {ψ : Q'.E → Q.E}
    (hψ : ψ ∈ connectionMaps A A') : F ∘ ψ ∈ connectionMaps Θ A' := by
  refine ⟨hF.1.comp hψ.1, fun g q => (congrArg F (hψ.2.1 g q)).trans (hF.2.1 g (ψ q)),
    fun q => ?_⟩
  have h : mfderiv IQ' IP (F ∘ ψ) q = (mfderiv IQ IP F (ψ q)).comp (mfderiv IQ' IQ ψ q) :=
    mfderiv_comp q (hF.1.mdifferentiableAt (by simp)) (hψ.1.mdifferentiableAt (by simp))
  rw [h, ← ContinuousLinearMap.comp_assoc, show Θ ((F ∘ ψ) q) ∘L mfderiv IQ IP F (ψ q) = A (ψ q)
    from hF.2.2 (ψ q), hψ.2.2 q]

variable [LieGroup I ∞ G] {EY HY EY' HY' : Type} [NormedAddCommGroup EY] [NormedSpace ℝ EY]
  [TopologicalSpace HY] {IY : ModelWithCorners ℝ EY HY} [ChartedSpace HY Y] [IsManifold IY ∞ Y]
  [NormedAddCommGroup EY'] [NormedSpace ℝ EY'] [TopologicalSpace HY']
  {IY' : ModelWithCorners ℝ EY' HY'} [ChartedSpace HY' Y'] [IsManifold IY' ∞ Y']
  [IsManifold IQ ∞ Q.E] [IsManifold IQ' ∞ Q'.E]

/-- Composition with a bundle map over a diffeomorphism is a bijection of classifying maps. -/
theorem bijOn_connectionMaps (hQ : Q.IsSmooth IY I IQ) (hQ' : Q'.IsSmooth IY' I IQ')
    {ψ : Q'.E → Q.E} (hψ : ψ ∈ connectionMaps A A') (φ : Y' ≃ₘ⟮IY', IY⟯ Y)
    (hφ : ∀ q, Q.proj (ψ q) = φ (Q'.proj q)) :
    Set.BijOn (fun F => F ∘ ψ) (connectionMaps Θ A) (connectionMaps Θ A') := by
  obtain ⟨χ, hχ, hχg, hχψ, hψχ⟩ := hQ.exists_inverse hQ' hψ.1 hψ.2.1 φ hφ
  have hχA : χ ∈ connectionMaps A' A := ⟨hχ, hχg, fun q => by
    rw [← hψ.2.2 (χ q)]
    exact comp_mfderiv_inverse (hψ.1.mdifferentiable (by simp)) (hχ.mdifferentiable (by simp))
      hψχ A q⟩
  refine ⟨fun F hF => comp_mem_connectionMaps hF hψ,
    fun F _ F' _ h => funext fun q => ?_,
    fun F' hF' => ⟨F' ∘ χ, comp_mem_connectionMaps hF' hχA, funext fun p => ?_⟩⟩
  · have := congrFun h (χ q)
    simpa [Function.comp_apply, hψχ] using this
  · simp [Function.comp_apply, hχψ]

end PrincipalBundle

namespace ChernSimons.UniversalData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} {D : UniversalData I G ξ lam}
  {EY HY : Type} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
  {IY : ModelWithCorners ℝ EY HY}
  {Y : Type} [TopologicalSpace Y] [ChartedSpace HY Y] [IsManifold IY ∞ Y]
  {EQ : Type} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] {HQ : Type} [TopologicalSpace HQ]
  {IQ : ModelWithCorners ℝ EQ HQ} {Q : PrincipalBundle.{0} G Y} [ChartedSpace HQ Q.E]
  {o : Orientation IY Y}
  {A : ∀ q : Q.E, TangentSpace IQ q →L[ℝ] GroupLieAlgebra I G}
  {Y' : Type} [TopologicalSpace Y'] [ChartedSpace HY Y'] [IsManifold IY ∞ Y']
  {EQ' : Type} [NormedAddCommGroup EQ'] [NormedSpace ℝ EQ'] {HQ' : Type} [TopologicalSpace HQ']
  {IQ' : ModelWithCorners ℝ EQ' HQ'} {Q' : PrincipalBundle.{0} G Y'} [ChartedSpace HQ' Q'.E]
  {o' : Orientation IY Y'}
  {A' : ∀ q : Q'.E, TangentSpace IQ' q →L[ℝ] GroupLieAlgebra I G}
  {ψ : Q'.E → Q.E} {φ : Y' ≃ₘ⟮IY, IY⟯ Y}

/-- A map of lines of a bundle map is given by the defining formula. -/
theorem IsPushforward.apply_eq {Ψ : D.line o' A' →ₗ[ℂ] D.line o A}
    (hΨ : D.IsPushforward ψ φ Ψ) (hψ : ψ ∈ PrincipalBundle.connectionMaps A A')
    (s : D.line o' A') (F : PrincipalBundle.connectionMaps D.connection A)
    {y : SmoothFundamentalCycle o 2} {y' : SmoothFundamentalCycle o' 2}
    (hy : y.chain = pushChain φ.contMDiff 2 y'.chain) :
    (Ψ s).1 F y = s.1 ⟨F.1 ∘ ψ, PrincipalBundle.comp_mem_connectionMaps F.2 hψ⟩ y' :=
  hΨ.2.2.2 s F _ y y' rfl hy

/-- The map of lines of a bundle map is unique. -/
theorem IsPushforward.unique {Ψ Ψ' : D.line o' A' →ₗ[ℂ] D.line o A}
    (hΨ : D.IsPushforward ψ φ Ψ) (hΨ' : D.IsPushforward ψ φ Ψ')
    (hψ : ψ ∈ PrincipalBundle.connectionMaps A A') (hφ : o'.Preserves o φ) : Ψ = Ψ' := by
  refine LinearMap.ext fun s => Subtype.ext (funext fun F => funext fun y => ?_)
  obtain ⟨y', -, hy⟩ := y.exists_eq_push φ hφ
  rw [hΨ.apply_eq hψ s F hy, hΨ'.apply_eq hψ s F hy]

/-- A bundle map over an orientation-preserving diffeomorphism that pulls `A` back to `A'` has a
map of lines. -/
theorem exists_isPushforward (hψ : ψ ∈ PrincipalBundle.connectionMaps A A')
    (hφ : o'.Preserves o φ) (hproj : ∀ q, Q.proj (ψ q) = φ (Q'.proj q)) :
    ∃ Ψ : D.line o' A' →ₗ[ℂ] D.line o A, D.IsPushforward ψ φ Ψ := by
  choose l hl hl' using fun y : SmoothFundamentalCycle o 2 => y.exists_eq_push φ hφ
  let c : PrincipalBundle.connectionMaps D.connection A →
      PrincipalBundle.connectionMaps D.connection A' :=
    fun F => ⟨F.1 ∘ ψ, PrincipalBundle.comp_mem_connectionMaps F.2 hψ⟩
  have hmem : ∀ s : D.line o' A', (fun F y => s.1 (c F) (l y)) ∈ D.line o A := by
    intro s
    refine ⟨fun y F₀ F₁ K hK h0 h1 k hk hkK => ?_, fun F y y' w hw f hf hfF => ?_⟩
    · have hk' : ContMDiff (𝓘(ℝ, ℝ).prod IY) D.IB ∞ fun p : ℝ × Y' => k (p.1, φ p.2) :=
        hk.comp (contMDiff_fst.prodMk (φ.contMDiff.comp contMDiff_snd))
      have hK' : PrincipalBundle.IsConnectionFamily 𝓘(ℝ, ℝ) D.connection A'
          fun z : ℝ × Q'.E => K (z.1, ψ z.2) :=
        PrincipalBundle.PullsBackToProd.comp_bundleMap hK hψ.1 hψ.2.1 hψ.2.2
      have h : s.1 (c F₁) (l y) = D.cylinderPhase hk' (l y).chain * s.1 (c F₀) (l y) :=
        s.2.1 (l y) (c F₀) (c F₁) _ hK' (fun q => h0 (ψ q)) (fun q => h1 (ψ q)) _ hk'
          fun t q => by rw [← hproj, hkK]
      have e : D.cylinderPhase hk' (l y).chain = D.cylinderPhase hk y.chain := by
        unfold cylinderPhase productPhase
        conv_rhs => rw [hl' y]
        rw [pushChain_crossOne_pushChain hk φ.contMDiff]
      show s.1 (c F₁) (l y) = D.cylinderPhase hk y.chain * s.1 (c F₀) (l y)
      rw [h, e]
    · have hw' : chainBoundary 2 (pushChain φ.symm.contMDiff 3 w) = (l y').chain - (l y).chain := by
        rw [chainBoundary_pushChain φ.symm.contMDiff, hw, map_sub, hl, hl]
      have h : s.1 (c F) (l y') =
          D.cochainPhase (pushChain (hf.comp φ.contMDiff) 3 (pushChain φ.symm.contMDiff 3 w)) *
            s.1 (c F) (l y) :=
        s.2.2 (c F) (l y) (l y') _ hw' _ (hf.comp φ.contMDiff) fun q => by
          show f (φ (Q'.proj q)) = _
          rw [← hproj, hfF]
          rfl
      rw [pushChain_pushChain, pushChain_congr _ hf (fun x => congrArg f (φ.apply_symm_apply x))]
        at h
      exact h
  refine ⟨{ toFun := fun s => ⟨fun F y => s.1 (c F) (l y), hmem s⟩
            map_add' := fun s t => rfl
            map_smul' := fun a s => rfl }, hψ, hproj, hφ, fun s F F' y y' hF hy => ?_⟩
  show s.1 (c F) (l y) = s.1 F' y'
  have e : c F = F' := Subtype.ext hF.symm
  have e' : l y = y' := SmoothFundamentalCycle.chain_injective (by
    rw [hl, hy, pushChain_pushChain, pushChain_eq_self _ φ.symm_apply_apply])
  rw [e, e']

/-- A composite of maps of lines is the map of lines of the composite. -/
theorem IsPushforward.comp {Y'' : Type} [TopologicalSpace Y''] [ChartedSpace HY Y'']
    [IsManifold IY ∞ Y''] {EQ'' : Type} [NormedAddCommGroup EQ''] [NormedSpace ℝ EQ'']
    {HQ'' : Type} [TopologicalSpace HQ''] {IQ'' : ModelWithCorners ℝ EQ'' HQ''}
    {Q'' : PrincipalBundle.{0} G Y''} [ChartedSpace HQ'' Q''.E]
    {o'' : Orientation IY Y''} {A'' : ∀ q : Q''.E, TangentSpace IQ'' q →L[ℝ] GroupLieAlgebra I G}
    {χ : Q''.E → Q'.E} {φ' : Y'' ≃ₘ⟮IY, IY⟯ Y'}
    {Ψ : D.line o' A' →ₗ[ℂ] D.line o A} (hΨ : D.IsPushforward ψ φ Ψ)
    {Φ : D.line o'' A'' →ₗ[ℂ] D.line o' A'} (hΦ : D.IsPushforward χ φ' Φ)
    (hψ : ψ ∈ PrincipalBundle.connectionMaps A A') (hφ' : o''.Preserves o' φ') :
    D.IsPushforward (ψ ∘ χ) (φ'.trans φ) (Ψ.comp Φ) := by
  have : IsManifold IY 1 Y := IsManifold.of_le (n := ∞) (by decide)
  have : IsManifold IY 1 Y' := IsManifold.of_le (n := ∞) (by decide)
  have : IsManifold IY 1 Y'' := IsManifold.of_le (n := ∞) (by decide)
  refine ⟨PrincipalBundle.comp_mem_connectionMaps hψ hΦ.1,
    fun q => (hΨ.2.1 (χ q)).trans (congrArg φ (hΦ.2.1 q)),
    hΨ.2.2.1.comp hφ' (φ.contMDiff.mdifferentiable (by simp))
      (φ'.contMDiff.mdifferentiable (by simp)), ?_⟩
  intro s F F'' y y'' hF hy
  obtain ⟨y', hy'⟩ := y''.exists_push φ' hφ'
  have hy2 : y.chain = pushChain φ.contMDiff 2 y'.chain := by
    rw [hy', pushChain_pushChain, hy]
    exact pushChain_congr _ _ (fun _ => rfl) 2 _
  rw [LinearMap.comp_apply, hΨ.apply_eq hψ (Φ s) F hy2]
  exact hΦ.2.2.2 s _ F'' y' y'' hF hy'

end ChernSimons.UniversalData
