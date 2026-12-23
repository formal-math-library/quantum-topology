import Canon.Geometry.Manifold.Bordism.HQFTBridge.Ends
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

open Set Topology Manifold Filter
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Bordism.HQFTBridge

variable {n : ℕ}

/-- Step (1), the boundary in a chart: a boundary point `y` of a `C^∞` manifold over HQFT's
model `𝓡∂ (n + 1)` has first coordinate `0` in every atlas chart `e` whose source contains it
(otherwise its image would lie in the interior of the half-space, hence of the extended
target, and `y` would be an interior point). Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem extend_fst_eq_zero_of_isBoundaryPoint {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) N] [IsManifold (𝓡∂ (n + 1)) ∞ N]
    {e : OpenPartialHomeomorph N (EuclideanHalfSpace (n + 1))}
    (he : e ∈ atlas (EuclideanHalfSpace (n + 1)) N) {y : N} (hy : y ∈ e.source)
    (hb : (𝓡∂ (n + 1)).IsBoundaryPoint y) :
    (e.extend (𝓡∂ (n + 1)) y) 0 = 0 := by
  by_contra h0
  have hpos : 0 < (e.extend (𝓡∂ (n + 1)) y) 0 :=
    lt_of_le_of_ne (e y).2 (Ne.symm h0)
  have hint : (𝓡∂ (n + 1)) (e y) ∈ interior (range (𝓡∂ (n + 1))) := by
    rw [interior_range_modelWithCornersEuclideanHalfSpace]
    exact hpos
  have hI : (𝓡∂ (n + 1)).IsInteriorPoint y := by
    rw [ModelWithCorners.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) he hy]
    exact e.mem_interior_extend_target (e.map_source hy) hint
  exact ((𝓡∂ (n + 1)).isInteriorPoint_iff_not_isBoundaryPoint y).1 hI hb

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace (n + 1)) N]
  [IsManifold (𝓡∂ (n + 1)) ∞ N]

/-- Steps (2) and (3), the inverse function theorem and the new chart: a `C^∞` map `f` from a
manifold over `𝓡 n` (no boundary) to a manifold over `𝓡∂ (n + 1)`, every value of which is a
boundary point, and whose `mfderiv` at `x` is injective, is a Mathlib immersion at `x`, with
the complement `EuclideanSpace ℝ (Fin 1)` (the normal direction) and the linear equivalence
`(rechartCLE n).symm : (u, t) ↦ (t, u)`. The domain chart is the chart at `x` followed by the
local inverse of the tail coordinates of `f` (inverse function theorem); the target chart is
the chart at `f x`. Hypotheses: smoothness, values in the boundary, injective differential at
`x`; all three hold for the ends of an HQFT cobordism.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem isImmersionAtOfComplement_of_boundary {f : M → N}
    (hf : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞ f)
    (hb : ∀ m, (𝓡∂ (n + 1)).IsBoundaryPoint (f m)) {x : M}
    (hinj : Function.Injective (mfderiv (𝓡 n) (𝓡∂ (n + 1)) f x)) :
    IsImmersionAtOfComplement (EuclideanSpace ℝ (Fin 1)) (𝓡 n) (𝓡∂ (n + 1)) ∞ f x := by
  set φ := chartAt (EuclideanSpace ℝ (Fin n)) x with hφ
  set ψ := chartAt (EuclideanHalfSpace (n + 1)) (f x) with hψ
  set g := writtenInExtChartAt (𝓡 n) (𝓡∂ (n + 1)) x f with hg
  set R := rechartCLE n with hR
  set h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun u => (R (g u)).1 with hh
  set O := φ.target ∩ φ.symm ⁻¹' (f ⁻¹' ψ.source) with hO
  have hOopen : IsOpen O :=
    φ.isOpen_inter_preimage_symm (hf.continuous.isOpen_preimage _ ψ.open_source)
  have hxφ : x ∈ φ.source := mem_chart_source _ x
  have haO : φ x ∈ O := by
    refine ⟨φ.map_source hxφ, ?_⟩
    show f (φ.symm (φ x)) ∈ ψ.source
    rw [φ.left_inv hxφ]
    exact mem_chart_source _ (f x)
  have hgO : ∀ u ∈ O, ContDiffAt ℝ ∞ g u := by
    intro u hu
    have h1 := hf (φ.symm u)
    have hu1 : φ.symm u ∈ (chartAt (EuclideanSpace ℝ (Fin n)) x).source := φ.map_target hu.1
    rw [contMDiffAt_iff_of_mem_source hu1 hu.2] at h1
    have h2 := h1.2
    rw [modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ] at h2
    have h3 : ContDiffAt ℝ ∞ g (extChartAt (𝓡 n) x (φ.symm u)) := h2
    have h4 : extChartAt (𝓡 n) x (φ.symm u) = u := by
      simp only [extChartAt_coe, modelWithCornersSelf_coe, Function.comp_apply, id]
      exact φ.right_inv hu.1
    rwa [h4] at h3
  have hzero : ∀ u ∈ O, g u 0 = 0 := by
    intro u hu
    have := extend_fst_eq_zero_of_isBoundaryPoint (chart_mem_atlas _ (f x)) hu.2
      (hb (φ.symm u))
    exact this
  have hRg2 : ∀ u ∈ O, (R (g u)).2 = 0 := by
    intro u hu
    rw [hR, rechartCLE_apply]
    ext i
    simp [hzero u hu]
  have hgeq : ∀ u ∈ O, g u = R.symm (h u, 0) := by
    intro u hu
    calc g u = R.symm (R (g u)) := (R.symm_apply_apply _).symm
      _ = R.symm (h u, 0) := by rw [← hRg2 u hu]
  have hga : ContDiffAt ℝ ∞ g (φ x) := hgO _ haO
  have hdiff : DifferentiableAt ℝ g (φ x) := hga.differentiableAt (by simp)
  set D := fderiv ℝ g (φ x) with hD
  have hmf : mfderiv (𝓡 n) (𝓡∂ (n + 1)) f x = D := by
    rw [((hf x).mdifferentiableAt (by simp)).mfderiv]
    simp only [modelWithCornersSelf_coe, range_id, fderivWithin_univ]
    rfl
  set RL : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1) := R.toContinuousLinearMap with hRL
  have hk1 : HasFDerivAt (fun u => (R (g u)).2)
      ((ContinuousLinearMap.snd ℝ _ _).comp (RL.comp D)) (φ x) :=
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin 1))).hasFDerivAt.comp (φ x) (R.hasFDerivAt.comp _ hdiff.hasFDerivAt)
  have hk2 : HasFDerivAt (fun u => (R (g u)).2)
      (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin 1)) (φ x) :=
    (hasFDerivAt_const _ _).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hOopen.mem_nhds haO) hRg2)
  have hk := hk1.unique hk2
  set T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (ContinuousLinearMap.fst ℝ _ _).comp (RL.comp D) with hT
  have hh1 : HasFDerivAt h T (φ x) :=
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin 1))).hasFDerivAt.comp (φ x) (R.hasFDerivAt.comp _ hdiff.hasFDerivAt)
  have hTinj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have h2 : ((ContinuousLinearMap.snd ℝ _ _).comp (RL.comp D)) v = 0 := by
      rw [hk]; rfl
    have h3 : R (D v) = 0 := Prod.ext hv h2
    have h4 : D v = 0 := by simpa using h3
    apply hinj
    have e1 : (mfderiv (𝓡 n) (𝓡∂ (n + 1)) f x) v = D v := congrArg (fun L => L v) hmf
    have e2 : (mfderiv (𝓡 n) (𝓡∂ (n + 1)) f x) 0 = D 0 := congrArg (fun L => L 0) hmf
    exact e1.trans (h4.trans ((map_zero D).symm.trans e2.symm))
  set L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (LinearEquiv.ofInjectiveEndo T.toLinearMap hTinj).toContinuousLinearEquiv with hLdef
  have hL : (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) = T := by
    ext v; rfl
  have hhsmooth : ∀ u ∈ O, ContDiffAt ℝ ∞ h u := fun u hu =>
    ((contDiff_fst.comp R.contDiff).contDiffAt).comp _ (hgO u hu)
  have hhC : ContDiffAt ℝ ∞ h (φ x) := hhsmooth _ haO
  have hhL : HasFDerivAt h (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (φ x) := by
    rw [hL]; exact hh1
  set Φ0 := ContDiffAt.toOpenPartialHomeomorph h hhC hhL (by simp) with hΦ0
  have hhO : ContDiffOn ℝ ∞ h O := fun u hu => (hhsmooth u hu).contDiffWithinAt
  set U := O ∩ fderiv ℝ h ⁻¹'
    range (ContinuousLinearEquiv.toContinuousLinearMap :
      (EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) → _) with hU
  have hUopen : IsOpen U :=
    (hhO.continuousOn_fderiv_of_isOpen hOopen (by simp)).isOpen_inter_preimage hOopen
      ContinuousLinearEquiv.isOpen
  have haU : φ x ∈ U := ⟨haO, L, hhL.fderiv.symm⟩
  set Φ := Φ0.restrOpen U hUopen with hΦ
  have hΦsrc : Φ.source ⊆ U := fun u hu => hu.2
  have hΦsmooth : ContDiffOn ℝ ∞ Φ Φ.source := hhO.mono (fun u hu => (hΦsrc hu).1)
  have hΦsymm : ContDiffOn ℝ ∞ Φ.symm Φ.target := by
    intro b hb
    have hs := Φ.map_target hb
    obtain ⟨L', hL'⟩ := (hΦsrc hs).2
    have hd : HasFDerivAt Φ (L' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
        (Φ.symm b) := by
      rw [hL']
      exact ((hhsmooth _ (hΦsrc hs).1).differentiableAt (by simp)).hasFDerivAt
    exact (Φ.contDiffAt_symm hb hd (hhsmooth _ (hΦsrc hs).1)).contDiffWithinAt
  set φ' := φ.trans Φ with hφ'
  have hmax : φ' ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M := by
    apply φ'.mem_maximalAtlas_of_contMDiffOn
    · have h1 : ContMDiffOn (𝓡 n) (𝓡 n) ∞ φ φ.source := contMDiffOn_chart
      have h2 : ContMDiffOn (𝓡 n) (𝓡 n) ∞ Φ Φ.source := hΦsmooth.contMDiffOn
      exact h2.comp (h1.mono (fun y hy => hy.1)) (fun y hy => hy.2)
    · have h1 : ContMDiffOn (𝓡 n) (𝓡 n) ∞ φ.symm φ.target := contMDiffOn_chart_symm
      have h2 : ContMDiffOn (𝓡 n) (𝓡 n) ∞ Φ.symm Φ.target := hΦsymm.contMDiffOn
      exact h1.comp (h2.mono (fun y hy => hy.1)) (fun y hy => hy.2)
  have hxsrc : x ∈ φ'.source :=
    ⟨hxφ, ContDiffAt.mem_toOpenPartialHomeomorph_source hhC hhL (by simp), haU⟩
  refine IsImmersionAtOfComplement.mk_of_charts R.symm φ' ψ hxsrc (mem_chart_source _ (f x))
    hmax (IsManifold.chart_mem_maximalAtlas (f x)) ?_ ?_
  · intro y hy
    have hu := (hΦsrc hy.2).1
    have h5 := hu.2
    change f (φ.symm (φ y)) ∈ ψ.source at h5
    rwa [φ.left_inv hy.1] at h5
  · intro u hu
    simp only [mfld_simps] at hu
    have hu' : u ∈ Φ.target := hu.1
    have hw : Φ.symm u ∈ Φ.source := Φ.map_target hu'
    have hwO := (hΦsrc hw).1
    have h6 : h (Φ.symm u) = u := Φ.right_inv hu'
    show ψ.extend (𝓡∂ (n + 1)) (f (φ.symm (Φ.symm u))) = R.symm (u, 0)
    calc ψ.extend (𝓡∂ (n + 1)) (f (φ.symm (Φ.symm u))) = g (Φ.symm u) := rfl
      _ = R.symm (h (Φ.symm u), 0) := hgeq _ hwO
      _ = R.symm (u, 0) := by rw [h6]

/-- Step (4), first half: a `C^∞` map from a manifold over `𝓡 n` into the boundary of a
manifold over `𝓡∂ (n + 1)` with injective `mfderiv` at every point is a Mathlib `C^∞`
immersion (one complement, `EuclideanSpace ℝ (Fin 1)`, at every point). Hypotheses:
smoothness, values in the boundary, injective differential everywhere.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem isImmersion_of_boundary {f : M → N} (hf : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞ f)
    (hb : ∀ m, (𝓡∂ (n + 1)).IsBoundaryPoint (f m))
    (hinj : ∀ x, Function.Injective (mfderiv (𝓡 n) (𝓡∂ (n + 1)) f x)) :
    IsImmersion (𝓡 n) (𝓡∂ (n + 1)) ∞ f :=
  IsImmersionOfComplement.isImmersion (F := EuclideanSpace ℝ (Fin 1))
    fun x => isImmersionAtOfComplement_of_boundary hf hb (hinj x)

/-- Step (4): every HQFT cobordism, in every
dimension `n` (`n = 0` included), lies in the domain `EndsAreImmersions`: both ends are
Mathlib `C^∞` immersions over HQFT's models `𝓡 n` and `𝓡∂ (n + 1)`. With `isSmoothEmbedding_incl₀_rechart`, `isSmoothEmbedding_incl₁_rechart` it gives the fields
`isSmoothEmbedding_inclIn`, `isSmoothEmbedding_inclOut` of `ClosedOrientedManifold.Cobordism`
on every HQFT cobordism. No hypothesis.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem EndsAreImmersionsEverywhere :
    ∀ (n : ℕ) (W : HQFT.Cobordism.{u} n), EndsAreImmersions W := by
  intro n W
  have hb₀ : ∀ m, (𝓡∂ (n + 1)).IsBoundaryPoint (W.incl₀ m) := by
    intro m
    have hm : W.incl₀ m ∈ (𝓡∂ (n + 1)).boundary W.W := by
      rw [← W.range_union]
      exact Or.inl ⟨m, rfl⟩
    exact hm
  have hb₁ : ∀ m, (𝓡∂ (n + 1)).IsBoundaryPoint (W.incl₁ m) := by
    intro m
    have hm : W.incl₁ m ∈ (𝓡∂ (n + 1)).boundary W.W := by
      rw [← W.range_union]
      exact Or.inr ⟨m, rfl⟩
    exact hm
  exact ⟨isImmersion_of_boundary W.contMDiff₀ hb₀ (injective_mfderiv_incl₀ W),
    isImmersion_of_boundary W.contMDiff₁ hb₁ (injective_mfderiv_incl₁ W)⟩

end Bordism.HQFTBridge
