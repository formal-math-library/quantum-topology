import Canon.Geometry.Manifold.Bordism.Embedded
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Lp.lpSpace

universe u

open CategoryTheory Manifold Set Topology Simplicial
open scoped ContDiff

noncomputable section

namespace Manifold.EmbeddedBordismSanity

/-- Off the source's regime, for `n = 1`: the sequence space `ℓ²` is not finite-dimensional (its
unit sequences are linearly independent, and there are infinitely many of them), and the point
`{0}` of `ℓ²` is still a point of `Sub₀(ℓ²)`: a compact smooth `0`-submanifold of `ℓ²` (one
chart onto `ℝ⁰`, immersed with complement `ℓ²`).
Catalogue: qt-def-sub-0-v-closed-n-1-submanifolds-of-a-vector-space. -/
theorem closedSubmanifolds_lp_point :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ => ℝ) 2) ∧
      ({0} : Set (lp (fun _ : ℕ => ℝ) 2)) ∈ closedSubmanifolds (lp (fun _ : ℕ => ℝ) 2) 1 := by
  refine ⟨fun h => ?_, ?_⟩
  · refine Module.Finite.not_linearIndependent_of_infinite (R := ℝ)
      (fun i : ℕ => lp.single 2 i (1 : ℝ)) ?_
    rw [linearIndependent_iff']
    intro s g hg i hi
    have h1 := congrArg (fun f : lp (fun _ : ℕ => ℝ) 2 => (f : ∀ _ : ℕ, ℝ) i) hg
    simp [lp.coeFn_single] at h1
    have h2 : (∑ j ∈ s, g j • (Pi.single j 1 : ℕ → ℝ)) i = g i := by
      simp [Finset.sum_apply, Pi.single_apply, hi]
    exact h2.symm.trans h1
  let e : ({0} : Set (lp (fun _ : ℕ => ℝ) 2)) ≃ₜ EuclideanSpace ℝ (Fin 0) :=
    { toFun := fun _ => 0
      invFun := fun _ => ⟨0, rfl⟩
      left_inv := fun x => Subtype.ext x.2.symm
      right_inv := fun _ => Subsingleton.elim _ _
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const }
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 0)) ({0} : Set (lp (fun _ : ℕ => ℝ) 2)) :=
    e.toOpenPartialHomeomorph.singletonChartedSpace (by simp)
  have hM : IsManifold (𝓡 0) ∞ ({0} : Set (lp (fun _ : ℕ => ℝ) 2)) :=
    e.toOpenPartialHomeomorph.isManifold_singleton (by simp)
  refine ⟨⟨isClosed_singleton, by simp [ModelWithCorners.Boundaryless.boundary_eq_empty],
    inferInstance, hM, ⟨?_, IsEmbedding.subtypeVal⟩⟩, isCompact_singleton⟩
  refine IsImmersionOfComplement.isImmersion (F := lp (fun _ : ℕ => ℝ) 2) fun x => ?_
  refine IsImmersionAtOfComplement.mk_of_continuousAt continuous_subtype_val.continuousAt
    (ContinuousLinearEquiv.uniqueProd ℝ (lp (fun _ : ℕ => ℝ) 2) (EuclideanSpace ℝ (Fin 0)))
    (chartAt (EuclideanSpace ℝ (Fin 0)) x) (OpenPartialHomeomorph.refl _)
    (mem_chart_source _ x) (mem_univ _) (IsManifold.chart_mem_maximalAtlas _)
    (IsManifold.chart_mem_maximalAtlas (H := lp (fun _ : ℕ => ℝ) 2) 0) ?_
  intro z _
  simp
  exact (e.symm z).2

/-- Off the source's regime, for `n = 1`: over `ℓ²` (not finite-dimensional), the segment
`{0} × [0, 1] ⊆ ℓ² × [0, 1]` lies in `Sub(ℓ²)`: it is compact, a smooth `1`-manifold with boundary
its two ends (the charts of `[0, 1]`, moved along `(0, s) ↦ s`), immersed with complement `ℓ²`
(through the translation by `-(0, 0)` at the bottom and the reflection `(v, s) ↦ (-v, 1 - s)` at
the top). With the times `0 < 1` it is a `1`-simplex of `SemiCob(1)^{ℓ²}`: its two slices are the
point `{0}` of `Sub₀(ℓ²)`, and it meets both end levels transversely along `s ↦ (0, s)` and
`s ↦ (0, 1 - s)`.
Catalogue: qt-def-sub-v-compact-n-manifolds-properly-embedded-in-v-0-1. -/
theorem properSubmanifolds_lp_segment :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ => ℝ) 2) ∧
      ({q | q.1 = 0 ∧ q.2 ∈ Icc 0 1} : Set (lp (fun _ : ℕ => ℝ) 2 × ℝ)) ∈
        properSubmanifolds (lp (fun _ : ℕ => ℝ) 2) 1 ∧
      ∃ x : SemiCob (lp (fun _ : ℕ => ℝ) 2) 1 1,
        x.1 = (![0, 1], {q | q.1 = 0 ∧ q.2 ∈ Icc 0 1}) := by
  refine ⟨closedSubmanifolds_lp_point.1, ?_⟩
  set V := lp (fun _ : ℕ => ℝ) 2 with hV
  set A : Set (V × ℝ) := {q | q.1 = 0 ∧ q.2 ∈ Icc 0 1} with hA
  have hN : ({0} : Set V) ∈ closedSubmanifolds V 1 := closedSubmanifolds_lp_point.2
  let hom : A ≃ₜ Icc (0 : ℝ) 1 :=
    { toFun := fun q => ⟨q.1.2, q.2.2⟩
      invFun := fun s => ⟨((0 : V), s.1), rfl, s.2⟩
      left_inv := fun q => Subtype.ext (Prod.ext q.2.1.symm rfl)
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_snd.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_const.prodMk continuous_subtype_val).subtype_mk _ }
  let cs : ChartedSpace (EuclideanHalfSpace 1) A :=
    @ChartedSpace.comp _ _ (Icc (0 : ℝ) 1) _ A _ _
      (hom.toOpenPartialHomeomorph.singletonChartedSpace (by simp))
  have hM : IsManifold (𝓡∂ 1) ∞ A := by
    apply isManifold_of_contDiffOn
    intro e e' he he'
    obtain ⟨e₀, he₀, c, hc, rfl⟩ := he
    obtain ⟨e₀', he₀', c', hc', rfl⟩ := he'
    rw [show e₀ = hom.toOpenPartialHomeomorph from he₀,
      show e₀' = hom.toOpenPartialHomeomorph from he₀',
      OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.trans_assoc,
      ← OpenPartialHomeomorph.trans_assoc hom.toOpenPartialHomeomorph.symm,
      ← Homeomorph.symm_toOpenPartialHomeomorph, ← Homeomorph.trans_toOpenPartialHomeomorph,
      Homeomorph.symm_trans_self, Homeomorph.refl_toOpenPartialHomeomorph,
      OpenPartialHomeomorph.refl_trans]
    exact (mem_groupoid_of_pregroupoid.mp
      (HasGroupoid.compatible (G := contDiffGroupoid ∞ (𝓡∂ 1)) hc hc')).1
  let eq : (EuclideanSpace ℝ (Fin 1) × V) ≃L[ℝ] V × ℝ :=
    (ContinuousLinearEquiv.prodComm ℝ (EuclideanSpace ℝ (Fin 1)) V).trans
      ((ContinuousLinearEquiv.refl ℝ V).prodCongr (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)))
  let R : (V × ℝ) ≃ₜ (V × ℝ) :=
    { toFun := fun p => ((0 : V) - p.1, 1 - p.2)
      invFun := fun p => ((0 : V) - p.1, 1 - p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hRat : R.toOpenPartialHomeomorph ∈ IsManifold.maximalAtlas 𝓘(ℝ, V × ℝ) ∞ (V × ℝ) := by
    have : ContDiff ℝ ∞ fun p : V × ℝ => ((0 : V) - p.1, 1 - p.2) := by fun_prop
    exact OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ this.contMDiff.contMDiffOn
      this.contMDiff.contMDiffOn
  have hTat : (Homeomorph.addLeft (-((0 : V), (0 : ℝ)))).toOpenPartialHomeomorph ∈
      IsManifold.maximalAtlas 𝓘(ℝ, V × ℝ) ∞ (V × ℝ) := by
    apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
    · have : ContDiff ℝ ∞ (fun y : V × ℝ ↦ -((0 : V), (0 : ℝ)) + y) := by fun_prop
      simpa [contMDiffOn_iff_contDiffOn, contDiffOn_univ]
    · have : ContDiff ℝ ∞ (fun y : V × ℝ ↦ ((0 : V), (0 : ℝ)) + y) := by fun_prop
      simpa [contMDiffOn_iff_contDiffOn, contDiffOn_univ, Homeomorph.addLeft]
  have hI : IsImmersionOfComplement V (𝓡∂ 1) 𝓘(ℝ, V × ℝ) ∞ (Subtype.val : A → V × ℝ) := by
    intro z
    have hchart : chartAt (EuclideanHalfSpace 1) z =
        hom.toOpenPartialHomeomorph ≫ₕ chartAt _ (hom z) := rfl
    by_cases hz : (z.1.2 : ℝ) < 1
    · refine IsImmersionAtOfComplement.mk_of_continuousAt continuous_subtype_val.continuousAt
        eq (chartAt (EuclideanHalfSpace 1) z)
        (Homeomorph.addLeft (-((0 : V), (0 : ℝ)))).toOpenPartialHomeomorph
        (mem_chart_source _ z) (by simp [Homeomorph.addLeft])
        (IsManifold.chart_mem_maximalAtlas _) hTat ?_
      intro z' hz'
      rw [hchart, Icc_chartedSpaceChartAt_of_le_top
        (show (hom z).val < 1 from hz)] at hz' ⊢
      obtain ⟨⟨u, rfl⟩, hu⟩ : (∃ y, (𝓡∂ 1) y = z') ∧
          (𝓡∂ 1).symm z' ∈ (IccLeftChart (0 : ℝ) 1).target := by
        simpa using! hz'
      replace hu : WithLp.ofLp u.val 0 ≤ 1 - 0 := by
        apply le_of_lt
        simpa [modelWithCornersEuclideanHalfSpace_symm_apply, max_eq_left u.property,
          IccLeftChart] using! hu
      refine Prod.ext ?_ ?_
      · simp [Homeomorph.addLeft, eq, hom]
      · simp [Homeomorph.addLeft, eq, hom, IccLeftChart_symm_apply_of_le hu,
          modelWithCornersEuclideanHalfSpace_symm_apply, u.property]
    · refine IsImmersionAtOfComplement.mk_of_continuousAt continuous_subtype_val.continuousAt
        eq (chartAt (EuclideanHalfSpace 1) z) R.toOpenPartialHomeomorph
        (mem_chart_source _ z) (mem_univ _) (IsManifold.chart_mem_maximalAtlas _) hRat ?_
      intro z' hz'
      rw [hchart, Icc_chartedSpaceChartAt_of_top_le
        (show 1 ≤ (hom z).val from not_lt.1 hz)] at hz' ⊢
      obtain ⟨⟨u, rfl⟩, hu⟩ : (∃ y, (𝓡∂ 1) y = z') ∧
          (𝓡∂ 1).symm z' ∈ (IccRightChart (0 : ℝ) 1).target := by
        simpa using! hz'
      replace hu : WithLp.ofLp u.val 0 ≤ 1 - 0 := by
        apply le_of_lt
        simpa [modelWithCornersEuclideanHalfSpace_symm_apply, max_eq_left u.property,
          IccRightChart] using! hu
      refine Prod.ext ?_ ?_
      · simp [R, eq, hom]
      · simp [R, eq, hom, IccRightChart_symm_apply_of_le hu,
          modelWithCornersEuclideanHalfSpace_symm_apply, u.property]
  have hP : A ∈ properSubmanifolds V 1 := by
    refine ⟨isCompact_iff_compactSpace.2 hom.symm.compactSpace,
      fun p hp => hp.2, cs, hM, ⟨hI.isImmersion, IsEmbedding.subtypeVal⟩, ?_⟩
    rw [show (𝓡∂ 1).boundary A =
      hom ⁻¹' (𝓡∂ 1).boundary (Icc (0 : ℝ) 1) from rfl, boundary_Icc]
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨p.2, ?_⟩
      rcases hp with hp | hp
      · exact Or.inl (congrArg Subtype.val hp)
      · exact Or.inr (congrArg Subtype.val hp)
    · rintro ⟨hS, h⟩
      refine ⟨⟨q, hS⟩, ?_, rfl⟩
      rcases h with h | h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Subtype.ext h)
  refine ⟨hP, ⟨(![0, 1], A), fun i j h => ?_, fun p hp => hp.2, fun i => ?_,
    fun i j h => ?_⟩, rfl⟩
  · fin_cases i <;> fin_cases j <;> simp_all
  · have e : {v | (v, (![0, 1] : Fin 2 → ℝ) i) ∈ A} = {0} := by
      fin_cases i <;> ext v <;> simp [hA]
    rw [e]
    exact hN
  fin_cases i <;> fin_cases j <;> simp at h
  refine ⟨?_, fun l _ _ => ?_⟩
  · convert hP using 1
    ext ⟨v, s⟩
    simp [rescale, slab, hA]
    exact fun h => h.2
  simp only [Fin.zero_eta, Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  fin_cases l
  · rintro x hx hx2
    have hd : HasDerivAt (fun s : ℝ => (x.1, s)) ((0 : V), (1 : ℝ)) 0 :=
      HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) x.1) (hasDerivAt_id (0 : ℝ))
    refine ⟨fun s => (x.1, s), by fun_prop, Prod.ext rfl hx2.symm, ?_, by simp [hd.deriv]⟩
    filter_upwards [Ico_mem_nhdsGE (zero_lt_one' ℝ)] with s hs
    exact ⟨⟨hx.1.1, hs.1, hs.2.le⟩, hs.1, hs.2.le⟩
  · rintro x hx hx2
    have hd : HasDerivAt (fun s : ℝ => (x.1, 1 - s)) ((0 : V), (-1 : ℝ)) 0 :=
      HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) x.1) ((hasDerivAt_id (0 : ℝ)).const_sub 1)
    refine ⟨fun s => (x.1, 1 - s), by fun_prop, Prod.ext rfl (by simp [hx2]), ?_,
      by simp [hd.deriv]⟩
    filter_upwards [Ico_mem_nhdsGE (zero_lt_one' ℝ)] with s hs
    have h1 : 0 ≤ 1 - s := by linarith [hs.2]
    have h2 : 1 - s ≤ 1 := by linarith [hs.1]
    exact ⟨⟨hx.1.1, h1, h2⟩, h1, h2⟩

end Manifold.EmbeddedBordismSanity
