import Canon.Geometry.Manifold.Bordism.Embedded
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Geometry.Manifold.Instances.Icc

universe u

open CategoryTheory Manifold Set Topology Simplicial
open scoped ContDiff

noncomputable section

namespace Manifold.EmbeddedBordismRegimeColim

/-- The sequence space `ℓ²` is not finite-dimensional: its unit sequences are linearly
independent, and there are infinitely many of them. -/
theorem not_finiteDimensional_lp_two : ¬ FiniteDimensional ℝ (lp (fun _ : ℕ => ℝ) 2) := by
  intro h
  refine Module.Finite.not_linearIndependent_of_infinite (R := ℝ)
    (fun i : ℕ => lp.single 2 i (1 : ℝ)) ?_
  rw [linearIndependent_iff']
  intro s g hg i hi
  have h1 := congrArg (fun f : lp (fun _ : ℕ => ℝ) 2 => (f : ∀ _ : ℕ, ℝ) i) hg
  simp only [AddSubgroup.val_finsetSum, lp.coeFn_smul, lp.coeFn_single, ZeroMemClass.coe_zero,
    PreLp.zero_apply] at h1
  have h2 : (∑ j ∈ s, g j • (Pi.single j 1 : ℕ → ℝ)) i = g i := by
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, hi, ↓reduceIte]
  exact h2.symm.trans h1

/-- For any real normed space `V`, the point `{0}` is a compact smooth `0`-submanifold of `V`, a
point of `Sub₀(V)` for `n = 1` (one chart onto `ℝ⁰`, immersed with complement `V`). -/
theorem zero_mem_closedSubmanifolds (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    ({0} : Set V) ∈ closedSubmanifolds V 1 := by
  let e : ({0} : Set V) ≃ₜ EuclideanSpace ℝ (Fin 0) :=
    { toFun := fun _ => 0
      invFun := fun _ => ⟨0, rfl⟩
      left_inv := fun x => Subtype.ext x.2.symm
      right_inv := fun _ => Subsingleton.elim _ _
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const }
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 0)) ({0} : Set V) :=
    e.toOpenPartialHomeomorph.singletonChartedSpace
      e.toOpenPartialHomeomorph_source
  have hM : IsManifold (𝓡 0) ∞ ({0} : Set V) :=
    e.toOpenPartialHomeomorph.isManifold_singleton
      e.toOpenPartialHomeomorph_source
  refine ⟨⟨isClosed_singleton, by simp only [ModelWithCorners.Boundaryless.boundary_eq_empty,
      disjoint_singleton_left, mem_empty_iff_false, not_false_eq_true],
    inferInstance, hM, ⟨?_, IsEmbedding.subtypeVal⟩⟩, isCompact_singleton⟩
  refine IsImmersionOfComplement.isImmersion (F := V) fun x => ?_
  refine IsImmersionAtOfComplement.mk_of_continuousAt continuous_subtype_val.continuousAt
    (ContinuousLinearEquiv.uniqueProd ℝ V (EuclideanSpace ℝ (Fin 0)))
    (chartAt (EuclideanSpace ℝ (Fin 0)) x) (OpenPartialHomeomorph.refl _)
    (mem_chart_source _ x) (mem_univ _) (IsManifold.chart_mem_maximalAtlas _)
    (IsManifold.chart_mem_maximalAtlas (H := V) 0) ?_
  intro z _
  simp only [Nat.add_one_sub_one, OpenPartialHomeomorph.extend,
    OpenPartialHomeomorph.refl_partialEquiv, modelWithCornersSelf_partialEquiv,
    PartialEquiv.trans_refl, PartialEquiv.refl_coe,
    OpenPartialHomeomorph.singletonChartedSpace_chartAt_eq,
    PartialHomeomorph.coe_toPartialEquiv_symm, OpenPartialHomeomorph.coe_toPartialHomeomorph_symm,
    Homeomorph.toOpenPartialHomeomorph_symm_apply, Function.comp_apply, id_eq,
    ContinuousLinearEquiv.uniqueProd_apply]
  exact (e.symm z).2

/-- For any real normed space `V`, the vertical line `{0} × ℝ ⊆ V × ℝ` is a closed smooth
`1`-submanifold (one chart, its height; immersed with complement `V`), its height is proper (a
homeomorphism onto `ℝ`), and it meets every level `c` transversely along `s ↦ (0, c + s)`. -/
theorem line_mem_preCob (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    ({q | q.1 = 0} : Set (V × ℝ)) ∈ embeddedSubmanifolds 𝓘(ℝ, V × ℝ) (V × ℝ) 1 ∧
      IsProperMap (fun x : ({q | q.1 = 0} : Set (V × ℝ)) => (x : V × ℝ).2) ∧
      ∀ c : ℝ, IsTransverseAt V ({q | q.1 = 0} : Set (V × ℝ)) c := by
  let hR : ({q | q.1 = 0} : Set (V × ℝ)) ≃ₜ ℝ :=
    { toFun := fun q => q.1.2
      invFun := fun s => ⟨((0 : V), s), rfl⟩
      left_inv := fun q => Subtype.ext (Prod.ext q.2.symm rfl)
      right_inv := fun _ => rfl
      continuous_toFun := continuous_snd.comp continuous_subtype_val
      continuous_invFun := (continuous_const.prodMk continuous_id).subtype_mk _ }
  let hE : ({q | q.1 = 0} : Set (V × ℝ)) ≃ₜ EuclideanSpace ℝ (Fin 1) :=
    hR.trans (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)).symm.toHomeomorph
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 1)) ({q | q.1 = 0} : Set (V × ℝ)) :=
    hE.toOpenPartialHomeomorph.singletonChartedSpace
      hE.toOpenPartialHomeomorph_source
  have hM : IsManifold (𝓡 1) ∞ ({q | q.1 = 0} : Set (V × ℝ)) :=
    hE.toOpenPartialHomeomorph.isManifold_singleton
      hE.toOpenPartialHomeomorph_source
  have hψ : ({q | q.1 = 0} : Set (V × ℝ)) ∈ embeddedSubmanifolds 𝓘(ℝ, V × ℝ) (V × ℝ) 1 := by
    refine ⟨isClosed_eq continuous_fst continuous_const,
      by simp only [ModelWithCorners.Boundaryless.boundary_eq_empty, disjoint_empty],
      inferInstance, hM, ⟨?_, IsEmbedding.subtypeVal⟩⟩
    refine IsImmersionOfComplement.isImmersion (F := V) fun x => ?_
    refine IsImmersionAtOfComplement.mk_of_continuousAt continuous_subtype_val.continuousAt
      ((ContinuousLinearEquiv.prodComm ℝ (EuclideanSpace ℝ (Fin 1)) V).trans
        ((ContinuousLinearEquiv.refl ℝ V).prodCongr
          (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ))))
      (chartAt (EuclideanSpace ℝ (Fin 1)) x)
      (Homeomorph.addLeft (-((0 : V), (0 : ℝ)))).toOpenPartialHomeomorph
      (mem_chart_source _ x)
      (by simp only [Homeomorph.addLeft, Prod.neg_mk, neg_zero,
        Homeomorph.toOpenPartialHomeomorph_source, mem_ofPred_eq, mem_univ])
      (IsManifold.chart_mem_maximalAtlas _) ?_ ?_
    · apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
      · have : ContDiff ℝ ∞ (fun y : V × ℝ ↦ -((0 : V), (0 : ℝ)) + y) := by fun_prop
        simpa only [Prod.neg_mk, neg_zero, Homeomorph.toOpenPartialHomeomorph_apply,
          Homeomorph.coe_addLeft, Homeomorph.toOpenPartialHomeomorph_source,
          contMDiffOn_iff_contDiffOn, contDiffOn_univ]
      · have : ContDiff ℝ ∞ (fun y : V × ℝ ↦ ((0 : V), (0 : ℝ)) + y) := by fun_prop
        simpa only [Homeomorph.addLeft, Prod.neg_mk, neg_zero,
          Homeomorph.toOpenPartialHomeomorph_symm_apply, Homeomorph.homeomorph_mk_coe_symm,
          Equiv.addLeft_symm, Equiv.coe_addLeft, Homeomorph.toOpenPartialHomeomorph_target,
          contMDiffOn_iff_contDiffOn, contDiffOn_univ]
    intro z _
    simp only [OpenPartialHomeomorph.extend, Homeomorph.addLeft, Prod.neg_mk, neg_zero,
      modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl, PartialHomeomorph.toFun_eq_coe,
      OpenPartialHomeomorph.coe_toPartialHomeomorph, Homeomorph.toOpenPartialHomeomorph_apply,
      Homeomorph.homeomorph_mk_coe, Equiv.coe_addLeft, mem_ofPred_eq,
      OpenPartialHomeomorph.singletonChartedSpace_chartAt_eq,
      ContinuousLinearEquiv.toHomeomorph_symm, Homeomorph.trans_toOpenPartialHomeomorph,
      OpenPartialHomeomorph.trans_toPartialEquiv, Homeomorph.symm_toOpenPartialHomeomorph,
      OpenPartialHomeomorph.symm_toPartialEquiv, PartialEquiv.coe_trans_symm,
      PartialHomeomorph.coe_toPartialEquiv_symm, OpenPartialHomeomorph.coe_toPartialHomeomorph_symm,
      Homeomorph.toOpenPartialHomeomorph_symm_apply, Homeomorph.homeomorph_mk_coe_symm,
      Equiv.symm_mk, Equiv.coe_fn_mk, PartialEquiv.symm_symm,
      ContinuousLinearEquiv.coe_toHomeomorph,
      Function.comp_apply, PiLp.equivOfUnique_apply, Fin.default_eq_zero, Fin.isValue,
      Prod.mk_add_mk, add_zero, zero_add, ContinuousLinearEquiv.trans_apply,
      ContinuousLinearEquiv.prodComm_apply, Prod.swap_prod_mk,
      ContinuousLinearEquiv.prodCongr_apply, ContinuousLinearEquiv.refl_apply, hE, hR]
  have hT : ∀ c : ℝ, IsTransverseAt V ({q | q.1 = 0} : Set (V × ℝ)) c := by
    rintro c y hy -
    have hd : HasDerivAt (fun s : ℝ => (y.1, y.2 + s)) ((0 : V), (1 : ℝ)) 0 :=
      HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) y.1) ((hasDerivAt_id (0 : ℝ)).const_add y.2)
    exact ⟨fun s => (y.1, y.2 + s), by fun_prop, by simp only [add_zero, Prod.mk.eta],
      Filter.Eventually.of_forall fun _ => hy,
      by simp only [hd.deriv, ne_eq, one_ne_zero, not_false_eq_true]⟩
  exact ⟨hψ, hR.isProperMap, hT⟩

/-- For any real normed space `V`, the segment `{0} × [0, 1] ⊆ V × [0, 1]` lies in `Sub(V)` for
`n = 1` (the charts of `[0, 1]`, moved along `(0, s) ↦ s`; immersed with complement `V` through the
translation by `-(0, 0)` at the bottom and the reflection `(v, s) ↦ (-v, 1 - s)` at the top), and
with the times `0 < 1` it is a `1`-simplex of `SemiCob(1)^V`: its two slices are the point `{0}`,
and it meets both end levels transversely along `s ↦ (0, s)` and `s ↦ (0, 1 - s)`. -/
theorem segment_mem_semiCob (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    ({q | q.1 = 0 ∧ q.2 ∈ Icc 0 1} : Set (V × ℝ)) ∈ properSubmanifolds V 1 ∧
      IsSemiCob V 1 ![0, 1] ({q | q.1 = 0 ∧ q.2 ∈ Icc 0 1} : Set (V × ℝ)) := by
  set A : Set (V × ℝ) := {q | q.1 = 0 ∧ q.2 ∈ Icc 0 1} with hA
  have hN : ({0} : Set V) ∈ closedSubmanifolds V 1 := zero_mem_closedSubmanifolds V
  let hom : A ≃ₜ Icc (0 : ℝ) 1 :=
    { toFun := fun q => ⟨q.1.2, q.2.2⟩
      invFun := fun s => ⟨((0 : V), s.1), rfl, s.2⟩
      left_inv := fun q => Subtype.ext (Prod.ext q.2.1.symm rfl)
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_snd.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_const.prodMk continuous_subtype_val).subtype_mk _ }
  let cs : ChartedSpace (EuclideanHalfSpace 1) A :=
    @ChartedSpace.comp _ _ (Icc (0 : ℝ) 1) _ A _ _
      (hom.toOpenPartialHomeomorph.singletonChartedSpace
        hom.toOpenPartialHomeomorph_source)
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
      left_inv := fun p => by
        simp only [zero_sub, sub_neg_eq_add, zero_add, sub_sub_cancel, Prod.mk.eta]
      right_inv := fun p => by
        simp only [zero_sub, sub_neg_eq_add, zero_add, sub_sub_cancel, Prod.mk.eta]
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
      simpa only [Prod.neg_mk, neg_zero, Homeomorph.toOpenPartialHomeomorph_apply,
        Homeomorph.coe_addLeft, Homeomorph.toOpenPartialHomeomorph_source,
        contMDiffOn_iff_contDiffOn, contDiffOn_univ]
    · have : ContDiff ℝ ∞ (fun y : V × ℝ ↦ ((0 : V), (0 : ℝ)) + y) := by fun_prop
      simpa only [Homeomorph.addLeft, Prod.neg_mk, neg_zero,
        Homeomorph.toOpenPartialHomeomorph_symm_apply, Homeomorph.homeomorph_mk_coe_symm,
        Equiv.addLeft_symm, Equiv.coe_addLeft, Homeomorph.toOpenPartialHomeomorph_target,
        contMDiffOn_iff_contDiffOn, contDiffOn_univ]
  have hI : IsImmersionOfComplement V (𝓡∂ 1) 𝓘(ℝ, V × ℝ) ∞ (Subtype.val : A → V × ℝ) := by
    intro z
    have hchart : chartAt (EuclideanHalfSpace 1) z =
        hom.toOpenPartialHomeomorph ≫ₕ chartAt _ (hom z) := rfl
    by_cases hz : (z.1.2 : ℝ) < 1
    · refine IsImmersionAtOfComplement.mk_of_continuousAt continuous_subtype_val.continuousAt
        eq (chartAt (EuclideanHalfSpace 1) z)
        (Homeomorph.addLeft (-((0 : V), (0 : ℝ)))).toOpenPartialHomeomorph
        (mem_chart_source _ z)
        (by simp only [Homeomorph.addLeft, Prod.neg_mk, neg_zero,
          Homeomorph.toOpenPartialHomeomorph_source, mem_univ])
        (IsManifold.chart_mem_maximalAtlas _) hTat ?_
      intro z' hz'
      rw [hchart, Icc_chartedSpaceChartAt_of_le_top
        (show (hom z).val < 1 from hz)] at hz' ⊢
      obtain ⟨⟨u, rfl⟩, hu⟩ : (∃ y, (𝓡∂ 1) y = z') ∧
          (𝓡∂ 1).symm z' ∈ (IccLeftChart (0 : ℝ) 1).target := by
        simpa only [modelWithCornersEuclideanHalfSpace_toFun, Fin.isValue,
          OpenPartialHomeomorph.extend, OpenPartialHomeomorph.trans_toPartialEquiv,
          PartialEquiv.trans_target, ModelWithCorners.target_eq,
          ModelWithCorners.toPartialEquiv_coe_symm, PartialHomeomorph.coe_toPartialEquiv_symm,
          OpenPartialHomeomorph.coe_toPartialHomeomorph_symm,
          Homeomorph.toOpenPartialHomeomorph_target, preimage_univ, inter_univ, mem_inter_iff,
          mem_range, mem_preimage] using! hz'
      replace hu : WithLp.ofLp u.val 0 ≤ 1 - 0 := by
        apply le_of_lt
        simpa only [Fin.isValue, sub_zero, IccLeftChart, add_zero, unitInterval.coe_lt_one,
          modelWithCornersEuclideanHalfSpace_toFun, modelWithCornersEuclideanHalfSpace_symm_apply,
          max_eq_left u.property, Function.update_eq_self, WithLp.toLp_ofLp, Subtype.coe_eta,
          mem_ofPred_eq] using! hu
      refine Prod.ext ?_ ?_
      · simp only [OpenPartialHomeomorph.extend, Homeomorph.addLeft, Prod.neg_mk, neg_zero,
          modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl,
          PartialHomeomorph.toFun_eq_coe, OpenPartialHomeomorph.coe_toPartialHomeomorph,
          Homeomorph.toOpenPartialHomeomorph_apply, Homeomorph.homeomorph_mk_coe,
          Equiv.coe_addLeft, OpenPartialHomeomorph.trans_toPartialEquiv,
          PartialHomeomorph.coe_toPartialEquiv_symm, PartialEquiv.coe_trans_symm,
          OpenPartialHomeomorph.coe_toPartialHomeomorph_symm,
          Homeomorph.toOpenPartialHomeomorph_symm_apply, Homeomorph.homeomorph_mk_coe_symm,
          Equiv.symm_mk, Equiv.coe_fn_mk, ModelWithCorners.toPartialEquiv_coe_symm,
          modelWithCornersEuclideanHalfSpace_toFun, Fin.isValue, Function.comp_apply,
          Prod.mk_add_mk, add_zero, zero_add, ContinuousLinearEquiv.trans_apply,
          ContinuousLinearEquiv.prodComm_apply, Prod.swap_prod_mk,
          ContinuousLinearEquiv.prodCongr_apply, ContinuousLinearEquiv.refl_apply,
          PiLp.equivOfUnique_apply, Fin.default_eq_zero, hom, eq]
      · simp only [OpenPartialHomeomorph.extend, Homeomorph.addLeft, Prod.neg_mk, neg_zero,
          modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl,
          PartialHomeomorph.toFun_eq_coe, OpenPartialHomeomorph.coe_toPartialHomeomorph,
          Homeomorph.toOpenPartialHomeomorph_apply, Homeomorph.homeomorph_mk_coe,
          Equiv.coe_addLeft, OpenPartialHomeomorph.trans_toPartialEquiv,
          PartialHomeomorph.coe_toPartialEquiv_symm, PartialEquiv.coe_trans_symm,
          OpenPartialHomeomorph.coe_toPartialHomeomorph_symm,
          Homeomorph.toOpenPartialHomeomorph_symm_apply, Homeomorph.homeomorph_mk_coe_symm,
          Equiv.symm_mk, Equiv.coe_fn_mk, ModelWithCorners.toPartialEquiv_coe_symm,
          modelWithCornersEuclideanHalfSpace_toFun, Fin.isValue, Function.comp_apply,
          modelWithCornersEuclideanHalfSpace_symm_apply, u.property, sup_of_le_left,
          Function.update_eq_self, WithLp.toLp_ofLp, Subtype.coe_eta,
          IccLeftChart_symm_apply_of_le hu, add_zero, Prod.mk_add_mk, zero_add,
          ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.prodComm_apply,
          Prod.swap_prod_mk, ContinuousLinearEquiv.prodCongr_apply,
          ContinuousLinearEquiv.refl_apply, PiLp.equivOfUnique_apply, Fin.default_eq_zero,
          hom, eq]
    · refine IsImmersionAtOfComplement.mk_of_continuousAt continuous_subtype_val.continuousAt
        eq (chartAt (EuclideanHalfSpace 1) z) R.toOpenPartialHomeomorph
        (mem_chart_source _ z) (mem_univ _) (IsManifold.chart_mem_maximalAtlas _) hRat ?_
      intro z' hz'
      rw [hchart, Icc_chartedSpaceChartAt_of_top_le
        (show 1 ≤ (hom z).val from not_lt.1 hz)] at hz' ⊢
      obtain ⟨⟨u, rfl⟩, hu⟩ : (∃ y, (𝓡∂ 1) y = z') ∧
          (𝓡∂ 1).symm z' ∈ (IccRightChart (0 : ℝ) 1).target := by
        simpa only [modelWithCornersEuclideanHalfSpace_toFun, Fin.isValue,
          OpenPartialHomeomorph.extend, OpenPartialHomeomorph.trans_toPartialEquiv,
          PartialEquiv.trans_target, ModelWithCorners.target_eq,
          ModelWithCorners.toPartialEquiv_coe_symm, PartialHomeomorph.coe_toPartialEquiv_symm,
          OpenPartialHomeomorph.coe_toPartialHomeomorph_symm,
          Homeomorph.toOpenPartialHomeomorph_target, preimage_univ, inter_univ, mem_inter_iff,
          mem_range, mem_preimage] using! hz'
      replace hu : WithLp.ofLp u.val 0 ≤ 1 - 0 := by
        apply le_of_lt
        simpa only [Fin.isValue, sub_zero, IccRightChart, unitInterval.coe_pos,
          modelWithCornersEuclideanHalfSpace_toFun, modelWithCornersEuclideanHalfSpace_symm_apply,
          max_eq_left u.property, Function.update_eq_self, WithLp.toLp_ofLp, Subtype.coe_eta,
          mem_ofPred_eq] using! hu
      refine Prod.ext ?_ ?_
      · simp only [OpenPartialHomeomorph.extend, zero_sub, modelWithCornersSelf_partialEquiv,
          PartialEquiv.trans_refl, PartialHomeomorph.toFun_eq_coe,
          OpenPartialHomeomorph.coe_toPartialHomeomorph,
          Homeomorph.toOpenPartialHomeomorph_apply, Homeomorph.homeomorph_mk_coe,
          Equiv.coe_fn_mk, OpenPartialHomeomorph.trans_toPartialEquiv,
          PartialHomeomorph.coe_toPartialEquiv_symm, PartialEquiv.coe_trans_symm,
          OpenPartialHomeomorph.coe_toPartialHomeomorph_symm,
          Homeomorph.toOpenPartialHomeomorph_symm_apply, Homeomorph.homeomorph_mk_coe_symm,
          Equiv.symm_mk, ModelWithCorners.toPartialEquiv_coe_symm,
          modelWithCornersEuclideanHalfSpace_toFun, Fin.isValue, Function.comp_apply, neg_zero,
          ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.prodComm_apply,
          Prod.swap_prod_mk, ContinuousLinearEquiv.prodCongr_apply,
          ContinuousLinearEquiv.refl_apply, PiLp.equivOfUnique_apply, Fin.default_eq_zero,
          R, hom, eq]
      · simp only [OpenPartialHomeomorph.extend, zero_sub, modelWithCornersSelf_partialEquiv,
          PartialEquiv.trans_refl, PartialHomeomorph.toFun_eq_coe,
          OpenPartialHomeomorph.coe_toPartialHomeomorph,
          Homeomorph.toOpenPartialHomeomorph_apply, Homeomorph.homeomorph_mk_coe,
          Equiv.coe_fn_mk, OpenPartialHomeomorph.trans_toPartialEquiv,
          PartialHomeomorph.coe_toPartialEquiv_symm, PartialEquiv.coe_trans_symm,
          OpenPartialHomeomorph.coe_toPartialHomeomorph_symm,
          Homeomorph.toOpenPartialHomeomorph_symm_apply, Homeomorph.homeomorph_mk_coe_symm,
          Equiv.symm_mk, ModelWithCorners.toPartialEquiv_coe_symm,
          modelWithCornersEuclideanHalfSpace_toFun, Fin.isValue, Function.comp_apply,
          modelWithCornersEuclideanHalfSpace_symm_apply, u.property, sup_of_le_left,
          Function.update_eq_self, WithLp.toLp_ofLp, Subtype.coe_eta,
          IccRightChart_symm_apply_of_le hu, neg_zero, sub_sub_cancel,
          ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.prodComm_apply,
          Prod.swap_prod_mk, ContinuousLinearEquiv.prodCongr_apply,
          ContinuousLinearEquiv.refl_apply, PiLp.equivOfUnique_apply, Fin.default_eq_zero,
          R, hom, eq]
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
  refine ⟨hP, fun i j h => ?_, fun p hp => hp.2, fun i => ?_, fun i j h => ?_⟩
  · fin_cases i <;> fin_cases j <;>
      simp_all only [mem_Icc, Prod.neg_mk, neg_zero, Nat.succ_eq_add_one, Nat.reduceAdd,
        Fin.zero_eta, Fin.isValue, lt_self_iff_false, Fin.mk_one, zero_lt_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, not_lt_zero]
  · have e : {v | (v, (![0, 1] : Fin 2 → ℝ) i) ∈ A} = {0} := by
      fin_cases i <;> ext v <;>
        simp only [hA, mem_Icc, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta, Fin.isValue,
          Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          mem_ofPred_eq, Std.le_refl, zero_le_one, and_self, and_true, ofPred_eq_eq_singleton,
          mem_singleton_iff]
    rw [e]
    exact hN
  fin_cases i <;> fin_cases j <;>
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta, Fin.isValue, Fin.mk_one,
      lt_self_iff_false, zero_lt_one, not_lt_zero] at h
  refine ⟨?_, fun l _ _ => ?_⟩
  · convert hP using 1
    ext ⟨v, s⟩
    simp only [rescale, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta, Fin.isValue,
      Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_zero,
      one_mul, zero_add, Prod.mk.eta, hA, mem_Icc, slab, preimage_inter, preimage_ofPred_eq,
      preimage_id', mem_inter_iff, mem_ofPred_eq, mem_preimage, and_self_right]
  simp only [Fin.zero_eta, Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  fin_cases l
  · rintro x hx hx2
    have hd : HasDerivAt (fun s : ℝ => (x.1, s)) ((0 : V), (1 : ℝ)) 0 :=
      HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) x.1) (hasDerivAt_id (0 : ℝ))
    refine ⟨fun s => (x.1, s), by fun_prop, Prod.ext rfl hx2.symm, ?_,
      by simp only [hd.deriv, ne_eq, one_ne_zero, not_false_eq_true]⟩
    filter_upwards [Ico_mem_nhdsGE (zero_lt_one' ℝ)] with s hs
    exact ⟨⟨hx.1.1, hs.1, hs.2.le⟩, hs.1, hs.2.le⟩
  · rintro x hx hx2
    have hd : HasDerivAt (fun s : ℝ => (x.1, 1 - s)) ((0 : V), (-1 : ℝ)) 0 :=
      HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) x.1) ((hasDerivAt_id (0 : ℝ)).const_sub 1)
    refine ⟨fun s => (x.1, 1 - s), by fun_prop,
      Prod.ext rfl (by simp only [sub_zero, hx2, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.mk_one,
        Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]), ?_,
      by simp only [hd.deriv, ne_eq, neg_eq_zero, one_ne_zero, not_false_eq_true]⟩
    filter_upwards [Ico_mem_nhdsGE (zero_lt_one' ℝ)] with s hs
    have h1 : 0 ≤ 1 - s := by linarith [hs.2]
    have h2 : 1 - s ≤ 1 := by linarith [hs.1]
    exact ⟨⟨hx.1.1, h1, h2⟩, h1, h2⟩

/-- For any real normed space `V`, the point `(0, 3)` of `V × ℝ` at the single time `3` is a
`0`-simplex of `SemiCob(1)^V`: its slice at the time `3` is the point `{0}` of `Sub₀(V)`. -/
theorem exists_semiCob_point (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    ∃ x : SemiCob V 1 0, x.1 = (![3], {q | q.1 = 0 ∧ q.2 = 3}) := by
  have hs : StrictMono (![3] : Fin 1 → ℝ) := fun i j h =>
    absurd h (by rw [Subsingleton.elim (α := Fin 1) i j]; exact lt_irrefl j)
  have e : ∀ i : Fin 1,
      {v | (v, (![3] : Fin 1 → ℝ) i) ∈ ({q | q.1 = 0 ∧ q.2 = 3} : Set (V × ℝ))} = {0} := by
    intro i
    rw [Subsingleton.elim i 0]
    ext v
    exact ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩
  refine ⟨⟨(![3], {q | q.1 = 0 ∧ q.2 = 3}), hs, fun q hq => ?_, fun i => ?_,
    fun i j h => absurd h (by rw [Subsingleton.elim (α := Fin 1) i j]; exact lt_irrefl j)⟩, rfl⟩
  · show q.2 ∈ Icc (3 : ℝ) 3
    rw [hq.2]
    exact ⟨le_rfl, le_rfl⟩
  · rw [e i]
    exact zero_mem_closedSubmanifolds V

/-- On the source's regime (`W = ℓ²`, infinite-dimensional), for
the line `V = ℝ e₀` spanned by the first unit sequence: `pushPair` sends `(0 < 1; V × [0, 1])` to
`(0 < 1; S)`, where `S` is the set of the points `(a e₀, s)` of `ℓ² × ℝ` with `s ∈ [0, 1]`: the
times are kept and a point of `V` is the same sequence in `ℓ²`.
Catalogue: qt-con-semicob-n-as-colimit-over-finite-dimensional-subspaces-of-r. -/
theorem pushPair_lp_span_strip :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ => ℝ) 2) ∧
      pushPair (lp (fun _ : ℕ => ℝ) 2) (V := ℝ ∙ (lp.single 2 0 1 : lp (fun _ : ℕ => ℝ) 2))
          ((![0, 1], univ ×ˢ Icc 0 1) : (Fin 2 → ℝ) ×
            Set ((ℝ ∙ (lp.single 2 0 1 : lp (fun _ : ℕ => ℝ) 2)) × ℝ)) =
        (![0, 1], {q | (∃ a : ℝ, a • (lp.single 2 0 1 : lp (fun _ : ℕ => ℝ) 2) = q.1) ∧
          q.2 ∈ Icc 0 1}) := by
  refine ⟨not_finiteDimensional_lp_two, Prod.ext rfl ?_⟩
  ext ⟨w, s⟩
  constructor
  · rintro ⟨⟨v, r⟩, ⟨-, hr⟩, he⟩
    obtain ⟨h1, h2⟩ := Prod.mk.inj he
    refine ⟨Submodule.mem_span_singleton.1 ?_, h2 ▸ hr⟩
    rw [← h1]
    exact v.2
  · rintro ⟨hw, hs⟩
    exact ⟨(⟨w, Submodule.mem_span_singleton.2 hw⟩, s), ⟨mem_univ _, hs⟩, rfl⟩

end Manifold.EmbeddedBordismRegimeColim
