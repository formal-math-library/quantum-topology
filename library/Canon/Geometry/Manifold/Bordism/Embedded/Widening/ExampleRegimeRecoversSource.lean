import Canon.Geometry.Manifold.Bordism.Embedded
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Lp.lpSpace

universe u

open CategoryTheory Manifold Set Topology Simplicial
open scoped ContDiff

noncomputable section

namespace Manifold.EmbeddedBordismRegimeRecoversSource

/-- For any real normed space `V`, the images of the smooth embeddings of the point `ℝ⁰` into `V`
are exactly the one-point subsets `{c}` of `V`: a map from a point is an embedding onto its value,
an immersion since the domain has dimension `0`, and its range is that one value.
Catalogue: qt-def-classifying-space-of-a-diffeomorphism-group. -/
theorem mem_embeddingImages_point_iff (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (N : Set V) :
    N ∈ embeddingImages V (𝓡 0) (EuclideanSpace ℝ (Fin 0)) ↔ ∃ c : V, N = {c} := by
  have hs : ∀ z : EuclideanSpace ℝ (Fin 0), z = 0 := fun z => PiLp.ext fun i => i.elim0
  have : Subsingleton (EuclideanSpace ℝ (Fin 0)) := ⟨fun a b => (hs a).trans (hs b).symm⟩
  constructor
  · rintro ⟨e, -, rfl⟩
    refine ⟨e 0, ext fun v => ⟨?_, ?_⟩⟩
    · rintro ⟨z, rfl⟩
      rw [hs z]
      rfl
    · rintro rfl
      exact mem_range_self _
  · rintro ⟨c, rfl⟩
    have hTat : (Homeomorph.addLeft (-c)).toOpenPartialHomeomorph ∈
        IsManifold.maximalAtlas 𝓘(ℝ, V) ∞ V := by
      apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
      · have : ContDiff ℝ ∞ (fun y : V ↦ -c + y) := by fun_prop
        simpa [contMDiffOn_iff_contDiffOn, contDiffOn_univ]
      · have : ContDiff ℝ ∞ (fun y : V ↦ c + y) := by fun_prop
        simpa [contMDiffOn_iff_contDiffOn, contDiffOn_univ, Homeomorph.addLeft]
    refine ⟨fun _ => c, ⟨?_, IsEmbedding.of_subsingleton _⟩, (range_const).symm⟩
    refine IsImmersionOfComplement.isImmersion (F := V) fun x => ?_
    refine IsImmersionAtOfComplement.mk_of_continuousAt continuous_const.continuousAt
      (ContinuousLinearEquiv.uniqueProd ℝ V (EuclideanSpace ℝ (Fin 0)))
      (chartAt (EuclideanSpace ℝ (Fin 0)) x) (Homeomorph.addLeft (-c)).toOpenPartialHomeomorph
      (mem_chart_source _ x) (by simp) (IsManifold.chart_mem_maximalAtlas _) hTat ?_
    intro z _
    simp [OpenPartialHomeomorph.extend, Homeomorph.addLeft]

/-- On the source's regime for `Emb(M, V)/Diff(M)`: `M` the point `ℝ⁰`, a closed smooth
`0`-manifold, and `V = ℝᵏ` a Euclidean space. A subset `N` of
`ℝᵏ` is the image of a smooth embedding of the point exactly when it is a single point, so the
points of `Emb(pt, ℝᵏ)/Diff(pt)` are the singletons of `ℝᵏ`, one for each point. The empty family
fails the second direction, the family of all subsets the first.
Catalogue: qt-def-classifying-space-of-a-diffeomorphism-group. -/
theorem embeddingImages_point_euclidean (k : ℕ) (N : Set (EuclideanSpace ℝ (Fin k))) :
    N ∈ embeddingImages (EuclideanSpace ℝ (Fin k)) (𝓡 0) (EuclideanSpace ℝ (Fin 0)) ↔
      ∃ c, N = {c} :=
  mem_embeddingImages_point_iff _ N

/-- On the source's regime for `BDiff(M)`: `M` the point `ℝ⁰`, a
closed smooth `0`-manifold, and `W = ℓ²`, which is not finite-dimensional (its unit sequences are
linearly independent, and there are infinitely many of them). A subset of `ℓ²` is a point of
`BDiff(pt)` exactly when it is a single point: each `{w}` lies in the line spanned by `w`. The
empty family fails the second direction, the family of all subsets the first.
Catalogue: qt-def-classifying-space-of-a-diffeomorphism-group. -/
theorem classifyingSpaceDiff_point_lp :
    ∃ hW : ¬ FiniteDimensional ℝ (lp (fun _ : ℕ => ℝ) 2), ∀ N : Set (lp (fun _ : ℕ => ℝ) 2),
      N ∈ classifyingSpaceDiff (lp (fun _ : ℕ => ℝ) 2) (𝓡 0) (EuclideanSpace ℝ (Fin 0)) hW ↔
        ∃ w, N = {w} := by
  have hW : ¬ FiniteDimensional ℝ (lp (fun _ : ℕ => ℝ) 2) := by
    intro h
    refine Module.Finite.not_linearIndependent_of_infinite (R := ℝ)
      (fun i : ℕ => lp.single 2 i (1 : ℝ)) ?_
    rw [linearIndependent_iff']
    intro s g hg i hi
    have h1 := congrArg (fun f : lp (fun _ : ℕ => ℝ) 2 => (f : ∀ _ : ℕ, ℝ) i) hg
    simp [lp.coeFn_single] at h1
    have h2 : (∑ j ∈ s, g j • (Pi.single j 1 : ℕ → ℝ)) i = g i := by
      simp [Finset.sum_apply, Pi.single_apply, hi]
    exact h2.symm.trans h1
  refine ⟨hW, fun N => ⟨?_, ?_⟩⟩
  · rintro ⟨V, -, N', hN', rfl⟩
    obtain ⟨c, rfl⟩ := (mem_embeddingImages_point_iff V N').1 hN'
    exact ⟨c, image_singleton⟩
  · rintro ⟨w, rfl⟩
    refine ⟨ℝ ∙ w, inferInstance, {⟨w, Submodule.mem_span_singleton_self w⟩},
      (mem_embeddingImages_point_iff _ _).2 ⟨_, rfl⟩, by rw [image_singleton]⟩

/-- For any real normed space `V`, the vertical line `{0} × ℝ ⊆ V × ℝ` is a smooth `1`-submanifold
without boundary, closed as a subset (one chart, its height; immersed with complement `V`), its
height is proper (a
homeomorphism onto `ℝ`), and it meets every level `c` transversely along `s ↦ (0, c + s)`.
Catalogue: qt-con-simplicial-space-precob-n-v-of-possibly-noncompact-embedded. -/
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
      (by simp only [Homeomorph.toOpenPartialHomeomorph_source])
  have hM : IsManifold (𝓡 1) ∞ ({q | q.1 = 0} : Set (V × ℝ)) :=
    hE.toOpenPartialHomeomorph.isManifold_singleton
      (by simp only [Homeomorph.toOpenPartialHomeomorph_source])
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
      Homeomorph.symm_toOpenPartialHomeomorph, OpenPartialHomeomorph.trans_toPartialEquiv,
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

end Manifold.EmbeddedBordismRegimeRecoversSource
