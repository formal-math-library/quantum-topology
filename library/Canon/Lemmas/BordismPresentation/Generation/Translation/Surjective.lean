/-
Every bordism between bordisms without sides is a translated bordism of closed surfaces.
-/
import Canon.Lemmas.BordismPresentation.Generation.Translation.Cobordism
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.ModelChange

/-!
# The translation is surjective

Let `V` be a bordism between bordisms `S` and `T` of manifolds without points.  It has no sides,
hence no corners: around every point it has a chart which avoids the boundary of the half plane
in the product of the half line and the half plane.  Following these charts by the change of
models charts `V` over the half space, and gives a bordism of the closed surfaces of `S` and `T`
whose translation is equivalent to `V`.

## Main results

* `BordismPresentation.Generation.toClass_surjective`.
-/

open scoped Manifold ContDiff
open Set Function Manifold BordismB

noncomputable section

namespace BordismPresentation

namespace Generation

section Rechart

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {X : Type} [TopologicalSpace X] [ChartedSpace H X]

/-- If around every point of a manifold there is a chart with values in the source of a smooth
change of models, the manifold can be charted over the second model with the identity of the
points smooth in both directions. -/
theorem exists_chartedSpace_of_charts {ψ : OpenPartialHomeomorph H H'}
    (hψ : ContMDiffOn I I' ∞ ψ ψ.source) (hψ' : ContMDiffOn I' I ∞ ψ.symm ψ.target)
    (h : ∀ x : X, ∃ e ∈ IsManifold.maximalAtlas I ∞ X, x ∈ e.source ∧ e x ∈ ψ.source) :
    ∃ cs : ChartedSpace H' X, letI := cs
      IsManifold I' ∞ X ∧ ContMDiff I I' ∞ (id : X → X) ∧ ContMDiff I' I ∞ (id : X → X) := by
  choose e he hx hψx using h
  let cs : ChartedSpace H' X :=
    { atlas := range fun x => e x ≫ₕ ψ
      chartAt := fun x => e x ≫ₕ ψ
      mem_chart_source := fun x => ⟨hx x, hψx x⟩
      chart_mem_atlas := fun x => mem_range_self x }
  have hg : HasGroupoid X (contDiffGroupoid ∞ I') := by
    refine ⟨?_⟩
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    rw [ModelChange.trans_symm_trans_trans]
    exact ModelChange.conj_mem_contDiffGroupoid hψ hψ'
      ((contDiffGroupoid ∞ I).compatible_of_mem_maximalAtlas (he x) (he y))
  have : IsManifold I' ∞ X := IsManifold.mk' I' ∞ X
  have hmax : ∀ x, e x ≫ₕ ψ ∈ IsManifold.maximalAtlas I' ∞ X := fun x =>
    IsManifold.chart_mem_maximalAtlas x
  refine ⟨cs, ‹IsManifold I' ∞ X›, fun x => ?_, fun x => ?_⟩
  · have h1 : ContMDiffOn I I' ∞ (ψ ∘ e x) (e x ≫ₕ ψ).source :=
      hψ.comp ((contMDiffOn_of_mem_maximalAtlas (he x)).mono inter_subset_left) fun y hy => hy.2
    have h2 : ContMDiffOn I I' ∞ ((e x ≫ₕ ψ).symm ∘ (ψ ∘ e x)) (e x ≫ₕ ψ).source :=
      (contMDiffOn_symm_of_mem_maximalAtlas (hmax x)).comp h1 fun y hy =>
        (e x ≫ₕ ψ).map_source hy
    exact (h2.congr fun y hy => ((e x ≫ₕ ψ).left_inv hy).symm).contMDiffAt
      ((e x ≫ₕ ψ).open_source.mem_nhds ⟨hx x, hψx x⟩)
  · have h1 : ContMDiffOn I' I ∞ (ψ.symm ∘ (e x ≫ₕ ψ)) (e x ≫ₕ ψ).source :=
      hψ'.comp (contMDiffOn_of_mem_maximalAtlas (hmax x)) fun y hy =>
        ((e x ≫ₕ ψ).map_source hy).1
    have h2 : ContMDiffOn I' I ∞ ((e x).symm ∘ (ψ.symm ∘ (e x ≫ₕ ψ))) (e x ≫ₕ ψ).source :=
      (contMDiffOn_symm_of_mem_maximalAtlas (he x)).comp h1 fun y hy =>
        ((e x ≫ₕ ψ).map_source hy).2
    exact (h2.congr fun y hy => ((e x ≫ₕ ψ).left_inv hy).symm).contMDiffAt
      ((e x ≫ₕ ψ).open_source.mem_nhds ⟨hx x, hψx x⟩)

end Rechart

variable {M N : ClosedOrientedManifold 1} [IsEmpty M.carrier] [IsEmpty N.carrier]
  {S T : BordismB M N}

/-- On a collar of a face without boundary there are charts avoiding the boundary of the half
plane. -/
theorem exists_chart_of_collar {V : TwoBordism S T} {F : BordismB M N}
    {c : EuclideanHalfSpace 1 × F.carrier → V.carrier}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞ c)
    (q : EuclideanHalfSpace 1 × F.carrier) :
    ∃ e ∈ IsManifold.maximalAtlas ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞ V.carrier,
      c q ∈ e.source ∧ e (c q) ∈ SignatureBall.modelMap.target := by
  obtain ⟨Φ, hq, hΦ⟩ := hc q
  let f := chartAt (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (1 + 1))) q
  have hf : f ∈ IsManifold.maximalAtlas ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞
      (EuclideanHalfSpace 1 × F.carrier) :=
    IsManifold.chart_mem_maximalAtlas q
  refine ⟨Φ.toOpenPartialHomeomorph.symm ≫ₕ f,
    OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_, ?_, ?_⟩
  · exact (contMDiffOn_of_mem_maximalAtlas hf).comp
      (Φ.contMDiffOn_invFun.mono inter_subset_left) fun y hy => hy.2
  · exact Φ.contMDiffOn_toFun.comp
      ((contMDiffOn_symm_of_mem_maximalAtlas hf).mono inter_subset_left) fun y hy => hy.2
  · refine ⟨?_, ?_⟩
    · show c q ∈ Φ.target
      rw [hΦ hq]
      exact Φ.map_source hq
    · show Φ.symm (c q) ∈ f.source
      rw [hΦ hq, show Φ.symm (Φ q) = q from Φ.left_inv hq]
      exact mem_chart_source _ q
  · show f (Φ.symm (c q)) ∈ SignatureBall.modelMap.target
    rw [hΦ hq, show Φ.symm (Φ q) = q from Φ.left_inv hq]
    have hi : extChartAt (𝓡∂ (1 + 1)) q.2 q.2 ∈ interior (range (𝓡∂ (1 + 1))) :=
      BoundarylessManifold.isInteriorPoint
    rw [interior_range_modelWithCornersEuclideanHalfSpace] at hi
    exact ⟨⟨mem_univ _, hi⟩, mem_univ _⟩

/-- Every point of a bordism without sides has a chart which avoids the boundary of the half
plane. -/
theorem exists_chart (V : TwoBordism S T) (x : V.carrier) :
    ∃ e ∈ IsManifold.maximalAtlas ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞ V.carrier,
      x ∈ e.source ∧ e x ∈ SignatureBall.modelMap.target := by
  have := isEmpty_cylinder_carrier M
  have := isEmpty_cylinder_carrier N
  rcases ((𝓡∂ 1).prod (𝓡∂ (1 + 1))).isInteriorPoint_or_isBoundaryPoint x with h | h
  · refine ⟨chartAt _ x, IsManifold.chart_mem_maximalAtlas x, mem_chart_source _ x, ?_⟩
    have h' : extChartAt ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) x x ∈
        interior (range ((𝓡∂ 1).prod (𝓡∂ (1 + 1)))) := h
    rw [ModelWithCorners.range_prod, interior_prod_eq,
      interior_range_modelWithCornersEuclideanHalfSpace (n := 1 + 1)] at h'
    exact ⟨⟨mem_univ _, h'.2⟩, mem_univ _⟩
  · have h' : x ∈ ((𝓡∂ 1).prod (𝓡∂ (1 + 1))).boundary V.carrier := h
    rw [V.boundary_eq] at h'
    rcases h' with (⟨p, -, rfl⟩ | ⟨p, -, rfl⟩) | ⟨p, -, rfl⟩ | ⟨p, -, rfl⟩
    · exact exists_chart_of_collar V.isLocalDiffeomorph_sourceCollar p
    · exact exists_chart_of_collar V.isLocalDiffeomorph_targetCollar p
    · exact isEmptyElim p.2
    · exact isEmptyElim p.2

/-- A bordism without sides is, charted over the half space, a bordism of closed surfaces with
the same collars. -/
theorem exists_bordism_diffeomorph (V : TwoBordism S T) :
    ∃ (W : BordismB (toSurface S) (toSurface T))
      (Φ : V.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)), 𝓡∂ (1 + 1 + 1)⟯ W.carrier),
      V.orientation.Preserves W.orientation Φ ∧
        W.inCollar = Φ ∘ V.sourceCollar ∘ (collarEquiv S).symm ∧
        W.outCollar = Φ ∘ V.targetCollar ∘ (collarEquiv T).symm := by
  have := isEmpty_cylinder_carrier M
  have := isEmpty_cylinder_carrier N
  obtain ⟨cs, hX, hto, hfrom⟩ := exists_chartedSpace_of_charts
    (ψ := SignatureBall.modelMap.symm) (SignatureBall.contMDiffOn_modelMap_symm ∞)
    (by rw [OpenPartialHomeomorph.symm_symm]; exact SignatureBall.contMDiffOn_modelMap ∞)
    (fun y => exists_chart V y)
  let := cs
  have := hX
  let Φ : V.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)), 𝓡∂ (1 + 1 + 1)⟯ V.carrier :=
    ⟨Equiv.refl _, hto, hfrom⟩
  obtain ⟨o, ho, -⟩ := Manifold.Orientation.existsUnique_preserves_diffeomorph (n := ∞) (by simp)
    V.orientation Φ
  have hd : ∀ {F : BordismB M N} {c : EuclideanHalfSpace 1 × F.carrier → V.carrier},
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞ c →
        IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 (1 + 1))) (𝓡∂ (1 + 1 + 1)) ∞
          (Φ ∘ c ∘ (collarEquiv F).symm) := fun hc =>
    (Diffeomorph.isLocalDiffeomorph_diffeomorph_comp_iff Φ).2
      ((Diffeomorph.isLocalDiffeomorph_comp_diffeomorph_iff (collarEquiv _).symm).2 hc)
  have hp : ∀ {F : BordismB M N} {c : EuclideanHalfSpace 1 × F.carrier → V.carrier}
      (oV : Manifold.Orientation ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) V.carrier)
      (o' : Manifold.Orientation (𝓡∂ (1 + 1 + 1)) V.carrier),
      oV.Preserves o' Φ →
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞ c →
      (BordismB.halfLine.prod F.orientation).Preserves oV c →
        (BordismB.halfLine.prod (toSurface F).orientation).Preserves o'
          (Φ ∘ c ∘ (collarEquiv F).symm) := fun {F c} oV o' ho' hc hco p =>
    Manifold.Orientation.PreservesAt.comp (g := Φ) (f := c ∘ (collarEquiv F).symm) (ho' _)
      (Manifold.Orientation.PreservesAt.comp (g := c) (f := (collarEquiv F).symm) (hco _)
        ((preserves_collarEquiv F).diffeomorph_symm p)
        ((hc _).mdifferentiableAt (by simp)) ((collarEquiv F).symm.mdifferentiable (by simp) _))
      (Φ.mdifferentiable (by simp) _)
      (((hc _).mdifferentiableAt (by simp)).comp p
        ((collarEquiv F).symm.mdifferentiable (by simp) p))
  let W : BordismB (toSurface S) (toSurface T) :=
    { carrier := V.carrier
      orientation := o
      inCollar := Φ ∘ V.sourceCollar ∘ (collarEquiv S).symm
      outCollar := Φ ∘ V.targetCollar ∘ (collarEquiv T).symm
      isLocalDiffeomorph_inCollar := hd V.isLocalDiffeomorph_sourceCollar
      injective_inCollar :=
        Φ.injective.comp (V.injective_sourceCollar.comp (collarEquiv S).symm.injective)
      preserves_inCollar :=
        hp V.orientation o ho V.isLocalDiffeomorph_sourceCollar V.preserves_sourceCollar
      isLocalDiffeomorph_outCollar := hd V.isLocalDiffeomorph_targetCollar
      injective_outCollar :=
        Φ.injective.comp (V.injective_targetCollar.comp (collarEquiv T).symm.injective)
      reverses_outCollar := hp (-V.orientation) (-o)
        (Manifold.Orientation.preserves_neg_neg_iff.2 ho) V.isLocalDiffeomorph_targetCollar
        V.reverses_targetCollar
      disjoint_range := V.disjoint_range_sourceCollar_targetCollar.mono
        (range_comp_subset_range (collarEquiv S).symm V.sourceCollar)
        (range_comp_subset_range (collarEquiv T).symm V.targetCollar)
      boundary_eq := by
        rw [← Φ.image_boundary (by simp), V.boundary_eq]
        ext y
        constructor
        · rintro ⟨z, (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) | ⟨p, -, rfl⟩ | ⟨p, -, rfl⟩, rfl⟩
          · exact Or.inl ⟨collarEquiv S p, hp, by
              simp only [Function.comp_apply, Diffeomorph.symm_apply_apply]⟩
          · exact Or.inr ⟨collarEquiv T p, hp, by
              simp only [Function.comp_apply, Diffeomorph.symm_apply_apply]⟩
          · exact isEmptyElim p.2
          · exact isEmptyElim p.2
        · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
          · exact ⟨_, Or.inl (Or.inl ⟨_, hp, rfl⟩), rfl⟩
          · exact ⟨_, Or.inl (Or.inr ⟨_, hp, rfl⟩), rfl⟩ }
  exact ⟨W, Φ, ho, rfl, rfl⟩

/-- **The translation of classes is surjective.** -/
theorem toClass_surjective :
    Surjective (toClass : BordismB.Hom (toSurface S) (toSurface T) → TwoBordism.Class S T) := by
  intro x
  obtain ⟨V, rfl⟩ := x.exists_rep
  have := isEmpty_cylinder_carrier M
  have := isEmpty_cylinder_carrier N
  obtain ⟨W, Φ, ho, hin, hout⟩ := exists_bordism_diffeomorph V
  refine ⟨BordismB.Hom.mk W, TwoBordism.Class.mk_eq_mk_iff.2
    ⟨(twoCarrierEquiv W).symm.trans Φ.symm, fun y => ?_, 1, one_pos, fun p _ => ?_, fun p _ => ?_,
      fun p => isEmptyElim p.2, fun p => isEmptyElim p.2⟩⟩
  · let y' : TwoCarrier W := y
    have h : (twoOrientation W).PreservesAt V.orientation
        (Φ.symm ∘ (twoCarrierEquiv W).symm) y' :=
      Manifold.Orientation.PreservesAt.comp (g := Φ.symm) (f := (twoCarrierEquiv W).symm)
        (ho.diffeomorph_symm _) (preserves_twoCarrierEquiv_symm W y')
        (Φ.symm.mdifferentiable (by simp) _)
        ((twoCarrierEquiv W).symm.mdifferentiable (by simp) _)
    exact h
  · change Φ.symm (W.inCollar (collarEquiv S p)) = V.sourceCollar p
    rw [hin]
    simp only [Function.comp_apply, Diffeomorph.symm_apply_apply]
  · change Φ.symm (W.outCollar (collarEquiv T p)) = V.targetCollar p
    rw [hout]
    simp only [Function.comp_apply, Diffeomorph.symm_apply_apply]

end Generation

end BordismPresentation
