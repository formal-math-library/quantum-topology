/-
The free faces of a traced graph straightened in the collars.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.FaceCoordinates.FaceStep
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.FaceCoordinates.FreeFace
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.FaceCoordinates.FreeRibbon

/-!
# The free faces of a traced graph

A ribbon to a free face runs into the collar of the end of the face over the marked point at its
barycentre.  Hence a small change at the face puts the chart in product form there and the trace on
the axis; it keeps the framed end of the leg and is on the end the last map of a smoothing track.

## Main results

* `FieldTheoryResults.Orbifold.Rigidity.exists_freeFaceChange`
-/

open Set Filter Function Metric CategoryTheory MonoidalCategory
open scoped Manifold ContDiff Topology
open DGGPR DefectTQFT DefectTQFT.TetraSystem DefectTQFT.DualModel RibbonGraphB BordismB
open DefectTQFT.SpecialOrbifoldDatum FieldTheoryResults.Orbifold.Rigidity.FaceCoordinates

noncomputable section

universe w v u

namespace FieldTheoryResults.Orbifold.Rigidity

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}
  {S S' : BordismB.ExtendedSurface} {W : BordismB S.surface S'.surface}
  {τ : OrderedTriangulation S.surface} {τ' : OrderedTriangulation S'.surface}
  {t : BordismTriangulation W τ τ'}
  {G : CobordismGraph (S := D.dualSurface S τ) (S' := D.dualSurface S' τ') W}
  {ribbonAt : Fin G.diagram.graph.ribbons ≃ t.toTriangulation.Simplex 2}
  {couponAt : Fin G.diagram.graph.coupons ≃ t.toTriangulation.Simplex 3}
  {κ : Fin (orbifoldSystem t).card → ℝ × ℝ → ℝ × ℝ × ℝ}
  {z n : Fin (orbifoldSystem t).card × Fin 4 → ℝ → ℝ × ℝ × ℝ}
  {v : Fin (orbifoldSystem t).card × Fin 4 → ℝ}
  {μ : Fin (orbifoldSystem t).card × Fin 4 → ℝ → ℝ}
  {P : W.carrier ≃ₜ W.carrier}
  {hP : P '' (𝓡∂ (2 + 1)).boundary W.carrier = (𝓡∂ (2 + 1)).boundary W.carrier}

/-- A point of an end collar is on the boundary exactly at its foot. -/
theorem collar_mem_boundary_iff :
    (∀ q, W.inCollar q ∈ (𝓡∂ (2 + 1)).boundary W.carrier ↔ Manifold.halfLineCoord q.1 = 0) ∧
      ∀ q, W.outCollar q ∈ (𝓡∂ (2 + 1)).boundary W.carrier ↔ Manifold.halfLineCoord q.1 = 0 :=
  ⟨fun q => ⟨Dual.inCollar_mem_boundary, fun h => W.boundary_eq.ge (Or.inl ⟨q, h, rfl⟩)⟩,
    fun q => ⟨Dual.outCollar_mem_boundary, fun h => W.boundary_eq.ge (Or.inr ⟨q, h, rfl⟩)⟩⟩

/-- A free ribbon that runs along a segment of a collar ends over its point at the crossing of a
traced graph. -/
theorem collar_eq_crossing {F : Type} [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
    {c : EuclideanHalfSpace 1 × F → W.carrier} (hc : Continuous c)
    {T : Fin (orbifoldSystem t).card → ℝ × ℝ × ℝ → W.carrier}
    (hTc : ∀ a, ContinuousOn (T a) closedTetrahedron)
    (hT : IsTracedBy G ribbonAt couponAt T κ z n v μ) (hn : G.nhd.Nonempty)
    {a : Fin (orbifoldSystem t).card × Fin 4} (ha : (orbifoldSystem t).mate a = none)
    {s : ℝ → ℝ} {y : F} (hs : Tendsto s (𝓝[<] (1 : ℝ)) (𝓝 0))
    (hrun : ∀ᶠ l in 𝓝[<] (1 : ℝ),
      G.chart hn (G.diagram.strand (legRibbon G ribbonAt a) (legParam G ribbonAt a l)) =
        c (Manifold.halfLineMk (s l), y)) :
    T a.1 (z a (v a)) = c (Manifold.halfLineMk 0, y) := by
  have hv := hT.free a ha
  have hz := hT.isLegTrace a
  obtain ⟨hμc, hμm, -, hμ1⟩ := hT.parameter a
  rw [hv] at hz hμc hμm hμ1 ⊢
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hle : 𝓝[<] (1 : ℝ) ≤ 𝓝[Icc 0 1] (1 : ℝ) :=
    nhdsWithin_le_iff.2 (Icc_mem_nhdsLT zero_lt_one)
  have hμt : Tendsto (μ a) (𝓝[<] (1 : ℝ)) (𝓝[<] (1 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa [hμ1] using (hμc 1 h1).tendsto.mono_left hle
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with l hl
      have := hμm ⟨hl.1.le, hl.2.le⟩ h1 hl.2
      rwa [hμ1] at this
  have hin : ∀ᶠ l in 𝓝[<] (1 : ℝ), z a l ∈ closedTetrahedron := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with l hl using
      ⟨fun i => (hz.mem l ⟨hl.1.le, hl.2⟩ i).le, sum_bary _⟩
  have hzl : Tendsto (z a) (𝓝[<] (1 : ℝ)) (𝓝 (z a 1)) :=
    (hz.contDiffOn.continuousOn 1 h1).tendsto.mono_left hle
  have hzt : Tendsto (fun l => T a.1 (z a l)) (𝓝[<] (1 : ℝ)) (𝓝 (T a.1 (z a 1))) :=
    ((hTc a.1) _ (isCompact_closedTetrahedron.isClosed.mem_of_tendsto hzl hin)).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hzl, hin⟩)
  refine tendsto_nhds_unique hzt ((((hc.tendsto _).comp
    (((Manifold.continuous_halfLineMk.tendsto 0).comp (hs.comp hμt)).prodMk_nhds
      tendsto_const_nhds))).congr' ?_)
  filter_upwards [hμt.eventually hrun, hμt.eventually self_mem_nhdsWithin,
    Ioo_mem_nhdsLT zero_lt_one] with l hl hl1 hl'
  exact hl.symm.trans (hT.point hn a l ⟨hl'.1.le, hv.symm ▸ hl'.2.le⟩ hl1).symm

/-- A free face straightened in the collar of its end, for a ribbon over its triangle. -/
theorem exists_freeFaceChange_of_collar {F : BordismB.ExtendedSurface}
    {σ : OrderedTriangulation F.surface}
    {ι : Fin σ.toTriangulation.numVertices → Fin t.toTriangulation.numVertices} (hι : StrictMono ι)
    {c : EuclideanHalfSpace 1 × F.surface.carrier → W.carrier}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c) (hinj : Function.Injective c)
    (hbd : ∀ q, c q ∈ (𝓡∂ (2 + 1)).boundary W.carrier ↔ Manifold.halfLineCoord q.1 = 0)
    (happly : ∀ (y : σ.toTriangulation.complex.stdRealization)
      (y' : t.toTriangulation.complex.stdRealization),
      (∀ v, (y' : Fin t.toTriangulation.numVertices → ℝ) (ι v) =
        (y : Fin σ.toTriangulation.numVertices → ℝ) v) →
      t.toTriangulation.toHomeomorph y' =
        c (Manifold.halfLineMk 0, σ.toTriangulation.toHomeomorph y))
    (hPB : ∀ x ∈ (𝓡∂ (2 + 1)).boundary W.carrier, P x = x)
    (hC1 : ∀ a, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) 1
      (((orbifoldSystem t).map P hP).chart a) closedTetrahedron)
    (hbij : ∀ a, ∀ p ∈ closedTetrahedron, Bijective (mfderivWithin 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1))
      (((orbifoldSystem t).map P hP).chart a) closedTetrahedron p))
    (hT : IsTracedBy G ribbonAt couponAt ((orbifoldSystem t).map P hP).chart κ z n v μ)
    (hend : ∀ a, z a (v a) = faceDiffeo a.2 0) (hn : G.nhd.Nonempty)
    {a : Fin (orbifoldSystem t).card × Fin 4} (ha : (orbifoldSystem t).mate a = none)
    {tri : σ.toTriangulation.Simplex 2}
    (htri : ((orbifoldTet t a.1).face a.2.rev).1 = tri.1.image ι)
    {s : ℝ → ℝ} (hs : Tendsto s (𝓝[<] (1 : ℝ)) (𝓝 0))
    (hrun : ∀ᶠ l in 𝓝[<] (1 : ℝ), 0 < s l ∧
      G.chart hn (G.diagram.strand (legRibbon G ribbonAt a) (legParam G ribbonAt a l)) =
        c (Manifold.halfLineMk (s l), (D.dualMark σ tri).pt) ∧
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (G.chart hn)
        (G.diagram.strand (legRibbon G ribbonAt a) (legParam G ribbonAt a l))
        (G.diagram.framing (legRibbon G ribbonAt a) (legParam G ribbonAt a l)) :
          EuclideanSpace ℝ (Fin (2 + 1))) =
        mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun y => c (Manifold.halfLineMk (s l), y))
          (D.dualMark σ tri).pt (D.dualMark σ tri).vec)
    {r : ℝ} (hr : 0 < r) :
    ∃ (e : W.carrier ≃ₜ W.carrier)
      (he : e '' (𝓡∂ (2 + 1)).boundary W.carrier = (𝓡∂ (2 + 1)).boundary W.carrier)
      (z' n' : ℝ → ℝ × ℝ × ℝ) (μ' : ℝ → ℝ)
      (q : ℝ → F.surface.carrier → F.surface.carrier) (g : ℝ × ℝ → F.surface.carrier) (δ : ℝ),
      IsFreeFaceChange G ribbonAt hn ((orbifoldSystem t).map P hP) a a r (κ a.1 '' unitSquare) e
        z' n' μ' ∧
      IsSmoothingTrack (halfDualSurface D F σ) q ∧
      (∀ y, e (c (Manifold.halfLineMk 0, y)) = c (Manifold.halfLineMk 0, q 1 y)) ∧
      (∀ x ∉ range c, e x = x) ∧
      0 < δ ∧ IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0 ∧
      (∀ x y s : ℝ, |x| < δ → |y| < δ → 0 ≤ s → s < δ →
        e (((orbifoldSystem t).map P hP).chart a.1 (inward a.2 x y s)) =
          c (Manifold.halfLineMk s, g (x, y))) ∧
      TetraSystem.legFrame (V := W) (((orbifoldSystem t).map P hP).map e he) a 1 =
        TetraSystem.legFrame (V := W) (orbifoldSystem t) a 1 := by
  obtain ⟨g₀, hg₀, hg₀b, hface, hline⟩ := exists_endGerm t hι
    (incl := fun y => c (Manifold.halfLineMk 0, y)) happly htri
  have hPface : ∀ y : ℝ × ℝ,
      (orbifoldSystem t).chart a.1 (inward a.2 y.1 y.2 0) = c (Manifold.halfLineMk 0, g₀ y) →
      ((orbifoldSystem t).map P hP).chart a.1 (inward a.2 y.1 y.2 0) =
        c (Manifold.halfLineMk 0, g₀ y) := fun y hy => by
    rw [TetraSystem.chart_map, hy]
    exact hPB _ ((hbd _).2 (Manifold.halfLineCoord_mk_of_nonneg le_rfl))
  have hpt : (D.dualMark σ tri).pt = g₀ 0 := hline.self_of_nhds.symm
  have hvec : (D.dualMark σ tri).vec = mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g₀ 0 ((1 : ℝ), (0 : ℝ)) := by
    have hκ : HasDerivAt (fun u : ℝ => (u, (0 : ℝ))) ((1 : ℝ), (0 : ℝ)) 0 :=
      (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    have h1 := HasMFDerivAt.comp (f := fun u : ℝ => (u, (0 : ℝ))) (0 : ℝ)
      ((hg₀.mdifferentiableAt one_ne_zero).hasMFDerivAt :
        HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g₀ ((0 : ℝ), (0 : ℝ)) _)
      hκ.hasFDerivAt.hasMFDerivAt
    show mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (triangleLine tri) 0 (1 : ℝ) = _
    rw [← hline.mfderiv_eq]
    show mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (g₀ ∘ fun u : ℝ => (u, (0 : ℝ))) 0 (1 : ℝ) = _
    rw [h1.mfderiv]
    show mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g₀ (0, 0)
      (ContinuousLinearMap.toSpanSingleton ℝ ((1 : ℝ), (0 : ℝ)) (1 : ℝ)) = _
    rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul]
    rfl
  have hv := hT.free a ha
  have hz := hT.isLegTrace a
  have hμ := hT.parameter a
  have hz1 := hend a
  have hpoint := hT.point hn a
  have hvel := hT.velocity hn a
  have hframe := hT.framing hn a
  rw [hv] at hz hμ hz1 hpoint hvel hframe
  have hμI : ∀ l ∈ Ico (0 : ℝ) 1, μ a l < 1 := fun l hl =>
    hμ.2.2.2 ▸ hμ.2.1 (Ico_subset_Icc_self hl) (right_mem_Icc.2 zero_le_one) hl.2
  set Γ : ℝ → W.carrier := fun l =>
    G.chart hn (G.diagram.strand (legRibbon G ribbonAt a) (legParam G ribbonAt a l))
  set Θ : ℝ → EuclideanSpace ℝ (Fin (2 + 1)) := fun l =>
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (G.chart hn)
      (G.diagram.strand (legRibbon G ribbonAt a) (legParam G ribbonAt a l))
      (G.diagram.framing (legRibbon G ribbonAt a) (legParam G ribbonAt a l))
  set V : ℝ → EuclideanSpace ℝ (Fin (2 + 1)) := fun l =>
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (G.chart hn)
      (G.diagram.strand (legRibbon G ribbonAt a) (legParam G ribbonAt a l))
      (deriv (fun s => G.diagram.strand (legRibbon G ribbonAt a) (legParam G ribbonAt a s)) l)
  have hcol : ∀ ε > (0 : ℝ), ∀ᶠ l in 𝓝[<] (1 : ℝ), ∃ s ∈ Ioo 0 ε,
      Γ l = c (Manifold.halfLineMk s, g₀ 0) ∧
      Θ l = mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun y => c (Manifold.halfLineMk s, y)) (g₀ 0)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g₀ 0 ((1 : ℝ), (0 : ℝ))) := fun ε hε => by
    filter_upwards [hrun, hs.eventually (gt_mem_nhds hε)] with l ⟨h1, h2, h3⟩ hl
    refine ⟨s l, ⟨h1, hl⟩, hpt ▸ h2, ?_⟩
    rw [hvec, hpt] at h3
    exact h3
  obtain ⟨e, z', n', μ', q, g, δ, ⟨hoff, hrange, heB⟩, hchart, hμ', ⟨hz', hp', hv', hf', hfin,
      hfin1⟩, ⟨hq, hqe⟩, hδ, hg, hg0, hdg, hgerm⟩ :=
    exists_collar_straightening (S₀ := halfDualSurface D F σ) ((orbifoldSystem t).map P hP) hc hinj
      hbd hC1 hbij a hg₀ hg₀b (hface.mono hPface)
      ((isCompact_Icc.prod isCompact_Icc : IsCompact unitSquare).image_of_continuousOn
        (hT.contDiffOn a.1).continuousOn) (image_subset_iff.2 (hT.mem a.1)) hz hz1 hμ
      (Γ := Γ) (Θ := Θ) (V := V) (fun l hl => hpoint l (Ico_subset_Icc_self hl) (hμI l hl))
      hframe hvel hcol hr
  refine ⟨e, heB, z', n', μ', q, g, δ, ⟨hoff, heB, hchart, hμ', ⟨hz', fun l hl hl1 => ?_, hv', hf',
    hfin.mono fun _ hu => ⟨⟨_, hu.1⟩, hu.2⟩, hfin1⟩⟩, hq, hqe, hrange, hδ, hg, hgerm, ?_⟩
  · exact hp' l ⟨hl.1, lt_of_le_of_ne hl.2 fun h => by rw [h, hμ'.2.2.2] at hl1; exact hl1.false⟩
  -- the framed end
  have hev : (fun y : ℝ × ℝ => (((orbifoldSystem t).map P hP).map e heB).chart a.1
      (inward a.2 y.1 y.2 0)) =ᶠ[𝓝 0] fun y => c (Manifold.halfLineMk 0, g y) := by
    filter_upwards [eventually_abs_lt hδ] with y hy
    exact (TetraSystem.chart_map _ _ _ _ _).trans (hgerm y.1 y.2 0 hy.1 hy.2 le_rfl hδ)
  have hcomp : ∀ f : ℝ × ℝ → F.surface.carrier, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f 0 →
      tangentMap 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) (fun y => c (Manifold.halfLineMk 0, f y))
          ⟨0, ((1 / 2 : ℝ), (0 : ℝ))⟩ =
        tangentMap (𝓡 2) (𝓡∂ (2 + 1)) (fun y => c (Manifold.halfLineMk 0, y))
          (tangentMap 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f ⟨0, ((1 / 2 : ℝ), (0 : ℝ))⟩) := fun f hf =>
    tangentMap_comp_at _ ((hc.mdifferentiable (by simp) _).comp _
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id)) hf
  exact (TetraSystem.legFrame_one hev).trans ((hcomp g (hg.mdifferentiableAt (by simp))).trans
    ((congrArg _ (Manifold.tangentBundle_ext hg0
      (congrArg (fun L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => L (1 / 2, 0)) hdg))).trans
      ((hcomp g₀ (hg₀.mdifferentiableAt one_ne_zero)).symm.trans
        (TetraSystem.legFrame_one hface).symm)))

/-- **A free face of a traced graph straightened** at the end that holds it. -/
theorem exists_freeFaceChange (hG : IsDualShape t G ribbonAt couponAt)
    (hPB : ∀ x ∈ (𝓡∂ (2 + 1)).boundary W.carrier, P x = x)
    (hC1 : ∀ a, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) 1
      (((orbifoldSystem t).map P hP).chart a) closedTetrahedron)
    (hbij : ∀ a, ∀ p ∈ closedTetrahedron, Bijective (mfderivWithin 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1))
      (((orbifoldSystem t).map P hP).chart a) closedTetrahedron p))
    (hT : IsTracedBy G ribbonAt couponAt ((orbifoldSystem t).map P hP).chart κ z n v μ)
    (hend : ∀ a, z a (v a) = faceDiffeo a.2 0) (hn : G.nhd.Nonempty)
    {a : Fin (orbifoldSystem t).card × Fin 4} (ha : (orbifoldSystem t).mate a = none)
    {r : ℝ} (hr : 0 < r) :
    ∃ (e : W.carrier ≃ₜ W.carrier)
      (he : e '' (𝓡∂ (2 + 1)).boundary W.carrier = (𝓡∂ (2 + 1)).boundary W.carrier)
      (z' n' : ℝ → ℝ × ℝ × ℝ) (μ' : ℝ → ℝ)
      (q : ℝ → S.surface.carrier → S.surface.carrier)
      (q' : ℝ → S'.surface.carrier → S'.surface.carrier) (δ : ℝ),
      IsFreeFaceChange G ribbonAt hn ((orbifoldSystem t).map P hP) a a r (κ a.1 '' unitSquare) e
        z' n' μ' ∧
      IsSmoothingTrack (halfDualSurface D S τ) q ∧ IsSmoothingTrack (halfDualSurface D S' τ') q' ∧
      (∀ y, e (W.inEnd y) = W.inEnd (q 1 y)) ∧ (∀ y, e (W.outEnd y) = W.outEnd (q' 1 y)) ∧
      0 < δ ∧
      ((∃ g : ℝ × ℝ → S.surface.carrier, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0 ∧
        ∀ x y s : ℝ, |x| < δ → |y| < δ → 0 ≤ s → s < δ →
          e (((orbifoldSystem t).map P hP).chart a.1 (inward a.2 x y s)) =
            W.inCollar (Manifold.halfLineMk s, g (x, y))) ∨
      ∃ g : ℝ × ℝ → S'.surface.carrier, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0 ∧
        ∀ x y s : ℝ, |x| < δ → |y| < δ → 0 ≤ s → s < δ →
          e (((orbifoldSystem t).map P hP).chart a.1 (inward a.2 x y s)) =
            W.outCollar (Manifold.halfLineMk s, g (x, y))) ∧
      TetraSystem.legFrame (V := W) (((orbifoldSystem t).map P hP).map e he) a 1 =
        TetraSystem.legFrame (V := W) (orbifoldSystem t) a 1 := by
  have hin : ∀ (y : τ.toTriangulation.complex.stdRealization)
      (y' : t.toTriangulation.complex.stdRealization),
      (∀ v, (y' : Fin t.toTriangulation.numVertices → ℝ) (t.inVertex v) =
        (y : Fin τ.toTriangulation.numVertices → ℝ) v) →
      t.toTriangulation.toHomeomorph y' =
        W.inCollar (Manifold.halfLineMk 0, τ.toTriangulation.toHomeomorph y) :=
    fun y y' h => t.inVertex_apply y y' _ (Manifold.halfLineCoord_mk_of_nonneg le_rfl) h
  have hout : ∀ (y : τ'.toTriangulation.complex.stdRealization)
      (y' : t.toTriangulation.complex.stdRealization),
      (∀ v, (y' : Fin t.toTriangulation.numVertices → ℝ) (t.outVertex v) =
        (y : Fin τ'.toTriangulation.numVertices → ℝ) v) →
      t.toTriangulation.toHomeomorph y' =
        W.outCollar (Manifold.halfLineMk 0, τ'.toTriangulation.toHomeomorph y) :=
    fun y y' h => t.outVertex_apply y y' _ (Manifold.halfLineCoord_mk_of_nonneg le_rfl) h
  have hcen : ∀ {X : BordismB.ClosedOrientedManifold 2}
      {c : EuclideanHalfSpace 1 × X.carrier → W.carrier} {y : X.carrier},
      (∀ q, c q ∈ (𝓡∂ (2 + 1)).boundary W.carrier ↔ Manifold.halfLineCoord q.1 = 0) →
      (orbifoldSystem t).chart a.1 (inward a.2 0 0 0) = c (Manifold.halfLineMk 0, y) →
      ((orbifoldSystem t).map P hP).chart a.1 (faceDiffeo a.2 0) =
        c (Manifold.halfLineMk 0, y) := fun hb he => by
    rw [faceDiffeo_apply, Prod.fst_zero, Prod.snd_zero, Prod.fst_zero, Prod.snd_zero,
      TetraSystem.chart_map, he]
    exact hPB _ ((hb _).2 (Manifold.halfLineCoord_mk_of_nonneg le_rfl))
  rcases exists_ribbon_in_collar hG hn ha with ⟨tri, s, hs, hrun⟩ | ⟨tri, s, hs, hrun⟩
  · have hlim := collar_eq_crossing W.isLocalDiffeomorph_inCollar.contMDiff.continuous
      (fun a => (hC1 a).continuousOn) hT hn ha hs (hrun.mono fun l hl => hl.2.1)
    rw [hend a] at hlim
    have htri : ((orbifoldTet t a.1).face a.2.rev).1 = tri.1.image t.inVertex := by
      rcases exists_end_triangle t ha with ⟨r₁, hr₁⟩ | ⟨r₁, hr₁⟩
      · obtain ⟨g, -, -, hg, hl⟩ := exists_endGerm t t.strictMono_inVertex
          (incl := fun y => W.inCollar (Manifold.halfLineMk 0, y)) hin hr₁
        have h := (hcen collar_mem_boundary_iff.1 hg.self_of_nhds).symm.trans hlim
        have h0 := (Prod.ext_iff.1 (W.injective_inCollar h)).2
        rw [← triangleLine_zero_injective (hl.self_of_nhds.symm.trans h0)]
        exact hr₁
      · obtain ⟨g, -, -, hg, -⟩ := exists_endGerm t t.strictMono_outVertex
          (incl := fun y => W.outCollar (Manifold.halfLineMk 0, y)) hout hr₁
        have h := (hcen collar_mem_boundary_iff.2 hg.self_of_nhds).symm.trans hlim
        exact absurd ⟨_, h⟩ (disjoint_left.1 W.disjoint_range (mem_range_self _))
    obtain ⟨e, he, z', n', μ', q, g, δ, hch, hq, hqe, hr', hδ, hg, hgerm, hleg⟩ :=
      exists_freeFaceChange_of_collar t.strictMono_inVertex W.isLocalDiffeomorph_inCollar
        W.injective_inCollar collar_mem_boundary_iff.1 hin hPB hC1 hbij hT hend hn ha htri hs hrun
        hr
    exact ⟨e, he, z', n', μ', q, _, δ, hch, hq, .refl _, hqe,
      fun y => hr' _ fun ⟨p, hp⟩ => disjoint_left.1 W.disjoint_range ⟨p, hp⟩ ⟨_, rfl⟩,
      hδ, Or.inl ⟨g, hg, hgerm⟩, hleg⟩
  · have hlim := collar_eq_crossing W.isLocalDiffeomorph_outCollar.contMDiff.continuous
      (fun a => (hC1 a).continuousOn) hT hn ha hs (hrun.mono fun l hl => hl.2.1)
    rw [hend a] at hlim
    have htri : ((orbifoldTet t a.1).face a.2.rev).1 = tri.1.image t.outVertex := by
      rcases exists_end_triangle t ha with ⟨r₁, hr₁⟩ | ⟨r₁, hr₁⟩
      · obtain ⟨g, -, -, hg, -⟩ := exists_endGerm t t.strictMono_inVertex
          (incl := fun y => W.inCollar (Manifold.halfLineMk 0, y)) hin hr₁
        have h := (hcen collar_mem_boundary_iff.1 hg.self_of_nhds).symm.trans hlim
        exact absurd ⟨_, h.symm⟩ (disjoint_left.1 W.disjoint_range (mem_range_self _))
      · obtain ⟨g, -, -, hg, hl⟩ := exists_endGerm t t.strictMono_outVertex
          (incl := fun y => W.outCollar (Manifold.halfLineMk 0, y)) hout hr₁
        have h := (hcen collar_mem_boundary_iff.2 hg.self_of_nhds).symm.trans hlim
        have h0 := (Prod.ext_iff.1 (W.injective_outCollar h)).2
        rw [← triangleLine_zero_injective (hl.self_of_nhds.symm.trans h0)]
        exact hr₁
    obtain ⟨e, he, z', n', μ', q, g, δ, hch, hq, hqe, hr', hδ, hg, hgerm, hleg⟩ :=
      exists_freeFaceChange_of_collar t.strictMono_outVertex W.isLocalDiffeomorph_outCollar
        W.injective_outCollar collar_mem_boundary_iff.2 hout hPB hC1 hbij hT hend hn ha htri hs
        hrun hr
    exact ⟨e, he, z', n', μ', _, q, δ, hch, .refl _, hq,
      fun y => hr' _ fun ⟨p, hp⟩ => disjoint_left.1 W.disjoint_range ⟨_, rfl⟩ ⟨p, hp⟩, hqe,
      hδ, Or.inr ⟨g, hg, hgerm⟩, hleg⟩

end FieldTheoryResults.Orbifold.Rigidity

end
