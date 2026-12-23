/-
Closed models of the two manifolds of a surgery trade.
-/
import Canon.Bridge.Proofs.CGP.State.Value.ExistsModel
import Canon.Bridge.Proofs.ReshetikhinTuraev.DoubleModel.ClosedTransfer
import Canon.DGGPR.Proofs.ClosedInvariant.TradeData
import Canon.Lemmas.RibbonGraph.InManifoldMap
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.Exchange
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.FramedSurgery
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedConnected

/-!
# Models of a surgery trade between closed cobordisms

The two manifolds of a surgery trade between closed cobordisms are closed manifolds over space
and the surgery is a gluing between these.  The graph of the trade in the first of them is drawn:
a drawing of the graph of the second, brought back by the inverse of the gluing map.

## Main results

* `DGGPR.Spanning.exists_closedModel`
* `DGGPR.Spanning.IsSurgeryTrade.exists_models`
* `DGGPR.Spanning.IsSurgeryTrade.exists_drawing`
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Function
open Canon (coreCircle IsFramedSurgeryGluing)

noncomputable section

universe v u

namespace DGGPR.Spanning

/-- A connected bordism of empty surfaces has a closed model over space. -/
theorem exists_closedModel {A A' : BordismB.ClosedOrientedManifold 2} [IsEmpty A.carrier]
    [IsEmpty A'.carrier] (W : BordismB A A') :
    ∃ (M : BordismB.ClosedOrientedManifold 3)
      (f : W.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡 3⟯ M.carrier),
      W.orientation.Preserves M.orientation f := by
  have : IsEmpty A.toOther.carrier := inferInstanceAs (IsEmpty A.carrier)
  have : IsEmpty A'.toOther.carrier := inferInstanceAs (IsEmpty A'.carrier)
  obtain ⟨C₀, κ, hκ⟩ := W.toOther.exists_closedOrientedManifold_diffeomorph
  refine ⟨.ofOther C₀, (κ.trans W.toOtherDiffeomorph.symm).symm,
    Manifold.Orientation.Preserves.diffeomorph_symm fun x => ?_⟩
  exact (Manifold.ModelChange.preserves_equiv_symm _ _ W.orientation (κ x)).comp
    (((Manifold.Orientation.ofOther C₀.orientation).preserves_toOther_iff
      (OverCollarModel.orientation W.carrier W.orientation) κ).1 hκ x)
    (W.toOtherDiffeomorph.symm.mdifferentiable (by simp) _)
    (κ.mdifferentiable (by simp) _)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {R : FreeMonoidalCategory (C × Bool)} {f₀ : RibbonDiagramB.obj R ⟶ RibbonDiagramB.obj R} {G : C}
  {V W : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty}
  {τ : Fin 1 → Circle × ℂ → V.toBordismB.carrier}
  {σ : Fin 1 → Circle × ℂ → W.toBordismB.carrier}
  {ψ : V.toBordismB.carrier → W.toBordismB.carrier}
  {χ : ℝ × ℝ × ℝ → V.toBordismB.carrier} {U : Set (ℝ × ℝ × ℝ)}
  {graph rest : BordismFigure C V.toBordismB.carrier}

/-- The identity onto the other part of the library's bordism is orientation preserving. -/
theorem isOrientationPreserving_toOther {A A' : BordismB.ClosedOrientedManifold 2}
    (B : BordismB A A') : Canon.IsOrientationPreserving B.orientation.toOther
      B.toOther.orientation B.toOtherDiffeomorph :=
  (Manifold.Orientation.preserves_toOther_iff _ _ _).2
    (Manifold.ModelChange.preserves_equiv _ _ B.orientation)

/-- **The surgery of a trade in models** of the two manifolds. -/
theorem IsSurgeryTrade.gluing_models (h : IsSurgeryTrade R f₀ G V W τ σ ψ χ U graph rest)
    (M N : BordismB.ClosedOrientedManifold 3)
    (fV : V.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡 3⟯ M.carrier)
    (hV : V.toBordismB.orientation.Preserves M.orientation fV)
    (fW : W.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡 3⟯ N.carrier)
    (hW : W.toBordismB.orientation.Preserves N.orientation fW) :
    IsFramedSurgeryGluing M.toOther.orientation N.toOther.orientation (fun i => fV ∘ τ i)
      (fun i => fW ∘ σ i) (fW ∘ ψ ∘ fV.symm) := by
  have hκ : Canon.IsOrientationPreserving M.toOther.orientation V.toBordismB.toOther.orientation
      (fV.symm.trans V.toBordismB.toOtherDiffeomorph) :=
    (isOrientationPreserving_toOther V.toBordismB).comp
      ((Manifold.Orientation.preserves_toOther_iff _ _ _).2 hV.diffeomorph_symm)
      (V.toBordismB.toOtherDiffeomorph.mdifferentiable (by simp))
      (fV.symm.mdifferentiable (by simp))
  have hκ' : Canon.IsOrientationPreserving N.toOther.orientation W.toBordismB.toOther.orientation
      (fW.symm.trans W.toBordismB.toOtherDiffeomorph) :=
    (isOrientationPreserving_toOther W.toBordismB).comp
      ((Manifold.Orientation.preserves_toOther_iff _ _ _).2 hW.diffeomorph_symm)
      (W.toBordismB.toOtherDiffeomorph.mdifferentiable (by simp))
      (fW.symm.mdifferentiable (by simp))
  exact h.surgery.gluing.read (fV.symm.trans V.toBordismB.toOtherDiffeomorph) hκ
    (fW.symm.trans W.toBordismB.toOtherDiffeomorph) hκ'

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The image of a figure of space depends on the germs of the map at its ribbons. -/
theorem image_congr_germ {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type} [TopologicalSpace X]
    [ChartedSpace H X] {f g : ℝ × ℝ × ℝ → X} (F : RibbonGraphB.Figure C)
    (h₁ : ∀ z ∈ F.1, f =ᶠ[𝓝 z.1] g) (h₂ : ∀ w ∈ F.2, f ∘ w.1 = g ∘ w.1) :
    RibbonGraphB.Figure.image I f F = RibbonGraphB.Figure.image I g F := by
  refine Prod.ext (image_congr fun z hz => ?_) (Set.ext fun w => ?_)
  · have hp := (h₁ z hz).self_of_nhds
    have hd := (h₁ z hz).mfderiv_eq (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (I' := I)
    rw [hd]
    exact Sigma.ext hp (by rw [hp])
  · exact ⟨fun ⟨w₀, hw₀, hc, hs⟩ => ⟨w₀, hw₀, hc, h₂ w₀ hw₀ ▸ hs⟩,
      fun ⟨w₀, hw₀, hc, hs⟩ => ⟨w₀, hw₀, hc, (h₂ w₀ hw₀).symm ▸ hs⟩⟩

/-- **The graph of a trade is drawn** off the core in a model of the first manifold, and the
gluing map carries the drawing to the image of the graph of the second cobordism. -/
theorem IsSurgeryTrade.exists_drawing (h : IsSurgeryTrade R f₀ G V W τ σ ψ χ U graph rest)
    [Nonempty V.toBordismB.carrier]
    (M N : BordismB.ClosedOrientedManifold 3)
    (fV : V.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡 3⟯ M.carrier)
    (hV : V.toBordismB.orientation.Preserves M.orientation fV)
    (fW : W.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡 3⟯ N.carrier)
    (hW : W.toBordismB.orientation.Preserves N.orientation fW)
    {T : InManifold C W.toBordismB.orientation} (hT : W.HasClosedGraph T) :
    ∃ P : InManifold.Drawing C M.orientation,
      Disjoint (P.chart '' P.diagram.support) (⋃ i, coreCircle (fV ∘ τ i)) ∧
      RibbonGraphB.Figure.image (𝓡 3) ((fW ∘ ψ ∘ fV.symm) ∘ P.chart) P.diagram.figure =
        (T.mapDiffeomorph fW hW).figure ∧
      RibbonGraphB.Figure.image (𝓡∂ (2 + 1)) (fV.symm ∘ P.chart) P.diagram.figure = graph := by
  classical
  have : Nonempty M.toOther.carrier := ‹Nonempty V.toBordismB.carrier›.map fV
  have : Nonempty N.carrier := ‹Nonempty V.toBordismB.carrier›.map (fW ∘ ψ)
  have hgl := h.gluing_models M N fV hV fW hW
  set φ : M.toOther.carrier → N.toOther.carrier := fW ∘ ψ ∘ fV.symm with hφdef
  have H := hgl.isSurgeryExchange
  have Hs := H.symm
  set Cs : Set M.toOther.carrier := Canon.tubeCores (fun i => (fV ∘ τ i) ∘ Canon.Link.tubeCover)
    with hCs
  set Ns : Set N.toOther.carrier := Canon.tubeCores (fun i => (fW ∘ σ i) ∘ Canon.Link.tubeCover)
    with hNs
  have hcore : Cs = fV '' coreCircle (τ 0) := by
    rw [hCs, Canon.tubeCores_comp_tubeCover,
      show (⋃ i, coreCircle (fV ∘ τ i)) = coreCircle (fV ∘ τ 0) from
        iSup_unique (f := fun i : Fin 1 => coreCircle (fV ∘ τ i))]
    exact range_comp fV fun z => τ 0 (z, 0)
  have hoff : ∀ x, x ∉ coreCircle (τ 0) → fV x ∉ Cs := fun x hx hm => hx (by
    obtain ⟨y, hy, e⟩ := hcore ▸ hm
    exact fV.injective e ▸ hy)
  set φi : N.toOther.carrier → M.toOther.carrier := invFunOn φ Csᶜ with hφi
  obtain ⟨Q, hQ⟩ := (T.mapDiffeomorph fW hW).exists_graph_eq
  have hQfig : RibbonGraphB.Figure.image (𝓡 3) Q.chart Q.diagram.figure =
      (T.mapDiffeomorph fW hW).figure := by rw [← Q.figure_graph, hQ]
  -- the graph of the second cobordism avoids the new core
  have hT₁ : ∀ z ∈ T.strands, fW z.1 ∉ Ns := by
    intro z hz
    rw [show T.strands = (graph.map ψ).1 from congrArg Prod.fst (hT.trans h.graph_map.symm)] at hz
    obtain ⟨z₀, hz₀, rfl⟩ := hz
    have hn := H.notMem_tubeCores (hoff _ (h.graph_ribbons z₀ hz₀))
    rwa [hφdef, Function.comp_apply, Function.comp_apply, fV.symm_apply_apply] at hn
  have hT₂ : ∀ w ∈ T.coupons, ∀ q, fW (w.1 q) ∉ Ns := by
    intro w hw q
    rw [show T.coupons = (graph.map ψ).2 from congrArg Prod.snd (hT.trans h.graph_map.symm)] at hw
    obtain ⟨w₀, hw₀, rfl⟩ := hw
    have hn := H.notMem_tubeCores (hoff _ (h.graph_coupons w₀ hw₀ q))
    rwa [hφdef, Function.comp_apply, Function.comp_apply, fV.symm_apply_apply] at hn
  have hsupp : ∀ p ∈ Q.diagram.support, Q.chart p ∉ Ns := fun p hp => by
    have hm : Q.chart p ∈ (T.mapDiffeomorph fW hW).support :=
      hQ ▸ Q.support_graph ▸ mem_image_of_mem _ hp
    rw [InManifold.mapDiffeomorph_support, InManifold.support_eq_figure] at hm
    obtain ⟨x, hx, e⟩ := hm
    rw [← e]
    rcases hx with ⟨z, hz, rfl⟩ | hx
    · exact hT₁ z hz
    · obtain ⟨w, hw, q, rfl⟩ := mem_iUnion₂.1 hx
      exact hT₂ w hw q
  set U' := Q.nhd ∩ Q.chart ⁻¹' Nsᶜ
  have hU' : IsOpen U' :=
    Q.contMDiffOn_chart.continuousOn.isOpen_inter_preimage Q.isOpen_nhd
      H.target_tubes.isOpen_compl_tubeCores
  have hQd : ∀ p ∈ U', MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) Q.chart p := fun p hp =>
    (Q.contMDiffOn_chart.contMDiffAt (Q.isOpen_nhd.mem_nhds hp.1)).mdifferentiableAt (by simp)
  let P : InManifold.Drawing C M.orientation :=
    InManifold.Drawing.mk Q.diagram U' (φi ∘ Q.chart) hU'
      (fun p hp => ⟨Q.support_subset_nhd hp, hsupp p hp⟩)
      (fun p hp => ((Hs.isLocalDiffeomorphAt _ hp.2).contMDiffAt.comp p
        (Q.contMDiffOn_chart.contMDiffAt (Q.isOpen_nhd.mem_nhds hp.1))).contMDiffWithinAt)
      (fun p hp q hq e => Q.injOn_chart hp.1 hq.1 (Hs.injOn hp.2 hq.2 e))
      fun p hp => ((N.orientation.preservesAt_iff_other M.orientation φi _).2
        (Hs.preservesOrientationAt hp.2)).comp (Q.preservesAt_chart p hp.1)
        ((Hs.isLocalDiffeomorphAt _ hp.2).mdifferentiableAt (by simp)) (hQd p hp)
  have hPc : ∀ p ∈ U', P.chart p ∉ Cs ∧ φ (P.chart p) = Q.chart p := fun p hp =>
    H.invFunOn_spec hp.2
  have hPU : ∀ p ∈ P.diagram.support, p ∈ U' := fun p hp => P.support_subset_nhd hp
  have hz : ∀ z ∈ P.diagram.figure.1, z.1 ∈ U' := fun z hz =>
    hPU _ (P.diagram.support_eq_figure.superset (Or.inl ⟨z, hz, rfl⟩))
  have hw : ∀ w ∈ P.diagram.figure.2, ∀ q, w.1 q ∈ U' := fun w hw q =>
    hPU _ (P.diagram.support_eq_figure.superset
      (Or.inr (mem_iUnion₂.2 ⟨w, hw, mem_range_self q⟩)))
  refine ⟨P, disjoint_left.2 ?_, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩ hm
    exact (hPc p (hPU p hp)).1 (by rwa [hCs, Canon.tubeCores_comp_tubeCover])
  · rw [← hQfig]
    exact image_congr_germ _ (fun z hz' => Filter.eventuallyEq_of_mem (hU'.mem_nhds (hz z hz'))
      fun p hp => (hPc p hp).2) fun w hw' => funext fun q => (hPc _ (hw w hw' q)).2
  -- the drawing seen in the first cobordism is the graph of the trade
  let g : ℝ × ℝ × ℝ → V.toBordismB.carrier := fV.symm ∘ P.chart
  have hψ : ψ = fW.symm ∘ φ ∘ fV := funext fun x => by simp [hφdef]
  have hφs : ∀ x, x ∉ coreCircle (τ 0) → MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ψ x ∧
      Injective (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ψ x) := fun x hx => by
    have hl : IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ ψ x := hψ ▸
      ((fV.isLocalDiffeomorph x).comp _ _ (H.isLocalDiffeomorphAt _ (hoff x hx))).comp _ _
        (fW.symm.isLocalDiffeomorph _)
    exact ⟨hl.mdifferentiableAt (by simp), (hl.bijective_mfderiv (by simp)).1⟩
  have hgout : ∀ p ∈ U', g p ∉ coreCircle (τ 0) := fun p hp hm => (hPc p hp).1 (by
    rw [hcore]
    exact ⟨_, hm, fV.apply_symm_apply _⟩)
  have hgd : ∀ p ∈ U', MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) g p := fun p hp =>
    (fV.symm.mdifferentiable (by simp) _).comp p
      ((Hs.isLocalDiffeomorphAt _ hp.2).mdifferentiableAt (by simp) |>.comp p (hQd p hp))
  have hmap : BordismFigure.map ψ (RibbonGraphB.Figure.image (𝓡∂ (2 + 1)) g P.diagram.figure) =
      graph.map ψ := by
    refine Eq.trans ?_ (hT.trans h.graph_map.symm)
    have e₁ : RibbonGraphB.Figure.image (𝓡∂ (2 + 1)) (ψ ∘ g) P.diagram.figure =
        RibbonGraphB.Figure.image (𝓡∂ (2 + 1)) (fW.symm ∘ Q.chart) P.diagram.figure :=
      image_congr_germ _
        (fun z hz' => Filter.eventuallyEq_of_mem (hU'.mem_nhds (hz z hz')) fun p hp => by
          simp [g, hψ, (hPc p hp).2])
        fun w hw' => funext fun q => by simp [g, hψ, (hPc _ (hw w hw' q)).2]
    have e₂ := RibbonGraphB.Figure.image_comp (I := 𝓡∂ (2 + 1)) (I' := 𝓡∂ (2 + 1)) g ψ
      P.diagram.figure (fun z hz' => hgd _ (hz z hz')) fun z hz' => (hφs _ (hgout _ (hz z hz'))).1
    refine Eq.trans ?_ (e₂.symm.trans (e₁.trans ?_))
    · rfl
    have hQfig' : RibbonGraphB.Figure.image (𝓡 3) Q.chart P.diagram.figure =
        (T.mapDiffeomorph fW hW).figure := hQfig
    rw [RibbonGraphB.Figure.image_comp (I := 𝓡 3) (I' := 𝓡∂ (2 + 1)) Q.chart fW.symm
      P.diagram.figure (fun z hz' => hQd _ (hz z hz'))
      fun z _ => fW.symm.mdifferentiable (by simp) _,
      hQfig']
    have hid : (T.mapDiffeomorph fW hW).mapDiffeomorph fW.symm hW.diffeomorph_symm = T := by
      refine InManifold.ext_figure (Prod.ext ?_ ?_)
      · show _ '' (_ '' T.strands) = T.strands
        rw [image_image]
        refine Eq.trans (image_congr fun z _ => ?_) (image_id' T.strands)
        obtain ⟨x, v, w, c⟩ := z
        have hd : (mfderiv (𝓡 3) (𝓡∂ (2 + 1)) fW.symm (fW x)).comp
            (mfderiv (𝓡∂ (2 + 1)) (𝓡 3) fW x) = mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) id x := by
          rw [← mfderiv_comp x (fW.symm.mdifferentiable (by simp) _)
            (fW.mdifferentiable (by simp) _),
            show (⇑fW.symm ∘ ⇑fW) = id from funext fW.symm_apply_apply]
        exact figurePoint_ext (fW.symm_apply_apply x)
          ((DFunLike.congr_fun hd v).trans (by rw [mfderiv_id]; rfl))
          ((DFunLike.congr_fun hd w).trans (by rw [mfderiv_id]; rfl)) c
      · show _ '' (_ '' T.coupons) = T.coupons
        rw [image_image]
        refine Eq.trans (image_congr fun w _ => ?_) (image_id' T.coupons)
        exact Prod.ext (funext fun q => fW.symm_apply_apply (w.1 q)) rfl
    exact congrArg InManifold.figure hid
  refine Prod.ext ?_ ?_
  · refine (Set.InjOn.image_eq_image_iff (s := {z | z.1 ∉ coreCircle (τ 0)}) ?_ ?_ ?_).1
      (congrArg Prod.fst hmap :)
    · rintro ⟨x, a, b, c⟩ hx ⟨y, a', b', c'⟩ hy e
      obtain rfl : x = y := by
        have e₀ : fW.symm (φ (fV x)) = fW.symm (φ (fV y)) := by
          simpa [hφdef] using congrArg Sigma.fst e
        exact fV.injective (H.injOn (hoff x hx) (hoff y hy) (fW.symm.injective e₀))
      have e' := eq_of_heq (Sigma.mk.inj e).2
      simp only [Prod.mk.injEq] at e'
      exact congrArg (Sigma.mk x) (Prod.ext ((hφs x hx).2 e'.1)
        (Prod.ext ((hφs x hx).2 e'.2.1) e'.2.2))
    · rintro _ ⟨z, hz', rfl⟩
      exact hgout _ (hz z hz')
    · exact h.graph_ribbons
  · refine (Set.InjOn.image_eq_image_iff (s := {w | ∀ q, w.1 q ∉ coreCircle (τ 0)}) ?_ ?_ ?_).1
      (congrArg Prod.snd hmap :)
    · rintro ⟨w, a⟩ hx ⟨w', a'⟩ hy e
      obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
      refine Prod.ext (funext fun q => ?_) e₂
      have e₀ : fW.symm (φ (fV (w q))) = fW.symm (φ (fV (w' q))) := by
        simpa [hφdef] using congrFun e₁ q
      exact fV.injective (H.injOn (hoff _ (hx q)) (hoff _ (hy q)) (fW.symm.injective e₀))
    · rintro w ⟨w₀, hw₀, -, hs⟩ q
      obtain ⟨q', hq'⟩ := hs.range_eq.subset (mem_range_self (f := w.1) q)
      rw [← hq']
      exact hgout _ (hw w₀ hw₀ q')
    · exact h.graph_coupons

end DGGPR.Spanning

end
