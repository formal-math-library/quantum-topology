/-
The parts of a surgery trade between closed cobordisms.
-/
import Canon.Bridge.Proofs.Bordism.SurgeryPart
import Canon.DGGPR.Proofs.ClosedInvariant.Parts
import Canon.DGGPR.Proofs.ClosedInvariant.TradePush
import Canon.Lemmas.DGGPR.PlainCobordism
import Canon.Lemmas.RibbonDiagram.UprightFigure
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BordismSurgeryComponents

/-!
# The parts of a surgery trade

In a trade between closed cobordisms whose column meets the tube, the gluing map carries the
components off the tube onto components, with their parts of the graph, and restricts to a trade
between the component of the tube and a connected part of the surgered cobordism.

## Main results

* `DGGPR.Spanning.IsSurgeryTrade.exists_parts`
-/

open scoped Manifold ContDiff Topology
open CategoryTheory MonoidalCategory BordismB RibbonGraphB Set Filter Function TopologicalSpace

noncomputable section

universe v u

namespace DGGPR.Spanning.IsSurgeryTrade

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The gluing map preserves orientations off the core. -/
private theorem preservesAt_of_toOther {S S' : DecoratedSurface C}
    {R : FreeMonoidalCategory (C × Bool)}
    {f : RibbonDiagramB.obj R ⟶ RibbonDiagramB.obj R} {G : C}
    {V W : DecoratedCobordism S S'} {τ : Fin 1 → Circle × ℂ → V.toBordismB.carrier}
    {σ : Fin 1 → Circle × ℂ → W.toBordismB.carrier}
    {ψ : V.toBordismB.carrier → W.toBordismB.carrier} {χ : ℝ × ℝ × ℝ → V.toBordismB.carrier}
    {U : Set (ℝ × ℝ × ℝ)} {graph rest : BordismFigure C V.toBordismB.carrier}
    (h : IsSurgeryTrade R f G V W τ σ ψ χ U graph rest) {x : V.toBordismB.carrier}
    (hx : x ∉ Canon.coreCircle (τ 0)) :
    V.toBordismB.orientation.PreservesAt W.toBordismB.orientation ψ x := by
  have hp : V.toBordismB.toOtherPoint x ∈
      (⋃ i, Canon.coreCircle fun p => V.toBordismB.toOtherPoint (τ i p))ᶜ := fun hm => by
    obtain ⟨i, z, hz⟩ := mem_iUnion.1 hm
    rw [Subsingleton.elim i 0] at hz
    exact hx ⟨z, V.toBordismB.toOtherPoint.injective hz⟩
  have hd := h.surgery.isLocalDiffeomorphAt hp
  have h₁ := (Manifold.Orientation.preservesAt_iff_other
    (OverCollarModel.orientation V.toBordismB.carrier V.toBordismB.orientation)
    (OverCollarModel.orientation W.toBordismB.carrier W.toBordismB.orientation) _ _).2
    (h.surgery.gluing.orientation _ fun i hi => hp (mem_iUnion.2 ⟨i, hi⟩))
  have h₂ := h₁.comp (Manifold.ModelChange.preserves_equiv
      (contMDiffOn_collarHomeomorph_symm 1) (contMDiffOn_collarHomeomorph_symm_symm 1)
      V.toBordismB.orientation x)
    (hd.mdifferentiableAt (by simp)) (V.toBordismB.toOtherDiffeomorph.mdifferentiable (by simp) x)
  exact (Manifold.ModelChange.preserves_equiv_symm
      (contMDiffOn_collarHomeomorph_symm 1) (contMDiffOn_collarHomeomorph_symm_symm 1)
      W.toBordismB.orientation _).comp h₂
    (W.toBordismB.toOtherDiffeomorph.symm.mdifferentiable (by simp) _)
    ((hd.mdifferentiableAt (by simp)).comp x
      (V.toBordismB.toOtherDiffeomorph.mdifferentiable (by simp) x))

/-- The open cube is in the column. -/
private theorem openCube_subset_column : openCube ⊆ column := fun p hp => by
  simp only [openCube, openSquare, mem_prod, mem_Ioo, mem_ofPred_eq] at hp
  simp only [column, unitSquare, mem_ofPred_eq, mem_prod, mem_Icc]
  exact ⟨⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, by linarith, by linarith⟩

variable {R : FreeMonoidalCategory (C × Bool)}
  {f : RibbonDiagramB.obj R ⟶ RibbonDiagramB.obj R} {G : C}
  {V W : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty}
  {τ : Fin 1 → Circle × ℂ → V.toBordismB.carrier}
  {σ : Fin 1 → Circle × ℂ → W.toBordismB.carrier}
  {ψ : V.toBordismB.carrier → W.toBordismB.carrier} {χ : ℝ × ℝ × ℝ → V.toBordismB.carrier}
  {U : Set (ℝ × ℝ × ℝ)} {graph rest : BordismFigure C V.toBordismB.carrier}

/-- **The parts of a trade between closed cobordisms.**  If the column meets the tube, the
component of the tube and a connected part of the surgered cobordism form a trade and what is
left of the two cobordisms is one cobordism, embedded in both. -/
theorem exists_parts (h : IsSurgeryTrade R f G V W τ σ ψ χ U graph rest)
    (hmeet : (χ '' column ∩ range (τ 0)).Nonempty) :
    ∃ (P P' Q : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
        DecoratedSurface.empty)
      (j : P.toBordismB.carrier → V.toBordismB.carrier)
      (jQ : Q.toBordismB.carrier → V.toBordismB.carrier)
      (j' : P'.toBordismB.carrier → W.toBordismB.carrier)
      (τ₀ : Fin 1 → Circle × ℂ → P.toBordismB.carrier)
      (σ₀ : Fin 1 → Circle × ℂ → P'.toBordismB.carrier)
      (ψ₀ : P.toBordismB.carrier → P'.toBordismB.carrier)
      (χ₀ : ℝ × ℝ × ℝ → P.toBordismB.carrier)
      (U₀ : Set (ℝ × ℝ × ℝ)) (graph₀ rest₀ : BordismFigure C P.toBordismB.carrier),
      IsSurgeryTrade R f G P P' τ₀ σ₀ ψ₀ χ₀ U₀ graph₀ rest₀ ∧ (∀ i p, j (τ₀ i p) = τ i p) ∧
      (∀ p ∈ column, j (χ₀ p) = χ p) ∧
      ConnectedSpace P.toBordismB.carrier ∧ ConnectedSpace P'.toBordismB.carrier ∧
      V.IsPart P j ∧ V.IsPart Q jQ ∧ range jQ = (range j)ᶜ ∧
      W.IsPart P' j' ∧ W.IsPart Q (ψ ∘ jQ) ∧ range (ψ ∘ jQ) = (range j')ᶜ ∧
      P.weight = V.weight ∧ P'.weight = W.weight ∧ Q.weight = 0 := by
  have hE : IsEmpty (DecoratedSurface.empty : DecoratedSurface C).surface.carrier :=
    DecoratedSurface.isEmpty_surface_empty
  have hE' : IsEmpty (DecoratedSurface.empty : DecoratedSurface C).surface.toOther.carrier := hE
  have : LocallyConnectedSpace
      (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) :=
    inferInstanceAs (LocallyConnectedSpace (EuclideanSpace ℝ (Fin 2) × EuclideanHalfSpace 1))
  have : LocallyConnectedSpace (EuclideanHalfSpace (2 + 1)) :=
    collarHomeomorph.symm.isOpenEmbedding.locallyConnectedSpace
  have : LocallyConnectedSpace V.toBordismB.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace (2 + 1)) V.toBordismB.carrier
  -- the component of the tube
  let x₀ : V.toBordismB.carrier := τ 0 (1, 0)
  let K : Set V.toBordismB.carrier := connectedComponent x₀
  have hKc : IsClopen K := ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  have hτd : ∀ i, Topology.IsOpenEmbedding fun p => V.toBordismB.toOtherPoint (τ i p) := fun i =>
    (h.surgery.gluing.link.tube i).isOpenEmbedding
  have hτc : ∀ i, Continuous (τ i) := fun i =>
    V.toBordismB.toOtherDiffeomorph.symm.continuous.comp (hτd i).continuous
  have hτK : ∀ i, range (τ i) ⊆ K := fun i => Subsingleton.elim 0 i ▸
    (isPreconnected_range (hτc 0)).subset_connectedComponent ⟨(1, 0), rfl⟩
  have hcol : χ '' column ⊆ K := by
    obtain ⟨y, hy, hyτ⟩ := hmeet
    have he : connectedComponent x₀ = connectedComponent y :=
      connectedComponent_eq (hτK 0 hyτ)
    show χ '' column ⊆ connectedComponent x₀
    rw [he]
    exact (isPreconnected_column.image _ (h.contMDiffOn.continuousOn.mono
      h.column_subset)).subset_connectedComponent hy
  have hcore : Canon.coreCircle (τ 0) ⊆ K := (range_subset_iff.2 fun c =>
    hτK 0 (mem_range_self ((c, 0) : Circle × ℂ)))
  have hKoff : Kᶜ ⊆ (Canon.coreCircle (τ 0))ᶜ := compl_subset_compl.2 hcore
  -- the gluing map
  have hext : ∀ x : V.toBordismB.carrier,
      V.toBordismB.toOtherPoint x ∈ Canon.coresExterior
        (fun i p => V.toBordismB.toOtherPoint (τ i p)) ↔ x ∉ Canon.coreCircle (τ 0) := fun x => by
    refine not_congr ⟨fun hm => ?_, fun ⟨c, hc⟩ =>
      mem_iUnion.2 ⟨0, c, congrArg V.toBordismB.toOtherPoint hc⟩⟩
    obtain ⟨i, c, hc⟩ := mem_iUnion.1 hm
    exact ⟨c, Subsingleton.elim i 0 ▸ V.toBordismB.toOtherPoint.injective hc⟩
  have hinj : InjOn ψ (Canon.coreCircle (τ 0))ᶜ := fun a ha b hb hab =>
    V.toBordismB.toOtherPoint.injective (h.surgery.gluing.injOn ((hext a).2 ha) ((hext b).2 hb)
      (congrArg W.toBordismB.toOtherPoint hab))
  have hext' : ∀ y : W.toBordismB.carrier,
      y ∉ Canon.coreCircle (σ 0) ↔ ∃ x, x ∉ Canon.coreCircle (τ 0) ∧ ψ x = y := fun y => by
    refine Iff.trans ?_ ((Set.ext_iff.1 h.surgery.gluing.image_compl
      (W.toBordismB.toOtherPoint y)).symm.trans ⟨?_, ?_⟩)
    · refine not_congr ⟨fun ⟨c, hc⟩ =>
        mem_iUnion.2 ⟨0, c, congrArg W.toBordismB.toOtherPoint hc⟩, fun hm => ?_⟩
      obtain ⟨i, c, hc⟩ := mem_iUnion.1 hm
      exact ⟨c, Subsingleton.elim i 0 ▸ W.toBordismB.toOtherPoint.injective hc⟩
    · rintro ⟨x, hx, he⟩
      exact ⟨_, (hext _).1 hx, W.toBordismB.toOtherPoint.injective he⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, (hext x).2 hx, rfl⟩
  let K' : Set W.toBordismB.carrier := (ψ '' Kᶜ)ᶜ
  have hKc' : IsClopen K' := by
    have hco : ContinuousOn ψ Kᶜ := fun x hx =>
      (h.isLocalDiffeomorphAt (hKoff hx)).contMDiffAt.continuousAt.continuousWithinAt
    refine IsClopen.compl ⟨(hKc.compl.isClosed.isCompact.image_of_continuousOn hco).isClosed, ?_⟩
    have := (h.surgery.isOpen_image
      (hKc.compl.isOpen.preimage V.toBordismB.toOtherDiffeomorph.symm.continuous)
      fun x hx => by
        obtain ⟨x, rfl⟩ := V.toBordismB.toOtherPoint.surjective x
        exact (hext x).2 (hKoff hx)).preimage W.toBordismB.toOtherDiffeomorph.continuous
    convert this using 1
    ext y
    exact ⟨fun ⟨x, hx, he⟩ => ⟨V.toBordismB.toOtherPoint x, hx, congrArg _ he⟩,
      fun ⟨x, hx, he⟩ => ⟨_, hx, W.toBordismB.toOtherPoint.injective he⟩⟩
  have hiff : ∀ x, x ∉ Canon.coreCircle (τ 0) → (ψ x ∈ K' ↔ x ∈ K) := fun x hx =>
    ⟨fun hm => by_contra fun hn => hm ⟨x, hn, rfl⟩,
      fun hm ⟨x', hx', he⟩ => hx' (hinj (hKoff hx') hx he ▸ hm)⟩
  have hσK : ∀ i, range (σ i) ⊆ K' := fun i => by
    rw [Subsingleton.elim i 0]
    rintro _ ⟨⟨z, u⟩, rfl⟩ ⟨x, hx, he⟩
    have hnot := (hext' _).2 ⟨x, hKoff hx, he⟩
    have hu : u ≠ 0 := fun h0 => hnot ⟨z, by rw [h0]⟩
    have hσx := h.surgery.gluing.gluing 0 (Canon.exchangeCircles (z, u)).1
      (Canon.exchangeCircles (z, u)).2 (by simpa [Canon.exchangeCircles] using hu)
    rw [Prod.mk.eta, Canon.exchangeCircles_exchangeCircles (p := (z, u)) hu] at hσx
    have hτx : τ 0 (Canon.exchangeCircles (z, u)) ∉ Canon.coreCircle (τ 0) := fun ⟨c, hc⟩ =>
      (show (Canon.exchangeCircles (z, u)).2 ≠ 0 by simpa [Canon.exchangeCircles] using hu)
        (congrArg Prod.snd ((hτd 0).injective (congrArg V.toBordismB.toOtherPoint hc))).symm
    exact hx (hinj (hKoff hx) hτx (he.trans (W.toBordismB.toOtherPoint.injective hσx).symm) ▸
      hτK 0 (mem_range_self _))
  -- the parts
  obtain ⟨P, j, hP, hPr, hPw⟩ := V.exists_isPart ⟨K, hKc.isOpen⟩ hKc.isClosed V.weight
  obtain ⟨Q, jQ, hQ, hQr, hQw⟩ := V.exists_isPart ⟨Kᶜ, hKc.compl.isOpen⟩ hKc.compl.isClosed 0
  obtain ⟨P', j', hP', hPr', hPw'⟩ := W.exists_isPart ⟨K', hKc'.isOpen⟩ hKc'.isClosed W.weight
  simp only [Opens.coe_mk] at hPr hQr hPr'
  have hPn : Nonempty P.toBordismB.carrier := by
    obtain ⟨a, -⟩ := hPr.ge (show x₀ ∈ K from mem_connectedComponent)
    exact ⟨a⟩
  have hPn' : Nonempty P'.toBordismB.carrier := by
    obtain ⟨a, -⟩ := hPr'.ge (hσK 0 (mem_range_self ((1, 0) : Circle × ℂ)))
    exact ⟨a⟩
  -- the surgery between the two parts
  have hd₁ : IsLocalDiffeomorph (Canon.collarModel 2) (Canon.collarModel 2) ∞
      (fun a => V.toBordismB.toOtherPoint (j (P.toBordismB.toOtherPoint.symm a))) := fun a =>
    ((P.toBordismB.toOtherDiffeomorph.symm.isLocalDiffeomorph a).comp _ _
      (hP.isLocalDiffeomorph _)).comp _ _ (V.toBordismB.toOtherDiffeomorph.isLocalDiffeomorph _)
  have hd₂ : IsLocalDiffeomorph (Canon.collarModel 2) (Canon.collarModel 2) ∞
      (fun a => W.toBordismB.toOtherPoint (j' (P'.toBordismB.toOtherPoint.symm a))) := fun a =>
    ((P'.toBordismB.toOtherDiffeomorph.symm.isLocalDiffeomorph a).comp _ _
      (hP'.isLocalDiffeomorph _)).comp _ _ (W.toBordismB.toOtherDiffeomorph.isLocalDiffeomorph _)
  have : Nonempty P.toBordismB.toOther.carrier := hPn
  have : Nonempty P'.toBordismB.toOther.carrier := hPn'
  obtain ⟨τ', σ', ψ', hsurg, eτ, eσ, eψ⟩ := h.surgery.exists_part
    (A := P.toBordismB.toOther) (A' := P'.toBordismB.toOther) hd₁
    (V.toBordismB.toOtherPoint.injective.comp
      (hP.injective.comp P.toBordismB.toOtherPoint.symm.injective))
    (fun a => by
      obtain ⟨a, rfl⟩ := P.toBordismB.toOtherPoint.surjective a
      exact IsGluing.preservesOrientationAt_toOtherPoint
        (hP.isLocalDiffeomorph.mdifferentiable (by simp) a) (hP.preserves a))
    hd₂ (W.toBordismB.toOtherPoint.injective.comp
      (hP'.injective.comp P'.toBordismB.toOtherPoint.symm.injective))
    (fun a => by
      obtain ⟨a, rfl⟩ := P'.toBordismB.toOtherPoint.surjective a
      exact IsGluing.preservesOrientationAt_toOtherPoint
        (hP'.isLocalDiffeomorph.mdifferentiable (by simp) a) (hP'.preserves a))
    (fun i => by
      rintro _ ⟨p, rfl⟩
      obtain ⟨a, ha⟩ := hPr.ge (hτK i (mem_range_self p))
      exact ⟨P.toBordismB.toOtherPoint a, by simp [ha]⟩)
    (fun i => by
      rintro _ ⟨p, rfl⟩
      obtain ⟨a, ha⟩ := hPr'.ge (hσK i (mem_range_self p))
      exact ⟨P'.toBordismB.toOtherPoint a, by simp [ha]⟩)
    (by
      ext y
      obtain ⟨y, rfl⟩ := W.toBordismB.toOtherPoint.surjective y
      constructor
      · rintro ⟨x, ⟨⟨a, rfl⟩, hx⟩, he⟩
        have hx' := (hext _).1 hx
        have hy : ψ (j (P.toBordismB.toOtherPoint.symm a)) = y :=
          W.toBordismB.toOtherPoint.injective he
        obtain ⟨b, hb⟩ := hPr'.ge ((hiff _ hx').2 (hPr.le (mem_range_self _)))
        refine ⟨⟨P'.toBordismB.toOtherPoint b, by simp [hb, hy]⟩, fun hm => ?_⟩
        obtain ⟨i, c, hc⟩ := mem_iUnion.1 hm
        exact (hext' y).2 ⟨_, hx', hy⟩
          ⟨c, Subsingleton.elim i 0 ▸ W.toBordismB.toOtherPoint.injective hc⟩
      · rintro ⟨⟨b, hb⟩, hy⟩
        have hyK : y ∈ K' := hPr'.le ⟨_, W.toBordismB.toOtherPoint.injective hb⟩
        obtain ⟨x, hx, rfl⟩ := (hext' y).1 fun ⟨c, hc⟩ =>
          hy (mem_iUnion.2 ⟨0, c, congrArg W.toBordismB.toOtherPoint hc⟩)
        obtain ⟨a, rfl⟩ := hPr.ge ((hiff x hx).1 hyK)
        exact ⟨_, ⟨⟨P.toBordismB.toOtherPoint a, by simp⟩, (hext _).2 hx⟩, by simp⟩)
  let τ₀ : Fin 1 → Circle × ℂ → P.toBordismB.carrier := fun i p =>
    P.toBordismB.toOtherPoint.symm (τ' i p)
  let σ₀ : Fin 1 → Circle × ℂ → P'.toBordismB.carrier := fun i p =>
    P'.toBordismB.toOtherPoint.symm (σ' i p)
  let ψ₀ : P.toBordismB.carrier → P'.toBordismB.carrier := fun a =>
    P'.toBordismB.toOtherPoint.symm (ψ' (P.toBordismB.toOtherPoint a))
  have hjτ : ∀ i p, j (τ₀ i p) = τ i p := fun i p =>
    V.toBordismB.toOtherPoint.injective (eτ i p)
  have hjψ : ∀ a, j a ∉ Canon.coreCircle (τ 0) → j' (ψ₀ a) = ψ (j a) := fun a ha =>
    W.toBordismB.toOtherPoint.injective ((congrArg (fun b => W.toBordismB.toOtherPoint
      (j' (P'.toBordismB.toOtherPoint.symm b))) rfl).trans
        (eψ (P.toBordismB.toOtherPoint a) ((hext _).2 ha)))
  let g : V.toBordismB.carrier → P.toBordismB.carrier := invFun j
  let g' : W.toBordismB.carrier → P'.toBordismB.carrier := invFun j'
  have hg : ∀ {w}, w ∈ K → _ := fun {w} hw => hP.invFun_spec (hPr.ge hw)
  have hg' : ∀ {w}, w ∈ K' → _ := fun {w} hw => hP'.invFun_spec (hPr'.ge hw)
  have hjg : ∀ {w}, w ∈ K → j (g w) = w := fun {w} hw => invFun_eq (hPr.ge hw)
  have hgj : ∀ a, g (j a) = a := leftInverse_invFun hP.injective
  have hχU : ∀ p ∈ column, χ p ∈ K := fun p hp => hcol ⟨p, hp, rfl⟩
  -- an open set about the column on which the chart stays in the component
  let U' := U ∩ χ ⁻¹' K
  -- parts of figures seen in the part
  have hback : BordismFigure.map g (V.graph.figure.part K) = P.graph.figure := by
    rw [← hPr, hP.figure, BordismFigure.map_map_of_mem j g _
      (fun z _ => hP.isLocalDiffeomorph.mdifferentiable (by simp) _)
      (fun z _ => (hP.invFun_spec (mem_range_self _)).1.mdifferentiableAt (by simp)),
      show g ∘ j = id from funext hgj, BordismFigure.map_id_eq]
  have hback' : BordismFigure.map g' (W.graph.figure.part K') = P'.graph.figure := by
    rw [← hPr', hP'.figure, BordismFigure.map_map_of_mem j' g' _
      (fun z _ => hP'.isLocalDiffeomorph.mdifferentiable (by simp) _)
      (fun z _ => (hP'.invFun_spec (mem_range_self _)).1.mdifferentiableAt (by simp)),
      show g' ∘ j' = id from funext (leftInverse_invFun hP'.injective), BordismFigure.map_id_eq]
  have hpsi : ∀ {L : Set V.toBordismB.carrier} {L' : Set W.toBordismB.carrier},
      (∀ x, x ∉ Canon.coreCircle (τ 0) → (ψ x ∈ L' ↔ x ∈ L)) →
      (graph.map ψ).part L' = (graph.part L).map ψ := fun {L L'} hL => by
    refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (Set.ext fun w => ⟨?_, ?_⟩)
    · rintro ⟨⟨z₀, hz₀, rfl⟩, hz⟩
      exact ⟨z₀, ⟨hz₀, (hL _ (h.graph_ribbons z₀ hz₀)).1 hz⟩, rfl⟩
    · rintro ⟨z₀, ⟨hz₀, hzK⟩, rfl⟩
      exact ⟨⟨z₀, hz₀, rfl⟩, (hL _ (h.graph_ribbons z₀ hz₀)).2 hzK⟩
    · rintro ⟨⟨w₀, hw₀, rfl⟩, hw⟩
      exact ⟨w₀, ⟨hw₀, fun q => (hL _ (h.graph_coupons w₀ hw₀ q)).1 (hw q)⟩, rfl⟩
    · rintro ⟨w₀, ⟨hw₀, hwK⟩, rfl⟩
      exact ⟨⟨w₀, hw₀, rfl⟩, fun q => (hL _ (h.graph_coupons w₀ hw₀ q)).2 (hwK q)⟩
  have hgimg : ∀ {A B : FreeMonoidalCategory (C × Bool)} (E : RibbonDiagramB C A B),
      (∀ w ∈ (columnFigure E).2, ∀ q, w.1 q ∈ column) →
      BordismFigure.map g (BordismFigure.part
          (Figure.image (𝓡∂ (2 + 1)) χ (columnFigure E)) K) =
        Figure.image (𝓡∂ (2 + 1)) (g ∘ χ) (columnFigure E) := fun E hc => by
    rw [BordismFigure.part_eq_self ?_ ?_]
    · exact map_figureImage χ g _ (fun z hz => (h.contMDiffOn.contMDiffAt
        (h.isOpen.mem_nhds (h.fst_mem E hz))).mdifferentiableAt (by simp))
        fun z hz => (hg (hχU _ (columnSlab_subset_column hz.2))).1.mdifferentiableAt (by simp)
    · rintro _ ⟨z, hz, rfl⟩
      exact hχU _ (columnSlab_subset_column hz.2)
    · rintro w ⟨w₀, hw₀, -, ρ, hρ, -⟩ q
      rw [hρ q]
      exact hχU _ (hc w₀ hw₀ _)
  have hcu : ∀ {A B : FreeMonoidalCategory (C × Bool)} (E : RibbonDiagramB C A B),
      ∀ w ∈ (columnFigure E).2, ∀ q, w.1 q ∈ column := fun {A B} E w hw q =>
    openCube_subset_column (RibbonDiagramB.mem_openCube_of_mem_figure_snd E hw q)
  have htrade : IsSurgeryTrade R f G P P' τ₀ σ₀ ψ₀ (g ∘ χ) U' ((graph.part K).map g)
      ((rest.part K).map g) := by
    refine
      { surgery := ?_
        isOpen := h.contMDiffOn.continuousOn.isOpen_inter_preimage h.isOpen hKc.isOpen
        column_subset := fun p hp => ⟨h.column_subset hp, hχU p hp⟩
        contMDiffOn := fun p hp => ((hg hp.2).1.contMDiffAt.comp p
          (h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds hp.1))).contMDiffWithinAt
        injOn := fun p hp p' hp' he => h.injOn hp.1 hp'.1
          ((hjg hp.2).symm.trans ((congrArg j he).trans (hjg hp'.2)))
        preservesAt := fun p hp => (hg hp.2).2.comp (h.preservesAt p hp.1)
          ((hg hp.2).1.mdifferentiableAt (by simp))
          ((h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds hp.1)).mdifferentiableAt (by simp))
        rest_ribbons := ?_
        rest_coupons := ?_
        graph_ribbons := ?_
        graph_coupons := ?_
        graph_map := ?_
        graph_core := ?_
        figure_eq := ?_ }
    · rw [show (fun i p => P.toBordismB.toOtherPoint (τ₀ i p)) = τ' from
          funext fun i => funext fun p => Equiv.apply_symm_apply _ _,
        show (fun i p => P'.toBordismB.toOtherPoint (σ₀ i p)) = σ' from
          funext fun i => funext fun p => Equiv.apply_symm_apply _ _,
        show (fun x => P'.toBordismB.toOtherPoint (ψ₀ (P.toBordismB.toOtherPoint.symm x))) = ψ'
          from funext fun x => (Equiv.apply_symm_apply _ _).trans
            (congrArg ψ' (Equiv.apply_symm_apply _ _))]
      exact hsurg
    · rintro _ ⟨z, ⟨hz, hzK⟩, rfl⟩ ⟨p, hp, he⟩
      exact h.rest_ribbons z hz ⟨p, hp, (hjg (hχU _ (columnSlab_subset_column hp))).symm.trans
        ((congrArg j he).trans (hjg hzK))⟩
    · rintro _ ⟨w, ⟨hw, hwK⟩, rfl⟩ q ⟨p, hp, he⟩
      exact h.rest_coupons w hw q ⟨p, hp, (hjg (hχU _ hp)).symm.trans
        ((congrArg j he).trans (hjg (hwK q)))⟩
    · rintro _ ⟨z, ⟨hz, hzK⟩, rfl⟩ ⟨c, hc⟩
      exact h.graph_ribbons z hz ⟨c, (hjτ 0 _).symm.trans ((congrArg j hc).trans (hjg hzK))⟩
    · rintro _ ⟨w, ⟨hw, hwK⟩, rfl⟩ q ⟨c, hc⟩
      exact h.graph_coupons w hw q
        ⟨c, (hjτ 0 _).symm.trans ((congrArg j hc).trans (hjg (hwK q)))⟩
    · have hψg : ∀ x ∈ K, x ∉ Canon.coreCircle (τ 0) → ψ₀ (g x) = g' (ψ x) := fun x hxK hx => by
        have := hjψ (g x) (by rwa [hjg hxK])
        rw [hjg hxK] at this
        exact (leftInverse_invFun hP'.injective _).symm.trans (congrArg g' this)
      have hψ₀ : ∀ x ∈ K, x ∉ Canon.coreCircle (τ 0) →
          MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ψ₀ (g x) := fun x hxK hx => by
        have hp : P.toBordismB.toOtherPoint (g x) ∈ Canon.coresExterior τ' := fun hm => hx (by
          obtain ⟨i, c, hc⟩ := mem_iUnion.1 hm
          rw [Subsingleton.elim i 0] at hc
          exact ⟨c, (hjτ 0 (c, 0)).symm.trans ((congrArg j
            (P.toBordismB.toOtherPoint.symm_apply_eq.2 hc)).trans (hjg hxK))⟩)
        exact (((P.toBordismB.toOtherDiffeomorph.isLocalDiffeomorph (g x)).comp _ _
          (hsurg.isLocalDiffeomorphAt hp)).comp _ _
            (P'.toBordismB.toOtherDiffeomorph.symm.isLocalDiffeomorph _)).mdifferentiableAt
              (by simp)
      rw [BordismFigure.map_map_of_mem g ψ₀ (graph.part K)
        (fun z hz => (hg hz.2).1.mdifferentiableAt (by simp))
        (fun z hz => hψ₀ _ hz.2 (h.graph_ribbons z hz.1)), ← hback', ← h.graph_map, hpsi hiff,
        BordismFigure.map_map_of_mem ψ g' (graph.part K)
          (fun z hz => (h.isLocalDiffeomorphAt (h.graph_ribbons z hz.1))
            |>.mdifferentiableAt (by simp))
          (fun z hz => (hg' ((hiff _ (h.graph_ribbons z hz.1)).2 hz.2)).1.mdifferentiableAt
            (by simp))]
      exact BordismFigure.map_congr (fun z hz => eventually_of_mem
        ((hKc.isOpen.inter h.isClosed_core.isOpen_compl).mem_nhds
          ⟨hz.2, h.graph_ribbons z hz.1⟩) fun x hx => hψg x hx.1 hx.2)
        fun w hw q => hψg _ (hw.2 q) (h.graph_coupons w hw.1 q)
    · have hcoreK : coreFigure (τ₀ 0) G = ((coreFigure (τ 0) G).part K).map g := by
        rw [BordismFigure.part_eq_self (fun z hz => hcore (fst_mem_of_mem_coreFigure _ _ hz))
          fun w hw => hw.elim, coreFigure_map _ _ _ (fun s => h.mdifferentiableAt_tube 0 _)
          fun s => (hg (hτK 0 (mem_range_self _))).1.mdifferentiableAt (by simp)]
        exact congrArg (coreFigure · G) (funext fun p => by
          show τ₀ 0 p = g (τ 0 p)
          rw [← hjτ, hgj])
      rw [hcoreK, ← BordismFigure.map_sup, ← BordismFigure.part_sup, h.graph_core,
        BordismFigure.part_sup, BordismFigure.map_sup, hgimg _ (hcu _)]
    · rw [← hback, h.figure_eq, BordismFigure.part_sup, BordismFigure.map_sup, hgimg _ (hcu _)]
  -- the other components
  have hVK : V.graph.figure.part Kᶜ = graph.part Kᶜ := by
    have hout : ∀ {A B : FreeMonoidalCategory (C × Bool)} (E : RibbonDiagramB C A B),
        BordismFigure.part (Figure.image (𝓡∂ (2 + 1)) χ (columnFigure E)) Kᶜ = ⊥ := fun E => by
      refine BordismFigure.part_eq_bot ?_ ?_
      · rintro _ ⟨z, hz, rfl⟩ hn
        exact hn (hχU _ (columnSlab_subset_column hz.2))
      · rintro w ⟨w₀, hw₀, -, ρ, hρ, -⟩ q hn
        rw [hρ q] at hn
        exact hn (hχU _ (hcu E w₀ hw₀ _))
    have e : graph.part Kᶜ = (graph ⊔ coreFigure (τ 0) G).part Kᶜ := by
      rw [BordismFigure.part_sup, BordismFigure.part_eq_bot (T := coreFigure (τ 0) G) (K := Kᶜ)
        (fun z hz hn => hn (hcore (fst_mem_of_mem_coreFigure _ _ hz))) fun w hw => hw.elim,
        sup_bot_eq]
    rw [e, h.graph_core, h.figure_eq, BordismFigure.part_sup, BordismFigure.part_sup, hout, hout]
  have hQoff : ∀ a, jQ a ∉ Canon.coreCircle (τ 0) := fun a =>
    hKoff (hQr.le (mem_range_self a))
  have hrange : range (ψ ∘ jQ) = K'ᶜ := by rw [range_comp, hQr, compl_compl]
  have hPartQ : W.IsPart Q (ψ ∘ jQ) := by
    refine ⟨fun a => (hQ.isLocalDiffeomorph a).comp _ _ (h.isLocalDiffeomorphAt (hQoff a)),
      fun a b hab => hQ.injective (hinj (hQoff a) (hQoff b) hab), fun a =>
      (preservesAt_of_toOther h (hQoff a)).comp (hQ.preserves a)
        ((h.isLocalDiffeomorphAt (hQoff a)).mdifferentiableAt (by simp))
        (hQ.isLocalDiffeomorph.mdifferentiable (by simp) a), ?_⟩
    rw [hrange, ← h.graph_map, hpsi (L := Kᶜ) (L' := K'ᶜ) fun x hx => not_congr (hiff x hx),
      ← hVK, ← hQr, hQ.figure, BordismFigure.map_map_of_mem jQ ψ _
        (fun z _ => hQ.isLocalDiffeomorph.mdifferentiable (by simp) _)
        fun z _ => (h.isLocalDiffeomorphAt (hQoff _)).mdifferentiableAt (by simp)]
  have hcP : ConnectedSpace P.toBordismB.carrier :=
    connectedSpace_iff_univ.2 <| by
      rw [show (univ : Set P.toBordismB.carrier) = j ⁻¹' K by rw [← hPr, preimage_range]]
      exact isConnected_connectedComponent.preimage_of_isOpenMap hP.injective
        hP.isLocalDiffeomorph.isLocalHomeomorph.isOpenMap hPr.ge
  have hcP' : ConnectedSpace P'.toBordismB.carrier := by
    have : ConnectedSpace P.toBordismB.toOther.carrier := hcP
    have : ConnectedSpace P'.toBordismB.toOther.carrier := hsurg.gluing.connectedSpace
    exact P'.toBordismB.toOtherDiffeomorph.symm.surjective.connectedSpace
      P'.toBordismB.toOtherDiffeomorph.symm.continuous
  exact ⟨P, P', Q, j, jQ, j', τ₀, σ₀, ψ₀, g ∘ χ, U', _, _, htrade, hjτ, fun p hp => hjg (hχU p hp),
    hcP, hcP', hP, hQ,
    by rw [hQr, hPr], hP', hPartQ, by rw [hrange, hPr'], hPw, hPw', hQw⟩

end DGGPR.Spanning.IsSurgeryTrade

end
