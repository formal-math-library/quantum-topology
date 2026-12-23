/-
The connected part through the column of closed cobordisms that show figures in it.
-/
import Canon.DGGPR.Proofs.ClosedInvariant.Parts
import Canon.DGGPR.Proofs.Local.ImageFamily
import Canon.Lemmas.DGGPR.PlainCobordism
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loose.Basic

/-!
# Column figures in closed cobordisms and their parts

Closed cobordisms that show figures in the column of one chart and agree elsewhere are one
cobordism outside the component of the column.  Hence they are composites of connected cobordisms
of the same kind with one closed cobordism.

## Main results

* `DefectTQFT.RT.exists_parts_of_columnChart`.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Filter Function TopologicalSpace
  DGGPR DGGPR.Spanning
open LatticeConjectures.Skein (IsSpaceChart)

noncomputable section

universe w v u

namespace DefectTQFT.RT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {ι : Type w}
  {V : ι → DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty}
  {B : BordismB (DecoratedSurface.empty : DecoratedSurface C).surface
    (DecoratedSurface.empty : DecoratedSurface C).surface}
  {χ : ℝ × ℝ × ℝ → B.carrier} {U : Set (ℝ × ℝ × ℝ)} {rest : BordismFigure C B.carrier} {n : ℤ}
  {Fs : ι → Figure C}

/-- **The parts of closed cobordisms that show figures in one column.**  They are composites of
connected ones with the same column figures and one closed cobordism. -/
theorem exists_parts_of_columnChart [Nonempty ι] (hχ : IsSpaceChart B.orientation χ U)
    (hcU : column ⊆ U) (hr₁ : ∀ z ∈ rest.1, z.1 ∉ χ '' columnSlab)
    (hr₂ : ∀ w ∈ rest.2, ∀ q, w.1 q ∉ χ '' column)
    (hFs : ∀ i, ∀ z ∈ (Fs i).1, z.1 ∈ columnSlab) (hFc : ∀ i, ∀ w ∈ (Fs i).2, ∀ q, w.1 q ∈ column)
    (hV : ∀ i, ∃ ψ : (V i).toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ B.carrier,
      CGP.IsBordismEquiv (V i).toBordismB B ψ ∧ (V i).weight = n ∧
        (V i).graph.figure.map ψ = rest ⊔ Figure.image (𝓡∂ (2 + 1)) χ (Fs i)) :
    ∃ (P : ι → DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
        DecoratedSurface.empty)
      (Q : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
        DecoratedSurface.empty)
      (B' : BordismB (DecoratedSurface.empty : DecoratedSurface C).surface
        (DecoratedSurface.empty : DecoratedSurface C).surface)
      (χ' : ℝ × ℝ × ℝ → B'.carrier) (U' : Set (ℝ × ℝ × ℝ)) (rest' : BordismFigure C B'.carrier),
      IsSpaceChart B'.orientation χ' U' ∧ column ⊆ U' ∧
      (∀ z ∈ rest'.1, z.1 ∉ χ' '' columnSlab) ∧ (∀ w ∈ rest'.2, ∀ q, w.1 q ∉ χ' '' column) ∧
      (∀ i, ∃ ψ : (P i).toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ B'.carrier,
        CGP.IsBordismEquiv (P i).toBordismB B' ψ ∧ (P i).weight = n ∧
          (P i).graph.figure.map ψ = rest' ⊔ Figure.image (𝓡∂ (2 + 1)) χ' (Fs i)) ∧
      ∀ i, ConnectedSpace (P i).toBordismB.carrier ∧ (P i).IsGluing Q (V i) := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have : IsEmpty (EuclideanHalfSpace 1 ×
      (DecoratedSurface.empty : DecoratedSurface C).surface.carrier) := Prod.isEmpty_right
  have : LocallyConnectedSpace
      (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) :=
    inferInstanceAs (LocallyConnectedSpace (EuclideanSpace ℝ (Fin 2) × EuclideanHalfSpace 1))
  have : LocallyConnectedSpace (EuclideanHalfSpace (2 + 1)) :=
    collarHomeomorph.symm.isOpenEmbedding.locallyConnectedSpace
  have : LocallyConnectedSpace B.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace (2 + 1)) B.carrier
  choose ψ hψ hn hfig using hV
  let x₀ : B.carrier := χ (1 / 2, 1 / 2, 1 / 2)
  let K : Set B.carrier := connectedComponent x₀
  have hK : IsClopen K := ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  have hcol : ∀ p ∈ column, χ p ∈ K := fun p hp =>
    (isPreconnected_column.image χ (hχ.contMDiffOn.continuousOn.mono hcU))
      |>.subset_connectedComponent (mem_image_of_mem χ (by norm_num [column, unitSquare]))
        (mem_image_of_mem χ hp)
  have hin : ∀ i, BordismFigure.part (Figure.image (𝓡∂ (2 + 1)) χ (Fs i)) K =
      Figure.image (𝓡∂ (2 + 1)) χ (Fs i) := fun i => by
    refine BordismFigure.part_eq_self ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact hcol _ (columnSlab_subset_column (hFs i _ hz))
    · rintro w ⟨w₀, hw₀, -, ρ, hρ, -⟩ q
      rw [hρ q]
      exact hcol _ (hFc i _ hw₀ _)
  have hout : ∀ i, BordismFigure.part (Figure.image (𝓡∂ (2 + 1)) χ (Fs i)) Kᶜ =
      ⊥ := fun i => by
    refine BordismFigure.part_eq_bot ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩ hn
      exact hn (hcol _ (columnSlab_subset_column (hFs i _ hz)))
    · rintro w ⟨w₀, hw₀, -, ρ, hρ, -⟩ q hn
      rw [hρ q] at hn
      exact hn (hcol _ (hFc i _ hw₀ _))
  have hrest : ∀ i, (((V i).graph.figure.part (ψ i ⁻¹' Kᶜ)).map (ψ i)) = rest.part Kᶜ := fun i => by
    rw [← BordismFigure.part_map, hfig i, BordismFigure.part_sup, hout, sup_bot_eq]
  have hmd : ∀ i (x : (V i).toBordismB.carrier),
      MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (ψ i) x :=
    fun i x => (ψ i).mdifferentiable (by simp) x
  have hmd' : ∀ i (x : B.carrier), MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (ψ i).symm x :=
    fun i x => (ψ i).symm.mdifferentiable (by simp) x
  have hclop : ∀ i, IsClopen (ψ i ⁻¹' K) := fun i => hK.preimage (ψ i).continuous
  have hP : ∀ i, ∃ (P : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty) (j : P.toBordismB.carrier → (V i).toBordismB.carrier),
      (V i).IsPart P j ∧ range j = ψ i ⁻¹' K ∧ P.weight = n := fun i => by
    obtain ⟨P, j, hj, hr, hw⟩ := (V i).exists_isPart ⟨_, (hclop i).isOpen⟩ (hclop i).isClosed n
    exact ⟨P, j, hj, hr, hw⟩
  choose P j hPj hPr hPw using hP
  obtain ⟨Q, jQ, hQ, hQr, hQw⟩ := (V i₀).exists_isPart ⟨_, (hclop i₀).compl.isOpen⟩
    (hclop i₀).compl.isClosed 0
  simp only [Opens.coe_mk] at hQr
  -- the common rest
  let jQ' : ∀ i, Q.toBordismB.carrier → (V i).toBordismB.carrier :=
    fun i => (ψ i).symm ∘ ψ i₀ ∘ jQ
  have hrQ : ∀ i, range (jQ' i) = (range (j i))ᶜ := fun i => by
    rw [hPr, ← preimage_compl, range_comp, range_comp, hQr, ← preimage_compl,
      image_preimage_eq (f := ⇑(ψ i₀)) _ (ψ i₀).surjective]
    ext x
    exact ⟨fun ⟨y, hy, e⟩ => by rw [← e, mem_preimage, (ψ i).apply_symm_apply]; exact hy,
      fun hx => ⟨ψ i x, hx, (ψ i).symm_apply_apply x⟩⟩
  have hQi : ∀ i, (V i).IsPart Q (jQ' i) := fun i => by
    refine ⟨fun a => ((hQ.isLocalDiffeomorph a).comp _ _ ((ψ i₀).isLocalDiffeomorph _)).comp _ _
        ((ψ i).symm.isLocalDiffeomorph _),
      (ψ i).symm.injective.comp ((ψ i₀).injective.comp hQ.injective), fun a => ?_, ?_⟩
    · exact (((hψ i).1.diffeomorph_symm) _).comp (((hψ i₀).1 _).comp (hQ.preserves a)
        (hmd i₀ _) (hQ.isLocalDiffeomorph.mdifferentiable (by simp) a)) (hmd' i _)
        ((hmd i₀ _).comp a (hQ.isLocalDiffeomorph.mdifferentiable (by simp) a))
    · have hback : (V i).graph.figure.part (ψ i ⁻¹' Kᶜ) = (rest.part Kᶜ).map (ψ i).symm := by
        rw [← hrest i, BordismFigure.map_map_of_mem (ψ i) (ψ i).symm _
          (fun z _ => hmd i _) (fun z _ => hmd' i _),
          show (ψ i).symm ∘ ψ i = id from funext (ψ i).symm_apply_apply, BordismFigure.map_id_eq]
      rw [hrQ, hPr, ← preimage_compl, hback, ← hrest i₀, preimage_compl, ← hQr, hQ.figure,
        BordismFigure.map_map_of_mem jQ (ψ i₀) _
          (fun z _ => hQ.isLocalDiffeomorph.mdifferentiable (by simp) _) (fun z _ => hmd i₀ _),
        BordismFigure.map_map_of_mem (ψ i₀ ∘ jQ) (ψ i).symm _
          (fun z _ => (hmd i₀ _).comp _ (hQ.isLocalDiffeomorph.mdifferentiable (by simp) _))
          (fun z _ => hmd' i _)]
  -- the family of the components of the column
  have hne : ∀ i, Nonempty (P i).toBordismB.carrier := fun i => by
    have hx : (ψ i).symm x₀ ∈ ψ i ⁻¹' K := by
      rw [mem_preimage, (ψ i).apply_symm_apply]
      exact mem_connectedComponent
    obtain ⟨a, -⟩ := (hPr i).ge hx
    exact ⟨a⟩
  let G : B.carrier → (P i₀).toBordismB.carrier := invFun (j i₀) ∘ (ψ i₀).symm
  have hGmem : ∀ {x : B.carrier}, x ∈ K → (ψ i₀).symm x ∈ range (j i₀) := fun {x} hx => by
    rw [hPr, mem_preimage, (ψ i₀).apply_symm_apply]
    exact hx
  have hGinv : ∀ {x : B.carrier}, x ∈ K → ψ i₀ (j i₀ (G x)) = x := fun {x} hx =>
    (congrArg (ψ i₀) (invFun_eq (hGmem hx))).trans ((ψ i₀).apply_symm_apply x)
  have hGl : ∀ {x : B.carrier}, x ∈ K →
      IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ G x ∧
        B.orientation.PreservesAt (P i₀).toBordismB.orientation G x := fun {x} hx => by
    obtain ⟨h1, h2⟩ := (hPj i₀).invFun_spec (hGmem hx)
    exact ⟨((ψ i₀).symm.isLocalDiffeomorph x).comp _ _ h1,
      h2.comp ((hψ i₀).1.diffeomorph_symm x) (h1.mdifferentiableAt (by simp)) (hmd' i₀ x)⟩
  have hjK : ∀ i a, ψ i (j i a) ∈ K := fun i a => (hPr i).le (mem_range_self a)
  have hj : ∀ i a, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (j i) a := fun i a =>
    (hPj i).isLocalDiffeomorph.mdifferentiable (by simp) a
  have hel : ∀ i, IsLocalDiffeomorph (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ (G ∘ ψ i ∘ j i) := fun i a =>
    (((hPj i).isLocalDiffeomorph a).comp _ _ ((ψ i).isLocalDiffeomorph _)).comp _ _
      (hGl (hjK i a)).1
  have heb : ∀ i, Bijective (G ∘ ψ i ∘ j i) := fun i => by
    refine ⟨fun a b hab => (hPj i).injective ((ψ i).injective ?_), fun b => ?_⟩
    · show ψ i (j i a) = ψ i (j i b)
      rw [← hGinv (hjK i a), ← hGinv (hjK i b)]
      exact congrArg (fun z => ψ i₀ (j i₀ z)) hab
    · have hb : (ψ i).symm (ψ i₀ (j i₀ b)) ∈ ψ i ⁻¹' K := by
        rw [mem_preimage, (ψ i).apply_symm_apply]
        exact hjK i₀ b
      obtain ⟨a, ha⟩ := (hPr i).ge hb
      refine ⟨a, ?_⟩
      show G (ψ i (j i a)) = b
      rw [ha, (ψ i).apply_symm_apply]
      exact (congrArg (invFun (j i₀)) ((ψ i₀).symm_apply_apply _)).trans
        (leftInverse_invFun (hPj i₀).injective b)
  let U₀ := U ∩ χ ⁻¹' K
  refine ⟨P, Q, (P i₀).toBordismB, G ∘ χ, U ∩ χ ⁻¹' K, (rest.part K).map G,
    { isOpen := hχ.contMDiffOn.continuousOn.isOpen_inter_preimage hχ.isOpen hK.isOpen
      contMDiffOn := fun p hp => ((hGl hp.2).1.contMDiffAt.comp p
        (hχ.contMDiffOn.contMDiffAt (hχ.isOpen.mem_nhds hp.1))).contMDiffWithinAt
      injOn := fun p hp p' hp' he => hχ.injOn hp.1 hp'.1
        ((hGinv hp.2).symm.trans ((congrArg (fun z => ψ i₀ (j i₀ z)) he).trans (hGinv hp'.2)))
      preservesAt := fun p hp => (hGl hp.2).2.comp (hχ.preservesAt p hp.1)
        ((hGl hp.2).1.mdifferentiableAt (by simp)) (hχ.mdifferentiableAt hp.1) },
    fun p hp => ⟨hcU hp, hcol p hp⟩, ?_, ?_, fun i => ?_, fun i => ⟨?_, ?_⟩⟩
  · rintro _ ⟨z, ⟨hz, hzK⟩, rfl⟩ ⟨p, hp, he⟩
    exact hr₁ z hz ⟨p, hp, (hGinv (hcol _ (columnSlab_subset_column hp))).symm.trans
      ((congrArg (fun z => ψ i₀ (j i₀ z)) he).trans (hGinv hzK))⟩
  · rintro _ ⟨w, ⟨hw, hwK⟩, rfl⟩ q ⟨p, hp, he⟩
    exact hr₂ w hw q ⟨p, hp, (hGinv (hcol _ hp)).symm.trans
      ((congrArg (fun z => ψ i₀ (j i₀ z)) he).trans (hGinv (hwK q)))⟩
  · refine ⟨(hel i).diffeomorphOfBijective (heb i), ⟨fun a => ?_, ⟨1, one_pos, isEmptyElim⟩,
      ⟨1, one_pos, isEmptyElim⟩⟩, hPw i, ?_⟩
    · have h₂ : (P i).toBordismB.orientation.PreservesAt B.orientation (ψ i ∘ j i) a :=
        ((hψ i).1 (j i a)).comp ((hPj i).preserves a) (hmd i _) (hj i a)
      exact Manifold.Orientation.PreservesAt.comp (f := ψ i ∘ j i) (hGl (hjK i a)).2 h₂
        ((hGl (hjK i a)).1.mdifferentiableAt (by simp)) ((hmd i _).comp a (hj i a))
    · show (P i).graph.figure.map (G ∘ ψ i ∘ j i) = _
      have hd : ∀ z ∈ (P i).graph.figure.1,
          MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) G ((ψ i ∘ j i) z.1) := fun z _ =>
        (hGl (hjK i z.1)).1.mdifferentiableAt (by simp)
      rw [← BordismFigure.map_map_of_mem (ψ i ∘ j i) G _
          (fun z _ => (hmd i _).comp _ (hj i _)) hd,
        ← BordismFigure.map_map_of_mem (j i) (ψ i) _ (fun z _ => hj i _) (fun z _ => hmd i _),
        ← (hPj i).figure, hPr i, ← BordismFigure.part_map, hfig i, BordismFigure.part_sup,
        hin, BordismFigure.map_sup,
        map_figureImage χ G (Fs i) (fun z hz => (hχ.contMDiffOn.contMDiffAt
          (hχ.isOpen.mem_nhds (hcU (columnSlab_subset_column (hFs i _ hz)))))
            |>.mdifferentiableAt (by simp))
          fun z hz => (hGl (hcol _ (columnSlab_subset_column (hFs i _ hz)))).1.mdifferentiableAt
            (by simp)]
  · refine connectedSpace_iff_univ.2 ?_
    rw [show (univ : Set (P i).toBordismB.carrier) = (fun a => ψ i (j i a)) ⁻¹' K from
      (eq_univ_of_forall (hjK i)).symm]
    refine isConnected_connectedComponent.preimage_of_isOpenMap
      ((ψ i).injective.comp (hPj i).injective)
      ((ψ i).toHomeomorph.isOpenMap.comp (hPj i).isLocalDiffeomorph.isLocalHomeomorph.isOpenMap)
      fun x hx => ?_
    have hx' : (ψ i).symm x ∈ ψ i ⁻¹' K := by
      rw [mem_preimage, (ψ i).apply_symm_apply]
      exact hx
    obtain ⟨a, ha⟩ := (hPr i).ge hx'
    exact ⟨a, (congrArg (ψ i) ha).trans ((ψ i).apply_symm_apply x)⟩
  · exact DecoratedCobordism.isGluing_of_isPart (hPj i) (hQi i) (hrQ i)
      (by rw [hn i, hPw i, hQw, add_zero])

end DefectTQFT.RT

end
