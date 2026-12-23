/-
The connected part through the column of a closed cube family.
-/
import Canon.DGGPR.Proofs.ClosedInvariant.Parts
import Canon.DGGPR.Proofs.Local.ImageFamily
import Canon.Lemmas.DGGPR.PlainCobordism
import Canon.Lemmas.RibbonDiagram.UprightFigure

/-!
# Cube families of closed cobordisms and their parts

The members of a closed cube family are one cobordism outside the component of the column, so
they are composites of the members of a connected cube family with one closed cobordism.  A
relation between the values of all connected closed cube families is then one between those of
all closed cube families.

## Main results

* `DGGPR.Spanning.IsCubeFamily.exists_parts`.
* `DGGPR.Spanning.IsCubeFamily.sum_mul_eq_zero_of_connected`.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Filter Function TopologicalSpace

noncomputable section

universe w v u

namespace DGGPR

variable {C : Type u} [Category.{v} C]

namespace Spanning

variable [MonoidalCategory C] [RightRigidCategory C] {ι : Type w}
  {X Y : FreeMonoidalCategory (C × Bool)} {E : ι → RibbonDiagramB C X Y}
  {V : ι → DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty}

/-- **The parts of a closed cube family.** Its members are composites of the members of a
connected cube family with the same expressions and one closed cobordism. -/
theorem IsCubeFamily.exists_parts [Nonempty ι] (h : IsCubeFamily V E) :
    ∃ (P : ι → DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
        DecoratedSurface.empty)
      (Q : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
        DecoratedSurface.empty),
      IsCubeFamily P E ∧ ∀ i, ConnectedSpace (P i).toBordismB.carrier ∧ (P i).IsGluing Q (V i) ∧
        ((V i).IsAdmissible → (P i).IsAdmissible ∧ Q.IsAdmissible) := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨B, χ, U, rest, n, h⟩ := h
  have : IsEmpty (EuclideanHalfSpace 1 ×
      (DecoratedSurface.empty : DecoratedSurface C).surface.carrier) := Prod.isEmpty_right
  have : LocallyConnectedSpace
      (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) :=
    inferInstanceAs (LocallyConnectedSpace (EuclideanSpace ℝ (Fin 2) × EuclideanHalfSpace 1))
  have : LocallyConnectedSpace (EuclideanHalfSpace (2 + 1)) :=
    collarHomeomorph.symm.isOpenEmbedding.locallyConnectedSpace
  have : LocallyConnectedSpace B.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace (2 + 1)) B.carrier
  choose ψ hψ hn hfig using h.member
  let x₀ : B.carrier := χ (1 / 2, 1 / 2, 1 / 2)
  let K : Set B.carrier := connectedComponent x₀
  have hK : IsClopen K := ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  have hcol : ∀ p ∈ column, χ p ∈ K := fun p hp =>
    (isPreconnected_column.image χ (h.contMDiffOn.continuousOn.mono h.column_subset))
      |>.subset_connectedComponent (mem_image_of_mem χ (by norm_num [column, unitSquare]))
        (mem_image_of_mem χ hp)
  have hcube : openCube ⊆ column := fun p hp => by
    simp only [openCube, openSquare, mem_prod, mem_Ioo, mem_ofPred_eq] at hp
    simp only [column, unitSquare, mem_ofPred_eq, mem_prod, mem_Icc]
    exact ⟨⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, by linarith, by linarith⟩
  have hin : ∀ i, BordismFigure.part (Figure.image (𝓡∂ (2 + 1)) χ (columnFigure (E i))) K =
      Figure.image (𝓡∂ (2 + 1)) χ (columnFigure (E i)) := fun i => by
    refine BordismFigure.part_eq_self ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact hcol _ (columnSlab_subset_column hz.2)
    · rintro w ⟨w₀, hw₀, -, ρ, hρ, -⟩ q
      rw [hρ q]
      exact hcol _ (hcube (RibbonDiagramB.mem_openCube_of_mem_figure_snd (E i) hw₀ _))
  have hout : ∀ i, BordismFigure.part (Figure.image (𝓡∂ (2 + 1)) χ (columnFigure (E i))) Kᶜ =
      ⊥ := fun i => by
    refine BordismFigure.part_eq_bot ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩ hn
      exact hn (hcol _ (columnSlab_subset_column hz.2))
    · rintro w ⟨w₀, hw₀, -, ρ, hρ, -⟩ q hn
      rw [hρ q] at hn
      exact hn (hcol _ (hcube (RibbonDiagramB.mem_openCube_of_mem_figure_snd (E i) hw₀ _)))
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
  have hfam : IsCubeFamilyIn P E (P i₀).toBordismB (G ∘ χ) U₀ ((rest.part K).map G) n :=
    { isOpen := h.contMDiffOn.continuousOn.isOpen_inter_preimage h.isOpen hK.isOpen
      column_subset := fun p hp => ⟨h.column_subset hp, hcol p hp⟩
      contMDiffOn := fun p hp => ((hGl hp.2).1.contMDiffAt.comp p
        (h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds hp.1))).contMDiffWithinAt
      injOn := fun p hp p' hp' he => h.injOn hp.1 hp'.1
        ((hGinv hp.2).symm.trans ((congrArg (fun z => ψ i₀ (j i₀ z)) he).trans (hGinv hp'.2)))
      preservesAt := fun p hp => (hGl hp.2).2.comp (h.preservesAt p hp.1)
        ((hGl hp.2).1.mdifferentiableAt (by simp))
        ((h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds hp.1)).mdifferentiableAt (by simp))
      rest_ribbons := by
        rintro _ ⟨z, ⟨hz, hzK⟩, rfl⟩ ⟨p, hp, he⟩
        exact h.rest_ribbons z hz ⟨p, hp, (hGinv (hcol _ (columnSlab_subset_column hp))).symm.trans
          ((congrArg (fun z => ψ i₀ (j i₀ z)) he).trans (hGinv hzK))⟩
      rest_coupons := by
        rintro _ ⟨w, ⟨hw, hwK⟩, rfl⟩ q ⟨p, hp, he⟩
        exact h.rest_coupons w hw q ⟨p, hp, (hGinv (hcol _ hp)).symm.trans
          ((congrArg (fun z => ψ i₀ (j i₀ z)) he).trans (hGinv (hwK q)))⟩
      member := fun i => by
        refine ⟨(hel i).diffeomorphOfBijective (heb i), ⟨fun a => ?_, ⟨1, one_pos, isEmptyElim⟩,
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
            map_figureImage χ G (columnFigure (E i)) (fun z hz => (h.contMDiffOn.contMDiffAt
              (h.isOpen.mem_nhds (h.column_subset (columnSlab_subset_column hz.2))))
                |>.mdifferentiableAt (by simp))
              fun z hz => (hGl (hcol _ (columnSlab_subset_column hz.2))).1.mdifferentiableAt
                (by simp)] }
  refine ⟨P, Q, ⟨_, _, _, _, n, hfam⟩, fun i => ⟨?_, ?_, fun hV =>
    ⟨(hPj i).isAdmissible hV, (hQi i).isAdmissible hV⟩⟩⟩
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

/-- **Reduction to connected families.** For a multiplicative function, a relation between the
values of the members of all connected closed cube families is one for all closed ones. -/
theorem IsCubeFamily.sum_mul_eq_zero_of_connected {k : Type*} [CommRing k] [Fintype ι]
    {Z : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty → k}
    (hmul : ∀ (M N X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty), M.IsAdmissible → N.IsAdmissible → M.IsGluing N X → Z X = Z M * Z N)
    (c : ι → k)
    (hconn : ∀ P : ι → DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty, IsCubeFamily P E → (∀ i, (P i).IsAdmissible) →
        (∀ i, ConnectedSpace (P i).toBordismB.carrier) → ∑ i, c i * Z (P i) = 0)
    (h : IsCubeFamily V E) (hV : ∀ i, (V i).IsAdmissible) : ∑ i, c i * Z (V i) = 0 := by
  cases isEmpty_or_nonempty ι
  · exact Finset.sum_eq_zero fun i _ => isEmptyElim i
  obtain ⟨P, Q, hP, hPQ⟩ := h.exists_parts
  have hA : ∀ i, (P i).IsAdmissible := fun i => ((hPQ i).2.2 (hV i)).1
  rw [← mul_zero (Z Q), ← hconn P hP hA fun i => (hPQ i).1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hmul _ _ _ (hA i) ((hPQ i).2.2 (hV i)).2 (hPQ i).2.1]
  ring

end Spanning

end DGGPR

end
