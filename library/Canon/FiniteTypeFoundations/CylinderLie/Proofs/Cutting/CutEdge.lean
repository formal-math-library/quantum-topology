/-
A gluing of surgery on a clasper gives one on the clasper with an edge cut.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Cutting.EqOff
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.CutEdge

/-!
# Cutting an edge, with the map unchanged outside a compact set

The two new components of a cut edge give space back by a map supported in the edge, which
carries the two old ones onto the components of the edge.  So a gluing of surgery on a clasper
gives one on the clasper with the edge cut that agrees with it outside a compact set.

## Main results

* `FiniteTypeFoundations.Cutting.exists_cutEdge_gluing`
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations.Cutting

open Canon Canon.Clasper Canon.GraphClasper
open Canon.UnknotTube (V)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace V M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M}

omit [ChartedSpace V M] [IsManifold (𝓡 3) ∞ M] in
/-- A path that starts on a chart image of a subset of a compact set, and otherwise outside it,
meets that image only near the subset. -/
theorem eventually_mem_image_inter {g : V → M} (hg : Continuous g) {P W : Set V}
    (hP : IsCompact P) (hW : IsOpen W) {A : Set M} {c : ℝ → M} (hc : Continuous c)
    (h0 : c 0 ∉ g '' (P \ W)) (h : ∀ᶠ t in 𝓝 (0 : ℝ), c t ∈ A ∪ g '' P) :
    ∀ᶠ t in 𝓝 (0 : ℝ), c t ∈ A ∪ g '' (W ∩ P) := by
  filter_upwards [hc.continuousAt.eventually_mem
    (((hP.diff hW).image hg).isClosed.isOpen_compl.mem_nhds h0), h] with t ht htm
  rcases htm with hA | ⟨p, hp, hpt⟩
  · exact .inl hA
  · exact .inr ⟨p, ⟨by_contra fun hn => ht ⟨p, ⟨hp, hn⟩, hpt⟩, hp⟩, hpt⟩

/-- **A gluing of surgery on a clasper gives one on the clasper with an edge cut**, with the same
map outside a compact set. -/
theorem exists_cutEdge_gluing (G : Canon.GraphClasper o) (e : Fin G.numEdges) :
    ∃ (K : Bool → V → V) (hK : IsEdgeCut K),
      ∀ {N : Type*} [TopologicalSpace N] [ChartedSpace V N] [IsManifold (𝓡 3) ∞ N] [T2Space N]
        {o' : ManifoldOrientation (𝓡 3) N} {τ : Fin G.numEdges × Bool → Circle × ℂ → M}
        {σ : Fin G.numEdges × Bool → Circle × ℂ → N} {ψ : M → N},
        G.IsSurgeryLink τ → IsFramedSurgeryGluing o o' τ σ ψ →
        ∃ τ' σ' ψ', (G.cutEdge e hK).IsSurgeryLink τ' ∧
          IsFramedSurgeryGluing o o' τ' σ' ψ' ∧ ψ' =ᶠ[cocompact M] ψ := by
  obtain ⟨K, τm, σm, φ, B, hK, hφ, hB, hBE, hBJ, hout, hτB, hτm, hlong⟩ := exists_edgeSplit
  refine ⟨K, hK, fun {N} _ _ _ _ {o'} {τ σ ψ} hτ g₀ => ?_⟩
  set g := G.edgeChart e
  set C := G.cutEdge e hK
  have hgc : Continuous g :=
    continuousOn_univ.1 (G.edgeChart_isPositiveEmbeddingOn e).2.1.continuousOn
  obtain ⟨χ, hχ, hχg, hχout⟩ :=
    (G.edgeChart_isPositiveEmbeddingOn e).exists_gluing hφ hB hτB hout
  have hχid : χ =ᶠ[cocompact M] id :=
    eventuallyEq_of_mem (hB.image hgc).compl_mem_cocompact fun x hx => hχout x hx
  -- the map fixes the constituents and the other edges
  have hfixC : ∀ u, EqOn χ id (G.constituentChart u '' (G.kind u).region) := fun u y hy =>
    hχout y fun hm => by
      obtain ⟨r, hr, rfl⟩ := hm
      obtain ⟨-, b, -, hb, -⟩ := exists_joint_of_mem hy (hBE hr)
      exact disjoint_left.1 (hBJ b) hr hb
  have hfixE : ∀ f, f ≠ e → EqOn χ id (G.edgeChart f '' edgeRegion) := fun f hf y hy =>
    hχout y fun hm => disjoint_left.1 (G.edges_disjoint hf) hy (image_mono hBE hm)
  -- thin short components inside tubes of the cut clasper
  obtain ⟨ρ, hρ⟩ := C.exists_isSurgeryLink
  let short : Bool → Fin C.numEdges × Bool := fun b => (G.cutPiece e b, !b)
  have hTc : ∀ b, coreCircle (g ∘ τm b) = coreCircle (ρ (short b)) := fun b => by
    rw [show coreCircle (g ∘ τm b) = g '' coreCircle (τm b) from
      range_comp g fun z : Circle => τm b (z, 0), (hτm b).1, (hρ.2 (short b)).2.1]
    exact (G.halfEdgeImage_cutEdge_new e hK b hairpin).symm
  obtain ⟨τs, σs, h₁, hτs, hτsc, hline⟩ := hχ.exists_thin
    (W := fun b => range (ρ (short b)))
    (fun b => (hρ.1.tube (short b)).isOpenEmbedding.isOpen_range)
    fun b => (hTc b).subset.trans (coreCircle_subset_range _)
  let F : Bool ⊕ (Fin G.numEdges × Bool) ≃ Fin C.numEdges × Bool :=
    (Equiv.sumComm _ _).trans (G.cutEndEquiv e)
  let R : Bool ⊕ (Fin G.numEdges × Bool) → Circle × ℂ → M :=
    Sum.elim τs fun i => ρ (G.cutEnd e i)
  have hR : ∀ c, range (R c) ⊆ range (ρ (F c)) ∧ coreCircle (R c) = coreCircle (ρ (F c)) := by
    rintro (b | i)
    exacts [⟨(hτs b).trans inter_subset_left, (hτsc b).trans (hTc b)⟩, ⟨subset_rfl, rfl⟩]
  have hlinkR : IsFramedLinkTubes o R := ⟨Sum.rec h₁.link.tube fun i => hρ.1.tube (G.cutEnd e i),
    fun c d hcd => (hρ.1.disjoint (F.injective.ne hcd)).mono (hR c).1 (hR d).1, inferInstance⟩
  have hρR : C.IsSurgeryLink (R ∘ F.symm) := by
    refine ⟨⟨fun x => hlinkR.tube _, fun x y hxy => hlinkR.disjoint (F.symm.injective.ne hxy),
      inferInstanceAs (Finite (Fin (G.numEdges + 1) × Bool))⟩, fun x => ?_⟩
    obtain ⟨c, rfl⟩ := F.surjective x
    simp only [comp_apply, Equiv.symm_apply_apply]
    refine ⟨(hR c).1.trans (hρ.2 _).1, (hR c).2.trans (hρ.2 _).2.1, ?_⟩
    rcases c with b | i
    · intro z t _
      obtain ⟨s, hs⟩ := hline b z t
      show τs b (z, (t : ℂ)) ∈ C.halfEdgeImage (short b) framingPlane
      rw [hs]
      exact (G.halfEdgeImage_cutEdge_new e hK b framingPlane).symm ▸
        mem_image_of_mem g ((hτm b).2 z s)
    · exact (hρ.2 (G.cutEnd e i)).2.2
  -- the long components are carried onto the link of the clasper
  have hcarried : ∀ i, coreCircle (χ ∘ ρ (G.cutEnd e i)) = G.halfEdgeImage i hairpin ∧
      ∀ z, ∀ᶠ t : ℝ in 𝓝 0,
        χ (ρ (G.cutEnd e i) (z, (t : ℂ))) ∈ G.halfEdgeImage i framingPlane := by
    intro i
    set near : Set V → Set M := fun S =>
      G.constituentChart (G.attach i).1 '' ((G.kind (G.attach i).1).turn (G.attach i).2 '' S)
    set far : V → M := fun p => C.edgeChart (G.cutEnd e i).1 (edgeTurn i.2 p)
    have hC : ∀ S, C.halfEdgeImage (G.cutEnd e i) S = near S ∪ far '' S := fun S => by
      rw [show C.halfEdgeImage (G.cutEnd e i) S = _ from G.halfEdgeImage_cutEdge_old e hK i S]
      simp only [near, far, C, image_image]
    have hG : ∀ S, G.halfEdgeImage i S =
        near S ∪ (fun p => G.edgeChart i.1 (edgeTurn i.2 p)) '' S := fun S => by
      show near S ∪ _ = _
      rw [image_image]
    have hnear : ∀ {S}, S ⊆ hairpin ∪ framingPlane → EqOn χ id (near S) := fun {S} hS =>
      (hfixC _).mono (image_mono fun q ⟨p, hp, e'⟩ => e' ▸ G.turn_model_mem _ _ (.inl (hS hp)))
    have hfarc : Continuous far := by
      obtain ⟨T, hT, -⟩ := exists_edgeTurn_linear i.2
      exact (continuousOn_univ.1 (C.edgeChart_isPositiveEmbeddingOn _).2.1.continuousOn).comp
        (hT ▸ T.continuous)
    -- the map on the far half
    obtain ⟨W, hWo, hWh, hfarh, hfarp⟩ : ∃ W, IsOpen W ∧ hairpin ⊆ W ∧
        (χ ∘ far) '' hairpin = (fun p => G.edgeChart i.1 (edgeTurn i.2 p)) '' hairpin ∧
        ∀ p ∈ W ∩ framingPlane,
          χ (far p) ∈ (fun p => G.edgeChart i.1 (edgeTurn i.2 p)) '' framingPlane := by
      obtain ⟨f, b⟩ := i
      by_cases hf : f = e
      · subst hf
        obtain ⟨W, hWo, hWh, hWp⟩ := (hlong b).2
        have hfar : ∀ p, χ (far p) = g (φ (K b (edgeTurn b p))) := fun p => by
          show χ (C.edgeChart (G.cutEnd f (f, b)).1 (edgeTurn b p)) = _
          rw [cutEnd_self, show C.edgeChart (G.cutPiece f b) = g ∘ K b from
            G.cutEdgeChart_piece f K b, comp_apply, hχg]
        refine ⟨W, hWo, hWh, ?_, fun p hp => ?_⟩
        · simp only [comp_def, hfar]
          rw [← image_image g (edgeTurn b), ← (hlong b).1]
          simp only [image_image]
        · obtain ⟨q, hq, hqe⟩ := hWp p hp
          exact ⟨q, hq, by rw [hfar, ← hqe]⟩
      · have hfar : ∀ p ∈ hairpin ∪ framingPlane, χ (far p) = G.edgeChart f (edgeTurn b p) :=
          fun p hp => by
            show χ (C.edgeChart (G.cutEnd e (f, b)).1 (edgeTurn b p)) = _
            rw [cutEnd_of_ne (show (f, b).1 ≠ e from hf),
              show C.edgeChart f.castSucc = G.edgeChart f from G.cutEdgeChart_of_ne e K hf]
            exact hfixE f hf (mem_image_of_mem _ (edgeTurn_model_mem _ hp))
        exact ⟨univ, isOpen_univ, subset_univ _, image_congr fun p hp => hfar p (.inl hp),
          fun p hp => ⟨p, hp.2, (hfar p (.inr hp.2)).symm⟩⟩
    refine ⟨?_, fun z => ?_⟩
    · refine (range_comp χ fun z : Circle => ρ (G.cutEnd e i) (z, 0)).trans ?_
      refine (congrArg (χ '' ·) ((hρ.2 (G.cutEnd e i)).2.1.trans (hC hairpin))).trans ?_
      rw [hG, image_union, (hnear subset_union_left).image_eq, image_id, ← image_comp, hfarh]
    have h0 : ρ (G.cutEnd e i) (z, ((0 : ℝ) : ℂ)) ∉ far '' (framingPlane \ W) := by
      rintro ⟨p, ⟨hp, hpW⟩, he⟩
      refine hpW (hWh (Canon.GraphClasper.mem_hairpin_of_edgeChart (G := C)
        (i := G.cutEnd e i) hp ?_))
      rw [← (hρ.2 (G.cutEnd e i)).2.1]
      exact ⟨z, by simpa [far, cutEnd] using he.symm⟩
    have hm : ∀ᶠ t : ℝ in 𝓝 0,
        ρ (G.cutEnd e i) (z, (t : ℂ)) ∈ near framingPlane ∪ far '' framingPlane := by
      filter_upwards [eventually_plane hρ (G.cutEnd e i) z] with t ht
      rwa [hC] at ht
    filter_upwards [eventually_mem_image_inter hfarc isCompact_framingPlane hWo
      ((hρ.1.tube _).isOpenEmbedding.continuous.comp
        (continuous_const.prodMk Complex.continuous_ofReal)) h0 hm] with t ht
    rw [hG]
    rcases ht with hn | ⟨p, hp, he⟩
    · exact .inl ((hnear subset_union_right hn).symm ▸ hn)
    · have hm' := hfarp p hp
      rw [he] at hm'
      exact .inr hm'
  obtain ⟨σ', ψ', g', hψ'⟩ := exists_combine_eventuallyEq hτ g₀ h₁ hχid hlinkR
    (fun i => (hcarried i).1) fun i => (hcarried i).2
  exact ⟨_, _, ψ', hρR, g'.reindex F.symm, hψ'⟩

end FiniteTypeFoundations.Cutting

end
