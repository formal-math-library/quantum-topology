/-
Readings of closed decorated cobordisms are closed images.
-/
import Canon.Bridge.Proofs.CGP.State.Followed
import Canon.Bridge.Proofs.CGP.State.Functor.Empty
import Canon.Bridge.Proofs.CGP.State.SurfaceSum
import Canon.Bridge.Proofs.CGP.State.ValueComponents

/-!
# Closed images from readings

A decorated cobordism of the other part of the library that reads one of this library between surfaces
without points is, after both ends are made the empty surface, a closed image of it: the graph of
the drawing in normal form follows the drawn graph as the graph of the reading does, so the
identity carries one onto the other.

## Main results

* `CGP.CobordismGraph.isFollowedBy_embedded`: the drawing in normal form follows the graph.
* `CGP.DecoratedCobordism.IsReading.isClosedImage`: readings are closed images.
-/

open CategoryTheory MonoidalCategory Set Function
open scoped Manifold ContDiff Topology
open RibbonGraphB (openCube unitSquare IsEmbeddingOn shear bijOn_shear outward)

noncomputable section

namespace CGP

open AlgebraicTopology QuantumGroup UnrolledSl2 BordismB

attribute [local instance] Bridge.weightRibbon

variable {r : ℕ} [NeZero r]

/-- A shear of the square that fixes the vertical sides is a change of parameter along horizontal
lines. -/
theorem isLevelChange_shear {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (h01 : ∀ v, g (0, v) = 0 ∧ g (1, v) = 1)
    (hpos : ∀ p ∈ unitSquare, 0 < fderiv ℝ g p (1, 0)) : IsLevelChange (shear g) where
  contDiff := RibbonGraphB.contDiff_shear hg
  bijOn := by
    rw [Icc_prod_eq]
    exact bijOn_shear hg h01 hpos
  level _ _ := rfl
  side := by
    rintro ⟨u, v⟩ - (rfl | rfl)
    · exact Prod.ext (h01 v).1 rfl
    · exact Prod.ext (h01 v).2 rfl
  pos q hq := by
    rw [RibbonGraphB.fderiv_shear_apply hg]
    exact hpos q ((Icc_prod_eq (0 : ℝ × ℝ) 1).subset hq)

variable [r.AtLeastTwo] {E E' : DecoratedSurface r} [IsEmpty E.surface.carrier]
  [IsEmpty E'.surface.carrier]

namespace CobordismGraph

variable {W : BordismB E.surface E'.surface} [Nonempty W.carrier]
  (G : CobordismGraph (S := E) (S' := E') W) (R : G.diagram.Realisation)
  {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) Y]
  [IsManifold (Canon.collarModel 2) ∞ Y] {J : W.carrier → Y}

/-- **The drawing in normal form follows the graph.** -/
theorem isFollowedBy_embedded (hJ : MDifferentiable (𝓡∂ (2 + 1)) (Canon.collarModel 2) J)
    (hψ : IsEmbeddingOn (Canon.collarModel 2) (J ∘ G.totalChart) G.nhd) :
    G.IsFollowedBy (R.embedded (weightLabelling G.diagram.colouring) hψ
      G.support_diagram_subset_nhd G.not_isFree).1 J := by
  set Λ := weightLabelling G.diagram.colouring
  have hN : ∀ {ρ : Fin G.diagram.graph.ribbons} {s : ℝ}, s ∈ Icc (0 : ℝ) 1 →
      G.diagram.strand ρ s ∈ G.nhd := fun {ρ s} hs =>
    G.support_diagram_subset_nhd (Or.inl (mem_iUnion.2 ⟨ρ, s, hs, rfl⟩))
  have hchain : ∀ {p : ℝ × ℝ × ℝ}, p ∈ G.nhd → ∀ v : ℝ × ℝ × ℝ,
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (Canon.collarModel 2) (J ∘ G.totalChart) p v :
        EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
      mfderiv (𝓡∂ (2 + 1)) (Canon.collarModel 2) J (G.totalChart p)
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) G.totalChart p v) := fun {p} hp v =>
    DFunLike.congr_fun (mfderiv_comp p (hJ _)
      ((G.contMDiffOn_totalChart.contMDiffAt (G.isOpen_nhd.mem_nhds hp)).mdifferentiableAt
        (by simp))) v
  refine
    { strand := fun e t ht => Or.inr ?_
      strand_surj := fun z hz => ?_
      coupon := fun c => ?_
      coupon_surj := fun w hw => ?_ }
  · obtain ⟨ρ, hρ⟩ : ∃ ρ, R.strandRibbon Λ hψ G.support_diagram_subset_nhd G.not_isFree e = ρ :=
      ⟨_, rfl⟩
    have hp := R.isParam_embedded Λ hψ G.support_diagram_subset_nhd G.not_isFree ht
    have hcur := R.curve_embedded Λ hψ G.support_diagram_subset_nhd G.not_isFree e t
    have hvel := R.velocity_embedded Λ hψ G.support_diagram_subset_nhd G.not_isFree ht
    have hband := R.band_embedded Λ hψ G.support_diagram_subset_nhd G.not_isFree e t
    have hcol := R.strandColour_embedded Λ hψ G.support_diagram_subset_nhd G.not_isFree e
    rw [hρ] at hp hcur hvel hband hcol
    obtain ⟨s₀, hs₀, hf⟩ := G.diagram.exists_param hp
    have h1 := hf (G.diagram.strand ρ) fun hr => (G.diagram.annular_periodic ρ hr).1
    have h2 := hf (G.diagram.dirVel ρ) fun hr => G.diagram.periodic_dirVel hr
    have h3 := hf (R.side ρ) fun hr => R.side_periodic ρ hr
    rw [← h1] at hcur
    rw [← h1, ← h2] at hvel
    rw [RibbonGraphB.Diagram.Realisation.band, ← h1, ← h3] at hband
    have hN₀ := hN (ρ := ρ) hs₀
    let z₀ : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × WeightModuleB r :=
      (G.diagram.strand ρ s₀, G.diagram.dirVel ρ s₀, G.diagram.framing ρ s₀,
        G.diagram.colouring.ribbon ρ)
    have hz₀ : z₀ ∈ G.diagram.figure.1 := ⟨ρ, s₀, hs₀, 1, one_pos, 1, one_pos, 0, by
      simp [z₀, RibbonGraphB.Diagram.dirVel]⟩
    refine ⟨⟨G.totalChart z₀.1, mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) G.totalChart z₀.1 z₀.2.1,
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) G.totalChart z₀.1 z₀.2.2.1, z₀.2.2.2⟩, ?_,
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) G.totalChart z₀.1 (R.side ρ s₀), 1, one_pos, hcur,
      hcol, ?_, ?_, ?_⟩
    · rw [G.figure_eq_ofChart]
      exact ⟨z₀, hz₀, rfl⟩
    · rw [one_smul]
      exact hvel.trans (hchain hN₀ _)
    · exact (congrArg (fun v : TangentBundle (Canon.collarModel 2) Y =>
        (v.2 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))) hband).trans (hchain hN₀ _)
    · refine ⟨G.totalChart, G.diagram.strand ρ s₀, G.diagram.dirVel ρ s₀, R.side ρ s₀,
        G.diagram.framing ρ s₀, rfl,
        (G.contMDiffOn_totalChart.contMDiffAt (G.isOpen_nhd.mem_nhds hN₀)).mdifferentiableAt
          (by simp), ?_, rfl, rfl, rfl, Or.inl (R.side_pos ρ s₀ hs₀)⟩
      have h := G.preservesAt_chart ⟨_, hN₀⟩ _ hN₀
      rwa [← G.totalChart_eq ⟨_, hN₀⟩] at h
  · obtain ⟨h, ρ, s, hs, a, -, b, -, c, -, rfl⟩ := G.exists_of_mem_figure_fst hz
    obtain ⟨e, t, ht, he, hd⟩ :=
      R.exists_strand_embedded Λ hψ G.support_diagram_subset_nhd G.not_isFree ρ hs
    refine ⟨e, t, ht, ?_⟩
    rw [R.curve_embedded, he, hd, Function.comp_apply, G.totalChart_eq h]
  · refine ⟨(G.totalChart ∘ unitSquare.domRestrict (G.diagram.plaque c),
      Arrow.mk (G.diagram.colouring.coupon c)), ?_, ⟨shear (R.g c),
        isLevelChange_shear (R.isSquareShear.contDiff c) (R.isSquareShear.side c)
          (R.isSquareShear.pos c), fun q hq _ => ?_⟩,
      G.diagram.graph.baseEnds G.diagram.colouring.ribbon c false,
      G.diagram.graph.baseEnds G.diagram.colouring.ribbon c true,
      G.diagram.graph.baseColour_eq G.diagram.colouring.ribbon c false,
      G.diagram.graph.baseColour_eq G.diagram.colouring.ribbon c true, rfl⟩
    · rw [G.figure_eq_ofChart]
      exact ⟨_, ⟨c, rfl⟩, rfl⟩
    · exact R.coupon_eq hψ G.support_diagram_subset_nhd c ((Icc_prod_eq (0 : ℝ × ℝ) 1).subset hq)
  · obtain ⟨h, c, rfl⟩ := G.exists_of_mem_figure_snd hw
    refine ⟨c, ?_⟩
    have hb := bijOn_shear (R.isSquareShear.contDiff c) (R.isSquareShear.side c)
      (R.isSquareShear.pos c)
    rw [Icc_prod_eq]
    show R.coupon hψ G.support_diagram_subset_nhd c '' unitSquare = _
    rw [image_congr (f := R.coupon hψ G.support_diagram_subset_nhd c)
        (g := fun q => J (G.chart h (G.diagram.plaque c (shear (R.g c) q)))) fun q hq =>
          (R.coupon_eq hψ G.support_diagram_subset_nhd c hq).trans
            (congrArg J (congrFun (G.totalChart_eq h) _)),
      Set.range_comp, Set.range_domRestrict, image_image, image_image]
    conv_rhs => rw [← hb.image_eq, image_image]

end CobordismGraph

namespace DecoratedCobordism

variable {M : DecoratedCobordism E E'} {W : Canon.DecoratedCobordism E.toOther E'.toOther}
  {J : M.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), Canon.collarModel 2⟯ W.Carrier}

/-- **A reading is a closed image**, with both ends made the empty surface. -/
theorem IsReading.isClosedImage (h : M.IsReading W J) :
    M.IsClosedImage
      ((W.changeEmptyIn (B := Canon.DecoratedSurface.empty r)).relabel E'.toOtherEmpty) J := by
  have hC := Canon.DecoratedCobordism.numEnds_eq_zero
    ((W.changeEmptyIn (B := Canon.DecoratedSurface.empty r)).relabel E'.toOtherEmpty)
  refine ⟨?_, h.toIsPlainReading.weight, ?_, ?_⟩
  · have h' := (Manifold.Orientation.preserves_ofOther_iff _ _ _).2 h.toIsPlainReading.preserves
    exact (Manifold.ModelChange.preserves_comp_equiv_symm_iff _ _
      (J.mdifferentiable (by simp))).1 h'
  · intro hne
    obtain ⟨R⟩ := RibbonGraphB.Diagram.exists_realisation M.graph.diagram
    have hψ : IsEmbeddingOn (Canon.collarModel 2) (J ∘ M.graph.totalChart) M.graph.nhd :=
      ⟨M.graph.isOpen_nhd, J.contMDiff.comp_contMDiffOn M.graph.contMDiffOn_totalChart,
        fun p hp q hq e => M.graph.injOn_chart ⟨p, hp⟩ hp hq
          ((congrFun (M.graph.totalChart_eq ⟨p, hp⟩) p).symm.trans ((J.injective e).trans
            (congrFun (M.graph.totalChart_eq ⟨p, hp⟩) q))),
        fun p hp => by
          rw [mfderiv_comp p (J.mdifferentiable (by simp) _)
            ((M.graph.contMDiffOn_totalChart.contMDiffAt
              (M.graph.isOpen_nhd.mem_nhds hp)).mdifferentiableAt (by simp)),
            M.graph.totalChart_eq ⟨p, hp⟩]
          exact (J.mfderivToContinuousLinearEquiv (by simp) _).injective.comp
            (M.graph.bijective_mfderiv_chart _ hp).injective⟩
    exact ⟨R, hψ, CobordismGraph.IsFollowedBy.isCarriedBy h.toIsFollowedBy
      (M.graph.isFollowedBy_embedded R (J.mdifferentiable (by simp)) hψ)
      (fun i b k _ => (Fin.cast hC k).elim0) fun j b k _ => k.elim0⟩
  · intro γ γ' hγ
    have hpts : ∀ p : W.Complement, J.symm p.1 ∉ M.graph.support := fun p hp =>
      p.2 (h.toIsPlainReading.image.superset ⟨_, hp, J.apply_symm_apply p.1⟩)
    let j : C(W.Complement, ↥(M.graph.support)ᶜ) :=
      ⟨fun p => ⟨J.symm p.1, hpts p⟩,
        (J.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
    have hj : MapsTo j (Subtype.val ⁻¹' W.basePoints) M.graph.basePoints := by
      rintro p (⟨x, -, -⟩ | ⟨y, -, -⟩)
      exacts [isEmptyElim (α := E.surface.carrier) x, isEmptyElim (α := E'.surface.carrier) y]
    let δ : C(Circle, W.Complement) := γ
    have hω : Canon.RelativeCohomologyOne.toHomologyHom W.omega (Canon.loopHomologyClass δ) =
        -relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _
          (FundamentalGroup.circleLoop γ') M.cohomologyClass := by
      rw [h.toIsPlainReading.omega j hj fun p => J.apply_symm_apply p.1, map_neg,
        AddMonoidHom.neg_apply, Canon.RelativeCohomologyOne.toHomologyHom_map,
        Canon.singularHomologyMap_loopHomologyClass,
        relativeCohomology.toHomologyHom_equivOther_loopHomologyClass,
        show j.comp δ = γ' from ContinuousMap.ext fun z => Subtype.ext
          ((congrArg J.symm (hγ z)).trans (J.symm_apply_apply _))]
    refine Eq.trans ?_ hω
    refine (Canon.RelativeCohomologyOne.toHomologyHom_map _ _ _ _).trans ?_
    refine (Canon.RelativeCohomologyOne.toHomologyHom_map _ _ _ _).trans (congrArg _ ?_)
    exact (congrArg _ (Canon.singularHomologyMap_id _)).trans (Canon.singularHomologyMap_id _)

end DecoratedCobordism

end CGP

end
