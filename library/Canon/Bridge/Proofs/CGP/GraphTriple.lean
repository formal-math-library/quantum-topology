/-
The coloured triple of a drawn triple.
-/
import Canon.Bridge.Proofs.CGP.DrawingEmbedding
import Canon.Bridge.Proofs.CGP.Graph.Embedded
import Canon.Bridge.Proofs.CGP.PresentationTriple
import Canon.Lemmas.RibbonGraph.InManifold

/-!
# The coloured triple of a drawing

A drawing of the ribbon graph of a triple, put into normal form and read in the copy of the
manifold in the lowest universe, gives a coloured triple of the other part of the library; it is compatible
when the triple is.

## Main results

* `RibbonGraphB.InManifold.Drawing.isEmbeddingOn_comp`: the drawing read in the copy embeds.
* `CGP.exists_compatible_colouredTriple`: the coloured triple.
-/

open CategoryTheory Set Function
open scoped Manifold ContDiff

noncomputable section

namespace CGP

open AlgebraicTopology QuantumGroup UnrolledSl2

universe u

variable {r : ℕ} [NeZero r] [r.AtLeastTwo]
  {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {X₀ : Canon.ClosedOrientedManifold 3}

omit [r.AtLeastTwo] in
/-- A strand of the graph of a drawing, at a parameter of a closed one or between the ends,
carries the image of the velocity in its direction. -/
private theorem mem_strands (P : RibbonGraphB.InManifold.Drawing (WeightModuleB r) o)
    (ρ : Fin P.diagram.graph.ribbons) {s : ℝ}
    (hs : P.diagram.graph.annular ρ = true ∨ s ∈ Icc (0 : ℝ) 1) :
    ∃ ν : EuclideanSpace ℝ (Fin 3),
      (⟨P.chart (P.diagram.strand ρ s), mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) P.chart
          (P.diagram.strand ρ s) (P.diagram.dirVel ρ s), ν, P.diagram.colouring.ribbon ρ⟩ :
        Σ x : M, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × WeightModuleB r) ∈
        P.graph.strands := by
  obtain ⟨s', hs', h1, h2⟩ : ∃ s' ∈ Icc (0 : ℝ) 1, P.diagram.strand ρ s' = P.diagram.strand ρ s ∧
      P.diagram.dirVel ρ s' = P.diagram.dirVel ρ s := by
    rcases hs with h | h
    · refine ⟨Int.fract s, ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩,
        P.diagram.strand_fract h s, ?_⟩
      have hd := ((P.diagram.annulus_deriv_periodic h).sub_int_mul_eq ⌊s⌋ (x := s))
      rw [mul_one] at hd
      exact congrArg (RibbonGraphB.outward (P.diagram.graph.dir ρ) • ·) hd
    · exact ⟨s, h, rfl, rfl⟩
  refine ⟨mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) P.chart (P.diagram.strand ρ s')
    (P.diagram.framing ρ s'), (P.diagram.strand ρ s', P.diagram.dirVel ρ s',
      P.diagram.framing ρ s', P.diagram.colouring.ribbon ρ),
    ⟨ρ, s', hs', 1, one_pos, 1, one_pos, 0, ?_⟩, ?_⟩
  · simp [RibbonGraphB.Diagram.dirVel]
  · rw [h1, h2]

open Canon in
/-- **The coloured triple of a drawn triple**: on the copy of the manifold, with the class as a
homomorphism; it is compatible when the triple is. -/
theorem exists_compatible_colouredTriple {e : X₀.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M}
    (he : IsOrientationPreserving X₀.orientation o.toOther e)
    (P : RibbonGraphB.InManifold.Drawing (WeightModuleB r) o) (R : P.diagram.Realisation)
    (Lab : P.diagram.graph.Labelling (UnrolledWeightModule r)
      (CouponColour (UnrolledWeightModule r)))
    (hcol : ∀ ρ, Lab.col ρ = Bridge.toOtherObj (P.diagram.colouring.ribbon ρ))
    {w : singularCohomologyB ℤ ↥(P.graph.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    (hc : IsCompatible r P.graph w) :
    ∃ θ : singularHomology 1 ↥((R.embedded Lab (P.isEmbeddingOn_comp e.symm) P.support_subset_nhd
        P.diagram.not_isFree_empty).1.image)ᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ),
      e '' (R.embedded Lab (P.isEmbeddingOn_comp e.symm) P.support_subset_nhd
        P.diagram.not_isFree_empty).1.image = P.graph.support ∧
      (∀ (γ : C(Circle, ↥((R.embedded Lab (P.isEmbeddingOn_comp e.symm) P.support_subset_nhd
          P.diagram.not_isFree_empty).1.image)ᶜ)) (γ' : C(Circle, ↥(P.graph.support)ᶜ)),
        (∀ z, (γ' z : M) = e (γ z)) → θ (loopHomologyClass γ) =
          singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
            (FundamentalGroup.circleLoop γ') w) ∧
      (⟨X₀, (R.embedded Lab (P.isEmbeddingOn_comp e.symm) P.support_subset_nhd
        P.diagram.not_isFree_empty).1, (R.embedded Lab (P.isEmbeddingOn_comp e.symm)
          P.support_subset_nhd P.diagram.not_isFree_empty).2, θ⟩ :
        ColouredTriple r).IsCompatible := by
  have hK : e '' (R.embedded Lab (P.isEmbeddingOn_comp e.symm) P.support_subset_nhd
      P.diagram.not_isFree_empty).1.image = P.graph.support := by
    rw [R.image_embedded, P.support_graph, image_image]
    exact image_congr fun p _ => e.apply_symm_apply _
  obtain ⟨θ, hθ⟩ := exists_omega hK w
  refine ⟨θ, hK, hθ, ?_⟩
  refine isCompatible_colouredTriple (e := e) he hK hθ (fun s => ?_) hc
  set d := P.diagram with hd
  have key : ∀ (ρ : Fin d.graph.ribbons) (t : ℝ),
      d.graph.annular ρ = true ∨ t ∈ Icc (0 : ℝ) 1 →
      ∃ ν : TangentSpace (𝓡 3) (e (R.band (𝓡 3) (e.symm ∘ P.chart) ρ t).proj),
        (⟨e (R.band (𝓡 3) (e.symm ∘ P.chart) ρ t).proj, mfderiv 𝓘(ℝ) (𝓡 3)
            (fun u => e (R.band (𝓡 3) (e.symm ∘ P.chart) ρ u).proj) t (1 : ℝ), ν,
            d.colouring.ribbon ρ⟩ :
          Σ x : M, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × WeightModuleB r) ∈
          P.graph.strands := fun ρ t ht => by
    have hs : d.graph.annular ρ = true ∨
        RibbonGraphB.dirParam (d.graph.dir ρ) t ∈ Icc (0 : ℝ) 1 :=
      ht.imp id RibbonGraphB.dirParam_mem_Icc
    obtain ⟨L, hL, hL1⟩ :=
      RibbonGraphB.Diagram.Realisation.hasMFDerivAt_core P.isEmbeddingOn ρ (t := t)
        (P.support_subset_nhd (d.strand_mem_support_or ρ hs))
    obtain ⟨ν, hν⟩ := mem_strands P ρ hs
    have hfun : (fun u => e (R.band (𝓡 3) (e.symm ∘ P.chart) ρ u).proj) =
        fun u => P.chart (d.strand ρ (RibbonGraphB.dirParam (d.graph.dir ρ) u)) :=
      funext fun u => e.apply_symm_apply _
    have hgen : ∀ (x : M) (v : EuclideanSpace ℝ (Fin 3)),
        x = P.chart (d.strand ρ (RibbonGraphB.dirParam (d.graph.dir ρ) t)) →
        v = mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) P.chart
          (d.strand ρ (RibbonGraphB.dirParam (d.graph.dir ρ) t))
          (d.dirVel ρ (RibbonGraphB.dirParam (d.graph.dir ρ) t)) →
        ∃ ν' : EuclideanSpace ℝ (Fin 3), (⟨x, v, ν', d.colouring.ribbon ρ⟩ :
          Σ x : M, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × WeightModuleB r) ∈
          P.graph.strands := by
      rintro x v rfl rfl
      exact ⟨ν, hν⟩
    refine hgen _ _ (congrFun hfun t) ?_
    rw [hfun]
    exact (DFunLike.congr_fun hL.mfderiv (1 : ℝ)).trans hL1
  rcases s with i | i
  · exact ⟨_, (hcol _).symm, fun t _ =>
      key (RibbonGraphB.Diagram.Realisation.loopIndex d i).1 t
        (Or.inl (RibbonGraphB.Diagram.Realisation.loopIndex d i).2)⟩
  · exact ⟨_, (hcol _).symm, fun t ht =>
      key (RibbonGraphB.Diagram.Realisation.edgeIndex d i).1 t (Or.inr (interior_subset ht))⟩

end CGP
