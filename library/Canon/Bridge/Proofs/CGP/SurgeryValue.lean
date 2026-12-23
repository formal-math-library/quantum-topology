import Canon.Bridge.Proofs.CGP.Graph.Isotopy
import Canon.Bridge.Proofs.CGP.GraphTriple
import Canon.Bridge.Proofs.CGP.PresentationReading
import Canon.Bridge.Proofs.CGP.RecolourLoops
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Invariance

/-!
# Values on a presentation as values of a graph with loops

If a renormalised value of a closed expression is a value of the graph in space of any diagram
with its figure, then a value of `F'` on a presentation is the value of the graph of the rest
with the link as loops, coloured by the corresponding combinations.

## Main results

* `CGP.eq_valueWithLoops_of_isColouredValue`
* `CGP.IsSurgeryPresentation.hasProjectiveStrand`
-/

open CategoryTheory MonoidalCategory Set Function
open scoped Manifold ContDiff

noncomputable section

namespace CGP

open AlgebraicTopology QuantumGroup UnrolledSl2 Metric
open RibbonGraphB (isEmbeddingOn_ofCoords3)

universe u

attribute [local instance] Bridge.weightRibbon

variable {r : ℕ} [NeZero r] [r.AtLeastTwo]

/-- A renormalised value of a closed expression is a value of the graph in space of every diagram
with its figure. -/
def FiguresHaveValues (r : ℕ) [NeZero r] [r.AtLeastTwo] : Prop :=
  ∀ (t : ∀ P : (isProjective (WeightModuleB r)).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[ℂ] ℂ)
    (E : RibbonDiagramB (WeightModuleB r) FreeMonoidalCategory.unit FreeMonoidalCategory.unit)
    (D : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary (WeightModuleB r))
      RibbonGraphB.Boundary.empty) (R : D.Realisation) (x : ℂ),
    IsModifiedTrace r t → D.figure = E.figure →
      RibbonDiagramB.IsRenormalizedValue (WeightModuleB.twist r) (isProjective (WeightModuleB r))
        t E x →
      Canon.SpaceRibbonGraph.HasValue (R.embedded (weightLabelling D.colouring)
        isEmbeddingOn_ofCoords3 (subset_univ _) D.not_isFree_empty) x

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {T : RibbonGraphB.InManifold (WeightModuleB r) o}
  {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {Tb : Knot.Tube L} {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
  {Λ : RibbonGraphB.Diagram
    (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary (WeightModuleB r))
    RibbonGraphB.Boundary.empty}
  {κ : Fin n → Fin Λ.graph.ribbons}

open scoped Classical in
/-- **A value of `F'` on a presentation is the value of the rest with the link as loops.** -/
theorem eq_valueWithLoops_of_isColouredValue (hval : FiguresHaveValues r)
    (h : IsSurgeryPresentation Tb φ Λ κ T) (R : Λ.Realisation)
    (c : Fin n → WeightModuleB r →₀ ℂ) {v : ℂ} (hv : IsColouredValue r Λ κ c v) :
    v = (h.readingGraph (R.withoutAnnuli h.annular_of_mem)).valueWithLoops
      (Λ.annuliLink h.2.1 fun j => (h.2.2.1 j).1).toFramedLink
      fun i => (c i).mapDomain Bridge.toOtherObj := by
  obtain ⟨t, ht, w, hw, rfl⟩ := hv.exists_trace
  let R₀ : h.rest.Realisation := R.withoutAnnuli h.annular_of_mem
  show _ = (h.readingGraph R₀).valueWithLoops _ _
  set G := h.readingGraph R₀ with hG
  set K := (Λ.annuliLink h.2.1 fun j => (h.2.2.1 j).1)
  have hd : Disjoint K.toFramedLink.image G.1.image := by
    have hKi : K.toFramedLink.image = K.toLink.image := Set.ext fun x =>
      ⟨fun ⟨y, hy, e⟩ => by
        obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hy
        exact e ▸ mem_iUnion.2 ⟨i, t, rfl⟩,
      fun hx => by
        obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
        exact ⟨_, mem_iUnion.2 ⟨i, t, rfl⟩, rfl⟩⟩
    rw [hG, hKi, h.image_readingGraph R₀]
    exact h.disjoint_image_rest
  have hinj : Function.Injective (Bridge.toOtherObj (r := r)) := (Bridge.moduleEquiv r).injective
  have hwV : ∀ V ∈ Fintype.piFinset fun i => (c i).support,
      (G.withLoops K.toFramedLink (fun i => Bridge.toOtherObj (V i)) hd).value = w V := by
    intro V hV
    obtain ⟨Λ', E, hrec, ⟨D, hDE, hdef⟩, hE⟩ := hw V hV
    obtain ⟨RD⟩ := D.exists_realisation
    obtain ⟨RV'⟩ := Λ'.exists_realisation
    obtain ⟨h2, h1⟩ := Λ.figure_recolourAnnuli h.2.1 (fun i => (h.2.2.1 i).1) V
    have hfig : Λ'.figure = (Λ.recolourAnnuli (fun i => (h.2.2.1 i).1) V).figure :=
      Prod.ext (hrec.2.trans h1.symm) (hrec.1.trans h2.symm)
    have ho : ∀ p, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ)
        RibbonGraphB.spaceOrientation).PreservesAt (Manifold.Orientation.euclidean 3)
          Skein.ofCoords3 p := RibbonGraphB.preserves_ofCoords3
    have hlab : ∀ {Γ Γ' : RibbonGraphB} (K : Γ.Colouring (WeightModuleB r))
        (K' : Γ'.Colouring (WeightModuleB r)) (c : Fin Γ.coupons) (c' : Fin Γ'.coupons),
        (∀ top, (Γ.legs c top).map (fun b => (K.ribbon b.1, Γ.upward b !top)) =
          (Γ'.legs c' top).map fun b => (K'.ribbon b.1, Γ'.upward b !top)) →
        Arrow.mk (K.coupon c) = Arrow.mk (K'.coupon c') →
          (weightLabelling K).lab c = (weightLabelling K').lab c' :=
      fun K K' c c' he ha => (Bridge.transfer r).labelling_lab_eq K K' he ha
    have s1 := hdef.isIsotopic (Lab := fun K => weightLabelling K) (F := Bridge.toOtherObj)
      isEmbeddingOn_ofCoords3 ho (fun _ _ => rfl) hlab RD RV'
    have s2 := RibbonGraphB.Diagram.Realisation.isIsotopic_of_figure_eq
      (Lab := fun K => weightLabelling K) (F := Bridge.toOtherObj)
      isEmbeddingOn_ofCoords3 ho (fun _ _ => rfl) hlab RV'
      (R.recolourAnnuli (fun i => (h.2.2.1 i).1) V) hfig
    have s3 : Canon.EmbeddedRibbonGraph.IsCarriedBy id _
        (Canon.SpaceRibbonGraph.withLoops G K.toFramedLink (fun i => Bridge.toOtherObj (V i)) hd).1 :=
      R.isCarriedBy_withLoops (Lab := fun K => weightLabelling K) (F := Bridge.toOtherObj)
        (fun _ _ => rfl) hlab h.2.1 (fun i => (h.2.2.1 i).1) (fun i => (h.2.2.1 i).2.1) V
        (by rwa [Canon.FramedLink.image_toRibbonGraph])
    refine Eq.trans (Canon.SpaceRibbonGraph.value_eq_of_isIsotopic ?_).symm
      (hval t E D RD (w V) ht hDE hE).value_eq
    exact Relation.EqvGen.trans _ _ _ s1 (Relation.EqvGen.trans _ _ _ s2
      (Canon.SpaceRibbonGraph.isIsotopic_of_isCarriedBy_id s3))
  rw [Canon.SpaceRibbonGraph.valueWithLoops, dif_pos hd]
  symm
  refine Finset.sum_nbij' (fun c' i => Bridge.ofOtherObj (c' i))
    (fun V i => Bridge.toOtherObj (V i)) (fun c' hc' => ?_) (fun V hV => ?_)
    (fun c' _ => funext fun i => Bridge.toOtherObj_ofOtherObj _)
    (fun V _ => funext fun i => Bridge.ofOtherObj_toOtherObj _) (fun c' hc' => ?_)
  · refine Fintype.mem_piFinset.2 fun i => ?_
    have h' := Fintype.mem_piFinset.1 hc' i
    rw [Finsupp.mapDomain_support_of_injective hinj, Finset.mem_image] at h'
    obtain ⟨X, hX, e⟩ := h'
    show Bridge.ofOtherObj (c' i) ∈ _
    rw [← e, Bridge.ofOtherObj_toOtherObj]
    exact hX
  · refine Fintype.mem_piFinset.2 fun i => ?_
    rw [Finsupp.mapDomain_support_of_injective hinj]
    exact Finset.mem_image_of_mem _ (Fintype.mem_piFinset.1 hV i)
  · have e : c' = fun i => Bridge.toOtherObj (Bridge.ofOtherObj (c' i)) :=
      funext fun i => (Bridge.toOtherObj_ofOtherObj _).symm
    have hm : (fun i => Bridge.ofOtherObj (c' i)) ∈ Fintype.piFinset fun i => (c i).support :=
      Fintype.mem_piFinset.2 fun i => by
        have h' := Fintype.mem_piFinset.1 hc' i
        rw [Finsupp.mapDomain_support_of_injective hinj, Finset.mem_image] at h'
        obtain ⟨X, hX, e⟩ := h'
        rw [← e, Bridge.ofOtherObj_toOtherObj]
        exact hX
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ => ?_) ?_
    · show ((c i).mapDomain Bridge.toOtherObj) (c' i) = c i (Bridge.ofOtherObj (c' i))
      conv_lhs => rw [← Bridge.toOtherObj_ofOtherObj (c' i)]
      exact Finsupp.mapDomain_apply hinj _ _
    · refine Eq.trans ?_ (hwV _ hm)
      exact congrArg Canon.SpaceRibbonGraph.value
        (by congr 1)

/-- A projective colour off the link gives the graph of the rest a projective strand. -/
theorem IsSurgeryPresentation.hasProjectiveStrand (h : IsSurgeryPresentation Tb φ Λ κ T)
    (R : h.rest.Realisation) (hn : n = 0) {ρ : Fin Λ.graph.ribbons}
    (hρ : Projective (Λ.colouring.ribbon ρ)) : (h.readingGraph R).HasProjectiveStrand := by
  have hmem : ρ ∉ Finset.univ.image κ := fun hm => by
    obtain ⟨i, -, -⟩ := Finset.mem_image.1 hm
    exact (hn ▸ i : Fin 0).elim0
  have hj : ((Λ.graph.keptRibbon (Finset.univ.image κ))
      ((Λ.graph.keptRibbon _).symm ⟨ρ, hmem⟩)).1 = ρ := by
    rw [Equiv.apply_symm_apply]
  have hp : Projective (h.rest.colouring.ribbon ((Λ.graph.keptRibbon _).symm ⟨ρ, hmem⟩)) := by
    show Projective (Λ.colouring.ribbon _)
    rw [hj]
    exact hρ
  cases ha : h.rest.graph.annular ((Λ.graph.keptRibbon _).symm ⟨ρ, hmem⟩)
  · refine ⟨Sum.inr ((RibbonGraphB.Diagram.Realisation.edgeIndex h.rest).symm ⟨_, ha⟩), ?_⟩
    show Projective (Bridge.toOtherObj (h.rest.colouring.ribbon
      (RibbonGraphB.Diagram.Realisation.edgeIndex h.rest _).1))
    rw [Equiv.apply_symm_apply]
    exact (Bridge.projective_toOtherObj_iff _).2 hp
  · refine ⟨Sum.inl ((RibbonGraphB.Diagram.Realisation.loopIndex h.rest).symm ⟨_, ha⟩), ?_⟩
    show Projective (Bridge.toOtherObj (h.rest.colouring.ribbon
      (RibbonGraphB.Diagram.Realisation.loopIndex h.rest _).1))
    rw [Equiv.apply_symm_apply]
    exact (Bridge.projective_toOtherObj_iff _).2 hp

end CGP
