import Canon.Lemmas.BordismPresentation.StringNet.Closed.Extension
import Canon.Lemmas.BordismPresentation.StringNet.Closed.LoopUniv

/-!
# Fixed points without marks are filled in

The string nets with marked points off some fixed points are string nets off fewer fixed points.
When the points that are filled in are not marked, the map is onto, a small loop round such a point
becomes its dimension, and what dies is what dies under every linear map for which this holds.

## Main definitions

* `BordismPresentation.StringNets.markedInclusion`: the map that fills the points in.

## Main results

* `BordismPresentation.StringNets.markedInclusion_surjective`: it is onto.
* `BordismPresentation.StringNets.markedInclusion_roundValue`: a small loop is its dimension.
* `BordismPresentation.StringNets.exists_comp_markedInclusion`: what dies.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory TensorCat Set
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe w z s v u a

section Linear

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] {S : Type s}
  [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {A : Type a} {P Q : Set S} {v : A → ℝ → S} {V : A → C}

omit [Linear k C] [PivotalCategoryB C] [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] in
/-- A graph with marked points off some fixed points is one off fewer. -/
theorem IsMarkedGraph.mono {G : GraphData C S} (h : IsMarkedGraph Q v V G) (hPQ : P ⊆ Q) :
    IsMarkedGraph P v V G :=
  ⟨h.leg, fun x hx => h.mem_range x (hPQ hx)⟩

/-- Null combinations stay null off fewer points. -/
theorem markedNull_le_comap (hPQ : P ⊆ Q) : markedNull k σ Q v V ≤ (markedNull k σ P v V).comap
    (Finsupp.lmapDomain k k fun G : MarkedGraph σ Q v V => ⟨G.1, G.2.mono hPQ⟩) :=
  Submodule.span_le.2 fun c hc => by
    obtain ⟨n, x, G, L, h, y, hd, hy, ha, h0, rfl⟩ := hc
    exact Submodule.subset_span ⟨n, x, fun i => ⟨(G i).1, (G i).2.mono hPQ⟩, L, h, y,
      hd.mono (compl_subset_compl.2 hPQ), hy, ha, h0, by simp [map_sum, Finsupp.lmapDomain_apply]⟩

variable (k σ v V) in
/-- The string nets with marked points off `Q` as string nets off fewer points `P`. -/
noncomputable def markedInclusion (hPQ : P ⊆ Q) :
    MarkedSpace k σ Q v V →ₗ[k] MarkedSpace k σ P v V :=
  Submodule.mapQ _ _ _ (markedNull_le_comap hPQ)

/-- The class of a graph goes to its class. -/
theorem markedInclusion_markedMk (hPQ : P ⊆ Q) (G : MarkedGraph σ Q v V) :
    markedInclusion k σ v V hPQ (markedMk k G) = markedMk k ⟨G.1, G.2.mono hPQ⟩ := by
  rw [markedMk, Submodule.mkQ_apply, markedInclusion, Submodule.mapQ_apply,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  rfl

/-- **Every string net avoids the unmarked points**: the map that fills them in is onto. -/
theorem markedInclusion_surjective (hQ : Q.Finite) (hPQ : P ⊆ Q) (hv : ∀ a, v a 0 ∈ P) :
    Function.Surjective (markedInclusion k σ v V hPQ) := by
  have := σ.t2Space
  have e : Q \ (Q \ P) = P := sdiff_sdiff_cancel_left hPQ
  have hf : IsLocalIn k (Q \ (Q \ P))ᶜ (markedClass k P v V : ColouredGraph C σ univ → _) :=
    e.symm ▸ isLocalIn_markedClass (hQ.subset hPQ) hv
  rw [← LinearMap.range_eq_top, eq_top_iff]
  rintro x -
  obtain ⟨c, rfl⟩ := Submodule.mkQ_surjective _ x
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | single H a =>
    obtain ⟨G, hG, he, K, hK, hKP, ha⟩ := hf.exists_eq_of_finite hQ sdiff_subset H.1
    have hGP := H.2.of_agreeOutside hv hK (e ▸ hKP) ha
    have hGQ : IsMarkedGraph Q v V G.toGraphData := ⟨hGP.leg, fun x hx hxG =>
      hGP.mem_range x (by_contra fun hxP => disjoint_left.1 hG hxG ⟨hx, hxP⟩) hxG⟩
    rw [← Finsupp.smul_single_one, map_smul]
    refine Submodule.smul_mem _ _ ⟨markedMk k ⟨G, hGQ⟩, ?_⟩
    rw [markedInclusion_markedMk]
    exact (markedClass_of_isMarkedGraph ⟨G, hGP⟩).symm.trans
      (he.symm.trans (markedClass_of_isMarkedGraph H))

end Linear

section Loops

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C] [PivotalCategoryB C] {S : Type s} [TopologicalSpace S]
  [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}
  {A : Type a} {P Q U U' : Set S} {v : A → ℝ → S} {V : A → C} {p : S} {X : C} {M : Type z}
  [AddCommGroup M] [Module k M]

variable [T2Space S] {G L : ColouredGraph C σ univ} {g : ℂ → S}

/-- The value with a small loop is the value at the graph with the loop. -/
theorem IsLocalIn.roundValue_eq_of_loop {f : ColouredGraph C σ univ → M} (hf : IsLocalIn k Qᶜ f)
    (hC : IsUnitCentral C) (hQ : Q.Finite) (hp : p ∈ Q)
    (hg : IsPunctureDisc σ Q p G.toGraphData g)
    (hL : L.toGraphData = loopData G.toGraphData (g ∘ rim) X) : roundValue f Q p X G = f L :=
  (hf.roundValue_eq hC isOpen_univ hQ (subset_univ _) hp X hg).trans (eq_loopValue f hL).symm

omit [Linear k C] in
/-- A small loop off the fixed points does not matter for leaving the marked points. -/
theorem isMarkedGraph_loop_iff (hv : ∀ a, v a 0 ∈ Q) (hg : IsPunctureDisc σ Q p G.toGraphData g)
    (hL : L.toGraphData = loopData G.toGraphData (g ∘ rim) X) :
    IsMarkedGraph Q v V L.toGraphData ↔ IsMarkedGraph Q v V G.toGraphData := by
  have hγ := hg.isFreeLoop_rim
  have hK : IsClosed ((g ∘ rim) '' Icc 0 1) := (isCompact_Icc.image_of_continuousOn
    (continuousOn_iff_continuous_domRestrict.2 hγ.isPLPath.1)).isClosed
  have hKQ : Disjoint ((g ∘ rim) '' Icc 0 1) Q := disjoint_left.2 fun _ ⟨t, ht, e⟩ hq =>
    (hγ.mapsTo ht).1 (e ▸ hq)
  have ha : G.AgreeOutside L.toGraphData ((g ∘ rim) '' Icc 0 1) :=
    hL ▸ agreeOutside_loopData _ _ X (mapsTo_image _ _)
  exact ⟨fun h => h.of_agreeOutside hv hK hKQ ⟨ha.2, ha.1⟩, fun h => h.of_agreeOutside hv hK hKQ ha⟩

/-- A small loop round an unmarked fixed point can be added to a graph with marked points. -/
theorem MarkedGraph.exists_loop (hQ : Q.Finite) (hPQ : P ⊆ Q) (hv : ∀ a, v a 0 ∈ P)
    (hp : p ∈ Q \ P) (X : C) (G : MarkedGraph σ Q v V) :
    ∃ (g : ℂ → S) (L : MarkedGraph σ Q v V), IsPunctureDisc σ Q p G.1.toGraphData g ∧
      L.1.toGraphData = loopData G.1.toGraphData (g ∘ rim) X := by
  have hpG : p ∉ G.1.support := fun h => hp.2 (by
    obtain ⟨a, rfl⟩ := G.2.mem_range p hp.1 h
    exact hv a)
  obtain ⟨g, hg, hgc, hgQ, hgO⟩ := exists_puncture_disc (σ := σ) hQ hp.1
    ((isClosed_support G.1).isOpen_compl.mem_nhds hpG)
  have hdisc : IsPunctureDisc σ Q p G.1.toGraphData g := ⟨hg, hgc, hgQ.trans (congrArg _ hgc),
    disjoint_right.2 fun x ⟨z, hz, e⟩ => e ▸ hgO hz⟩
  obtain ⟨L, hL⟩ := exists_loopGraph isOpen_univ G.1
    (hdisc.isFreeLoop_rim.mono (subset_univ _)) X
  exact ⟨g, ⟨L, (isMarkedGraph_loop_iff (fun a => hPQ (hv a)) hdisc hL).2 G.2⟩, hdisc, hL⟩

variable [MonoidalPreadditive C] [MonoidalLinear k C] [IsSpherical C] [IsFusion k C]

/-- **A small loop round a point that is filled in is its dimension.** -/
theorem markedInclusion_roundValue (hC : IsUnitCentral C) (hQ : Q.Finite) (hPQ : P ⊆ Q)
    (hv : ∀ a, v a 0 ∈ P) (hp : p ∈ Q \ P) (X : C) (G : MarkedGraph σ Q v V) :
    markedInclusion k σ v V hPQ (roundValue (markedClass k Q v V) Q p X G.1) =
      PivotalCategoryB.scalarDim k X • markedInclusion k σ v V hPQ (markedMk k G) := by
  obtain ⟨g, L, hg, hL⟩ := G.exists_loop hQ hPQ hv hp X
  have hf : IsLocalIn k (Q \ {p})ᶜ (markedClass k P v V : ColouredGraph C σ univ → _) :=
    (isLocalIn_markedClass (hQ.subset hPQ) hv).mono
      (compl_subset_compl.2 fun x hx => ⟨hPQ hx, fun e => hp.2 (e ▸ hx)⟩)
  rw [(isLocalIn_markedClass hQ fun a => hPQ (hv a)).roundValue_eq_of_loop hC hQ hp.1 hg hL,
    markedClass_of_isMarkedGraph, markedInclusion_markedMk, markedInclusion_markedMk,
    ← markedClass_of_isMarkedGraph, ← markedClass_of_isMarkedGraph,
    ← hf.roundValue_eq_smul hC isOpen_univ hQ (subset_univ _) hp.1 X fun h => hp.2 ?_]
  · have hfQ := hf.mono (compl_subset_compl.2 (sdiff_subset : Q \ {p} ⊆ Q))
    exact (hfQ.roundValue_eq_of_loop hC hQ hp.1 hg hL).symm
  · obtain ⟨a, rfl⟩ := G.2.mem_range p hp.1 h
    exact hv a

/-- **What dies when unmarked points are filled in**: a linear map for which small loops round these
points are their dimensions is one of the string nets with the points filled in. -/
theorem exists_comp_markedInclusion [IsAlgClosed k] [CharZero k] (hC : IsUnitCentral C)
    (hQ : Q.Finite) (hPQ : P ⊆ Q) (hv : ∀ a, v a 0 ∈ P) (F : MarkedSpace k σ Q v V →ₗ[k] M)
    (hF : ∀ p ∈ Q \ P, ∀ (i : SimpleClass C) (G : MarkedGraph σ Q v V),
      F (roundValue (markedClass k Q v V) Q p i.out G.1) =
        PivotalCategoryB.scalarDim k i.out • F (markedMk k G)) :
    ∃ F' : MarkedSpace k σ P v V →ₗ[k] M, F' ∘ₗ markedInclusion k σ v V hPQ = F := by
  have hvQ : ∀ a, v a 0 ∈ Q := fun a => hPQ (hv a)
  have hcl := isLocalIn_markedClass (k := k) (C := C) (σ := σ) (V := V) hQ hvQ
  let f : ColouredGraph C σ (Q \ P)ᶜ → M := fun G =>
    F (markedClass k Q v V (G.ofSubset (subset_univ _)))
  have hf : IsLocalIn k Qᶜ f := (hcl.comp F).comp_ofSubset (subset_univ _)
  have hU : IsOpen (Q \ P)ᶜ := hQ.sdiff.isClosed.isOpen_compl
  have hQU : Qᶜ ⊆ (Q \ P)ᶜ := compl_subset_compl.2 sdiff_subset
  -- small loops are their dimensions, also for graphs that do not leave the marked points
  have hone : ∀ p ∈ Q \ P, IsOneValuedAt Q p f := fun p hp =>
    hf.isOneValuedAt hC hQ sdiff_subset hp fun i G => by
      obtain ⟨g, hg, hgc, hgQ, hgO⟩ := exists_puncture_disc (σ := σ) hQ hp.1
        ((isClosed_support G).isOpen_compl.mem_nhds (notMem_support (U := (Q \ P)ᶜ)
          (not_not.2 hp) G))
      have hdisc : IsPunctureDisc σ Q p G.toGraphData g := ⟨hg, hgc, hgQ.trans (congrArg _ hgc),
        disjoint_right.2 fun x ⟨z, hz, e⟩ => e ▸ hgO hz⟩
      obtain ⟨L, hL⟩ := exists_loopGraph hU G (hdisc.isFreeLoop_rim.mono hQU) i.out
      rw [hf.roundValue_eq hC hU hQ hQU hp.1 i.out hdisc, ← eq_loopValue f hL]
      by_cases h : IsMarkedGraph Q v V G.toGraphData
      · refine Eq.trans ?_ ((hF p hp i ⟨G.ofSubset (subset_univ _), h⟩).trans ?_)
        · exact congrArg F (hcl.roundValue_eq_of_loop (G := G.ofSubset (subset_univ _))
            (L := L.ofSubset (subset_univ _)) hC hQ hp.1 hdisc hL).symm
        · exact congrArg (_ • F ·) (markedClass_of_isMarkedGraph _).symm
      · have h' : ¬ IsMarkedGraph Q v V (L.ofSubset (subset_univ _)).toGraphData :=
          mt (isMarkedGraph_loop_iff (G := G.ofSubset (subset_univ _)) hvQ hdisc hL).1 h
        have h0 : ∀ {H : ColouredGraph C σ univ}, ¬ IsMarkedGraph Q v V H.toGraphData →
            F (markedClass k Q v V H) = 0 := fun h => by rw [markedClass, dif_neg h, map_zero]
        exact (h0 h').trans ((congrArg _ (h0 h)).trans (smul_zero _)).symm
  obtain ⟨f', hf', hext⟩ := hf.exists_extension hC hQ sdiff_subset hone
  rw [sdiff_sdiff_cancel_left hPQ] at hf'
  refine ⟨(markedNull k σ P v V).liftQ (Finsupp.linearCombination k fun G => f' G.1)
    (Submodule.span_le.2 ?_), Submodule.linearMap_qext _ (Finsupp.lhom_ext fun G a => ?_)⟩
  · rintro _ ⟨n, x, G, L, h, y, hd, hy, ha, h0, rfl⟩
    simpa [map_sum] using hf'.kills hd x (fun i => (G i).1) L y ha hy h0
  · obtain ⟨H, hH⟩ := exists_graph_compl G.1 (hQ.sdiff (t := P)) (disjoint_left.2 fun x hx hxQ =>
      hxQ.2 (by obtain ⟨a, rfl⟩ := G.2.mem_range x hxQ.1 hx; exact hv a))
    have e : H.ofSubset (subset_univ _) = G.1 := colouredGraph_ext hH
    rw [← Finsupp.smul_single_one, map_smul, map_smul]
    refine congrArg (a • ·) ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply]
    refine (congrArg _ (markedInclusion_markedMk hPQ G)).trans
      ((Submodule.liftQ_apply _ _ _).trans ?_)
    rw [Finsupp.linearCombination_single, one_smul]
    exact (congrArg f' e.symm).trans ((hext H).trans (congrArg F
      ((congrArg (markedClass k Q v V) e).trans (markedClass_of_isMarkedGraph G))))

end Loops

end BordismPresentation.StringNets
