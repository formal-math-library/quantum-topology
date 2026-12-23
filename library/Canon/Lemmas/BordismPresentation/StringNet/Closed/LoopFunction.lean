import Canon.Lemmas.BordismPresentation.StringNet.Cells.LoopAddition
import Canon.Lemmas.BordismPresentation.StringNet.Closed.LoopUnique
import Canon.Lemmas.BordismPresentation.StringNet.Closed.LoopUniqueDisc
import Canon.Lemmas.BordismPresentation.StringNet.Value.Congr

/-!
# Local functions after a small loop round a puncture is added

The value of a local function at a graph with a small loop round a puncture added is again a local
function of the graph: the loop may be drawn in a disc that misses all graphs of a null combination
and the disc of the combination, and there the same loop added to all of them keeps the combination
null.

## Main definitions and results

* `BordismPresentation.StringNets.occursOutside_loopData`: a common loop keeps occurrence
  outside a set.
* `BordismPresentation.StringNets.roundValue`: the value at the graph with the loop.
* `BordismPresentation.StringNets.IsLocalIn.eq_roundValue`: the value at loop additions.
* `BordismPresentation.StringNets.isLocalIn_roundValue`: it is local.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Filter Topology
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe w s v u

section Occurs

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {S : Type s}

/-- A graph with a loop added occurs outside a set in another one, when the graph does and the
other has the loop, with its vertex. -/
theorem occursOutside_loopData_left {G H : GraphData C S} {K : Set S} (h : G.OccursOutside H K)
    {γ : ℝ → S} {X : C} (v : Fin H.numVertices) (e : Fin H.numEdges) (hv : H.vertex v = γ 0)
    (he : ∀ t ∈ Icc (0 : ℝ) 1, H.edge e t = γ t) (hcol : H.colour e = X)
    (hhalf : H.halfEdges v = [(e, true), (e, false)])
    (hvc : ∃ hl : lineObj [(X, true), opposite (X, true)] = lineObj (H.ends v),
      H.vertexColour v = turnOn (X, true) ≫ eqToHom hl) :
    (loopData G γ X).OccursOutside H K := by
  obtain ⟨hl, hvc⟩ := hvc
  refine ⟨Fin.lastCases (fun a ha b hb _ _ => ⟨e, id, by simp [hcol], strictMonoOn_id,
      continuousOn_id, fun t ht => ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩,
      fun t ht => by simp [he t ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩]⟩)
    fun e' a ha b hb hab hn => ?_, Fin.lastCases (fun _ => ?_) fun v' hv' => ?_⟩
  · obtain ⟨e'', ψ, hc, hm, hψ, hI, heq⟩ := h.1 e' a ha b hb hab fun t ht => by
      simpa using hn t ht
    exact ⟨e'', ψ, by simpa using hc, hm, hψ, hI, fun t ht => by simpa using heq t ht⟩
  · refine ⟨v, by simp [hv], by simp [GraphData.ends, hhalf, hcol], by simp [hvc],
      fun i a ha => ?_⟩
    simp only [Fin.snoc_last] at ha
    rw [hhalf]
    match i with
    | 0 =>
      obtain rfl := Option.some.inj ha
      exact ⟨(e, true), rfl, 1, ⟨one_pos, le_rfl⟩, id, rfl, strictMonoOn_id,
        continuousOn_id, mapsTo_id _, fun t ht => by simp [GraphData.germ, he t ht]⟩
    | 1 =>
      obtain rfl := Option.some.inj ha
      exact ⟨(e, false), rfl, 1, ⟨one_pos, le_rfl⟩, id, rfl, strictMonoOn_id,
        continuousOn_id, mapsTo_id _, fun t ht => by
          simp [GraphData.germ, he (1 - t) ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩]⟩
    | n + 2 => simp at ha
  · obtain ⟨w, hw, he', hc, hg⟩ := h.2 v' (by simpa using hv')
    refine ⟨w, by simpa using hw, by simpa [GraphData.ends, Function.comp_def] using he',
      by simp [← hc], fun i a ha => ?_⟩
    simp only [Fin.snoc_castSucc, List.getElem?_map, Option.map_eq_some_iff] at ha
    obtain ⟨a, ha, rfl⟩ := ha
    obtain ⟨a', ha', ε, hε, ψ, h0, hm, hψ, hI, heq⟩ := hg i a ha
    exact ⟨a', ha', ε, hε, ψ, h0, hm, hψ, hI,
      fun t ht => (heq t ht).trans (congrFun (germ_castSucc G γ X a) t).symm⟩

/-- Graphs of which one occurs in the other outside a set do so with a common loop added. -/
theorem occursOutside_loopData {G G' : GraphData C S} {K : Set S} (h : G.OccursOutside G' K)
    (γ : ℝ → S) (X : C) : (loopData G γ X).OccursOutside (loopData G' γ X) K :=
  occursOutside_loopData_left (OccursOutside.trans h (occursOutside_self_loopData G' γ X K))
    (Fin.last _) (Fin.last _) (by simp) (fun t _ => by simp) (by simp) (by simp)
    ⟨by simp [GraphData.ends, opposite], by simp⟩

/-- Two loops are added in either order. -/
theorem occursOutside_loopData_comm (G : GraphData C S) (γ γ' : ℝ → S) (X X' : C) (K : Set S) :
    (loopData (loopData G γ X) γ' X').OccursOutside (loopData (loopData G γ' X') γ X) K :=
  occursOutside_loopData_left
    (occursOutside_loopData_left
      (OccursOutside.trans (occursOutside_self_loopData G γ' X' K)
        (occursOutside_self_loopData _ γ X K))
      (Fin.last _) (Fin.last _) (by simp) (fun t _ => by simp) (by simp) (by simp)
      ⟨by simp [GraphData.ends, opposite], by simp⟩)
    (Fin.last _).castSucc (Fin.last _).castSucc (by simp) (fun t _ => by simp) (by simp)
    (by simp) ⟨by simp [GraphData.ends, opposite], by simp⟩

end Occurs

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] {S : Type s}
  [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {U Q : Set S} {p : S} {M : Type*} [AddCommGroup M] [Module k M]
  {f : ColouredGraph C σ U → M} {G : ColouredGraph C σ U} {g : ℂ → S}

open Classical in
/-- The value of `f` at the graph `G` with a small loop coloured `X` round `p` added, which keeps
off `G` and the other points of `Q`; zero if there is no room for the loop. -/
noncomputable def roundValue (f : ColouredGraph C σ U → M) (Q : Set S) (p : S) (X : C)
    (G : ColouredGraph C σ U) : M :=
  if h : ∃ g, IsPunctureDisc σ Q p G.toGraphData g then loopValue f G X (h.choose ∘ rim) else 0

/-- The loop may be drawn in any disc. -/
theorem IsLocalIn.roundValue_eq (hf : IsLocalIn k Qᶜ f) (hC : IsUnitCentral C) (hU : IsOpen U)
    (hQ : Q.Finite) (hQU : Qᶜ ⊆ U) (hp : p ∈ Q) (X : C)
    (hg : IsPunctureDisc σ Q p G.toGraphData g) :
    roundValue f Q p X G = loopValue f G X (g ∘ rim) := by
  have h : ∃ g, IsPunctureDisc σ Q p G.toGraphData g := ⟨g, hg⟩
  rw [roundValue, dif_pos h]
  exact hf.loopValue_rim_eq hC hU hQ hQU hp hg h.choose_spec X

/-- The value at a loop addition in the part off `P` of a function that is local off `Q`, if the
graph meets the other points of `Q`. -/
theorem IsLocalIn.eq_roundValue {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [RigidCategory C] [PivotalCategoryB C] {P : Set S} {X : C}
    {f : ColouredGraph C σ Pᶜ → M} {G G' : ColouredGraph C σ Pᶜ} (hf : IsLocalIn k Qᶜ f)
    (hC : IsUnitCentral C) (hQ : Q.Finite) (hPQ : P ⊆ Q) (hG : Q \ P ⊆ G.support)
    (h : IsLoopAround p X G G') : f G' = roundValue f Q p X G := by
  have hP := hQ.subset hPQ
  obtain ⟨g, hd, hc, hgP, hdis, -, e⟩ := hf.exists_disc_of_isLoopAround hP h
  have hp : p ∈ P := (hgP.symm.subset rfl).2
  rw [e, hf.roundValue_eq hC hP.isClosed.isOpen_compl hQ (compl_subset_compl.2 hPQ) (hPQ hp) X
    ⟨hd, hc, Subset.antisymm (fun x hx => hgP.subset ⟨hx.1, by_contra fun hxP =>
      disjoint_left.1 hdis (hG ⟨hx.2, hxP⟩) hx.1⟩)
      (hgP.symm.subset.trans (inter_subset_inter_right _ hPQ)), hdis⟩]

omit [Preadditive C] [T2Space S] [PivotalCategoryB C] in
/-- The rim of a disc round a puncture is a free loop. -/
theorem IsPunctureDisc.isFreeLoop_rim {G : GraphData C S} (hg : IsPunctureDisc σ Q p G g) :
    IsFreeLoop Qᶜ G (g ∘ rim) :=
  hg.isFreeLoop (isPLPath_comp hg.disc RimLoop.isPLPath_rim fun t => (rim_mem · |>.1))
    (by rw [RimLoop.rim_one, RimLoop.rim_zero]) rim_injOn fun x hx =>
      ⟨(rim_mem hx).1, fun e => (rim_mem hx).2 (e ▸ squareCentre_mem)⟩

/-- **Local functions stay local** when a small loop round a puncture is added to the graph. -/
theorem isLocalIn_roundValue (hf : IsLocalIn k Qᶜ f) (hC : IsUnitCentral C) (hU : IsOpen U)
    (hQ : Q.Finite) (hQU : Qᶜ ⊆ U) (hp : p ∈ Q) (X : C) :
    IsLocalIn k Qᶜ (roundValue f Q p X) where
  kills := by
    intro h hd n x G L y ha hy hs
    have hK : IsClosed (h '' unitSquare) :=
      (isCompact_unitSquare.image_of_continuousOn (continuousOn_disc hd)).isClosed
    have hph : p ∉ h '' unitSquare := fun ⟨z, hz, e⟩ => hd.mapsTo hz (e ▸ hp)
    by_cases hpG : ∃ i, p ∈ (G i).support
    · -- no loop can be added to any of the graphs
      obtain ⟨i, hi⟩ := hpG
      refine Finset.sum_eq_zero fun j _ => ?_
      have hj : p ∈ (G j).support := support_sdiff_subset hK (ha i j).1 ⟨hi, hph⟩
      rw [roundValue, dif_neg, smul_zero]
      rintro ⟨g, hg⟩
      exact disjoint_left.1 hg.disjoint hj
        (hg.centre ▸ mem_image_of_mem g (interior_subset squareCentre_mem_interior))
    push Not at hpG
    -- a small disc round the puncture, off the disc and all the graphs
    have hO : (h '' unitSquare ∪ ⋃ j, (G j).support)ᶜ ∈ 𝓝 p :=
      (hK.union (isClosed_iUnion_of_finite fun j => isClosed_support (G j))).isOpen_compl
        |>.mem_nhds fun hm => hm.elim hph fun hm => let ⟨j, hj⟩ := mem_iUnion.1 hm; hpG j hj
    obtain ⟨g, hg, hgc, hgQ, hgO⟩ := exists_puncture_disc (σ := σ) hQ hp hO
    have hdisc : ∀ j, IsPunctureDisc σ Q p (G j).toGraphData g := fun j =>
      ⟨hg, hgc, hgQ.trans (congrArg _ hgc), disjoint_right.2 fun _ ⟨z, hz, e⟩ hm =>
        hgO hz (.inr (mem_iUnion.2 ⟨j, e ▸ hm⟩))⟩
    choose G' hG' using fun j => exists_loopGraph hU (G j) ((hdisc j).isFreeLoop_rim.mono hQU) X
    have hgK : IsClosed (g '' unitSquare) :=
      (isCompact_unitSquare.image_of_continuousOn (continuousOn_disc hg)).isClosed
    have hγ : MapsTo (g ∘ rim) (Icc (0 : ℝ) 1) (g '' unitSquare) := fun t ht =>
      mem_image_of_mem g (rim_mem ht).1
    simp only [hf.roundValue_eq hC hU hQ hQU hp X (hdisc _), ← eq_loopValue f (hG' _)]
    refine hf.kills hd x G' L y (fun i j => ?_) (fun j => ?_) hs
    · rw [GraphData.AgreeOutside, hG' i, hG' j]
      exact ⟨occursOutside_loopData (ha i j).1 _ X, occursOutside_loopData (ha i j).2 _ X⟩
    · exact hasValue_of_agreeOutside hgK (hG' j ▸ agreeOutside_loopData _ _ X hγ) (hy j)
        isPiece_unitSquare (disjoint_left.2 fun _ hm ⟨z, hz, e⟩ => hgO hz (.inl (e ▸ hm)))
  congr := by
    intro G G' ha
    have hsupp : G.support = G'.support := Subset.antisymm
      (by simpa using support_sdiff_subset isClosed_empty ha.1)
      (by simpa using support_sdiff_subset isClosed_empty ha.2)
    by_cases h : ∃ g, IsPunctureDisc σ Q p G.toGraphData g
    · obtain ⟨g, hg⟩ := h
      have hg' : IsPunctureDisc σ Q p G'.toGraphData g :=
        ⟨hg.disc, hg.centre, hg.only, hsupp ▸ hg.disjoint⟩
      obtain ⟨L, hL⟩ := exists_loopGraph hU G (hg.isFreeLoop_rim.mono hQU) X
      obtain ⟨L', hL'⟩ := exists_loopGraph hU G' (hg'.isFreeLoop_rim.mono hQU) X
      rw [hf.roundValue_eq hC hU hQ hQU hp X hg, hf.roundValue_eq hC hU hQ hQU hp X hg',
        ← eq_loopValue f hL, ← eq_loopValue f hL']
      refine hf.congr ?_
      rw [GraphData.AgreeOutside, hL, hL']
      exact ⟨occursOutside_loopData ha.1 _ X, occursOutside_loopData ha.2 _ X⟩
    · rw [roundValue, dif_neg h, roundValue, dif_neg]
      exact fun ⟨g, hg⟩ => h ⟨g, hg.disc, hg.centre, hg.only, hsupp ▸ hg.disjoint⟩

end BordismPresentation.StringNets
