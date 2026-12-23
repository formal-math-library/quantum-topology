import Canon.BordismPresentation.StringNet.Operators
import Canon.Lemmas.BordismPresentation.StringNet.Cells.RimPath
import Canon.Lemmas.BordismPresentation.StringNet.Cells.Rim
import Canon.Lemmas.BordismPresentation.StringNet.Closed.Agreement
import Canon.Lemmas.BordismPresentation.StringNet.Closed.LoopUniqueClass

/-!
# The loop of a loop addition

A loop addition agrees everywhere with the graph that has the rim of its disc added as a loop.

## Main results

* `BordismPresentation.StringNets.IsLocalIn.exists_disc_of_isLoopAround`: a local function has at
  a loop addition the value for the rim of a disc round the puncture.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Filter Topology Function
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe w s v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C] [PivotalCategoryB C] {S : Type s} [TopologicalSpace S]
  [T2Space S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {M : Type*} [AddCommGroup M] [Module k M]

/-- **A local function has at a loop addition the value for the rim of a disc round the
puncture.** -/
theorem IsLocalIn.exists_disc_of_isLoopAround {P W : Set S} {f : ColouredGraph C σ Pᶜ → M}
    (hf : IsLocalIn k W f) (hP : P.Finite) {p : S} {X : C} {G G' : ColouredGraph C σ Pᶜ}
    (h : IsLoopAround p X G G') :
    ∃ g : ℂ → S, IsEmbeddedDisc σ univ g ∧ g squareCentre = p ∧ g '' unitSquare ∩ P = {p} ∧
      Disjoint G.support (g '' unitSquare) ∧ IsFreeLoop Pᶜ G.toGraphData (g ∘ rim) ∧
      f G' = loopValue f G X (g ∘ rim) := by
  obtain ⟨g, hd, hc, hgP, hdis, hag, hsub, v, e, hv, he, hcol, hhalf, hl, hvc⟩ := h
  have hrim : ∀ t ∈ Icc (0 : ℝ) 1, rim t ∈ unitSquare := fun t ht => (rim_mem ht).1
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, g (rim t) ∉ P := fun t ht hp => by
    have hp' : g (rim t) = p := by
      have := (show g (rim t) ∈ g '' unitSquare ∩ P from ⟨mem_image_of_mem g (hrim t ht), hp⟩)
      rwa [hgP] at this
    have hco : squareCentre ∈ openUnitSquare := interior_unitSquare ▸ squareCentre_mem_interior
    exact (rim_mem ht).2
      (hd.injOn (hrim t ht) (openUnitSquare_subset hco) (hp'.trans hc.symm) ▸ hco)
  have hfree : IsFreeLoop Pᶜ G.toGraphData (g ∘ rim) :=
    { isPLPath := isPLPath_comp hd RimLoop.isPLPath_rim fun t => hrim t
      closed := by
        simp only [comp_apply]
        rw [← he 1 (right_mem_Icc.2 zero_le_one), ← hv, G'.edge_one,
          show G'.target e = v from
            (G'.mem_halfEdges v (e, false)).1 (by simp [hhalf])]
      injOn := fun a ha b hb hab => rim_injOn ha hb
        (hd.injOn (hrim a (Ico_subset_Icc_self ha)) (hrim b (Ico_subset_Icc_self hb)) hab)
      mapsTo := fun t ht => ⟨hne t ht,
        fun hs => disjoint_left.1 hdis hs (mem_image_of_mem g (hrim t ht))⟩ }
  refine ⟨g, hd, hc, hgP, hdis, hfree, ?_⟩
  obtain ⟨L, hL⟩ := exists_loopGraph hP.isClosed.isOpen_compl G hfree X
  rw [← eq_loopValue f hL]
  refine hf.congr ?_
  have hKγ : MapsTo (g ∘ rim) (Icc (0 : ℝ) 1) (g '' unitSquare) := fun t ht =>
    mem_image_of_mem g (hrim t ht)
  have hGL : G.AgreeOutside L.toGraphData (g '' unitSquare) :=
    hL ▸ agreeOutside_loopData G.toGraphData _ X hKγ
  have hag' : G'.AgreeOutside L.toGraphData (g '' unitSquare) :=
    AgreeOutside.trans ⟨hag.2, hag.1⟩ hGL
  -- in the disc both graphs are the loop alone
  have key : ∀ H H' : ColouredGraph C σ Pᶜ,
      (H.toGraphData).OccursOutside H'.toGraphData (g '' unitSquare) →
      H.support ∩ g '' unitSquare ⊆ g '' (rim '' Icc (0 : ℝ) 1) →
      ∀ (v : Fin H.numVertices) (e : Fin H.numEdges) (v' : Fin H'.numVertices)
        (e' : Fin H'.numEdges), H.vertex v = g (rim 0) →
        (∀ t ∈ Icc (0 : ℝ) 1, H.edge e t = g (rim t)) → H.halfEdges v = [(e, true), (e, false)] →
        H'.vertex v' = g (rim 0) → (∀ t ∈ Icc (0 : ℝ) 1, H'.edge e' t = g (rim t)) →
        H'.halfEdges v' = [(e', true), (e', false)] → H'.colour e' = H.colour e →
        (∀ he : H.ends v = H'.ends v',
          H.vertexColour v ≫ eqToHom (congrArg lineObj he) = H'.vertexColour v') →
        H.OccursOutside H'.toGraphData ∅ := by
    intro H H' hoc hsub v e v' e' hv he hh hv' he' hh' hcol hcv
    have honly : ∀ w, H.vertex w ∈ g '' unitSquare → w = v := by
      intro w hw
      obtain ⟨_, ⟨t, ht, rfl⟩, hy⟩ := hsub ⟨.inl (mem_range_self w), hw⟩
      rw [← he t ht] at hy
      rcases ht.1.eq_or_lt with rfl | h0
      · exact H.vertex_injective (hy.symm.trans ((he 0 ht).trans hv.symm))
      rcases ht.2.eq_or_lt with rfl | h1
      · refine H.vertex_injective (hy.symm.trans ((H.edge_one e).trans (congrArg H.vertex ?_)))
        exact (H.mem_halfEdges v (e, false)).1 (by simp [hh])
      exact absurd ⟨w, hy.symm⟩ (H.edge_mem e t ⟨h0, h1⟩).2
    refine ⟨fun a α hα β hβ hαβ _ => ?_, fun w _ => ?_⟩
    · by_cases hae : a = e
      · subst hae
        exact ⟨e', id, hcol, strictMonoOn_id, continuousOn_id,
          fun t ht => ⟨hα.1.trans ht.1, ht.2.trans hβ.2⟩, fun t ht => by
            rw [id, he t ⟨hα.1.trans ht.1, ht.2.trans hβ.2⟩,
              he' t ⟨hα.1.trans ht.1, ht.2.trans hβ.2⟩]⟩
      refine hoc.1 a α hα β hβ hαβ fun t ht hK => hae ?_
      have htI : t ∈ Icc (0 : ℝ) 1 := ⟨hα.1.trans ht.1, ht.2.trans hβ.2⟩
      have hend : ∀ b, cond b (H.source a) (H.target a) = v → a = e := fun b hb => by
        have := (H.mem_halfEdges v (a, b)).2 (by cases b <;> exact hb)
        rw [hh] at this
        simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this
        rcases this with h | h <;> exact h.1
      rcases htI.1.eq_or_lt with rfl | h0
      · exact hend true (honly _ (H.edge_zero a ▸ hK))
      rcases htI.2.eq_or_lt with rfl | h1
      · exact hend false (honly _ (H.edge_one a ▸ hK))
      obtain ⟨_, ⟨s, hs, rfl⟩, hy⟩ :=
        hsub ⟨.inr (mem_iUnion.2 ⟨a, mem_image_of_mem _ htI⟩), hK⟩
      exact (eq_of_edge_eq H ⟨h0, h1⟩ hs (hy.symm.trans (he s hs).symm)).1.symm
    · by_cases hwv : w = v
      · subst hwv
        have hends : H.ends w = H'.ends v' := by simp [GraphData.ends, hh, hh', hcol]
        refine ⟨v', hv'.trans hv.symm, hends, hcv hends, fun i a ha => ?_⟩
        rw [hh] at ha
        rw [hh']
        match i with
        | 0 =>
          obtain rfl := Option.some.inj ha
          exact ⟨(e', true), rfl, 1, ⟨one_pos, le_rfl⟩, id, rfl, strictMonoOn_id, continuousOn_id,
            mapsTo_id _, fun t ht => (he' t ht).trans (he t ht).symm⟩
        | 1 =>
          obtain rfl := Option.some.inj ha
          have hI : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) ∈ Icc (0 : ℝ) 1 := fun t ht =>
            ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩
          exact ⟨(e', false), rfl, 1, ⟨one_pos, le_rfl⟩, id, rfl, strictMonoOn_id, continuousOn_id,
            mapsTo_id _, fun t ht => (he' _ (hI t ht)).trans (he _ (hI t ht)).symm⟩
        | n + 2 => simp at ha
      · exact hoc.2 w fun hK => hwv (honly w hK)
  obtain ⟨D, l₁, l₂, l₃, l₄, l₅, l₆, l₇, l₈, l₉, l₁₀, l₁₁⟩ := L
  dsimp only at hL
  subst hL
  let L : ColouredGraph C σ Pᶜ := ⟨_, l₁, l₂, l₃, l₄, l₅, l₆, l₇, l₈, l₉, l₁₀, l₁₁⟩
  have hLsub : L.support ∩ g '' unitSquare ⊆ g '' (rim '' Icc (0 : ℝ) 1) := by
    rintro y ⟨hy, hyK⟩
    have hy : y ∈ (loopData G.toGraphData (g ∘ rim) X).support := hy
    rw [support_loopData] at hy
    rcases hy with hy | ⟨t, ht, rfl⟩
    · exact absurd hyK (disjoint_left.1 hdis hy)
    · exact ⟨rim t, mem_image_of_mem _ ht, rfl⟩
  refine ⟨key G' L hag'.1 hsub v e (Fin.last _) (Fin.last _) hv he hhalf (by simp [L])
      (fun t _ => by simp [L]) (by simp [L]) (by simp [L, hcol]) (fun hends => ?_),
    key L G' hag'.2 hLsub (Fin.last _) (Fin.last _) v e (by simp [L]) (fun t _ => by simp [L])
      (by simp [L]) hv he hhalf (by simp [L, hcol]) (fun hends => ?_)⟩
  · simp [L, hvc, eqToHom_trans]
  · simp [L, hvc, eqToHom_trans]

end BordismPresentation.StringNets
