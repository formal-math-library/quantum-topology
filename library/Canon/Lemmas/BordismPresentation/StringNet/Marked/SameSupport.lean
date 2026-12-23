import Canon.Lemmas.BordismPresentation.StringNet.Closed.Agreement
import Canon.Lemmas.BordismPresentation.StringNet.Invariance.Agree

/-!
# Graphs with the same points

Two coloured graphs with the same points and vertices agree when at every vertex they have the same
colours and their half-edges begin along the same paths, in the same order: an edge is determined
by its beginning.

## Main definitions and results

* `BordismPresentation.StringNets.SameStart`: two paths begin in the same way.
* `BordismPresentation.StringNets.agreeOutside_of_support_eq`: graphs with the same points.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Function
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe s v u

/-- Two paths begin in the same way up to increasing changes of the parameters. -/
def SameStart {S : Type s} (γ γ' : ℝ → S) : Prop :=
  ∃ ε ∈ Ioc (0 : ℝ) 1, ∃ ψ ψ' : ℝ → ℝ, (ψ 0 = 0 ∧ StrictMonoOn ψ (Icc 0 ε) ∧
    ContinuousOn ψ (Icc 0 ε) ∧ MapsTo ψ (Icc 0 ε) (Icc 0 1)) ∧
    (ψ' 0 = 0 ∧ StrictMonoOn ψ' (Icc 0 ε) ∧ ContinuousOn ψ' (Icc 0 ε) ∧
      MapsTo ψ' (Icc 0 ε) (Icc 0 1)) ∧ ∀ t ∈ Icc (0 : ℝ) ε, γ (ψ t) = γ' (ψ' t)

theorem SameStart.symm {S : Type s} {γ γ' : ℝ → S} (h : SameStart γ γ') : SameStart γ' γ :=
  let ⟨ε, hε, ψ, ψ', h₁, h₂, h₃⟩ := h
  ⟨ε, hε, ψ', ψ, h₂, h₁, fun t ht => (h₃ t ht).symm⟩

/-- The first path is the second one after a change of parameter. -/
theorem SameStart.exists_time {S : Type s} {γ γ' : ℝ → S} (h : SameStart γ γ') :
    ∃ ε ∈ Ioc (0 : ℝ) 1, ∃ χ : ℝ → ℝ, χ 0 = 0 ∧ StrictMonoOn χ (Icc 0 ε) ∧
      ContinuousOn χ (Icc 0 ε) ∧ MapsTo χ (Icc 0 ε) (Icc 0 1) ∧
      ∀ t ∈ Icc (0 : ℝ) ε, γ' (χ t) = γ t := by
  obtain ⟨ε, hε, ψ, ψ', ⟨h0, hm, hc, hI⟩, ⟨h0', hm', hc', hI'⟩, he⟩ := h
  have hl : (0 : ℝ) ∈ Icc 0 ε := ⟨le_rfl, hε.1.le⟩
  have hr : ε ∈ Icc 0 ε := ⟨hε.1.le, le_rfl⟩
  have hsub : Icc 0 (ψ ε) ⊆ ψ '' Icc 0 ε := by
    have := intermediate_value_Icc hε.1.le hc
    rwa [h0] at this
  have hmem : ∀ t ∈ Icc 0 (ψ ε), invFunOn ψ (Icc 0 ε) t ∈ Icc 0 ε ∧
      ψ (invFunOn ψ (Icc 0 ε) t) = t := fun t ht => ⟨invFunOn_mem (hsub ht), invFunOn_eq (hsub ht)⟩
  have hψε : 0 < ψ ε := h0 ▸ hm hl hr hε.1
  refine ⟨ψ ε, ⟨hψε, (hI hr).2⟩, ψ' ∘ invFunOn ψ (Icc 0 ε), ?_, hm'.comp (fun x hx y hy hxy => ?_)
    fun t ht => (hmem t ht).1, hc'.comp ((continuousOn_invFunOn_of_isCompact isCompact_Icc hc
      hm.injOn).mono hsub) fun t ht => (hmem t ht).1, fun t ht => hI' (hmem t ht).1,
    fun t ht => ?_⟩
  · have h := hmem 0 ⟨le_rfl, hψε.le⟩
    rw [Function.comp_apply, hm.injOn h.1 hl (h.2.trans h0.symm), h0']
  · exact (hm.lt_iff_lt (hmem x hx).1 (hmem y hy).1).1 (by rwa [(hmem x hx).2, (hmem y hy).2])
  · rw [Function.comp_apply, ← he _ (hmem t ht).1, (hmem t ht).2]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S : Type s}
  [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {U U' : Set S}

/-- **Graphs with the same points and vertices and the same beginnings of half-edges agree.** -/
theorem agreeOutside_of_support_eq (G : ColouredGraph C σ U) (G' : ColouredGraph C σ U')
    (hs : G.support = G'.support) (hr : range G.vertex = range G'.vertex)
    (hv : ∀ v v', G.vertex v = G'.vertex v' → ∃ he : G.ends v = G'.ends v',
      G.vertexColour v ≫ eqToHom (congrArg lineObj he) = G'.vertexColour v' ∧
      ∀ (i : ℕ) a a', (G.halfEdges v)[i]? = some a → (G'.halfEdges v')[i]? = some a' →
        SameStart (G.germ a) (G'.germ a')) : G.AgreeOutside G'.toGraphData ∅ := by
  suffices key : ∀ {U U' : Set S} (G : ColouredGraph C σ U) (G' : ColouredGraph C σ U'),
      G.support = G'.support → range G.vertex = range G'.vertex →
      (∀ v v', G.vertex v = G'.vertex v' → ∃ he : G.ends v = G'.ends v',
        G.vertexColour v ≫ eqToHom (congrArg lineObj he) = G'.vertexColour v' ∧
        ∀ (i : ℕ) a a', (G.halfEdges v)[i]? = some a → (G'.halfEdges v')[i]? = some a' →
          SameStart (G.germ a) (G'.germ a')) → G.OccursOutside G'.toGraphData ∅ from
    ⟨key G G' hs hr hv, key G' G hs.symm hr.symm fun v' v h => by
      obtain ⟨he, hc, hg⟩ := hv v v' h.symm
      exact ⟨he.symm, by rw [← hc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id],
        fun i a' a ha' ha => (hg i a a' ha ha').symm⟩⟩
  clear! G G'
  intro U U' G G' hs hr hv
  have hidx : ∀ v v' (i : ℕ) a, G.ends v = G'.ends v' → (G.halfEdges v)[i]? = some a →
      ∃ a', (G'.halfEdges v')[i]? = some a' ∧ (G'.colour a'.1, a'.2) = (G.colour a.1, a.2) := by
    intro v v' i a he ha
    have := congrArg (fun l : List (C × Bool) => l[i]?) he
    simp only [GraphData.ends, List.getElem?_map, ha, Option.map_some] at this
    obtain ⟨a', ha', h⟩ := Option.map_eq_some_iff.1 this.symm
    exact ⟨a', ha', h⟩
  refine ⟨fun e a ha b hb hab _ => ?_, fun v _ => ?_⟩
  · have hoff : ∀ t ∈ Ioo (0 : ℝ) 1, G.edge e t ∉ range G'.vertex := fun t ht =>
      hr ▸ (G.edge_mem e t ht).2
    -- the beginning of the edge
    obtain ⟨v', hv'⟩ : G.vertex (G.source e) ∈ range G'.vertex := hr ▸ mem_range_self _
    obtain ⟨he, -, hg⟩ := hv _ v' hv'.symm
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 ((G.mem_halfEdges _ (e, true)).2 rfl)
    obtain ⟨⟨e', b'⟩, ha', hcol⟩ := hidx _ _ i _ he hi
    obtain ⟨hcol, rfl⟩ := Prod.mk.inj hcol
    obtain ⟨ε, hε, χ, -, hχm, -, hχI, hχ⟩ := (hg i _ _ hi ha').exists_time
    refine isTraced_of_interior G G' ha.1 hb.2 hab
      (fun t ht => hoff t ⟨ha.1.trans_lt ht.1, ht.2.trans_le hb.2⟩) fun s u has hsu hub => ?_
    -- the interval from a time of this beginning on
    set s' := min s (ε / 2)
    set m := min u ε
    have hs0 : 0 < s := ha.1.trans_lt has
    have hs' : 0 < s' := lt_min hs0 (half_pos hε.1)
    have hsm : s' < m := lt_min ((min_le_left _ _).trans_lt hsu)
      ((min_le_right _ _).trans_lt (half_lt_self hε.1))
    have hs'u : s' ≤ u := hsm.le.trans (min_le_left _ _)
    have hIoo : Icc s' u ⊆ Ioo 0 1 := Icc_subset_Ioo hs' (hub.trans_le hb.2)
    obtain ⟨e'', ψ, hψc, hψ⟩ := exists_edge_time G' hs'u
      ((continuousOn_graph_edge G e).mono (hIoo.trans Ioo_subset_Icc_self)) fun t ht =>
        ⟨hs ▸ edge_mem_support _ e (Ioo_subset_Icc_self (hIoo ht)), hoff t (hIoo ht)⟩
    have hsame : ∀ t ∈ Icc s' m, e' = e'' ∧ χ t = ψ t := fun t ht => by
      have h1 : t ∈ Icc s' u := ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
      have h2 : t ∈ Icc 0 ε := ⟨hs'.le.trans ht.1, ht.2.trans (min_le_right _ _)⟩
      exact eq_of_edge_eq G' (hψ t h1).1 (hχI h2) ((hψ t h1).2.trans (hχ t h2).symm)
    obtain ⟨rfl, h1⟩ := hsame s' (left_mem_Icc.2 hsm.le)
    have hinj : InjOn ψ (Icc s' u) := fun x hx y hy h => G.edge_injOn e (hIoo hx) (hIoo hy)
      ((hψ x hx).2.symm.trans ((congrArg _ h).trans (hψ y hy).2))
    have hmono : StrictMonoOn ψ (Icc s' u) := by
      refine (hψc.strictMonoOn_of_injOn_Icc' hs'u hinj).resolve_right fun h => ?_
      have h3 := h ⟨le_rfl, hs'u⟩ ⟨hsm.le, min_le_left _ _⟩ hsm
      rw [← h1, ← (hsame m (right_mem_Icc.2 hsm.le)).2] at h3
      exact h3.asymm (hχm ⟨hs'.le, hsm.le.trans (min_le_right _ _)⟩
        ⟨(hs'.trans hsm).le, min_le_right _ _⟩ hsm)
    have hsub : Icc s u ⊆ Icc s' u := Icc_subset_Icc_left (min_le_left _ _)
    exact ⟨e', ψ, hcol, hmono.mono hsub, hψc.mono hsub,
      fun t ht => Ioo_subset_Icc_self (hψ t (hsub ht)).1, fun t ht => (hψ t (hsub ht)).2⟩
  · obtain ⟨v', hv'⟩ : G.vertex v ∈ range G'.vertex := hr ▸ mem_range_self _
    obtain ⟨he, hc, hg⟩ := hv v v' hv'.symm
    refine ⟨v', hv', he, hc, fun i a ha => ?_⟩
    obtain ⟨a', ha', -⟩ := hidx _ _ i a he ha
    exact ⟨a', ha', (hg i a a' ha ha').exists_time⟩

end BordismPresentation.StringNets
