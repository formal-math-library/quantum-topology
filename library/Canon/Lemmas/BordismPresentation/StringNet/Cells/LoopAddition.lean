import Canon.BordismPresentation.StringNet.Operators
import Canon.Lemmas.BordismPresentation.StringNet.Cells.RimPath
import Canon.Lemmas.BordismPresentation.StringNet.Cells.LoopGraph
import Canon.Lemmas.BordismPresentation.StringNet.Cells.Rim

/-!
# Loops around punctures exist

Around every puncture a small loop of any colour can be added to a graph: the image of the rim of
the square in a chart at the puncture, with its vertex at a corner.

## Main results

* `BordismPresentation.StringNets.exists_graph_loop`: the loop in a given disc.
* `BordismPresentation.StringNets.exists_puncture_disc`: small discs round a puncture.
* `BordismPresentation.StringNets.exists_isLoopAround`: loops around punctures exist.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Filter Topology BordismPresentation.StringNet
open scoped Manifold

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
  [PivotalCategoryB C] {S : Type s}

variable [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S}

/-- **The loop in a given disc.**  A disc round a puncture off the graph gives the graph with the
image of the rim added. -/
theorem exists_graph_loop [T2Space S] {P : Set S} (hP : P.Finite) (X : C)
    (G : ColouredGraph C σ Pᶜ) {g : ℂ → S} (hg : IsEmbeddedDisc σ univ g)
    (hgP : g '' unitSquare ∩ P = {g RimLoop.centre})
    (hgG : ∀ z ∈ unitSquare, g z ∉ G.support) :
    ∃ G' : ColouredGraph C σ Pᶜ, G'.toGraphData = loopData G.toGraphData (g ∘ rim) X ∧
      IsLoopAround (g RimLoop.centre) X G G' := by
  have hcK : RimLoop.centre ∈ unitSquare :=
    ⟨⟨by norm_num [RimLoop.centre], by norm_num [RimLoop.centre]⟩,
      by norm_num [RimLoop.centre], by norm_num [RimLoop.centre]⟩
  have hgPne : ∀ z ∈ unitSquare, z ≠ RimLoop.centre → g z ∉ P := fun z hz hne hzP =>
    hne (hg.injOn hz hcK (hgP.subset ⟨mem_image_of_mem g hz, hzP⟩))
  have hrimK : ∀ t ∈ Icc (0 : ℝ) 1, rim t ∈ unitSquare := fun t ht => RimLoop.rim_mem ht
  set γ : ℝ → S := g ∘ rim with hγ
  obtain ⟨⟨D, l₁, l₂, l₃, l₄, l₅, l₆, l₇, l₈, l₉, l₁₀, l₁₁⟩, hD⟩ :=
    exists_loopGraph hP.isClosed.isOpen_compl G (γ := γ)
      { isPLPath := isPLPath_comp hg RimLoop.isPLPath_rim fun t => RimLoop.rim_mem
        closed := by simp [hγ, RimLoop.rim_zero, RimLoop.rim_one]
        injOn := fun a ha b hb h => rim_injOn ha hb
          (hg.injOn (hrimK a (Ico_subset_Icc_self ha)) (hrimK b (Ico_subset_Icc_self hb)) h)
        mapsTo := fun t ht =>
          ⟨hgPne _ (hrimK t ht) (RimLoop.rim_ne_centre t), hgG _ (hrimK t ht)⟩ } X
  dsimp only at hD
  subst hD
  let G' : ColouredGraph C σ Pᶜ := ⟨_, l₁, l₂, l₃, l₄, l₅, l₆, l₇, l₈, l₉, l₁₀, l₁₁⟩
  refine ⟨G', rfl, g, hg, rfl, hgP,
    disjoint_left.2 fun x hx ⟨z, hz, hzx⟩ => hgG z hz (hzx ▸ hx),
    agreeOutside_loopData _ γ X fun t ht => mem_image_of_mem g (RimLoop.rim_mem ht),
    ?_, Fin.last _, Fin.last _, by simp [G', hγ], fun t _ => by simp [G', hγ],
    by simp [G'], by simp [G'],
    by simp [G', GraphData.ends, loopData, opposite], by simp [G', loopData]⟩
  · rintro x ⟨hx, z, hz, rfl⟩
    have hx : g z ∈ (loopData G.toGraphData γ X).support := hx
    rw [support_loopData] at hx
    rcases hx with hx | ⟨t, ht, e⟩
    · exact absurd hx (hgG z hz)
    · exact ⟨rim t, ⟨t, ht, rfl⟩, e⟩


omit [PivotalCategoryB C] in
/-- A point outside the part of the surface of a graph is off the graph. -/
theorem notMem_support {U : Set S} {p : S} (hp : p ∉ U)
    (G : ColouredGraph C σ U) : p ∉ G.support := by
  rintro (⟨v, rfl⟩ | h)
  · exact hp (G.vertex_mem v)
  obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.1 h
  rcases ht.1.eq_or_lt with rfl | h0
  · exact hp (G.edge_zero e ▸ G.vertex_mem (G.source e))
  rcases ht.2.eq_or_lt with rfl | h1
  · exact hp (G.edge_one e ▸ G.vertex_mem (G.target e))
  exact hp (G.edge_mem e t ⟨h0, h1⟩).1

/-- **Small discs round a puncture**: in every neighbourhood of a point of a finite set there is
a disc that is centred at the point and holds no other point of the set. -/
theorem exists_puncture_disc [T2Space S] {P : Set S} (hP : P.Finite) {p : S} (hp : p ∈ P)
    {O : Set S} (hO : O ∈ 𝓝 p) :
    ∃ g : ℂ → S, IsEmbeddedDisc σ univ g ∧ g RimLoop.centre = p ∧
      g '' unitSquare ∩ P = {g RimLoop.centre} ∧ MapsTo g unitSquare O := by
  set K : Set ℂ := Icc (-1 : ℝ) 2 ×ℂ Icc (-1 : ℝ) 2
  have hsK : unitSquare ⊆ K := fun z hz =>
    ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, by linarith [hz.2.1], by linarith [hz.2.2]⟩
  obtain ⟨g, hgc, hgi, hgO, hdisc⟩ := exists_chartDisc (σ := σ)
    (inter_mem (hP.sdiff.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl) hO :
      (P \ {p})ᶜ ∩ O ∈ 𝓝 p)
    (isCompact_Icc.reProdIm isCompact_Icc : IsCompact K) RimLoop.centre
  refine ⟨g, (hdisc (AffineMap.id ℝ ℂ) (by simp) hsK).mono (subset_univ _), hgc,
    subset_antisymm ?_ (singleton_subset_iff.2 ⟨⟨_, ?_, rfl⟩, hgc.symm ▸ hp⟩),
    fun z hz => (hgO (hsK hz)).2⟩
  · rintro _ ⟨⟨z, hz, rfl⟩, hzP⟩
    rw [hgc]
    exact mem_singleton_iff.2 (by_contra fun h => (hgO (hsK hz)).1 ⟨hzP, h⟩)
  · exact ⟨⟨by norm_num [RimLoop.centre], by norm_num [RimLoop.centre]⟩,
      by norm_num [RimLoop.centre], by norm_num [RimLoop.centre]⟩

/-- **Loops around punctures exist.** -/
theorem exists_isLoopAround [T2Space S] {P : Set S} (hP : P.Finite) {p : S} (hp : p ∈ P)
    (X : C) (G : ColouredGraph C σ Pᶜ) : ∃ G', IsLoopAround p X G G' := by
  obtain ⟨g, hg, hgc, hgP, hgO⟩ := exists_puncture_disc (σ := σ) hP hp
    ((isClosed_support G).isOpen_compl.mem_nhds (notMem_support (U := Pᶜ) (not_not.2 hp) G))
  obtain ⟨G', -, hG'⟩ := exists_graph_loop hP X G hg hgP hgO
  exact ⟨G', hgc ▸ hG'⟩

end BordismPresentation.StringNets
