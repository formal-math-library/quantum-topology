import Canon.BordismPresentation.StringNet.Value

/-!
# Coloured graphs moved by homeomorphisms of the surface

A homeomorphism of an oriented surface that carries discs to discs and paths to paths carries
coloured graphs to coloured graphs, and the value of a graph in a disc to the value of the image
in the image disc.

## Main definitions

* `BordismPresentation.StringNets.IsSurfaceAut`: such a homeomorphism.
* `BordismPresentation.StringNets.mapData`, `BordismPresentation.StringNets.mapGraph`: the image
  of a graph.
* `BordismPresentation.StringNets.IsPlaneChart`: a chart whose parallelograms are discs.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Topology
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s}

/-- The image of graph data under a map. -/
abbrev mapData {T : Type*} (φ : S → T) (G : GraphData C S) : GraphData C T :=
  { G with vertex := φ ∘ G.vertex, edge := fun e => φ ∘ G.edge e }

theorem support_mapData {T : Type*} (φ : S → T) (G : GraphData C S) :
    (mapData φ G).support = φ '' G.support := by
  simp [GraphData.support, image_union, image_iUnion, image_image, Function.comp_def]
  rw [← range_comp]
  rfl

theorem IsStar.mapData_of_injOn {T : Type*} {φ : S → T} {K : Set S} (hφ : InjOn φ K)
    {G : GraphData C S} {h : ℂ → S} (hG : G.support ⊆ K) {Q : Set ℂ} (hQK : h '' Q ⊆ K)
    {v : Fin G.numVertices} {m : ℂ} {q : List ℂ} (hs : G.IsStar h Q v m q) :
    (mapData φ G).IsStar (φ ∘ h) Q v m q := by
  obtain ⟨hm, hq, hl, hv, hlegs, huniq, hedge⟩ := hs
  refine ⟨hm, hq, hl, by simp [hv], fun i a z hi hz => ?_, fun w hw => ?_, fun e t ht he => ?_⟩
  · obtain ⟨ψ, h0, hmono, hc, hmaps, hgerm⟩ := hlegs i a z hi hz
    exact ⟨ψ, h0, hmono, hc, hmaps, fun t ht => congrArg φ (hgerm t ht)⟩
  · rw [image_comp] at hw
    exact huniq w ((hφ.mem_image_iff hQK (hG (.inl (mem_range_self w)))).1 hw)
  · rw [image_comp] at he
    obtain ⟨z, hz, hmem⟩ := hedge e t ht ((hφ.mem_image_iff hQK
      (hG (.inr (mem_iUnion.2 ⟨e, mem_image_of_mem _ ht⟩)))).1 he)
    exact ⟨z, hz, by rw [image_comp]; exact mem_image_of_mem φ hmem⟩

theorem IsStar.mapData {φ : S → S} (hφ : Function.Injective φ) {G : GraphData C S} {h : ℂ → S}
    {Q : Set ℂ} {v : Fin G.numVertices} {m : ℂ} {q : List ℂ} (hs : G.IsStar h Q v m q) :
    (mapData φ G).IsStar (φ ∘ h) Q v m q :=
  IsStar.mapData_of_injOn hφ.injOn (subset_univ _) (subset_univ _) hs

/-- A map injective on a set with the graph and the disc in it keeps the value. -/
theorem HasValue.mapData_of_injOn [PivotalCategoryB C] {T : Type*} {φ : S → T} {K : Set S}
    (hφ : InjOn φ K) {G : GraphData C S} {h : ℂ → S} (hG : G.support ⊆ K) {Q : Set ℂ}
    {L : List (Leg C)} {c : 𝟙_ C ⟶ legsObj L} (hv : HasValue G h Q L c) (hQK : h '' Q ⊆ K) :
    HasValue (StringNets.mapData φ G) (φ ∘ h) Q L c := by
  induction hv with
  | empty hd =>
    exact .empty (by rw [support_mapData, image_comp]; exact hd.image hφ hG hQK)
  | vertex v m he hs =>
    exact .vertex (G := StringNets.mapData φ G) v m he (IsStar.mapData_of_injOn hφ hG hQK hs)
  | strand e p m q ψ χ hm hp hq hj h1 h2 h3 h4 h5 h6 hon hsub hd =>
    refine .strand (G := StringNets.mapData φ G) e p m q ψ χ hm hp hq hj h1 h2 h3 h4 h5 h6
      (fun t ht => ⟨congrArg φ (hon t ht).1, congrArg φ (hon t ht).2⟩) ?_ ?_
    · rw [support_mapData, image_comp, ← hφ.image_inter hG hQK, image_comp]
      exact image_mono hsub
    · show Disjoint (range (φ ∘ G.vertex)) _
      rw [range_comp, image_comp]
      exact hd.image hφ (subset_union_left.trans hG) hQK
  | rotate _ ih => exact (ih hQK).rotate
  | cut n b h₁ h₂ hn hX hUW hord hex _ _ ih₁ ih₂ =>
    exact .cut n b h₁ h₂ hn hX hUW hord hex (ih₁ ((image_mono inter_subset_left).trans hQK))
      (ih₂ ((image_mono inter_subset_left).trans hQK))

/-- The value of the image of a graph in the image disc is the value of the graph. -/
theorem HasValue.mapData [PivotalCategoryB C] {φ : S → S} (hφ : Function.Injective φ)
    {G : GraphData C S} {h : ℂ → S} {Q : Set ℂ} {L : List (Leg C)} {c : 𝟙_ C ⟶ legsObj L}
    (hv : HasValue G h Q L c) : HasValue (StringNets.mapData φ G) (φ ∘ h) Q L c :=
  HasValue.mapData_of_injOn hφ.injOn (subset_univ _) hv (subset_univ _)

theorem OccursOutside.mapData {φ : S → S} {G G' : GraphData C S} {K : Set S}
    (ho : G.OccursOutside G' K) :
    (mapData φ G).OccursOutside (mapData φ G') (φ '' K) := by
  refine ⟨fun e a ha b hb hab hK => ?_, fun v hv => ?_⟩
  · obtain ⟨e', ψ, hc, hmono, hcont, hmaps, heq⟩ :=
      ho.1 e a ha b hb hab fun t ht hmem => hK t ht (mem_image_of_mem φ hmem)
    exact ⟨e', ψ, hc, hmono, hcont, hmaps, fun t ht => congrArg φ (heq t ht)⟩
  · obtain ⟨v', hv', he, hc, hgerm⟩ := ho.2 v fun hmem => hv (mem_image_of_mem φ hmem)
    refine ⟨v', congrArg φ hv', he, hc, fun i a ha => ?_⟩
    obtain ⟨a', ha', ε, hε, ψ, h0, h1, h2, h3, h4⟩ := hgerm i a ha
    exact ⟨a', ha', ε, hε, ψ, h0, h1, h2, h3, fun t ht => congrArg φ (h4 t ht)⟩

theorem AgreeOutside.mapData {φ : S → S} {G G' : GraphData C S} {K : Set S}
    (ha : G.AgreeOutside G' K) :
    (mapData φ G).AgreeOutside (mapData φ G') (φ '' K) :=
  ⟨OccursOutside.mapData ha.1, OccursOutside.mapData ha.2⟩

variable [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S}

/-- A map that fixes the points of a graph keeps the graph. -/
theorem agreeOutside_mapData_of_fix {U : Set S} (G : ColouredGraph C σ U) {φ : S → S}
    (hfix : ∀ x ∈ G.support, φ x = x) (K : Set S) :
    G.AgreeOutside (mapData φ G.toGraphData) K := by
  have he : ∀ e, ∀ t ∈ Icc (0 : ℝ) 1, φ (G.edge e t) = G.edge e t := fun e t ht =>
    hfix _ (.inr (mem_iUnion.2 ⟨e, mem_image_of_mem _ ht⟩))
  have hv : ∀ v, φ (G.vertex v) = G.vertex v := fun v => hfix _ (.inl (mem_range_self v))
  have hg : ∀ a : Fin G.numEdges × Bool, ∀ t ∈ Icc (0 : ℝ) 1,
      φ (G.germ a t) = G.germ a t := fun a t ht => he _ _ (by
    cases a.2
    · exact ⟨by simp; linarith [ht.2], by simp; linarith [ht.1]⟩
    · exact ht)
  have hI : ∀ {a b t : ℝ}, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → t ∈ Icc a b →
      t ∈ Icc (0 : ℝ) 1 := fun ha hb ht => ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩
  exact ⟨⟨fun e a ha b hb _ _ => ⟨e, id, rfl, strictMono_id.strictMonoOn _, continuousOn_id,
      fun t ht => hI ha hb ht, fun t ht => he e t (hI ha hb ht)⟩,
      fun v _ => ⟨v, hv v, rfl, Category.comp_id _, fun i a ha => ⟨a, ha, 1, ⟨one_pos, le_rfl⟩,
        id, rfl, strictMono_id.strictMonoOn _, continuousOn_id, mapsTo_id _, hg a⟩⟩⟩,
    ⟨fun e a ha b hb _ _ => ⟨e, id, rfl, strictMono_id.strictMonoOn _, continuousOn_id,
      fun t ht => hI ha hb ht, fun t ht => (he e t (hI ha hb ht)).symm⟩,
      fun v _ => ⟨v, (hv v).symm, rfl, Category.comp_id _, fun i a ha =>
        ⟨a, ha, 1, ⟨one_pos, le_rfl⟩, id, rfl, strictMono_id.strictMonoOn _, continuousOn_id,
          mapsTo_id _, fun t ht => (hg a t ht).symm⟩⟩⟩⟩

/-- A homeomorphism of the surface that carries discs to discs and paths to paths, as a
piecewise-linear orientation-preserving one does; the inverse does so as well. -/
structure IsSurfaceAut (σ : SurfaceOrientation S) (φ : S ≃ₜ S) : Prop where
  disc : ∀ {U : Set S} {h : ℂ → S}, IsEmbeddedDisc σ U h → IsEmbeddedDisc σ (φ '' U) (φ ∘ h)
  disc_symm : ∀ {U : Set S} {h : ℂ → S},
    IsEmbeddedDisc σ U h → IsEmbeddedDisc σ (φ.symm '' U) (φ.symm ∘ h)
  path : ∀ {γ : ℝ → S}, IsPLPath γ → IsPLPath (φ ∘ γ)
  path_symm : ∀ {γ : ℝ → S}, IsPLPath γ → IsPLPath (φ.symm ∘ γ)

theorem IsSurfaceAut.refl : IsSurfaceAut σ (Homeomorph.refl S) :=
  ⟨fun h => by simpa using h, fun h => by simpa using h, fun h => h, fun h => h⟩

theorem IsSurfaceAut.symm {φ : S ≃ₜ S} (hφ : IsSurfaceAut σ φ) : IsSurfaceAut σ φ.symm :=
  ⟨hφ.disc_symm, fun h => by simpa using hφ.disc h, hφ.path_symm,
    fun h => by simpa using hφ.path h⟩

theorem IsSurfaceAut.trans {φ ψ : S ≃ₜ S} (hφ : IsSurfaceAut σ φ) (hψ : IsSurfaceAut σ ψ) :
    IsSurfaceAut σ (φ.trans ψ) where
  disc {U h} hh := by
    have := hψ.disc (hφ.disc hh)
    rw [← image_comp] at this
    exact this
  disc_symm {U h} hh := by
    have := hφ.disc_symm (hψ.disc_symm hh)
    rw [← image_comp] at this
    exact this
  path h := hψ.path (hφ.path h)
  path_symm h := hφ.path_symm (hψ.path_symm h)

/-- The image of a coloured graph under a homeomorphism of the surface. -/
abbrev mapGraph {U U' : Set S} {φ : S ≃ₜ S} (hφ : IsSurfaceAut σ φ) (hU : MapsTo φ U U')
    (G : ColouredGraph C σ U) : ColouredGraph C σ U' where
  toGraphData := mapData φ G.toGraphData
  vertex_injective := φ.injective.comp G.vertex_injective
  vertex_mem v := hU (G.vertex_mem v)
  isPLPath e := hφ.path (G.isPLPath e)
  edge_zero e := congrArg φ (G.edge_zero e)
  edge_one e := congrArg φ (G.edge_one e)
  edge_injOn e := φ.injective.comp_injOn (G.edge_injOn e)
  edge_mem e t ht := ⟨hU (G.edge_mem e t ht).1, fun ⟨v, hv⟩ =>
    (G.edge_mem e t ht).2 ⟨v, φ.injective hv⟩⟩
  edge_disjoint e e' hne t ht t' ht' h := G.edge_disjoint e e' hne t ht t' ht' (φ.injective h)
  nodup_halfEdges := G.nodup_halfEdges
  mem_halfEdges := G.mem_halfEdges
  star v :=
    let ⟨h, hh, hs⟩ := G.star v
    ⟨φ ∘ h, (hφ.disc hh).mono (Set.mapsTo_iff_image_subset.1 hU), IsStar.mapData φ.injective hs⟩

/-- A map of the plane read as a chart on the open convex set `O`: it is injective there, with
open image, and every positively framed parallelogram in `O` is a disc of the surface. -/
structure IsPlaneChart (σ : SurfaceOrientation S) (Ψ : ℂ → S) (O : Set ℂ) : Prop where
  isOpen : IsOpen O
  convex : Convex ℝ O
  injOn : InjOn Ψ O
  isOpen_image : IsOpen (Ψ '' O)
  disc : ∀ A : ℂ →ᵃ[ℝ] ℂ, 0 < LinearMap.det A.linear → A '' unitSquare ⊆ O →
    IsEmbeddedDisc σ (Ψ '' O) (Ψ ∘ A)

end BordismPresentation.StringNets
