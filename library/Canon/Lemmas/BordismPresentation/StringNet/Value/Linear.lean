import Canon.Lemmas.BordismPresentation.StringNet.Value.Invariants
import Canon.Lemmas.BordismPresentation.StringNet.Words.Linear
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Values are linear in the colour of a vertex

Graphs that differ in the colour of one vertex have values by the same rules.  In a piece with
that vertex the value is a linear function of the colour; in a piece without it the value does not
depend on it.

## Main definitions

* `BordismPresentation.StringNets.recolour`: the data with another colour at one vertex.
* `BordismPresentation.StringNets.recolourGraph`: the coloured graph with that colour.

## Main results

* `BordismPresentation.StringNets.hasValue_recolour_of_notMem`: independence outside the piece.
* `BordismPresentation.StringNets.exists_linear_value`: linearity inside it.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Function
open _root_.BordismPresentation.StringNet
open scoped Manifold ComplexConjugate

universe w s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S : Type s}

/-- The graph data with the colour `a` at the vertex `v`. -/
abbrev recolour (G : GraphData C S) (v : Fin G.numVertices) (a : 𝟙_ C ⟶ lineObj (G.ends v)) :
    GraphData C S :=
  { G with vertexColour := update G.vertexColour v a }

theorem recolour_self (G : GraphData C S) (v : Fin G.numVertices) :
    recolour G v (G.vertexColour v) = G := by
  simp [recolour]

variable [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U U' : Set S}

/-- The coloured graph with the colour `a` at the vertex `v`. -/
abbrev recolourGraph (G : ColouredGraph C σ U) (v : Fin G.numVertices)
    (a : 𝟙_ C ⟶ lineObj (G.ends v)) : ColouredGraph C σ U where
  toGraphData := recolour G.toGraphData v a
  vertex_injective := G.vertex_injective
  vertex_mem := G.vertex_mem
  isPLPath := G.isPLPath
  edge_zero := G.edge_zero
  edge_one := G.edge_one
  edge_injOn := G.edge_injOn
  edge_mem := G.edge_mem
  edge_disjoint := G.edge_disjoint
  nodup_halfEdges := G.nodup_halfEdges
  mem_halfEdges := G.mem_halfEdges
  star := G.star

variable [PivotalCategoryB C] {h : ℂ → S} {Q : Set ℂ} {L : List (Leg C)}

omit [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] in
/-- **The value in a piece without the vertex does not depend on its colour.** -/
theorem hasValue_recolour_of_notMem {G : GraphData C S} {c : 𝟙_ C ⟶ legsObj L}
    (hv : HasValue G h Q L c) (v : Fin G.numVertices) (a : 𝟙_ C ⟶ lineObj (G.ends v))
    (hnot : G.vertex v ∉ h '' Q) : HasValue (recolour G v a) h Q L c := by
  induction hv with
  | empty hd => exact .empty hd
  | vertex w m he hs =>
    have hne : w ≠ v := fun e => hnot (e ▸ ⟨m, interior_subset hs.1, hs.2.2.2.1.symm⟩)
    have := HasValue.vertex (G := recolour G v a) w m he hs
    rwa [show (recolour G v a).vertexColour w = G.vertexColour w from update_of_ne hne _ _]
      at this
  | strand e p m q φ χ hm hp hq hj h1 h2 h3 h4 h5 h6 hon hsub hd =>
    exact .strand (G := recolour G v a) e p m q φ χ hm hp hq hj h1 h2 h3 h4 h5 h6 hon hsub hd
  | rotate _ ih => exact (ih hnot).rotate
  | cut n b h₁ h₂ hn hX hUW hord hex _ _ ih₁ ih₂ =>
    exact .cut n b h₁ h₂ hn hX hUW hord hex
      (ih₁ fun hm => hnot (image_mono inter_subset_left hm))
      (ih₂ fun hm => hnot (image_mono inter_subset_left hm))

variable {k : Type w} [Semiring k] [Preadditive C] [MonoidalPreadditive C] [Linear k C]
  [MonoidalLinear k C] [T2Space S]

/-- **The value in a piece with the vertex is linear in its colour.** -/
theorem exists_linear_value (G : ColouredGraph C σ U') (hd : IsEmbeddedDisc σ U h)
    {c : 𝟙_ C ⟶ legsObj L} (hv : HasValue G.toGraphData h Q L c) (v : Fin G.numVertices) :
    IsPiece Q → G.vertex v ∈ h '' Q →
      ∃ f : (𝟙_ C ⟶ lineObj (G.ends v)) →ₗ[k] (𝟙_ C ⟶ legsObj L),
        f (G.vertexColour v) = c ∧ ∀ a, HasValue (recolour G.toGraphData v a) h Q L (f a) := by
  induction hv with
  | empty hdis => exact fun _ hm => (disjoint_left.1 hdis (.inl ⟨v, rfl⟩) hm).elim
  | vertex w m he hs =>
    intro _ hm
    obtain rfl : v = w := hs.2.2.2.2.2.1 v hm
    refine ⟨Linear.rightComp k _ (castLine he), rfl, fun a => ?_⟩
    have := HasValue.vertex (G := recolour G.toGraphData v a) v m he hs
    rwa [show (recolour G.toGraphData v a).vertexColour v = a from update_self _ _ _] at this
  | strand e p m q φ χ _ _ _ _ _ _ _ _ _ _ _ _ hdis =>
    exact fun _ hm => (disjoint_left.1 hdis ⟨v, rfl⟩ hm).elim
  | @rotate Q x L c _ ih =>
    intro hQ hm
    obtain ⟨f, hfc, hf⟩ := ih hQ hm
    refine ⟨(Linear.rightComp k _ (castLine (by simp))).comp
      ({ toFun := rotateLine x.colour (L.map Leg.colour)
         map_add' := fun f g => by
           simp only [rotateLine_eq x.colour (L.map Leg.colour) _ rfl rfl]
           exact linePairing.turn_add _ _ _ _ _ _
         map_smul' := fun r f => by
           simp only [rotateLine_eq x.colour (L.map Leg.colour) _ rfl rfl, RingHom.id_apply]
           exact linePairing.turn_smul _ _ _ _ _ _ } ∘ₗ f), ?_, fun a => (hf a).rotate⟩
    simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, Linear.rightComp_apply, hfc]
  | @cut Q n b V X W L₁ L₂ c₁ c₂ h₁ h₂ hn hX hUW hord hex hv₁ hv₂ ih₁ ih₂ =>
    intro hQ hm
    obtain ⟨z, hz, hzv⟩ := hm
    have hinj : InjOn h Q := hd.injOn.mono hQ.subset
    rcases lt_trichotomy (conj n * z).re b with hlt | heq | hgt
    · have hnot : G.vertex v ∉ h '' (Q ∩ upperSide n b) := fun ⟨y, hy, hyv⟩ =>
        hlt.not_ge (hinj hy.1 hz (hyv.trans hzv.symm) ▸ hy.2)
      obtain ⟨f, hfc, hf⟩ := ih₁ (hQ.inter_lowerSide n b) ⟨z, ⟨hz, hlt.le⟩, hzv⟩
      refine ⟨(Linear.rightComp k _ (castLine (by simp))).comp
        ({ toFun := fun x => glueLines (V.map Leg.colour) (X.map Leg.colour) (W.map Leg.colour)
            (x ≫ castLine (by simp [h₁])) (c₂ ≫ castLine (by simp [h₂, Function.comp_def]))
           map_add' := fun f g => by rw [Preadditive.add_comp, glueLines_add_left]
           map_smul' := fun r f => by rw [Linear.smul_comp, glueLines_smul_left, RingHom.id_apply]
         } ∘ₗ f), ?_, fun a =>
        .cut n b h₁ h₂ hn hX hUW hord hex (hf a) (hasValue_recolour_of_notMem hv₂ v a hnot)⟩
      simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, Linear.rightComp_apply,
        hfc]
    · exact ((hasLegs_of_hasValue G hd hv₁ (hQ.inter_lowerSide n b)).vertex_ne z
        (mem_frontier_inter_lowerSide hn hz heq) v hzv.symm).elim
    · have hnot : G.vertex v ∉ h '' (Q ∩ lowerSide n b) := fun ⟨y, hy, hyv⟩ =>
        hgt.not_ge (hinj hy.1 hz (hyv.trans hzv.symm) ▸ hy.2)
      obtain ⟨f, hfc, hf⟩ := ih₂ (hQ.inter_upperSide n b) ⟨z, ⟨hz, hgt.le⟩, hzv⟩
      refine ⟨(Linear.rightComp k _ (castLine (by simp))).comp
        ({ toFun := fun x => glueLines (V.map Leg.colour) (X.map Leg.colour) (W.map Leg.colour)
            (c₁ ≫ castLine (by simp [h₁])) (x ≫ castLine (by simp [h₂, Function.comp_def]))
           map_add' := fun f g => by rw [Preadditive.add_comp, glueLines_add_right]
           map_smul' := fun r f => by
            rw [Linear.smul_comp, glueLines_smul_right, RingHom.id_apply]
         } ∘ₗ f), ?_, fun a =>
        .cut n b h₁ h₂ hn hX hUW hord hex (hasValue_recolour_of_notMem hv₁ v a hnot) (hf a)⟩
      simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, Linear.rightComp_apply,
        hfc]

end BordismPresentation.StringNets
