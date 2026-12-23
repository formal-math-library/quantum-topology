import Canon.Lemmas.BordismPresentation.StringNet.Normal.Realise.Slides
import Canon.Lemmas.StringNet.Decoration

/-!
# Isomorphic colours of the edges of a graph

The colours of the inner edges of a graph may be replaced by isomorphic ones, if the colours of the
vertices are carried along: local functions do not see the difference.

## Main definitions and results

* `BordismPresentation.StringNets.endsIso`: the isomorphism of the words at a vertex that
  isomorphisms of the colours of the edges give.
* `BordismPresentation.StringNets.IsLocalIn.recolourAll_eq`: a local function has one value at the
  two graphs.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous Set Topology
open _root_.BordismPresentation.StringNet
open _root_.StringNet (signed mixed toSource toTarget signedIso)
open scoped Manifold

universe w z s v u

section Words

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {n : ℕ}
  {col col' : Fin n → C} (ε : ∀ e, col e ≅ col' e)

/-- Isomorphisms of the colours of the edges give one of the word of signed colours of the
half-edges at a vertex. -/
def endsIso : ∀ H : List (Fin n × Bool),
    lineObj (H.map fun a => (col a.1, a.2)) ≅ lineObj (H.map fun a => (col' a.1, a.2))
  | [] => Iso.refl _
  | a :: H => signedIso a.2 (ε a.1) ⊗ᵢ endsIso H

/-- The isomorphism of the words as a product over the half-edges. -/
theorem listMap_heq_endsIso : ∀ H : List (Fin n × Bool),
    HEq (listMap (fun a : Fin n × Bool => (signedIso a.2 (ε a.1)).hom) H) (endsIso ε H).hom
  | [] => HEq.rfl
  | _ :: H => tensorHom_heq rfl rfl (halfEdges_lineObj col H) (halfEdges_lineObj col' H) HEq.rfl
      (listMap_heq_endsIso H)

end Words

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S : Type s}
  [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {U : Set S} {M : Type w} {k : Type z} [Ring k] [Preadditive C]
  [Linear k C] [PivotalCategoryB C] [T2Space S] {W : Set S} [AddCommGroup M] [Module k M]
  {F : ColouredGraph C σ U → M}

/-- **Isomorphic colours of the inner edges.** A local function has one value at a graph and at the
graph with isomorphic colours of the edges, where the isomorphisms act on the colours of the
vertices, if those that are not identities belong to edges with straight stretches everywhere. -/
theorem IsLocalIn.recolourAll_eq (hF : IsLocalIn k W F) (hW : W ⊆ U) (G : ColouredGraph C σ U)
    {col col' : Fin G.numEdges → C} (ε : ∀ e, col e ≅ col' e)
    (c : ∀ v, 𝟙_ C ⟶ lineObj ((G.halfEdges v).map fun a => (col a.1, a.2)))
    (h : ∀ e, (∃ he : col e = col' e, ε e = eqToIso he) ∨
      (W ∈ 𝓝[U] G.vertex (G.source e) ∧ W ∈ 𝓝[U] G.vertex (G.target e) ∧
        ∀ τ ∈ Ioo (0 : ℝ) 1, ∃ (g : ℂ → S) (a b : ℝ), IsEmbeddedDisc σ W g ∧
          IsStraightStretch G.toGraphData g e a b ∧ τ ∈ Ioo a b)) :
    F (recolourAll G col c) =
      F (recolourAll G col' fun v => c v ≫ (endsIso ε (G.halfEdges v)).hom) := by
  classical
  have hs : Slides F G fun e => (ε e).hom := hF.slides hW
    (Finset.univ.filter fun e => W ∈ 𝓝[U] G.vertex (G.source e) ∧ W ∈ 𝓝[U] G.vertex (G.target e) ∧
      ∀ τ ∈ Ioo (0 : ℝ) 1, ∃ (g : ℂ → S) (a b : ℝ), IsEmbeddedDisc σ W g ∧
        IsStraightStretch G.toGraphData g e a b ∧ τ ∈ Ioo a b)
    (fun e he => (Finset.mem_filter.1 he).2) _ fun e he => by
      obtain ⟨h1, h2⟩ := (h e).resolve_right fun h' =>
        he (Finset.mem_filter.2 ⟨Finset.mem_univ e, h'⟩)
      exact ⟨h1, congrArg Iso.hom h2⟩
  let μ : ∀ a : Fin G.numEdges × Bool, signed a.2 (col a.1) ⟶ mixed a.2 (col a.1) (col' a.1)
    | (_, true) => 𝟙 _
    | (e, false) => ((ε e).inv)ᘁ
  have h1 : ∀ a, μ a ≫ toSource a.2 (ε a.1).hom = 𝟙 _
    | (_, true) => Category.id_comp _
    | (e, false) => by
      refine (comp_rightAdjointMate ..).symm.trans ?_
      rw [Iso.hom_inv_id, rightAdjointMate_id]
      rfl
  have h2 : ∀ a, μ a ≫ toTarget a.2 (ε a.1).hom = (signedIso a.2 (ε a.1)).hom
    | (_, true) => Category.id_comp _
    | (_, false) => Category.comp_id _
  have key := hs fun v => (c v ≫ eqToHom (halfEdges_lineObj col _).symm) ≫ listMap μ _
  simp only [comp_listMap_comp h1, comp_listMap_comp h2] at key
  refine Eq.trans ?_ (key.trans ?_)
  · congr 2
    funext v
    rw [listMap_id]
    simp
  · congr 2
    funext v
    rw [(conj_eqToHom_iff_heq' _ _ (halfEdges_lineObj col _).symm (halfEdges_lineObj col' _)).2
      (listMap_heq_endsIso ε (G.halfEdges v)).symm, Category.assoc]

end BordismPresentation.StringNets
