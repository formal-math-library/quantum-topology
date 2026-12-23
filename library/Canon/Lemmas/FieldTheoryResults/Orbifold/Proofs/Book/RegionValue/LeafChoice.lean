/-
The reference of a leaf with a collar and its readings in books.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Front.Model.Member
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.CollarGraph
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.LeafReference
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.DualGluing.HalfSurface

/-!
# The reference of a leaf

A reference of a leaf with the collar of a region and exponents on it consists of a scene of the
row of the reference, a figure in its slab that shows the leaf glued to the weighted collar, and
its diagrams with the lines over the slots.  Diagrams of the glued graphs give references, and one
reference gives the data of the leaf in every book.

## Main definitions

* `FieldTheoryResults.Orbifold.IsLeafReference`: a reference.

## Main results

* `FieldTheoryResults.Orbifold.exists_leafReference`: references from diagrams of the glued graphs.
* `FieldTheoryResults.Orbifold.IsLeafReference.exists_bookSide`: the leaf in every book.
* `FieldTheoryResults.Orbifold.IsLeafReference.exists_isCompact`: the compact part of the domain.
-/

open Set Filter Function Topology RibbonGraphB CategoryTheory MonoidalCategory DGGPR
open DefectTQFT DefectTQFT.MappingCylinder
open scoped Manifold ContDiff Topology
open DefectTQFT.SurgeryHQFT.OpenBook DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Cell (BookShears BookChoices BookScene straightPoint centroid
  straightDomain)
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (rowTable slots PageStrand)
open SkeinStructure.GraphBasis (Model.bordism Model.toSpace)

universe v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ) {g : ℕ}
  {δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)} {h₀ : 1 + g ≤ g + 2}
  {K₀ : ℝ × ℝ × ℝ → ℂ} {hδ : IsRegionPattern g δ} {hK₀ : IsRegionChart h₀ δ K₀}
  (A : RegionCollar hδ hK₀) (v : Fin A.system.card → Fin 4 → Fin 4 → ℕ)
  (G : CobordismGraph (S := DecoratedSurface.empty)
    (S' := D.dualSurface (atomSurface g) A.triangulation) (memberFilling g).toBordismB)
  {w : List (Fin (g + 2 - 1) × Bool)} {s : BookShears w} {slack : ℝ} {Ch : BookChoices s slack}

/-- **A reference of a leaf.**  In the slab from `t₀` of the scene `E₀` of the row of the
reference the figure `F₀` shows, along the band of one level, the graph of the leaf glued to the
weighted collar, and with the lines over the slots it is the figure of the diagrams `D₀`. -/
structure IsLeafReference (E₀ : BookScene Ch) (t₀ : ℝ) (F₀ : Figure C)
    (D₀ : ∀ sl : Fin g → C, Diagram (blockBoundary D.T sl) (blockBoundary D.T sl)) : Prop where
  lt : t₀ < E₀.margin
  figure : ∀ sl, (D₀ sl).figure = F₀.map (seamBox E₀ t₀) ⊔ blockSlots sl
  compact : ∃ K' : Set (ℝ × ℝ × ℝ), IsCompact K' ∧ LiesIn F₀ K' ∧
    ∀ p ∈ K', p ∈ lensPlace K₀ t₀ E₀.margin '' openRounded g ∨ ∃ x : RegionIndex g,
      straightPoint p = centroid (slots (g + 2)) (rowTable (g + 2) (regionTri h₀ x)) ∧
        p.2.2 ∈ ({t₀, E₀.margin} : Set ℝ)
  graph : ∃ (X : DecoratedCobordism DecoratedSurface.empty
      (lensSurface hδ hK₀ (inv_pos.2 (two_pos (α := ℝ))) D.T))
    (jl₁ : (Model.bordism g).carrier → X.toBordismB.carrier)
    (jl₂ : (BordismB.cylinder (atomSurface g).surface).carrier → X.toBordismB.carrier)
    (G₁ : CobordismGraph (S := DecoratedSurface.empty)
      (S' := halfDualSurface D (atomSurface g) A.triangulation) (Model.bordism g))
    (G' : CobordismGraph (S := halfDualSurface D (atomSurface g) A.triangulation)
      (S' := lensSurface hδ hK₀ (inv_pos.2 (two_pos (α := ℝ))) D.T)
      (BordismB.cylinder (atomSurface g).surface))
    (μ₀ : ℝ) (c₀ : ℝ → ℝ) (hc₀ : IsBandLevel g μ₀ c₀) (j₀ : X.toBordismB.carrier → ℝ × ℝ × ℝ)
    (κ₀ : ℝ × ℝ × ℝ → X.toBordismB.carrier)
    (T : CobordismGraph (S := DecoratedSurface.empty)
      (S' := lensSurface hδ hK₀ (inv_pos.2 (two_pos (α := ℝ))) D.T) X.toBordismB),
    0 < μ₀ ∧ G₁.figure = G.figure ∧ G'.figure = (datumData D A.system v).innerFigure ∧
      BordismB.IsGluing (Model.bordism g) (BordismB.cylinder (atomSurface g).surface)
        X.toBordismB jl₁ jl₂ ∧
      X.graph.support = jl₁ '' G₁.support ∪ jl₂ '' G'.support ∧
      {z ∈ X.graph.figure.1 | z.1 ∉ range (jl₁ ∘ (Model.bordism g).outEnd)} =
        (G₁.figure.map jl₁).1 ∪ (G'.figure.map jl₂).1 ∧
      X.graph.figure.2 = (G₁.figure.map jl₁).2 ∪ (G'.figure.map jl₂).2 ∧
      (∀ x, j₀ (jl₁ x) = Model.toSpace g x) ∧ (∀ z, j₀ (jl₂ z) = (bandMap hc₀ z).1) ∧
      (∀ x ∈ (𝓡∂ (2 + 1)).interior X.toBordismB.carrier,
        j₀ x ∈ openRounded g ∧ κ₀ (lensPlace K₀ t₀ E₀.margin (j₀ x)) = x) ∧
      (∀ p ∈ lensPlace K₀ t₀ E₀.margin '' openRounded g,
        κ₀ p ∈ (𝓡∂ (2 + 1)).interior X.toBordismB.carrier ∧
          lensPlace K₀ t₀ E₀.margin (j₀ (κ₀ p)) = p) ∧
      X.IsDiffeomorphic ⟨X.toBordismB, T, X.weight⟩ ∧
      T.figure = Figure.image (𝓡∂ (2 + 1)) κ₀
        (({z ∈ F₀.1 | z.1.2.2 ∈ Ioo t₀ E₀.margin}, F₀.2) : Figure C)

/-- **References from diagrams of the glued graphs**, with their properties `P`: the graph of the
leaf is taken between the surfaces with halved vectors, that of the collar ends at the lens. -/
theorem exists_leafReference
    {P : ∀ sl : Fin g → C, Diagram (blockBoundary D.T sl) (blockBoundary D.T sl) → Prop}
    (hvalue : ∀ (G₁ : CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface C))
        (S' := halfDualSurface D (atomSurface g) A.triangulation) (Model.bordism g))
      (G' : CobordismGraph (S := halfDualSurface D (atomSurface g) A.triangulation)
        (S' := lensSurface hδ hK₀ (inv_pos.2 (two_pos (α := ℝ))) D.T)
        (BordismB.cylinder (atomSurface g).surface)),
      G'.figure = (datumData D A.system v).innerFigure →
      ∃ (w₀ : List (Fin (g + 2 - 1) × Bool)) (s₀ : BookShears w₀) (slack : ℝ)
        (C₀ : BookChoices s₀ slack) (E₀ : BookScene C₀) (t₀ μ : ℝ) (c : ℝ → ℝ)
        (hc : IsBandLevel g μ c)
        (X : DecoratedCobordism DecoratedSurface.empty
          (lensSurface hδ hK₀ (inv_pos.2 (two_pos (α := ℝ))) D.T))
        (j₁ : (Model.bordism g).carrier → X.toBordismB.carrier)
        (j₂ : (BordismB.cylinder (atomSurface g).surface).carrier → X.toBordismB.carrier)
        (j₀ : X.toBordismB.carrier → ℝ × ℝ × ℝ) (κ₀ : ℝ × ℝ × ℝ → X.toBordismB.carrier)
        (T' : CobordismGraph (S := DecoratedSurface.empty)
          (S' := lensSurface hδ hK₀ (inv_pos.2 (two_pos (α := ℝ))) D.T) X.toBordismB)
        (F₀ : Figure C) (K' : Set (ℝ × ℝ × ℝ)),
        0 < μ ∧ t₀ < E₀.margin ∧
        BordismB.IsGluing (Model.bordism g) (BordismB.cylinder (atomSurface g).surface)
          X.toBordismB j₁ j₂ ∧
        X.graph.support = j₁ '' G₁.support ∪ j₂ '' G'.support ∧
        {z ∈ X.graph.figure.1 | z.1 ∉ range (j₁ ∘ (Model.bordism g).outEnd)} =
          (G₁.figure.map j₁).1 ∪ (G'.figure.map j₂).1 ∧
        X.graph.figure.2 = (G₁.figure.map j₁).2 ∪ (G'.figure.map j₂).2 ∧
        (∀ x, j₀ (j₁ x) = Model.toSpace g x) ∧ (∀ z, j₀ (j₂ z) = (bandMap hc z).1) ∧
        (∀ x ∈ (𝓡∂ (2 + 1)).interior X.toBordismB.carrier,
          j₀ x ∈ openRounded g ∧ κ₀ (lensPlace K₀ t₀ E₀.margin (j₀ x)) = x) ∧
        (∀ p ∈ lensPlace K₀ t₀ E₀.margin '' openRounded g,
          κ₀ p ∈ (𝓡∂ (2 + 1)).interior X.toBordismB.carrier ∧
            lensPlace K₀ t₀ E₀.margin (j₀ (κ₀ p)) = p) ∧
        (∀ m, (⟨X.toBordismB, X.graph, m⟩ : DecoratedCobordism DecoratedSurface.empty
          (lensSurface hδ hK₀ (inv_pos.2 (two_pos (α := ℝ))) D.T)).IsDiffeomorphic
            ⟨X.toBordismB, T', m⟩) ∧
        (∀ p, (∃ z ∈ F₀.1, z.1 = p) ∨ (∃ q ∈ F₀.2, ∃ x, q.1 x = p) →
          p ∈ lensPlace K₀ t₀ E₀.margin '' openRounded g ∨ ∃ x : RegionIndex g,
            straightPoint p = centroid (slots (g + 2)) (rowTable (g + 2) (regionTri h₀ x)) ∧
              p.2.2 ∈ ({t₀, E₀.margin} : Set ℝ)) ∧
        T'.figure = Figure.image (𝓡∂ (2 + 1)) κ₀
          (({z ∈ F₀.1 | z.1.2.2 ∈ Ioo t₀ E₀.margin}, F₀.2) : Figure C) ∧
        IsCompact K' ∧ LiesIn F₀ K' ∧
        (∀ p ∈ K', p ∈ lensPlace K₀ t₀ E₀.margin '' openRounded g ∨ ∃ x : RegionIndex g,
          straightPoint p = centroid (slots (g + 2)) (rowTable (g + 2) (regionTri h₀ x)) ∧
            p.2.2 ∈ ({t₀, E₀.margin} : Set ℝ)) ∧
        ∀ sl : Fin g → C, ∃ D₀ : Diagram (blockBoundary D.T sl) (blockBoundary D.T sl),
          D₀.figure = F₀.map (seamBox E₀ t₀) ⊔ blockSlots sl ∧ P sl D₀) :
    ∃ (w : List (Fin (g + 2 - 1) × Bool)) (s : BookShears w) (slack : ℝ)
      (Ch : BookChoices s slack) (E₀ : BookScene Ch) (t₀ : ℝ) (F₀ : Figure C)
      (D₀ : ∀ sl : Fin g → C, Diagram (blockBoundary D.T sl) (blockBoundary D.T sl)),
      IsLeafReference D A v G E₀ t₀ F₀ D₀ ∧ ∀ sl, P sl (D₀ sl) := by
  obtain ⟨G', hG'⟩ := A.exists_graph D v
  obtain ⟨w, s, slack, Ch, E₀, t₀, μ, c, hc, X, j₁, j₂, j₀, κ₀, T, F₀, K', hμ, ht, hg, hsupp, hf₁,
    hf₂, hj₁, hj₂, hj, hκ, hdiff, -, hfig, hK'c, hF₀, hK', hD⟩ := hvalue
      (reframeOut (⟨_, G, 0⟩ : DecoratedCobordism DecoratedSurface.empty
        (D.dualSurface (atomSurface g) A.triangulation))
        (halfDualSurface D (atomSurface g) A.triangulation).finite_marks
        (halfDualSurface D (atomSurface g) A.triangulation).injOn_pt
        (sameRays_halfDualSurface D (atomSurface g) A.triangulation).symm).graph G' hG'
  choose D₀ hD₀ using hD
  exact ⟨w, s, slack, Ch, E₀, t₀, F₀, D₀, ⟨ht, fun sl => (hD₀ sl).1, ⟨K', hK'c, hF₀, hK'⟩, X, j₁,
    j₂, _, G', μ, c, hc, j₀, κ₀, T, hμ, figure_reframeOut _ _ _ _, hG', hg, hsupp, hf₁, hf₂, hj₁,
    hj₂, hj, hκ, hdiff X.weight, hfig⟩, fun sl => (hD₀ sl).2⟩

namespace IsLeafReference

variable {D A v G} {E₀ : BookScene Ch} {t₀ : ℝ} {F₀ : Figure C}
  {D₀ : ∀ sl : Fin g → C, Diagram (blockBoundary D.T sl) (blockBoundary D.T sl)}
  (hR : IsLeafReference D A v G E₀ t₀ F₀ D₀)

include hR in
/-- The straight points of the moved figure stay in a compact part of the domain, whatever the
slab. -/
theorem exists_isCompact {n a : ℕ} {h : a + g ≤ n} {W : ℝ → ℂ × ℝ → ℂ}
    (hW : IsRegionMotion (h₀ := h₀) h δ K₀ W) :
    ∃ Zs : Set ℂ, IsCompact Zs ∧ Zs ⊆ straightDomain (slots n) ∧
      ∀ t₂ m, ∀ p, (∃ z ∈ (F₀.map (regionMove W t₀ E₀.margin t₂ m)).1, z.1 = p) ∨
          (∃ q ∈ (F₀.map (regionMove W t₀ E₀.margin t₂ m)).2, ∃ x, q.1 x = p) →
        straightPoint p ∈ Zs := by
  obtain ⟨K', hK'c, hF₀, hK'⟩ := hR.compact
  obtain ⟨Zs, hZc, hZd, hZ⟩ := hW.exists_isCompact_straightPoint hδ hK₀ hR.lt hK'c fun p hp =>
    (hK' p hp).imp_right fun ⟨x, hx, _⟩ => ⟨x, hx⟩
  refine ⟨Zs, hZc, hZd, fun t₂ m p hp => ?_⟩
  rcases hp with ⟨_, ⟨z, hz, rfl⟩, rfl⟩ | ⟨_, ⟨q, hq, rfl⟩, x, rfl⟩
  exacts [hZ t₂ m _ (hF₀.1 z hz), hZ t₂ m _ (hF₀.2 q hq x)]

include hR in
/-- **The leaf in every book.**  One gluing of the leaf to the weighted collar has, for every
motion to a region, band level and slab, a reading along the band with an inverse at the lens of
the region that takes the moved figure to a graph diffeomorphic to the glued one. -/
theorem exists_bookSide :
    ∃ (X : DecoratedCobordism DecoratedSurface.empty
        (lensSurface hδ hK₀ (inv_pos.2 (two_pos (α := ℝ))) D.T))
      (jl₁ : (Model.bordism g).carrier → X.toBordismB.carrier)
      (jl₂ : (BordismB.cylinder (atomSurface g).surface).carrier → X.toBordismB.carrier)
      (G₁ : CobordismGraph (S := DecoratedSurface.empty)
        (S' := halfDualSurface D (atomSurface g) A.triangulation) (Model.bordism g))
      (G' : CobordismGraph (S := halfDualSurface D (atomSurface g) A.triangulation)
        (S' := lensSurface hδ hK₀ (inv_pos.2 (two_pos (α := ℝ))) D.T)
        (BordismB.cylinder (atomSurface g).surface)),
      G₁.figure = G.figure ∧ G'.figure = (datumData D A.system v).innerFigure ∧
      BordismB.IsGluing (Model.bordism g) (BordismB.cylinder (atomSurface g).surface)
        X.toBordismB jl₁ jl₂ ∧
      X.graph.support = jl₁ '' G₁.support ∪ jl₂ '' G'.support ∧
      {z ∈ X.graph.figure.1 | z.1 ∉ range (jl₁ ∘ (Model.bordism g).outEnd)} =
        (G₁.figure.map jl₁).1 ∪ (G'.figure.map jl₂).1 ∧
      X.graph.figure.2 = (G₁.figure.map jl₁).2 ∪ (G'.figure.map jl₂).2 ∧
      ∀ {n a : ℕ} {h : a + g ≤ n} {W : ℝ → ℂ × ℝ → ℂ}, IsRegionMotion (h₀ := h₀) h δ K₀ W →
      ∀ {μ : ℝ}, 0 < μ → ∀ {c : ℝ → ℝ} (hc : IsBandLevel g μ c) {t₂ m : ℝ}, t₂ < m →
      ∃ (j : X.toBordismB.carrier → ℝ × ℝ × ℝ) (inv : ℝ × ℝ × ℝ → X.toBordismB.carrier)
        (T' : CobordismGraph (S := DecoratedSurface.empty)
          (S' := lensSurface hδ hK₀ (inv_pos.2 (two_pos (α := ℝ))) D.T) X.toBordismB),
        (∀ x, j (jl₁ x) = Model.toSpace g x) ∧ (∀ z, j (jl₂ z) = (bandMap hc z).1) ∧
        (∀ x ∈ (𝓡∂ (2 + 1)).interior X.toBordismB.carrier,
          IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ j x ∧
          X.toBordismB.orientation.PreservesAt
            (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) j x ∧
          j x ∈ openRounded g ∧ inv (lensPlace (fun p => W 1 (K₀ p, p.2.2)) t₂ m (j x)) = x) ∧
        (∀ p ∈ lensPlace (fun p => W 1 (K₀ p, p.2.2)) t₂ m '' openRounded g,
          inv p ∈ (𝓡∂ (2 + 1)).interior X.toBordismB.carrier ∧
            lensPlace (fun p => W 1 (K₀ p, p.2.2)) t₂ m (j (inv p)) = p) ∧
        X.IsDiffeomorphic ⟨X.toBordismB, T', X.weight⟩ ∧
        T'.figure = Figure.image (𝓡∂ (2 + 1)) inv
          (slabInterior t₂ m (F₀.map (regionMove W t₀ E₀.margin t₂ m))) ∧
        ∀ p, (∃ z ∈ (F₀.map (regionMove W t₀ E₀.margin t₂ m)).1, z.1 = p) ∨
            (∃ q ∈ (F₀.map (regionMove W t₀ E₀.margin t₂ m)).2, ∃ x, q.1 x = p) →
          p ∈ lensPlace (fun p => W 1 (K₀ p, p.2.2)) t₂ m '' openRounded g ∨ ∃ x : RegionIndex g,
            straightPoint p = centroid (slots n) (rowTable n (regionTri h x)) ∧
              p.2.2 ∈ ({t₂, m} : Set ℝ) := by
  obtain ⟨K', -, hF₀, hK'⟩ := hR.compact
  obtain ⟨X, jl₁, jl₂, G₁, G', μ₀, c₀, hc₀, j₀, κ₀, T, hμ₀, hG₁, hG', hg, hsupp, hf₁, hf₂, hj₁,
    hj₂, hj, hκ, hdiff, hfig⟩ := hR.graph
  refine ⟨X, jl₁, jl₂, G₁, G', hG₁, hG', hg, hsupp, hf₁, hf₂, fun hW μ hμ c hc t₂ m ht' => ?_⟩
  have hpts : ∀ p, (∃ z ∈ F₀.1, z.1 = p) ∨ (∃ q ∈ F₀.2, ∃ x, q.1 x = p) →
      p ∈ lensPlace K₀ t₀ E₀.margin '' openRounded g ∨ ∃ x : RegionIndex g,
        straightPoint p = centroid (slots (g + 2)) (rowTable (g + 2) (regionTri h₀ x)) ∧
          p.2.2 ∈ ({t₀, E₀.margin} : Set ℝ) := by
    rintro _ (⟨z, hz, rfl⟩ | ⟨q, hq, x, rfl⟩)
    exacts [hK' _ (hF₀.1 z hz), hK' _ (hF₀.2 q hq x)]
  obtain ⟨j, inv, T', hj₁', hj₂', hreg, hinv, hd, hfig', hpts'⟩ := hW.exists_leafAtLevel hδ hK₀ hg
    hμ₀ hc₀ hj₁ hj₂ hR.lt hj hκ T hpts hfig hμ hc ht'
  exact ⟨j, inv, T', hj₁', hj₂', hreg, hinv, hdiff.trans (hd X.weight), hfig', hpts'⟩

end IsLeafReference

end FieldTheoryResults.Orbifold

end
