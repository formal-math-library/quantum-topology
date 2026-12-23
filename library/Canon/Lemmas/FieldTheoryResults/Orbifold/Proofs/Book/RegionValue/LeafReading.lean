/-
The graph of a leaf with the collar of a lens, read in the slab.
-/
import Canon.Lemmas.DGGPR.Operations.Gluing
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.BandReading
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.LensSurface

/-!
# A leaf in a lens

A graph in the model handlebody glued to a graph in a band that ends upright at the top of a lens
is a graph of a filling read as the rounded handlebody.  So it is, up to a diffeomorphism of this
filling, a diagram between the strands of the region.

## Main results

* `FieldTheoryResults.Orbifold.exists_leafDiagram`: the diagram.
-/

open Set Filter Function Topology RibbonGraphB Manifold CategoryTheory MonoidalCategory DGGPR
open scoped Manifold ContDiff Topology
open DefectTQFT.SurgeryHQFT.OpenBook DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Cell (BookShears BookChoices BookScene straightPoint centroid)
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (rowTable slots PageStrand)
open SkeinStructure.GraphBasis (Model.bordism Model.surface Model.toSpace Model.openSolid)
open Canon.StandardSurface (lift)
open Canon.HandlebodyProfile (edge)

universe v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {Cat : Type u} [Category.{v} Cat] [MonoidalCategory Cat] [RightRigidCategory Cat]
  {g : ℕ} {δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)} {h₀ : 1 + g ≤ g + 2}
  {K₀ : ℝ × ℝ × ℝ → ℂ} {n a : ℕ} {h : a + g ≤ n} {K : ℝ × ℝ × ℝ → ℂ}
  {w : List (Fin (n - 1) × Bool)} {s : BookShears w} {slack : ℝ} {C : BookChoices s slack}
  {mS : Set (MarkedPoint Cat (atomSurface g).surface)} {fS : mS.Finite}
  {iS : mS.InjOn MarkedPoint.pt}

/-- **A leaf in a lens.**  The graph of the leaf and the graph of the band glue to a graph in a
filling that is read by the handlebody and the band, and this graph is a diagram in the slab. -/
theorem exists_leafDiagram (hδ : IsRegionPattern g δ) (hK₀ : IsRegionChart h₀ δ K₀)
    (hK : IsRegionChart h δ K) {r : ℝ} (hr : 0 < r) (T : Cat) (E : BookScene C) {t₂ : ℝ}
    (ht : t₂ < E.margin) (colS : PageStrand n → Cat)
    (hcol : ∀ x, colS (.inl (regionTri h x)) = T)
    {W : BordismB (atomSurface g).surface (atomSurface g).surface} {b : W.carrier → ℝ × ℝ × ℝ}
    (hbi : Function.Injective b)
    (hb : ∀ x ∈ (𝓡∂ (2 + 1)).interior W.carrier,
      IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ b x ∧
        W.orientation.PreservesAt
          (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) b x)
    (hbr : b '' (W.outCollar '' {p | p.1.1 0 = 0})ᶜ = openRounded g \ Model.openSolid g)
    (hseam : ∀ᶠ u in 𝓝[≥] (0 : ℝ), ∀ y, b (W.inCollar (Manifold.halfLineMk u, y)) =
      SkeinStructure.GraphBasis.Model.bicollar g (u, y))
    {γ ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε)
    (htop : ∀ c v, (∀ᶠ v' in 𝓝 v, planeProfile g v' = edge) → ∀ u ∈ Ioo (0 : ℝ) ε,
      b (W.outCollar (Manifold.halfLineMk u, lift g c v)) =
        (v.1, v.2, if c then √edge - γ * u else γ * u - √edge))
    (G : CobordismGraph (S := DecoratedSurface.empty) (S' := ⟨atomSurface g, mS, fS, iS⟩)
      (Model.bordism g))
    (G' : CobordismGraph (S := ⟨atomSurface g, mS, fS, iS⟩) (S' := lensSurface hδ hK₀ hr T) W) :
    ∃ (X : DecoratedCobordism DecoratedSurface.empty (lensSurface hδ hK₀ hr T))
      (j₁ : (Model.bordism g).carrier → X.toBordismB.carrier)
      (j₂ : W.carrier → X.toBordismB.carrier) (j : X.toBordismB.carrier → ℝ × ℝ × ℝ)
      (κ : ℝ × ℝ × ℝ → X.toBordismB.carrier)
      (T' : CobordismGraph (S := DecoratedSurface.empty) (S' := lensSurface hδ hK₀ hr T)
        X.toBordismB)
      (Ed : Diagram (rowPoints colS (range (regionTri h))) (rowPoints colS (range (regionTri h))))
      (F₀ : Figure Cat),
      BordismB.IsGluing (Model.bordism g) W X.toBordismB j₁ j₂ ∧
      X.graph.support = j₁ '' G.support ∪ j₂ '' G'.support ∧
      {z ∈ X.graph.figure.1 | z.1 ∉ range (j₁ ∘ (Model.bordism g).outEnd)} =
        (G.figure.map j₁).1 ∪ (G'.figure.map j₂).1 ∧
      X.graph.figure.2 = (G.figure.map j₁).2 ∪ (G'.figure.map j₂).2 ∧
      (∀ x, j (j₁ x) = Model.toSpace g x) ∧ (∀ x, j (j₂ x) = b x) ∧
      (∀ x ∈ (𝓡∂ (2 + 1)).interior X.toBordismB.carrier,
        j x ∈ openRounded g ∧ κ (lensPlace K t₂ E.margin (j x)) = x) ∧
      (∀ p ∈ lensPlace K t₂ E.margin '' openRounded g,
        κ p ∈ (𝓡∂ (2 + 1)).interior X.toBordismB.carrier ∧
          lensPlace K t₂ E.margin (j (κ p)) = p) ∧
      (∀ m, (⟨X.toBordismB, X.graph, m⟩ : DecoratedCobordism DecoratedSurface.empty
        (lensSurface hδ hK₀ hr T)).IsDiffeomorphic ⟨X.toBordismB, T', m⟩) ∧
      Ed.support ∩ openCube ⊆ seamBox E t₂ '' (lensPlace K t₂ E.margin '' openRounded g) ∧
      F₀.map (seamBox E t₂) = Ed.figure ∧
      (∀ p, (∃ z ∈ F₀.1, z.1 = p) ∨ (∃ q ∈ F₀.2, ∃ x, q.1 x = p) →
        p ∈ lensPlace K t₂ E.margin '' openRounded g ∨ ∃ x : RegionIndex g,
          straightPoint p = centroid (slots n) (rowTable n (regionTri h x)) ∧
            p.2.2 ∈ ({t₂, E.margin} : Set ℝ)) ∧
      T'.figure = Figure.image (𝓡∂ (2 + 1)) κ
        (({z ∈ F₀.1 | z.1.2.2 ∈ Ioo t₂ E.margin}, F₀.2) : Figure Cat) := by
  obtain ⟨X, j₁, j₂, hg, hsupp, hfig₁, hfig₂, -⟩ := DecoratedCobordism.exists_isGluing
    (⟨Model.bordism g, G, 0⟩ : DecoratedCobordism DecoratedSurface.empty
      ⟨atomSurface g, mS, fS, iS⟩)
    (⟨W, G', 0⟩ : DecoratedCobordism ⟨atomSurface g, mS, fS, iS⟩ (lensSurface hδ hK₀ hr T))
  obtain ⟨j, hj, hji, hjr, hj₁, hj₂⟩ := exists_bandReading hg hbi hb hbr hseam
  obtain ⟨ε', hε', hend⟩ := hg.exists_outCollar
  obtain ⟨e, hsurj, hreach⟩ := exists_reachesMiddle hδ hK₀ hr hK T colS hcol
    (N := X.toBordismB) (j := j) hγ (lt_min hε hε') fun c v hv u hu => by
      have hu' : (Manifold.halfLineMk u).1 0 < ε' :=
        (Manifold.halfLineCoord_mk_of_nonneg hu.1.le).trans_lt (hu.2.trans_le (min_le_right _ _))
      rw [← hend (Manifold.halfLineMk u, lift g c v) hu', hj₂]
      exact htop c v hv u ⟨hu.1, hu.2.trans_le (min_le_left _ _)⟩
  obtain ⟨κ, T', Ed, F₀, hκj, hκ, hdiff, hEd, hF₀, hpts, hfig, -⟩ :=
    exists_lensDiagram hδ hK E ht colS hj hji hjr e hsurj hreach X.graph
  exact ⟨X, j₁, j₂, j, κ, T', Ed, F₀, hg, hsupp, hfig₁, hfig₂, hj₁, hj₂,
    fun x hx => ⟨hjr.subset (mem_image_of_mem j hx), hκj x hx⟩, hκ, hdiff, hEd, hF₀, hpts, hfig⟩

end FieldTheoryResults.Orbifold

end
