/-
The leaf between the two layers of a reference region as a morphism of the rest block.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.LegPictureExists
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.StairSquash
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Runs.LayerPictureOfStairs
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Stripped.Stairs
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Values.LayerPicture

/-!
# The leaf between two layers

At a large exponent the leaf between the two layers of a reference region, read in a scene of the
open book, has as value a morphism of the rest block conjugated by the weights of the two layers,
with a loop of each layer inserted: its picture in the ray frame is squashed onto levels, stripped
down to staircases and read as runs.

## Main results

* `FurtherProofs.Orbifold.eventually_exists_leafValue`: the leaf.
-/

open Set Filter Function Topology RibbonGraphB Manifold CategoryTheory MonoidalCategory DGGPR
open scoped Manifold ContDiff Topology
open DefectTQFT DefectTQFT.TetraSystem Autonomous
open FieldTheoryResults.Orbifold
open DefectTQFT.SurgeryHQFT.OpenBook DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Cell (BookShears BookChoices BookScene straightPoint centroid)
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (rowTable slots)
open SkeinStructure.GraphBasis (Model.bordism Model.surface Model.toSpace)

universe w v u

noncomputable section

namespace FurtherProofs.Orbifold

attribute [local instance] SpecialOrbifoldDatum.CrossingObject.monoidalCategory

variable {k : Type w} [Field k] {Cat : Type u} [Category.{v} Cat] [Preadditive Cat] [Linear k Cat]
  [MonoidalCategory Cat] [BraidedCategory Cat] [RightRigidCategory Cat]
  [MonoidalPreadditive Cat] [MonoidalLinear k Cat] {θ : 𝟭 Cat ≅ 𝟭 Cat}
  (D : SpecialOrbifoldDatum k θ)

/-- **The leaf between the two layers at the reference.** -/
theorem eventually_exists_leafValue (hθ : TensorCat.IsRibbon θ) (g : ℕ) :
    ∀ᶠ N in atTop, ∀ {δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)},
      (∀ x q, δ x q = referenceTriangle g N x q) →
      ∀ {hδ : IsRegionPattern g δ}
        {hK₀ : IsRegionChart (reference_le g) δ (referenceChart g N)}
        (A : RegionCollar hδ hK₀) (v : Fin A.system.card → Fin 4 → Fin 4 → ℕ),
      (∀ x c, v (layerTetrahedron hδ hK₀ x c) = layerExponent x c) →
      ∀ (G : CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface Cat))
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
      (F₀ : Figure Cat) (K' : Set (ℝ × ℝ × ℝ)),
      0 < μ ∧ t₀ < E₀.margin ∧
      BordismB.IsGluing (Model.bordism g) (BordismB.cylinder (atomSurface g).surface)
        X.toBordismB j₁ j₂ ∧
      X.graph.support = j₁ '' G.support ∪ j₂ '' G'.support ∧
      {z ∈ X.graph.figure.1 | z.1 ∉ range (j₁ ∘ (Model.bordism g).outEnd)} =
        (G.figure.map j₁).1 ∪ (G'.figure.map j₂).1 ∧
      X.graph.figure.2 = (G.figure.map j₁).2 ∪ (G'.figure.map j₂).2 ∧
      (∀ x, j₀ (j₁ x) = Model.toSpace g x) ∧ (∀ z, j₀ (j₂ z) = (bandMap hc z).1) ∧
      (∀ x ∈ (𝓡∂ (2 + 1)).interior X.toBordismB.carrier,
        j₀ x ∈ openRounded g ∧ κ₀ (lensPlace (referenceChart g N) t₀ E₀.margin (j₀ x)) = x) ∧
      (∀ p ∈ lensPlace (referenceChart g N) t₀ E₀.margin '' openRounded g,
        κ₀ p ∈ (𝓡∂ (2 + 1)).interior X.toBordismB.carrier ∧
          lensPlace (referenceChart g N) t₀ E₀.margin (j₀ (κ₀ p)) = p) ∧
      (∀ m, (⟨X.toBordismB, X.graph, m⟩ : DecoratedCobordism DecoratedSurface.empty
        (lensSurface hδ hK₀ (inv_pos.2 (two_pos (α := ℝ))) D.T)).IsDiffeomorphic
          ⟨X.toBordismB, T', m⟩) ∧
      (∀ p, (∃ z ∈ F₀.1, z.1 = p) ∨ (∃ q ∈ F₀.2, ∃ x, q.1 x = p) →
        p ∈ lensPlace (referenceChart g N) t₀ E₀.margin '' openRounded g ∨ ∃ x : RegionIndex g,
          straightPoint p =
              centroid (slots (g + 2)) (rowTable (g + 2) (regionTri (reference_le g) x)) ∧
            p.2.2 ∈ ({t₀, E₀.margin} : Set ℝ)) ∧
      T'.figure = Figure.image (𝓡∂ (2 + 1)) κ₀
        (({z ∈ F₀.1 | z.1.2.2 ∈ Ioo t₀ E₀.margin}, F₀.2) : Figure Cat) ∧
      IsCompact K' ∧ LiesIn F₀ K' ∧
      (∀ p ∈ K', p ∈ lensPlace (referenceChart g N) t₀ E₀.margin '' openRounded g ∨
        ∃ x : RegionIndex g,
          straightPoint p =
              centroid (slots (g + 2)) (rowTable (g + 2) (regionTri (reference_le g) x)) ∧
            p.2.2 ∈ ({t₀, E₀.margin} : Set ℝ)) ∧
      ∀ sl : Fin g → Cat, ∃ D₀ : Diagram (blockBoundary D.T sl) (blockBoundary D.T sl),
        D₀.figure = F₀.map (seamBox E₀ t₀) ⊔ blockSlots sl ∧
        ∃ E : restBlock D (fun i => ((sl i)ᘁ : Cat)) ⟶ restBlock D (fun i => ((sl i)ᘁ : Cat)),
          regionValue hθ D.T sl D₀ = (restWord D sl).hom ≫
            ((blockWeight D (fun i => ((sl i)ᘁ : Cat)) 0 ≪≫
                blockWeight D (fun i => ((sl i)ᘁ : Cat)) 1).hom ≫
              restLoop D (fun i => ((sl i)ᘁ : Cat)) 0 (restLoop D (fun i => ((sl i)ᘁ : Cat)) 1 E) ≫
              (blockWeight D (fun i => ((sl i)ᘁ : Cat)) 0 ≪≫
                blockWeight D (fun i => ((sl i)ᘁ : Cat)) 1).inv) ≫ (restWord D sl).inv := by
  obtain ⟨w, hw₁, hw₂⟩ := ((eventually_exists_legPicture D hθ g).and
    (eventually_exists_stairPicture (C := Cat) (θ := θ) g (le_refl (1 : ℝ)))).exists
  obtain ⟨r, hr₁, hr₂⟩ := (hw₁.and hw₂).exists
  filter_upwards [hr₁] with N hN
  intro δ hδ' hδ hK₀ A v hv G G' hG'
  obtain ⟨w₀, s₀, slack, C₀, E₀, t₀, μ, c, hc, X, j₁, j₂, j₀, κ₀, T', F₀, K', h₁, h₂, h₃, h₄, h₅,
    h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄, h₁₅, h₁₆, hsl⟩ := hN hδ' A v hv G G' hG'
  refine ⟨w₀, s₀, slack, C₀, E₀, t₀, μ, c, hc, X, j₁, j₂, j₀, κ₀, T', F₀, K', h₁, h₂, h₃, h₄, h₅,
    h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄, h₁₅, h₁₆, fun sl => ?_⟩
  obtain ⟨D₀, hD₀, A', hA', E, R, hword, hval, hR, hR1, P, hK, hw, hr⟩ := hsl sl
  refine ⟨D₀, hD₀, ?_⟩
  obtain ⟨E₁, hv₁, S, η, hS⟩ := hr₂ hθ hA' E P hK hw hr
  obtain ⟨E₂, hv₂, S', hn, hs⟩ := exists_strippedStairs hθ hA' E₁ hR hR1 S hS
  obtain ⟨E₃, hv₃, z, X', hpic⟩ := exists_layerPicture D hθ hA' E₂ S' hn hs
  obtain ⟨M, hM⟩ := exists_leafValue_of_layerPicture D sl hθ hA' E₃ hword hpic
  have eA : A'.colWord.map TangleB.RibbonCat.signedObj = (regionWord D.T sl).map sweepObj := by
    have e := map_regionOrder D.T sl (zero_add g).le
    simp only [zero_add, Fin.eta] at e
    rw [hword, ← e, List.map_map, List.map_map]
    rfl
  refine ⟨M, ?_⟩
  rw [hval eA, ← hM eA, hv₃, hv₂, hv₁]

end FurtherProofs.Orbifold
