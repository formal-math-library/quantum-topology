/-
The picture of two layers in the leaf of a reference region.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.LegPictures.Choices
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.LegPictures.OfFacts
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.UprightCoupon
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.UprightReading

/-!
# The picture of two layers in a leaf

For every small width about the places and every small radius of the turnings, at a large exponent
the leaf between the two layers of a reference region is the value of a diagram in the ray frame
whose figure is a picture of the two layers.

## Main results

* `FurtherProofs.Orbifold.eventually_exists_legPicture`: the picture.
-/

open Set Filter Function Topology RibbonGraphB Manifold CategoryTheory MonoidalCategory DGGPR
open scoped Manifold ContDiff Topology
open DefectTQFT Autonomous
open DefectTQFT.BookPicture (signedIso)
open FieldTheoryResults.Orbifold
open DefectTQFT.SurgeryHQFT.OpenBook DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Cell (BookShears BookChoices BookScene straightPoint centroid)
open DefectTQFT.SurgeryHQFT.OpenBook.Coordinates (openHexagon)
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (rowTable slots PageStrand restPath)
open SkeinStructure.GraphBasis (Model.bordism Model.surface Model.toSpace)
open Canon.HandlebodyProfile (edge)

universe w v u

noncomputable section

namespace FurtherProofs.Orbifold

attribute [local instance] SpecialOrbifoldDatum.CrossingObject.monoidalCategory

/-- A point of the rounded handlebody with its excess above `v` has such an excess at its page
place in the ray frame. -/
theorem hasExcess_of_rounded {g N : ℕ} {R : ℝ × ℝ → ℝ × ℝ} {y p : ℝ × ℝ × ℝ} {v : ℝ}
    (hp : p ∈ openRounded g) (hv : v < planeProfile g (p.1, p.2.1) - p.2.2 ^ 2)
    (hy : y = ((R (pagePlace (g + 2) (referenceChart g N p))).1,
      (R (pagePlace (g + 2) (referenceChart g N p))).2, 1 / 2 + p.2.2 / (2 * √edge))) :
    HasExcess R g N y (v ≤ ·) := by
  obtain ⟨hin, hle, -⟩ := referenceChart_excess (N := N) hp
  have he : (2 * √edge : ℝ) ≠ 0 := by positivity [Canon.HandlebodyProfile.edge_pos]
  refine ⟨_, hin, by rw [hy, sub_add_cancel], ?_⟩
  rw [hy]
  simp only [add_sub_cancel_left, mul_div_cancel₀ _ he]
  linarith

variable {k : Type w} [Field k] {Cat : Type u} [Category.{v} Cat] [Preadditive Cat] [Linear k Cat]
  [MonoidalCategory Cat] [BraidedCategory Cat] [RightRigidCategory Cat]
  [MonoidalPreadditive Cat] [MonoidalLinear k Cat] {θ : 𝟭 Cat ≅ 𝟭 Cat}
  (D : SpecialOrbifoldDatum k θ)

/-- **The picture of two layers in the leaf.** -/
theorem eventually_exists_legPicture (hθ : TensorCat.IsRibbon θ) (g : ℕ) :
    ∀ᶠ w in 𝓝[>] (0 : ℝ), ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ N in atTop,
      ∀ {δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)},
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
          straightPoint p = centroid (slots (g + 2))
            (rowTable (g + 2) (regionTri (reference_le g) x)) ∧
            p.2.2 ∈ ({t₀, E₀.margin} : Set ℝ)) ∧
      T'.figure = Figure.image (𝓡∂ (2 + 1)) κ₀
        (({z ∈ F₀.1 | z.1.2.2 ∈ Ioo t₀ E₀.margin}, F₀.2) : Figure Cat) ∧
      IsCompact K' ∧ LiesIn F₀ K' ∧
      (∀ p ∈ K', p ∈ lensPlace (referenceChart g N) t₀ E₀.margin '' openRounded g ∨
        ∃ x : RegionIndex g,
        straightPoint p = centroid (slots (g + 2))
          (rowTable (g + 2) (regionTri (reference_le g) x)) ∧
          p.2.2 ∈ ({t₀, E₀.margin} : Set ℝ)) ∧
      ∀ sl : Fin g → Cat, ∃ D₀ : Diagram (blockBoundary D.T sl) (blockBoundary D.T sl),
        D₀.figure = F₀.map (seamBox E₀ t₀) ⊔ blockSlots sl ∧
        ∃ (A' : Boundary Cat) (hA : A'.IsCentred) (E : Diagram A' A') (R : ℝ → ℝ × ℝ → ℝ × ℝ),
          A'.colWord = (regionOrder g).map (regionFactor D.T sl) ∧
          (∀ eA : A'.colWord.map TangleB.RibbonCat.signedObj =
              (regionWord D.T sl).map sweepObj,
            regionValue hθ D.T sl D₀ = (Boundary.evalObjIso A' ≪≫ signedIso sweepObj eA).inv ≫
              E.presentedVal hθ hA hA ≫ (Boundary.evalObjIso A' ≪≫ signedIso sweepObj eA).hom) ∧
          IsPlanePath fanDomain R ∧
          (∀ z ∈ openHexagon (g + 2), R 1 (pagePlace (g + 2) z) =
            ((pagePlace (g + 2) z).1, fanHeight (g + 2) (fanRay (g + 2) z))) ∧
          ∃ P : LegPicture E.figure D.T sl (R 1) N (fun x c => Arrow.mk (datumCoupon D
            (layerPositive x c) (layerExponent x c))),
            P.K = 1 ∧ P.room = w ∧ P.r = r := by
  obtain ⟨Pf, R, hPf, hR, hU⟩ := exists_rayLines g
  filter_upwards [eventually_exists_legFacts g hR.1 hR.2.2] with w hw
  filter_upwards [hw, self_mem_nhdsWithin] with r hw' hr
  filter_upwards [hw', eventually_flat_screen g, eventually_hasExcess_slot g]
    with N hfacts hflat hexc δ hN hδ hK₀ A v hv G G' hfig
  obtain ⟨ε, η, d, w₁, w₂, σ, P, S, μ, cl, hc, lev, p, q, η', fin, φ, hμ, hf⟩ := hfacts hN A
  have hfin : heightTime cl (1 / 2) < fin :=
    hf.lev_gt.trans ((hf.lev_lt.trans hf.p_lt).trans hf.q_lt)
  obtain ⟨w₀, s₀, slack, C₀, E₀, t₀, X, j₁, j₂, j₀, κ₀, T', F₀, K', ht₀, h₁, h₂, h₃, h₄, h₅, h₆,
      h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄, hsl⟩ :=
    exists_readBlock D hθ hN (hflat · · ·) A v hv G G' hfig S hμ hc hPf hR hU hfin hf.fin_lt
  refine ⟨w₀, s₀, slack, C₀, E₀, t₀, μ, cl, hc, X, j₁, j₂, j₀, κ₀, T', F₀, K', hμ, ht₀, h₁, h₂, h₃,
    h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄, fun sl => ?_⟩
  obtain ⟨D₀, hD₀, A', hA, E, Φ, hword, hval, hframe, hgerm, hstrand, hleg, hcross, hmem, hsrc,
    hbox⟩ := hsl sl
  have hreads : S.ReadsLayers (R 1) hc Φ E.figure D.T fin :=
    ⟨fun a t ht h₁ h₂ hT => hgerm _ (.inl ⟨a, t, ht, h₁, h₂, rfl⟩) hT,
      fun a t ht h₁ h₂ α hα β hβ m => hleg a t ht h₁ h₂ α β m hα hβ,
      fun a b hab ho h₁ h₂ α hα β hβ m => hcross a b hab ho h₁ h₂ α β m hα hβ⟩
  obtain ⟨Q, hQ⟩ := hf.exists_legPicture hr hreads sl
    (fun x c => Arrow.mk (datumCoupon D (layerPositive x c) (layerExponent x c))) hmem
    (fun x c a ha hT => (hgerm _ (.inr ⟨x, c, a, ha, rfl⟩) hT).self_of_nhds)
    (fun s T hT => ⟨(hstrand s T hT).1, (hstrand s T hT).2.1, (hstrand s T hT).2.2.1,
      (hstrand s T hT).2.2.2.1, (hstrand s T hT).2.2.2.2.1⟩)
    (fun k T hT => (hstrand (.inr k) T hT).2.2.2.2.2 k rfl)
    (fun k T hT => hexc hR.2.2 k T p hT)
    (fun z hz hzT => (hsrc z hz hzT).imp id (Or.imp
      (fun ⟨hb, _, hp, hex, _, he⟩ => ⟨hb, hasExcess_of_rounded hp hex he⟩)
      fun ⟨a, u, hu, h₁, h₂, he⟩ => ⟨a, u, hu, h₁, h₂, he,
        (congrArg (fun y : ℝ × ℝ × ℝ => y.2.2) he).trans
          ((hframe (S.move (P.legPlace a u)) h₂).2 0).1⟩))
    fun z hz => (hbox z hz).imp_left fun hl a =>
      let ⟨hb, _, hp, hex, _, he⟩ := hl a
      ⟨hb, hasExcess_of_rounded hp hex he⟩
  exact ⟨D₀, hD₀, A', hA, E, R, hword, hval, hR.1, hR.2.2, Q, hQ⟩

end FurtherProofs.Orbifold

end
