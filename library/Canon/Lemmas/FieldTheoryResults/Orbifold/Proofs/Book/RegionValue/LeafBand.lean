/-
The graph of a leaf with the collar of a lens, through the band in space.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.LensBand
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.CollarGraph
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.LeafReading

/-!
# A leaf in the band in space

The band in space reads the cylinder over the surface as the rounded handlebody off the handlebody,
along the collar at the start and linearly over the flat part at the end.  So a graph in the model
handlebody glued to one in the cylinder that ends at the top of a lens is a diagram between the
strands of the region; in particular with the graph of the collar of the region.

## Main results

* `FieldTheoryResults.Orbifold.exists_leafDiagram_bandMap`: the diagram.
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

variable {g : ℕ}

/-- Off the top the band in space fills the open rounded handlebody off the open handlebody. -/
theorem image_bandMap_compl_top {m : ℝ} {c : ℝ → ℝ} (hc : IsBandLevel g m c) :
    (fun z => (bandMap hc z).1) ''
        ((BordismB.cylinder (atomSurface g).surface).outCollar '' {p | p.1.1 0 = 0})ᶜ =
      openRounded g \ Model.openSolid g := by
  set W := BordismB.cylinder (atomSurface g).surface
  have htop : ∀ z, z ∈ W.outCollar '' {p | p.1.1 0 = 0} ↔
      ((BordismB.cylinderDiffeomorph (atomSurface g).surface z).1 : ℝ) = 1 := fun z => by
    constructor
    · rintro ⟨⟨u, y⟩, hu, rfl⟩
      exact (BordismB.cylinderOutCollar_fst_eq_one_iff _).2 hu
    · intro hz
      refine ⟨(Manifold.halfLineMk 0, (BordismB.cylinderDiffeomorph _ z).2),
        Manifold.halfLineCoord_mk_of_nonneg le_rfl,
        (BordismB.cylinderDiffeomorph _).injective (Prod.ext (Subtype.ext ?_) rfl)⟩
      exact ((BordismB.cylinderOutCollar_fst_eq_one_iff _).2
        (Manifold.halfLineCoord_mk_of_nonneg le_rfl)).trans hz.symm
  ext p
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨not_not.1 fun h => hz ((htop z).2 ((bandMap_notMem_openRounded_iff hc z).1 h)), ?_⟩
    exact (range_bandMap hc).subset (mem_range_self z)
  · rintro ⟨hp, hn⟩
    obtain ⟨z, hz⟩ := (range_bandMap hc).symm.subset
      (show (⟨p, show p.2.2 ^ 2 ≤ planeProfile g (p.1, p.2.1) from le_of_lt hp⟩ :
        closedRounded g) ∈ {y : closedRounded g | y.1 ∉ _} from hn)
    refine ⟨z, fun h => (bandMap_notMem_openRounded_iff hc z).2 ((htop z).1 h) ?_,
      congrArg Subtype.val hz⟩
    rwa [hz]

variable {Cat : Type u} [Category.{v} Cat] [MonoidalCategory Cat] [RightRigidCategory Cat]
  {δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)} {h₀ : 1 + g ≤ g + 2}
  {K₀ : ℝ × ℝ × ℝ → ℂ} {n a : ℕ} {h : a + g ≤ n} {K : ℝ × ℝ × ℝ → ℂ}
  {w : List (Fin (n - 1) × Bool)} {s : BookShears w} {slack : ℝ} {C : BookChoices s slack}
  {mS : Set (MarkedPoint Cat (atomSurface g).surface)} {fS : mS.Finite}
  {iS : mS.InjOn MarkedPoint.pt}

/-- **A leaf in the band in space is a diagram between the strands of the region.** -/
theorem exists_leafDiagram_bandMap (hδ : IsRegionPattern g δ) (hK₀ : IsRegionChart h₀ δ K₀)
    (hK : IsRegionChart h δ K) {r : ℝ} (hr : 0 < r) (T : Cat) (E : BookScene C) {t₂ : ℝ}
    (ht : t₂ < E.margin) (colS : PageStrand n → Cat)
    (hcol : ∀ x, colS (.inl (regionTri h x)) = T) {m : ℝ} (hm : 0 < m) {c : ℝ → ℝ}
    (hc : IsBandLevel g m c)
    (G : CobordismGraph (S := DecoratedSurface.empty) (S' := ⟨atomSurface g, mS, fS, iS⟩)
      (Model.bordism g))
    (G' : CobordismGraph (S := ⟨atomSurface g, mS, fS, iS⟩) (S' := lensSurface hδ hK₀ hr T)
      (BordismB.cylinder (atomSurface g).surface)) :
    ∃ (X : DecoratedCobordism DecoratedSurface.empty (lensSurface hδ hK₀ hr T))
      (j₁ : (Model.bordism g).carrier → X.toBordismB.carrier)
      (j₂ : (BordismB.cylinder (atomSurface g).surface).carrier → X.toBordismB.carrier)
      (j : X.toBordismB.carrier → ℝ × ℝ × ℝ) (κ : ℝ × ℝ × ℝ → X.toBordismB.carrier)
      (T' : CobordismGraph (S := DecoratedSurface.empty) (S' := lensSurface hδ hK₀ hr T)
        X.toBordismB)
      (Ed : Diagram (rowPoints colS (range (regionTri h))) (rowPoints colS (range (regionTri h))))
      (F₀ : Figure Cat),
      BordismB.IsGluing (Model.bordism g) (BordismB.cylinder (atomSurface g).surface)
        X.toBordismB j₁ j₂ ∧
      X.graph.support = j₁ '' G.support ∪ j₂ '' G'.support ∧
      {z ∈ X.graph.figure.1 | z.1 ∉ range (j₁ ∘ (Model.bordism g).outEnd)} =
        (G.figure.map j₁).1 ∪ (G'.figure.map j₂).1 ∧
      X.graph.figure.2 = (G.figure.map j₁).2 ∪ (G'.figure.map j₂).2 ∧
      (∀ x, j (j₁ x) = Model.toSpace g x) ∧ (∀ x, j (j₂ x) = (bandMap hc x).1) ∧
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
  obtain ⟨ε, hε, htop⟩ : ∃ ε > (0 : ℝ), ∀ u ∈ Ico (0 : ℝ) ε, ∀ (b : Bool) (v : ℝ × ℝ),
      (∀ᶠ v' in 𝓝 v, planeProfile g v' = edge) →
        (bandMap hc ((BordismB.cylinder (atomSurface g).surface).outCollar
          (Manifold.halfLineMk u, lift g b v))).1 =
            (v.1, v.2, Canon.StandardSurface.sign b * (√edge - m * u)) := by
    obtain ⟨ε, hε, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 (eventually_bandMap_outCollar hc)
    exact ⟨ε, hε, fun u hu => hsub hu⟩
  refine exists_leafDiagram hδ hK₀ hK hr T E ht colS hcol
    (W := BordismB.cylinder (atomSurface g).surface) (b := fun z => (bandMap hc z).1)
    (fun x y e => injective_bandMap hc (Subtype.ext e))
    (fun x hx => regular_bandMap hc fun h => ?_) (image_bandMap_compl_top hc) ?_ hm hε
    (fun b v hv u hu => ?_) G G'
  · exact disjoint_left.1 (𝓡∂ (2 + 1)).disjoint_interior_boundary hx h
  · filter_upwards [eventually_bandMap_inCollar hc] with u hu y
    exact congrArg Subtype.val (hu y)
  · refine (htop u ⟨hu.1.le, hu.2⟩ b v hv).trans ?_
    cases b <;> simp [Canon.StandardSurface.sign]

end FieldTheoryResults.Orbifold

end
