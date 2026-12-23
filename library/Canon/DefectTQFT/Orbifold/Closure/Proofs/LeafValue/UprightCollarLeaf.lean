/-
The leaf between the two layers of an upright separated position, as a diagram.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.UprightPosition
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Front.Model
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.LeafReference
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.UprightLeaf

/-!
# The upright leaf between the layers

In an upright separated position the coupons of the layers descend in every lens at the reference,
along every band, and those under the roofs lie in the lower part of space, which holds the
handlebody.  So the graph of a leaf with the collar of a region is a diagram between the strands of
the reference that shows the layers exactly: only a compact subset of the lower part is moved.

This file is a lemma library.

## Main definitions

* `FurtherProofs.Orbifold.lowerPart`: the lower part of space along a band.

## Main results

* `FurtherProofs.Orbifold.LayerSeparation.exists_uprightCollarLeaf`: the diagram.
-/

open Set Filter Function Topology RibbonGraphB Manifold CategoryTheory MonoidalCategory DGGPR
open DefectTQFT FieldTheoryResults.Orbifold
open scoped Manifold ContDiff Topology
open DefectTQFT.SurgeryHQFT.OpenBook DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Cell (BookShears BookChoices BookScene straightPoint centroid)
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (rowTable slots PageStrand)
open SkeinStructure.GraphBasis (Model.bordism Model.surface Model.toSpace Model.openSolid)
open Canon.HandlebodyProfile (edge)
open Canon.StandardSurface (sign)

universe w v u

noncomputable section

namespace FurtherProofs.Orbifold

variable {g N : ℕ} {δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)}
  {hδ : IsRegionPattern g δ} {hK : IsRegionChart (reference_le g) δ (referenceChart g N)}

/-! ### The lower part -/

/-- **The lower part of space**: the open rounded handlebody off the upper half of the band. -/
def lowerPart {m : ℝ} {c : ℝ → ℝ} (hc : IsBandLevel g m c) : Set (ℝ × ℝ × ℝ) :=
  openRounded g \ (fun z => (bandMap hc z).1) '' {z |
    1 / 2 ≤ ((BordismB.cylinderDiffeomorph (atomSurface g).surface z).1 : ℝ)}

theorem isOpen_lowerPart {m : ℝ} {c : ℝ → ℝ} (hc : IsBandLevel g m c) : IsOpen (lowerPart hc) :=
  (isOpen_openRounded g).sdiff ((((isClosed_le continuous_const (continuous_subtype_val.comp
    (BordismB.cylinderDiffeomorph (atomSurface g).surface).continuous.fst)).isCompact).image
      (continuous_subtype_val.comp (bandMap hc).continuous)).isClosed)

/-- A point of the band is in the lower part below one half only. -/
theorem bandMap_mem_lowerPart_iff {m : ℝ} {c : ℝ → ℝ} (hc : IsBandLevel g m c)
    (z : (BordismB.cylinder (atomSurface g).surface).carrier) :
    (bandMap hc z).1 ∈ lowerPart hc ↔
      ((BordismB.cylinderDiffeomorph (atomSurface g).surface z).1 : ℝ) < 1 / 2 := by
  refine ⟨fun h => not_le.1 fun hle => h.2 (mem_image_of_mem _ hle), fun h => ⟨?_, ?_⟩⟩
  · by_contra hn
    linarith [(bandMap_notMem_openRounded_iff hc z).1 hn]
  · rintro ⟨w, hw, e⟩
    obtain rfl : w = z := injective_bandMap hc (Subtype.ext e)
    exact absurd hw (not_le.2 h)

/-- The model handlebody off its end is in the lower part. -/
theorem toSpace_mem_lowerPart {m : ℝ} {c : ℝ → ℝ} (hc : IsBandLevel g m c)
    {w : (Model.bordism g).carrier}
    (hw : w ∈ (𝓡∂ (2 + 1)).interior (Model.bordism g).carrier) :
    Model.toSpace g w ∈ lowerPart hc := by
  have hs : Model.toSpace g w ∈ Model.openSolid g := toSpace_mem_openSolid g fun h => by
    refine disjoint_left.1 (𝓡∂ (2 + 1)).disjoint_interior_boundary hw ?_
    rw [(Model.bordism g).boundary_eq]
    exact .inr h
  refine ⟨openSolid_subset_openRounded g hs, ?_⟩
  rintro ⟨z, -, e⟩
  exact (range_bandMap hc).subset (mem_range_self z) (mem_of_eq_of_mem e hs)

section Graph

variable {Cat : Type u} [Category.{v} Cat] [MonoidalCategory Cat] [RightRigidCategory Cat]
  {S S' : DecoratedSurface Cat} {W : BordismB S.surface S'.surface}

/-- The coupons of a graph are inside. -/
theorem coupon_mem_interior (T : CobordismGraph (S := S) (S' := S') W) :
    ∀ q ∈ T.figure.2, ∀ x, q.1 x ∈ (𝓡∂ (2 + 1)).interior W.carrier := by
  intro q hq x
  obtain ⟨hne, w, ⟨cp, rfl⟩, -, σ, hσ, -⟩ := (T.mem_figure_snd_iff q).1 hq
  rw [hσ x]
  exact (isLocalDiffeomorphAt_chart T.isOpen_nhd (T.contMDiffOn_chart hne)
    (T.preservesAt_chart hne) (T.support_subset_nhd
      ⟨T.diagram.plaque_mem_support cp (σ x).2,
        T.diagram.plaque_mem_openCube cp _ (σ x).2⟩)).2

end Graph

/-! ### The position after the separation -/

variable {A : RegionCollar hδ hK} {Ks ε η r₀ d w₁ w₂ σ : ℝ} {P : LayerPosition A N Ks ε η r₀}

namespace LayerSeparation

variable (S : LayerSeparation P d w₁ w₂ σ)

/-- The separated position. -/
def map : (BordismB.cylinder (atomSurface g).surface).carrier ≃ₜ
    (BordismB.cylinder (atomSurface g).surface).carrier :=
  P.map.trans S.move.toHomeomorph

theorem map_boundary :
    S.map '' (𝓡∂ (2 + 1)).boundary (BordismB.cylinder (atomSurface g).surface).carrier =
      (𝓡∂ (2 + 1)).boundary (BordismB.cylinder (atomSurface g).surface).carrier := by
  show (S.move ∘ P.map) '' _ = _
  rw [image_comp, P.map_boundary]
  exact (image_congr S.move_boundary).trans (image_id' _)

theorem regular : ((doubleCollar hδ hK).map S.map S.map_boundary).IsRegular := by
  have hB : S.move.toHomeomorph '' (𝓡∂ (2 + 1)).boundary
      (BordismB.cylinder (atomSurface g).surface).carrier =
      (𝓡∂ (2 + 1)).boundary (BordismB.cylinder (atomSurface g).surface).carrier :=
    (image_congr S.move_boundary).trans (image_id' _)
  exact system_map_map P.map S.move.toHomeomorph P.map_boundary hB S.map_boundary ▸
    isRegular_map_bordismEquiv (ψ := S.move) S.move_collars (hB := hB) P.regular

/-- **The coupon of a layer descends in every lens along every band.** -/
theorem exists_descending_layerSquare (hN : ∀ x q, δ x q = referenceTriangle g N x q)
    (hflat : ∀ (x : RegionIndex g) (p : ℝ × ℝ × ℝ) (hp : DualModel.bary p ∈ stdSimplex ℝ (Fin 4)),
      (layerScreen (regionAbove x) p).1 = 0 → |(layerScreen (regionAbove x) p).2.1| ≤ 1 / 20 →
        ∀ᶠ u in 𝓝 (referenceTriangle g N x
          (stdSimplex.map (poleIdx (regionAbove x)).predAbove ⟨_, hp⟩)), planeProfile g u = edge)
    {μ : ℝ} {cl : ℝ → ℝ} (hc : IsBandLevel g μ cl) {t m : ℝ} (ht : t < m) (x : RegionIndex g)
    (c : Bool) :
    ∃ f : ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ f ∧ ∀ q ∈ unitSquare,
      f q = lensPlace (referenceChart g N) t m
        (bandMap hc (S.map ((doubleCollar hδ hK).plaque (layerTetrahedron hδ hK x c) q))).1 ∧
      f q ∈ lensPlace (referenceChart g N) t m '' openRounded g ∧
      Function.Injective (fderiv ℝ f q) ∧ (fderiv ℝ f q (0, 1)).2.2 < 0 := by
  set e := BordismB.cylinderDiffeomorph (atomSurface g).surface
  set lam := P.twistScale x
  set pos := layerPositive x c
  have h₀ : ((1 / 2, 1 / 2) : ℝ × ℝ) ∈ unitSquare := by
    constructor <;> exact ⟨by norm_num, by norm_num⟩
  set θ := S.threshold (e (P.map ((doubleCollar hδ hK).plaque (layerTetrahedron hδ hK x c)
    (1 / 2, 1 / 2)))).2
  obtain ⟨hf, hfd, -, hf0, hf1⟩ := S.height_smooth
    (e (P.map ((doubleCollar hδ hK).plaque (layerTetrahedron hδ hK x c) (1 / 2, 1 / 2)))).2
  have hθ : θ = 5 / 6 - d := S.layer_height x c _ h₀
  set a := lam * (outward x.isLeft * (3 * Real.sqrt 2 / 5)) with ha
  set b := lam * (outward x.isLeft * outward pos / 10) with hb
  have hlam : 0 < lam := P.twistScale_pos x
  -- the screen of a point of the coupon
  have hscreen : ∀ q ∈ unitSquare, ∃ p : ℝ × ℝ × ℝ, p ∈ DualModel.openTetrahedron ∧
      P.map ((doubleCollar hδ hK).plaque (layerTetrahedron hδ hK x c) q) =
        (doubleCollar hδ hK).chart (layerTetrahedron hδ hK x c) p ∧
      |a * (q.1 - 1 / 2)| ≤ 1 / 20 ∧
      |b * (q.2 - 1 / 2) + outward x.isLeft * Ks * a * (q.1 - 1 / 2)| ≤ 1 / 20 ∧
      layerScreen (regionAbove x) p = (0, a * (q.1 - 1 / 2),
        b * (q.2 - 1 / 2) + outward x.isLeft * Ks * a * (q.1 - 1 / 2)) := by
    intro q hq
    obtain ⟨p, hpe, hp, hmap⟩ := P.map_plaque x c hq
    have hq' := (doubleCollar hδ hK).plaque_coord_mem (layerTetrahedron hδ hK x c) hq
    rw [positive_layerTetrahedron] at hq'
    obtain ⟨P', W, hP, hW, hPb, hWb, hsc⟩ := P.twist_square x _ hq'
    have eP : P' = a * (q.1 - 1 / 2) := hP
    have eW : W = b * (q.2 - 1 / 2) + outward x.isLeft * Ks * a * (q.1 - 1 / 2) := by
      rw [hW, eP, hb]
      show lam * (outward x.isLeft / 10) * ((if pos then q.2 else 1 - q.2) - 1 / 2) + _ = _
      cases pos <;> simp [outward] <;> ring_nf
    exact ⟨p, hp, hmap, eP ▸ hPb, eW ▸ hWb, by rw [hpe, hsc, eP, eW]⟩
  obtain ⟨f, hfC, hfq⟩ := exists_descendingSquare x c hc hf hfd hf0 hf1 ht (a := a) (b := b)
    (e := outward x.isLeft * Ks * a)
    (mul_ne_zero hlam.ne' (mul_ne_zero (by cases x.isLeft <;> simp [outward])
      (by positivity)))
    (by
      rcases x with ⟨k, u⟩ | ⟨k, u⟩ <;> cases c <;>
        simp [hb, pos, layerPositive, outward, sign] <;> linarith)
    (fun q hq => (hscreen q hq).choose_spec.2.2.2.1)
  refine ⟨f, hfC, fun q hq => ?_⟩
  obtain ⟨p, hp, hmap, hPb, -, hsc⟩ := hscreen q hq
  obtain ⟨hfe, hinj, hneg⟩ := hfq q hq
  set z := S.map ((doubleCollar hδ hK).plaque (layerTetrahedron hδ hK x c) q)
  have hz : z = S.move ((doubleCollar hδ hK).chart (layerTetrahedron hδ hK x c) p) :=
    congrArg S.move hmap
  have hval : f q = lensPlace (referenceChart g N) t m (bandMap hc z).1 := by
    rw [lensPlace_layerChart hδ hK hN hc (TetraSystem.openTetrahedron_mem_stdSimplex hp)
      (z := z) (f := S.height θ) (by rw [hz, S.move_foot])
      (by rw [hz, S.move_height, ← hmap, S.layer_height x c q hq, hθ])
      (hflat x p _ (by rw [hsc]) (by rw [hsc]; exact hPb)) t m, hsc, hfe]
    obtain ⟨e₁, e₂⟩ := layerFoot_apply x (0, a * (q.1 - 1 / 2), 0)
    obtain ⟨e₁', e₂'⟩ := layerFoot_apply x (0, a * (q.1 - 1 / 2),
      b * (q.2 - 1 / 2) + outward x.isLeft * Ks * a * (q.1 - 1 / 2))
    exact Prod.ext (by linarith) (Prod.ext (by linarith) rfl)
  refine ⟨hval, hval ▸ mem_image_of_mem _ ?_, hinj, hneg⟩
  by_contra hn
  have h1 := (bandMap_notMem_openRounded_iff hc z).1 hn
  have hnb : P.map ((doubleCollar hδ hK).plaque (layerTetrahedron hδ hK x c) q) ∉
      (𝓡∂ (2 + 1)).boundary (BordismB.cylinder (atomSurface g).surface).carrier := fun hbd => by
    rw [← P.map_boundary] at hbd
    obtain ⟨w, hw, e'⟩ := hbd
    rw [P.map.injective e'] at hw
    exact disjoint_left.1 (𝓡∂ (2 + 1)).disjoint_interior_boundary
      ((doubleCollar hδ hK).plaque_mem_interior _ hq) hw
  have hzb : z ∈ (𝓡∂ (2 + 1)).boundary (BordismB.cylinder (atomSurface g).surface).carrier := by
    rw [show z = cylinderLevel (atomSurface g).surface (e z) from
      e.injective (SurfacePattern.cylinderDiffeomorph_level (S := (atomSurface g).surface) _).symm]
    exact (cylinderLevel_mem_boundary_iff _ _).2 (.inr h1)
  have hfix := S.move_boundary z hzb
  have e' : z = P.map ((doubleCollar hδ hK).plaque (layerTetrahedron hδ hK x c) q) :=
    S.move.injective hfix
  exact hnb (e' ▸ hzb)

/-! ### The leaf -/

variable {k : Type w} [Field k] {Cat : Type u} [Category.{v} Cat] [Preadditive Cat] [Linear k Cat]
  [MonoidalCategory Cat] [BraidedCategory Cat] [RightRigidCategory Cat]
  [MonoidalPreadditive Cat] [MonoidalLinear k Cat] {θ : 𝟭 Cat ≅ 𝟭 Cat}

/-- **The upright leaf between the layers.**  The graph of the leaf and the collar, in the
separated position up to a diffeomorphism of a compact subset of the lower part, is a diagram
between the strands of the reference in the slab of any scene. -/
theorem exists_uprightCollarLeaf (D : SpecialOrbifoldDatum k θ)
    (hN : ∀ x q, δ x q = referenceTriangle g N x q)
    (hflat : ∀ (x : RegionIndex g) (p : ℝ × ℝ × ℝ) (hp : DualModel.bary p ∈ stdSimplex ℝ (Fin 4)),
      (layerScreen (regionAbove x) p).1 = 0 → |(layerScreen (regionAbove x) p).2.1| ≤ 1 / 20 →
        ∀ᶠ u in 𝓝 (referenceTriangle g N x
          (stdSimplex.map (poleIdx (regionAbove x)).predAbove ⟨_, hp⟩)), planeProfile g u = edge)
    (v : Fin A.system.card → Fin 4 → Fin 4 → ℕ)
    (G : CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface Cat))
      (S' := halfDualSurface D (atomSurface g) A.triangulation) (Model.bordism g))
    (G' : CobordismGraph (S := halfDualSurface D (atomSurface g) A.triangulation)
      (S' := lensSurface hδ hK (inv_pos.2 (two_pos (α := ℝ))) D.T)
      (BordismB.cylinder (atomSurface g).surface))
    (hfig : G'.figure = (datumData D A.system v).innerFigure)
    {w₀ : List (Fin (g + 2 - 1) × Bool)} {s₀ : BookShears w₀} {slack : ℝ}
    {C₀ : BookChoices s₀ slack} (E₀ : BookScene C₀) {t₀ : ℝ} (ht₀ : t₀ < E₀.margin)
    {μ : ℝ} (hμ : 0 < μ) {cl : ℝ → ℝ} (hc : IsBandLevel g μ cl) :
    ∃ (G'' : CobordismGraph (S := halfDualSurface D (atomSurface g) A.triangulation)
        (S' := lensSurface hδ hK (inv_pos.2 (two_pos (α := ℝ))) D.T)
        (BordismB.cylinder (atomSurface g).surface))
      (X : DecoratedCobordism DecoratedSurface.empty
        (lensSurface hδ hK (inv_pos.2 (two_pos (α := ℝ))) D.T))
      (j₁ : (Model.bordism g).carrier → X.toBordismB.carrier)
      (j₂ : (BordismB.cylinder (atomSurface g).surface).carrier → X.toBordismB.carrier)
      (j₀ : X.toBordismB.carrier → ℝ × ℝ × ℝ) (κ₀ : ℝ × ℝ × ℝ → X.toBordismB.carrier)
      (T₁ T' : CobordismGraph (S := DecoratedSurface.empty)
        (S' := lensSurface hδ hK (inv_pos.2 (two_pos (α := ℝ))) D.T) X.toBordismB)
      (ψ : X.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ X.toBordismB.carrier)
      (Q : Set (ℝ × ℝ × ℝ)) (F₀ : Figure Cat) (K' : Set (ℝ × ℝ × ℝ)),
      G''.figure = (datumData D ((doubleCollar hδ hK).map S.map S.map_boundary) v).innerFigure ∧
      BordismB.IsGluing (Model.bordism g) (BordismB.cylinder (atomSurface g).surface)
        X.toBordismB j₁ j₂ ∧
      X.graph.support = j₁ '' G.support ∪ j₂ '' G'.support ∧
      {z ∈ X.graph.figure.1 | z.1 ∉ range (j₁ ∘ (Model.bordism g).outEnd)} =
        (G.figure.map j₁).1 ∪ (G'.figure.map j₂).1 ∧
      X.graph.figure.2 = (G.figure.map j₁).2 ∪ (G'.figure.map j₂).2 ∧
      (∀ x, j₀ (j₁ x) = Model.toSpace g x) ∧ (∀ z, j₀ (j₂ z) = (bandMap hc z).1) ∧
      (∀ x ∈ (𝓡∂ (2 + 1)).interior X.toBordismB.carrier,
        j₀ x ∈ openRounded g ∧
          κ₀ (lensPlace (referenceChart g N) t₀ E₀.margin (j₀ x)) = x) ∧
      (∀ p ∈ lensPlace (referenceChart g N) t₀ E₀.margin '' openRounded g,
        κ₀ p ∈ (𝓡∂ (2 + 1)).interior X.toBordismB.carrier ∧
          lensPlace (referenceChart g N) t₀ E₀.margin (j₀ (κ₀ p)) = p) ∧
      T₁.support = j₁ '' G.support ∪ j₂ '' G''.support ∧
      {z ∈ T₁.figure.1 | z.1 ∉ range (j₁ ∘ (Model.bordism g).outEnd)} =
        (G.figure.map j₁).1 ∪ (G''.figure.map j₂).1 ∧
      T₁.figure.2 = (G.figure.map j₁).2 ∪ (G''.figure.map j₂).2 ∧
      IsCompact Q ∧ Q ⊆ lowerPart hc ∧
      (∀ x, (x ∈ (𝓡∂ (2 + 1)).interior X.toBordismB.carrier → j₀ x ∉ Q) → ψ x = x) ∧
      T'.figure = T₁.figure.map ψ ∧
      (∀ m, (⟨X.toBordismB, X.graph, m⟩ : DecoratedCobordism DecoratedSurface.empty
        (lensSurface hδ hK (inv_pos.2 (two_pos (α := ℝ))) D.T)).IsDiffeomorphic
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
        ∃ x : RegionIndex g, straightPoint p =
            centroid (slots (g + 2)) (rowTable (g + 2) (regionTri (reference_le g) x)) ∧
          p.2.2 ∈ ({t₀, E₀.margin} : Set ℝ)) ∧
      ∀ sl : Fin g → Cat, ∃ D₀ : Diagram (blockBoundary D.T sl) (blockBoundary D.T sl),
        D₀.figure = F₀.map (seamBox E₀ t₀) ⊔ blockSlots sl := by
  classical
  obtain ⟨G'', hG'', hdiff⟩ := A.exists_layerGraph D v S.map S.map_boundary S.regular
    (fun y => (congrArg S.move (P.map_inEnd y)).trans (S.move_boundary _ (by
      rw [← A.map_boundary]
      exact mem_image_of_mem _ (BordismB.inEnd_mem_boundary _ y))))
    (fun y => (congrArg S.move (P.map_outEnd y)).trans (S.move_boundary _ (by
      rw [← A.map_boundary]
      exact mem_image_of_mem _ (BordismB.outEnd_mem_boundary _ y)))) hfig
  have hsplit : ∀ q ∈ G''.figure.2, (∀ x, (bandMap hc (q.1 x)).1 ∈ lowerPart hc) ∨
      (∀ x, (bandMap hc (q.1 x)).1 ∉ lowerPart hc) ∧ ∃ f : ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ f ∧
        (∀ x ∈ unitSquare,
          f x ∈ lensPlace (referenceChart g N) t₀ E₀.margin '' openRounded g ∧
            Function.Injective (fderiv ℝ f x) ∧ (fderiv ℝ f x (0, 1)).2.2 < 0) ∧
        IsSameCoupon (fun x => f x)
          fun x => lensPlace (referenceChart g N) t₀ E₀.margin (bandMap hc (q.1 x)).1 := by
    intro q hq
    rw [hG''] at hq
    simp only [TetraSystem.DualData.innerFigure, Prod.snd_sup, Prod.snd_iSup, sup_eq_union,
      iSup_eq_iUnion, mem_union, mem_iUnion, Figure.image, DualModel.crossFigure,
      mem_empty_iff_false, false_and, exists_false, ofPred_false, or_false] at hq
    obtain ⟨t, _, rfl, -, hs⟩ := hq
    have hplaque : ∀ p : unitSquare, ((doubleCollar hδ hK).map S.map S.map_boundary).chart t
        (DualModel.square ((p : ℝ × ℝ).1,
          if (doubleCollar hδ hK).positive t then (p : ℝ × ℝ).2 else 1 - (p : ℝ × ℝ).2)) =
        S.map ((doubleCollar hδ hK).plaque t p) := fun p =>
      (doubleCollar hδ hK).chart_map S.map S.map_boundary t _
    have hs' : IsSameCoupon (fun p : unitSquare => S.map ((doubleCollar hδ hK).plaque t p))
        q.1 := by
      convert hs using 1
      funext p
      exact (hplaque p).symm
    obtain ⟨σ, hσ, -⟩ := id hs'
    by_cases ht : IsCollarCore hδ hK t
    · refine .inl fun p => (bandMap_mem_lowerPart_iff hc _).2 ?_
      rw [hσ p]
      exact S.core_below t ht _ (σ p).2
    obtain ⟨x, c, rfl⟩ := exists_layerTetrahedron_eq hδ hK t ht
    refine .inr ⟨fun p => ?_, ?_⟩
    · rw [bandMap_mem_lowerPart_iff, not_lt, hσ p]
      exact (S.layer_above x c _ (σ p).2).le
    obtain ⟨f, hf, hfq⟩ := S.exists_descending_layerSquare hN hflat hc ht₀ x c
    refine ⟨f, hf, fun p hp => (hfq p hp).2, ?_⟩
    convert hs'.comp_left fun z => lensPlace (referenceChart g N) t₀ E₀.margin (bandMap hc z).1
      using 1
    · funext p
      exact (hfq p p.2).1
    · rfl
  obtain ⟨X, j₁, j₂, j, κ, T₁, T₂, ψ, Q, Ed, F₀, hg, hsupp, hfig₁, hfig₂, hj₁, hj₂, hj, hκ,
      hsupp', hfig₁', hfig₂', hQ, hQP, hψ, hT₂, hdiff', hEd, hF₀, hpts, hT₂fig⟩ :=
    exists_uprightLeaf hδ hK hK (inv_pos.2 (two_pos (α := ℝ))) D.T E₀ ht₀ (fun _ => D.T)
      (fun _ => rfl) hμ hc G G' G'' hdiff (isOpen_lowerPart hc) sdiff_subset
      (fun q hq p => toSpace_mem_lowerPart hc (coupon_mem_interior G q hq p)) hsplit
  obtain ⟨K', hK'c, hlies, hK', hD₀⟩ := exists_blockDiagram hK E₀ ht₀ D.T (fun _ => rfl) Ed hEd hF₀
  exact ⟨G'', X, j₁, j₂, j, κ, T₁, T₂, ψ, Q, F₀, K', hG'', hg, hsupp, hfig₁, hfig₂, hj₁, hj₂, hj,
    hκ, hsupp', hfig₁', hfig₂', hQ, hQP, hψ, hT₂, hdiff', hpts, hT₂fig, hK'c, hlies, hK', hD₀⟩

end LayerSeparation

end FurtherProofs.Orbifold

end
