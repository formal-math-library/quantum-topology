/-
The upright leaf in the slab with the parameters of the coupons of the layers.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Reading.BandFigure
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Reading.ExactSquares
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Reading.LayerPlaces

/-!
# The upright leaf with exact coupons

The diagram of an upright leaf in the slab can be given the squares of the layers as its coupons
over them.  Then its figure holds every member of the separated collar above one half with the
differential of the lens, and apart from them only points of the image of the lower part.

## Main results

* `FurtherProofs.Orbifold.LayerSeparation.exists_exactLeaf`: this figure.
-/

open Set Filter Function Topology RibbonGraphB Manifold CategoryTheory MonoidalCategory DGGPR
open DefectTQFT FieldTheoryResults.Orbifold
open DefectTQFT.SurgeryHQFT.OpenBook DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Cell (BookShears BookChoices BookScene straightPoint centroid)
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (rowTable slots)
open SkeinStructure.GraphBasis (Model.bordism Model.surface Model.toSpace)
open Canon.HandlebodyProfile (edge)
open scoped Manifold ContDiff Topology

universe w v u

noncomputable section

namespace FurtherProofs.Orbifold

/-- **What a diagram in the slab holds inside is in the lens.** -/
theorem lens_inside {Cat : Type u} [Category.{v} Cat] [MonoidalCategory Cat]
    [RightRigidCategory Cat] {g n : ℕ} {h : 1 + g ≤ n} {K : ℝ × ℝ × ℝ → ℂ}
    {w₀ : List (Fin (g + 2 - 1) × Bool)} {s₀ : BookShears w₀} {slack : ℝ}
    {C₀ : BookChoices s₀ slack} {E₀ : BookScene C₀} {t₀ : ℝ} (ht₀ : t₀ < E₀.margin)
    {F₀ : Figure Cat}
    (hpts : ∀ p, (∃ z ∈ F₀.1, z.1 = p) ∨ (∃ q ∈ F₀.2, ∃ x, q.1 x = p) →
      p ∈ lensPlace K t₀ E₀.margin '' openRounded g ∨ ∃ x : RegionIndex g,
        straightPoint p = centroid (slots n) (rowTable n (regionTri h x)) ∧
          p.2.2 ∈ ({t₀, E₀.margin} : Set ℝ))
    {T : Cat} {sl : Fin g → Cat} (D₀ : Diagram (blockBoundary T sl) (blockBoundary T sl))
    (hD₀ : D₀.figure = F₀.map (seamBox E₀ t₀) ⊔ blockSlots sl) :
    (∀ z ∈ F₀.1, z.1.2.2 ∈ Ioo t₀ E₀.margin → z.1 ∈ lensPlace K t₀ E₀.margin '' openRounded g) ∧
      ∀ w ∈ F₀.2, ∀ q, w.1 q ∈ lensPlace K t₀ E₀.margin '' openRounded g := by
  refine ⟨fun z hz ht => (hpts z.1 (Or.inl ⟨z, hz, rfl⟩)).resolve_right fun ⟨_, _, h⟩ => ?_,
    fun w hw q => ?_⟩
  · rcases h with h | h
    exacts [ht.1.ne' h, ht.2.ne h]
  obtain ⟨c, hcp⟩ : ∃ c, (seamBox E₀ t₀ ∘ w.1, w.2) =
      (unitSquare.domRestrict (D₀.plaque c), Arrow.mk (D₀.colouring.coupon c)) := by
    have h : (seamBox E₀ t₀ ∘ w.1, w.2) ∈ D₀.figure.2 := by
      rw [hD₀]
      exact Or.inl ⟨w, hw, rfl⟩
    obtain ⟨c, hc⟩ := h
    exact ⟨c, hc.symm⟩
  have hcube := (D₀.plaque_mem_openCube c q q.2).2
  rw [show D₀.plaque c q = seamBox E₀ t₀ (w.1 q) from
    (congrFun (congrArg Prod.fst hcp) q).symm] at hcube
  refine (hpts (w.1 q) (Or.inr ⟨w, hw, q, rfl⟩)).resolve_right fun ⟨_, _, ht⟩ => ?_
  simp only [seamBox, mem_Ioo] at hcube
  rcases ht with ht | ht <;> rw [ht] at hcube
  · rw [div_self (sub_pos.2 ht₀).ne'] at hcube
    exact lt_irrefl _ hcube.2
  · simp at hcube

namespace LayerSeparation

variable {g N : ℕ} {δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)}
  {hδ : IsRegionPattern g δ} {hK : IsRegionChart (reference_le g) δ (referenceChart g N)}
  {A : RegionCollar hδ hK} {Ks ε η r₀ d w₁ w₂ σ : ℝ} {P : LayerPosition A N Ks ε η r₀}
  (S : LayerSeparation P d w₁ w₂ σ)
  {k : Type w} [Field k] {Cat : Type u} [Category.{v} Cat] [Preadditive Cat] [Linear k Cat]
  [MonoidalCategory Cat] [BraidedCategory Cat] [RightRigidCategory Cat]
  [MonoidalPreadditive Cat] [MonoidalLinear k Cat] {θ : 𝟭 Cat ≅ 𝟭 Cat}

/-- **The upright leaf with exact coupons.** -/
theorem exists_exactLeaf (D : SpecialOrbifoldDatum k θ)
    (hN : ∀ x q, δ x q = referenceTriangle g N x q)
    (hflat : ∀ (x : RegionIndex g) (p : ℝ × ℝ × ℝ) (hp : DualModel.bary p ∈ stdSimplex ℝ (Fin 4)),
      (layerScreen (regionAbove x) p).1 = 0 → |(layerScreen (regionAbove x) p).2.1| ≤ 1 / 20 →
        ∀ᶠ u in 𝓝 (referenceTriangle g N x
          (stdSimplex.map (poleIdx (regionAbove x)).predAbove ⟨_, hp⟩)), planeProfile g u = edge)
    (v : Fin A.system.card → Fin 4 → Fin 4 → ℕ)
    (hv : ∀ x c, v (layerTetrahedron hδ hK x c) = layerExponent x c)
    (G : CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface Cat))
      (S' := halfDualSurface D (atomSurface g) A.triangulation) (Model.bordism g))
    (G' : CobordismGraph (S := halfDualSurface D (atomSurface g) A.triangulation)
      (S' := lensSurface hδ hK (inv_pos.2 (two_pos (α := ℝ))) D.T)
      (BordismB.cylinder (atomSurface g).surface))
    (hfig : G'.figure = (datumData D A.system v).innerFigure)
    {w₀ : List (Fin (g + 2 - 1) × Bool)} {s₀ : BookShears w₀} {slack : ℝ}
    {C₀ : BookChoices s₀ slack} (E₀ : BookScene C₀) {t₀ : ℝ} (ht₀ : t₀ < E₀.margin)
    {μ : ℝ} (hμ : 0 < μ) {cl : ℝ → ℝ} (hc : IsBandLevel g μ cl) :
    ∃ (X : DecoratedCobordism DecoratedSurface.empty
        (lensSurface hδ hK (inv_pos.2 (two_pos (α := ℝ))) D.T))
      (j₁ : (Model.bordism g).carrier → X.toBordismB.carrier)
      (j₂ : (BordismB.cylinder (atomSurface g).surface).carrier → X.toBordismB.carrier)
      (j₀ : X.toBordismB.carrier → ℝ × ℝ × ℝ) (κ₀ : ℝ × ℝ × ℝ → X.toBordismB.carrier)
      (T' : CobordismGraph (S := DecoratedSurface.empty)
        (S' := lensSurface hδ hK (inv_pos.2 (two_pos (α := ℝ))) D.T) X.toBordismB)
      (F₀ : Figure Cat) (K' : Set (ℝ × ℝ × ℝ))
      (f : RegionIndex g × Bool → ℝ × ℝ → ℝ × ℝ × ℝ),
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
      (∀ sl : Fin g → Cat, ∃ D₀ : Diagram (blockBoundary D.T sl) (blockBoundary D.T sl),
        D₀.figure = F₀.map (seamBox E₀ t₀) ⊔ blockSlots sl) ∧
      let B := fun z => lensPlace (referenceChart g N) t₀ E₀.margin (bandMap hc z).1
      (∀ s ∈ (datumData D ((doubleCollar hδ hK).map S.map S.map_boundary) v).innerFigure.1,
        1 / 2 ≤ ((BordismB.cylinderDiffeomorph (atomSurface g).surface s.1).1 : ℝ) →
        ((BordismB.cylinderDiffeomorph (atomSurface g).surface s.1).1 : ℝ) < 1 →
        ((B s.1, mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) B s.1 s.2.1,
          mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) B s.1 s.2.2.1, s.2.2.2) :
            (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × Cat) ∈ F₀.1) ∧
      (∀ a u, u ∈ Icc (0 : ℝ) 1 → 1 / 2 ≤ S.legHeight a u → S.legHeight a u < 1 →
        B (S.move (P.legPlace a u)) ∈ K') ∧
      (∀ x c, ∀ p ∈ unitSquare, f (x, c) p =
        B (S.move (P.map ((doubleCollar hδ hK).plaque (layerTetrahedron hδ hK x c) p)))) ∧
      (∀ x c, (unitSquare.domRestrict (f (x, c)),
        Arrow.mk (datumCoupon D (layerPositive x c) (layerExponent x c))) ∈ F₀.2) ∧
      (∀ z ∈ F₀.1, z.1.2.2 ∈ Ioo t₀ E₀.margin →
        z.1 ∈ lensPlace (referenceChart g N) t₀ E₀.margin '' lowerPart hc ∨
          ∃ a u, u ∈ Icc (0 : ℝ) 1 ∧ 1 / 2 ≤ S.legHeight a u ∧ S.legHeight a u < 1 ∧
            z.1 = B (S.move (P.legPlace a u))) ∧
      ∀ w ∈ F₀.2, (∀ q, w.1 q ∈ lensPlace (referenceChart g N) t₀ E₀.margin '' lowerPart hc) ∨
        ∃ x c, w = (unitSquare.domRestrict (f (x, c)),
          Arrow.mk (datumCoupon D (layerPositive x c) (layerExponent x c))) := by
  classical
  obtain ⟨G'', X, j₁, j₂, j₀, κ₀, T₁, T', ψ, Q, F₀, K', hG'', hg, hsupp, hX₁, hX₂, hj₁, hj₂, hκj,
      hκ, -, hT₁, hT₁', hQ, hQP, hψ, hT', hdiff, hpts, hT'fig, hK'c, hlies, hK', hD₀⟩ :=
    S.exists_uprightCollarLeaf D hN hflat v G G' hfig E₀ ht₀ hμ hc
  obtain ⟨f, hfC, hfq, hfsep⟩ := S.exists_layerSquares hN hflat hc ht₀
  obtain ⟨D₁, hD₁⟩ := hD₀ fun _ => D.T
  obtain ⟨hstr, hcpn⟩ := lens_inside ht₀ hpts D₁ hD₁
  set B := fun z => lensPlace (referenceChart g N) t₀ E₀.margin (bandMap hc z).1 with hB
  have hfig₁ : (T₁.figure.map ψ).1 = (Figure.image (𝓡∂ (2 + 1)) κ₀
      (({z ∈ F₀.1 | z.1.2.2 ∈ Ioo t₀ E₀.margin}, F₀.2) : Figure Cat)).1 := by
    rw [← hT', hT'fig]
  have hfig₂ : (T₁.figure.map ψ).2 = (Figure.image (𝓡∂ (2 + 1)) κ₀
      (({z ∈ F₀.1 | z.1.2.2 ∈ Ioo t₀ E₀.margin}, F₀.2) : Figure Cat)).2 := by
    rw [← hT', hT'fig]
  have hmemB : ∀ s ∈
      (datumData D ((doubleCollar hδ hK).map S.map S.map_boundary) v).innerFigure.1,
      1 / 2 ≤ ((BordismB.cylinderDiffeomorph (atomSurface g).surface s.1).1 : ℝ) →
      ((BordismB.cylinderDiffeomorph (atomSurface g).surface s.1).1 : ℝ) < 1 →
      ((B s.1, mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) B s.1 s.2.1,
        mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) B s.1 s.2.2.1, s.2.2.2) :
          (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × Cat) ∈ F₀.1 := by
    rintro ⟨w, v₁, v₂, col⟩ hs h₁ h₂
    exact (mem_bandFigure hg hc hK ht₀ hj₁ hj₂ hκj hκ hQ hQP hψ hT₁ hfig₁ hstr h₁ h₂
      (hG''.symm ▸ hs)).1
  -- coupons with a square of a layer are given its parameters
  have hsame : ∀ {w₀ : (unitSquare → ℝ × ℝ × ℝ) × Arrow Cat} {x c},
      IsSameCoupon (fun p : unitSquare => B (S.map ((doubleCollar hδ hK).plaque
        (layerTetrahedron hδ hK x c) p))) w₀.1 →
      exactSquare f w₀ = (unitSquare.domRestrict (f (x, c)), w₀.2) := fun {w₀ x c} hs =>
    exactSquare_eq hfsep (by
      convert hs using 1
      funext p
      exact (hfq (x, c) p p.2).1)
  refine ⟨X, j₁, j₂, j₀, κ₀, T', exactSquares f F₀, K', f, hg, hsupp, hX₁, hX₂, hj₁, hj₂, hκj,
    hκ, hdiff, fun p hp => ?_, ?_, hK'c, ⟨hlies.1, fun w hw q => ?_⟩, hK', fun sl => ?_, hmemB,
    fun a u hu h₁ h₂ => ?_, fun x c p hp => (hfq (x, c) p hp).1, fun x c => ?_,
    fun z hz ht => ?_, fun w hw => ?_⟩
  · rcases hp with h | ⟨w, ⟨w₀, hw₀, rfl⟩, q, rfl⟩
    · exact hpts p (Or.inl h)
    · obtain ⟨q', hq'⟩ := (exactSquare_same f w₀).2.range_eq.symm.subset (mem_range_self q)
      exact hpts _ (Or.inr ⟨w₀, hw₀, q', hq'⟩)
  · rw [hT'fig]
    refine Prod.ext rfl (Set.ext fun w => ⟨?_, ?_⟩)
    · rintro ⟨w₀, hw₀, hcol, hs⟩
      exact ⟨_, mem_image_of_mem _ hw₀, hcol.trans (exactSquare_same f w₀).1.symm,
        ((exactSquare_same f w₀).2.comp_left κ₀).trans hs⟩
    · rintro ⟨_, ⟨w₀, hw₀, rfl⟩, hcol, hs⟩
      exact ⟨w₀, hw₀, hcol.trans (exactSquare_same f w₀).1,
        ((exactSquare_same f w₀).2.symm.comp_left κ₀).trans hs⟩
  · obtain ⟨w₀, hw₀, rfl⟩ := hw
    obtain ⟨q', hq'⟩ := (exactSquare_same f w₀).2.range_eq.symm.subset (mem_range_self q)
    exact hq' ▸ hlies.2 w₀ hw₀ q'
  · obtain ⟨D₀, hD₀'⟩ := hD₀ sl
    exact exists_exactDiagram E₀ ht₀ hfC
      (fun i q hq => ⟨(hfq i q hq).2.2.1, (hfq i q hq).2.2.2⟩) D₀ hD₀'
  · exact S.legPlace_mem (W := B ⁻¹' K') (fun s hs h₁ h₂ => hlies.1 _ (hmemB s hs h₁ h₂)) a hu
      h₁ h₂
  · obtain ⟨w₀, hw₀, hcol, hs⟩ := exists_bandCoupon hc hj₂ hκ hQP hψ hT₁' hfig₂ hcpn
      (hG''.symm ▸ S.plaqueMember_mem D v hv x c) fun p => (S.layer_above x c _ p.2).le
    refine ⟨w₀, hw₀, ?_⟩
    rw [hsame hs, hcol]
  · rcases bandFigure_cases hg hc hj₁ hj₂ hκj hκ hQP hψ hT₁ hfig₁ hz ht (hstr z hz ht) with
      hl | ⟨s, hs, h₁, h₂, hsp⟩
    · exact .inl hl
    · obtain ⟨a, u, hu, hsu⟩ := S.member_cases D v (hG'' ▸ hs)
      rw [hsu] at h₁ h₂ hsp
      exact .inr ⟨a, u, hu, h₁, h₂, hsp.symm⟩
  · obtain ⟨w₀, hw₀, rfl⟩ := hw
    have hFC : ∀ q ∈ G''.figure.2,
        (∀ p, ((BordismB.cylinderDiffeomorph (atomSurface g).surface (q.1 p)).1 : ℝ) < 1 / 2) ∨
        ∀ p, 1 / 2 ≤ ((BordismB.cylinderDiffeomorph (atomSurface g).surface (q.1 p)).1 : ℝ) :=
      fun q hq => (S.coupon_cases D v hv (hG'' ▸ hq)).imp_right fun h p => (h.1 p).le
    rcases bandCoupon_cases hc hj₁ hj₂ hκ hQP hψ hT₁' hfig₂ (coupon_mem_interior G) hFC hw₀
      (hcpn w₀ hw₀) with hl | ⟨q, hq, hcol, hh, hs⟩
    · refine .inl fun p => ?_
      obtain ⟨p', hp'⟩ := (exactSquare_same f w₀).2.range_eq.symm.subset (mem_range_self p)
      exact hp' ▸ hl p'
    rcases S.coupon_cases D v hv (hG'' ▸ hq) with hlo | ⟨-, x, c, hcolq, hsm⟩
    · exact absurd (hh ⟨(0, 0), by simp [unitSquare]⟩) (not_le.2 (hlo _))
    refine .inr ⟨x, c, ?_⟩
    rw [hsame ((hsm.comp_left B).trans hs), hcol, hcolq]

end LayerSeparation

end FurtherProofs.Orbifold

end
