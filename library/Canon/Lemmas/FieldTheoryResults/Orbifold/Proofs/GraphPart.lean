/-
Parts of graphs in triangulated bordisms, and dual graphs made of parts.
-/
import Canon.Lemmas.DGGPR.Operations.Union
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.TriangulationPart

/-!
# Dual graphs made of parts

A graph of a part of a bordism, shrunk by a block, is a part of a graph of the whole when its
ribbons, coupons, colours and embedding are those of the whole graph there.  A graph all of whose
ribbons and coupons lie in two such parts, drawn from graphs dual to the two parts of a
triangulation, is dual to that triangulation.

## Main definitions

* `FieldTheoryResults.Orbifold.IsGraphPart`: a part of a graph in a bordism.

## Main results

* `FieldTheoryResults.Orbifold.isDualGraph_of_parts`: a graph made of two dual graphs is dual.
-/

open scoped Manifold ContDiff Topology
open CategoryTheory MonoidalCategory RibbonGraphB Set Function DGGPR DefectTQFT
open DefectTQFT.SpecialOrbifoldDatum

noncomputable section

universe w v u

namespace FieldTheoryResults.Orbifold

/-- The derivative of a function read through a block is its derivative at the image. -/
theorem fderiv_tube_apply {m : Block} (hm : m.det ≠ 0) {l l' : ℝ × ℝ × ℝ → ℝ} {w : ℝ × ℝ × ℝ}
    (h : (l' ∘ Block.tube fun _ => m) =ᶠ[𝓝 w] l) (v : ℝ × ℝ × ℝ) :
    fderiv ℝ l' (Block.tube (fun _ => m) w) (m.linTube v) = fderiv ℝ l w v := by
  rw [← h.fderiv_eq]
  by_cases hd : DifferentiableAt ℝ l' (Block.tube (fun _ => m) w)
  · rw [fderiv_comp w hd (Block.hasFDerivAt_tube_const m w).differentiableAt,
      ContinuousLinearMap.comp_apply, Block.fderiv_tube_const]
  · have hn : ¬ DifferentiableAt ℝ (l' ∘ Block.tube fun _ => m) w := fun hc => by
      refine hd ?_
      have hw : Block.tube (fun _ => m.inv) (Block.tube (fun _ => m) w) = w :=
        Block.tube_inv_tube (P := fun _ => m) (fun _ => hm) w
      have h1 := (hw.symm ▸ hc : DifferentiableAt ℝ (l' ∘ Block.tube fun _ => m)
        (Block.tube (fun _ => m.inv) (Block.tube (fun _ => m) w))).comp
          (Block.tube (fun _ => m) w)
          (Block.hasFDerivAt_tube_const m.inv (Block.tube (fun _ => m) w)).differentiableAt
      refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p => ?_)
      exact congrArg l' (Block.tube_tube_inv (P := fun _ => m) (fun _ => hm) p).symm
    simp [fderiv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hn]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}
  {D : SpecialOrbifoldDatum k θ} {S₁ S₁' S S' : BordismB.ExtendedSurface}
  {W₁ : BordismB S₁.surface S₁'.surface} {W : BordismB S.surface S'.surface}
  {τ₁ : OrderedTriangulation S₁.surface} {τ₁' : OrderedTriangulation S₁'.surface}
  {τ : OrderedTriangulation S.surface} {τ' : OrderedTriangulation S'.surface}

/-- The graph `G₁`, shrunk by the block `m` and carried by `f`, is the part of `G` with the
ribbons `ι` and the coupons `κ`. -/
structure IsGraphPart
    (G₁ : CobordismGraph (S := D.dualSurface S₁ τ₁) (S' := D.dualSurface S₁' τ₁') W₁)
    (G : CobordismGraph (S := D.dualSurface S τ) (S' := D.dualSurface S' τ') W)
    (f : W₁.carrier → W.carrier) (m : Block)
    (ι : Fin G₁.diagram.graph.ribbons → Fin G.diagram.graph.ribbons)
    (κ : Fin G₁.diagram.graph.coupons → Fin G.diagram.graph.coupons) : Prop where
  /-- The block is invertible. -/
  det_ne : m.det ≠ 0
  /-- The block keeps the square. -/
  app_mem : ∀ p ∈ openSquare, m.app p ∈ openSquare
  /-- The ribbons are the shrunk ribbons. -/
  strand : ∀ ρ, G.diagram.strand (ι ρ) = fun u => Block.tube (fun _ => m) (G₁.diagram.strand ρ u)
  /-- The framings are the shrunk framings. -/
  framing : ∀ ρ, G.diagram.framing (ι ρ) = fun u => m.linTube (G₁.diagram.framing ρ u)
  /-- The coupons are the shrunk coupons. -/
  plaque : ∀ c, G.diagram.plaque (κ c) = fun q => Block.tube (fun _ => m) (G₁.diagram.plaque c q)
  /-- The colours of the ribbons are kept. -/
  ribbon : ∀ ρ, G.diagram.colouring.ribbon (ι ρ) = G₁.diagram.colouring.ribbon ρ
  /-- The colours of the coupons are kept. -/
  coupon : ∀ c, Arrow.mk (G.diagram.colouring.coupon (κ c)) =
    Arrow.mk (G₁.diagram.colouring.coupon c)
  /-- The directions are kept. -/
  dir : ∀ ρ, G.diagram.graph.dir (ι ρ) = G₁.diagram.graph.dir ρ
  /-- The legs are kept. -/
  legs : ∀ c top, G.diagram.graph.legs (κ c) top =
    (G₁.diagram.graph.legs c top).map fun b => (ι b.1, b.2)
  /-- Only coupons of the part meet its ribbons. -/
  mem_range : ∀ ρ e c top, (ι ρ, e) ∈ G.diagram.graph.legs c top → c ∈ range κ
  /-- The embedding is that of the whole. -/
  chart : ∀ w ∈ G₁.nhd, (w.1, w.2.1) ∈ openSquare → Block.tube (fun _ => m) w ∈ G.nhd ∧
    ∀ h h₁, G.chart h (Block.tube (fun _ => m) w) = f (G₁.chart h₁ w)

namespace IsGraphPart

variable {t₁ : BordismTriangulation W₁ τ₁ τ₁'} {t : BordismTriangulation W τ τ'}
  {α : Fin t₁.toTriangulation.numVertices → Fin t.toTriangulation.numVertices}
  {f : W₁.carrier → W.carrier}
  {G₁ : CobordismGraph (S := D.dualSurface S₁ τ₁) (S' := D.dualSurface S₁' τ₁') W₁}
  {G : CobordismGraph (S := D.dualSurface S τ) (S' := D.dualSurface S' τ') W} {m : Block}
  {ι : Fin G₁.diagram.graph.ribbons → Fin G.diagram.graph.ribbons}
  {κ : Fin G₁.diagram.graph.coupons → Fin G.diagram.graph.coupons}
  (hP : IsPart t₁ t α f) (hG : IsGraphPart G₁ G f m ι κ)

include hG in
/-- The shrunk image of a point of the drawing is in the cube exactly when the point is. -/
theorem tube_mem_openCube_iff {w : ℝ × ℝ × ℝ} (hw : w ∈ G₁.diagram.support) :
    Block.tube (fun _ => m) w ∈ openCube ↔ w ∈ openCube :=
  ⟨fun h => ⟨G₁.diagram.fst_mem_openSquare_of_mem_support hw, h.2⟩,
    Block.tube_const_mem_openCube hG.app_mem⟩

include hP hG in
/-- The coordinates of a point of a part of the drawing. -/
theorem localCoord_tube (h : G.nhd.Nonempty) (h₁ : G₁.nhd.Nonempty) {w : ℝ × ℝ × ℝ}
    (hw : w ∈ G₁.nhd) (hsq : (w.1, w.2.1) ∈ openSquare) (s : t₁.toTriangulation.Simplex 3)
    (j : Fin 4) :
    D.localCoord t G h (hP.mapSimplex s) j (Block.tube (fun _ => m) w) =
      D.localCoord t₁ G₁ h₁ s j w := by
  rw [localCoord, localCoord, (hG.chart w hw hsq).2 h h₁, hP.vertex_mapSimplex,
    hP.coordinates_apply_vertex]

include hP hG in
/-- The coordinates near a point of a part of the drawing. -/
theorem localCoord_eventuallyEq (h : G.nhd.Nonempty) (h₁ : G₁.nhd.Nonempty) {w : ℝ × ℝ × ℝ}
    (hw : w ∈ G₁.nhd) (hsq : (w.1, w.2.1) ∈ openSquare) (s : t₁.toTriangulation.Simplex 3)
    (j : Fin 4) :
    (D.localCoord t G h (hP.mapSimplex s) j ∘ Block.tube fun _ => m) =ᶠ[𝓝 w]
      D.localCoord t₁ G₁ h₁ s j := by
  have ho : IsOpen {x : ℝ × ℝ × ℝ | (x.1, x.2.1) ∈ openSquare} :=
    (isOpen_Ioo.prod isOpen_Ioo).preimage
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  filter_upwards [(G₁.isOpen_nhd.inter ho).mem_nhds ⟨hw, hsq⟩] with x hx
  exact localCoord_tube hP hG h h₁ hx.1 hx.2 s j

include hP hG in
/-- The velocities of the coordinates at a point of a part of the drawing. -/
theorem coordVelocity_tube (h : G.nhd.Nonempty) (h₁ : G₁.nhd.Nonempty) {w : ℝ × ℝ × ℝ}
    (hw : w ∈ G₁.nhd) (hsq : (w.1, w.2.1) ∈ openSquare) (s : t₁.toTriangulation.Simplex 3)
    (v : ℝ × ℝ × ℝ) :
    coordVelocity (D.localCoord t G h (hP.mapSimplex s)) (Block.tube (fun _ => m) w)
        (m.linTube v) = coordVelocity (D.localCoord t₁ G₁ h₁ s) w v := by
  simp only [coordVelocity,
    fderiv_tube_apply hG.det_ne (localCoord_eventuallyEq hP hG h h₁ hw hsq s _)]

include hP in
/-- The colour of a coupon of a part. -/
theorem tetrahedronLabel_mapSimplex
    {owner₁ : t₁.toTriangulation.Simplex 1 → t₁.toTriangulation.Simplex 3}
    {owner : t.toTriangulation.Simplex 1 → t.toTriangulation.Simplex 3}
    (ho : ∀ e, owner (hP.mapSimplex e) = hP.mapSimplex (owner₁ e))
    (s : t₁.toTriangulation.Simplex 3) :
    D.tetrahedronLabel t owner (hP.mapSimplex s) = D.tetrahedronLabel t₁ owner₁ s := by
  have hψ : ∀ i j (h : i < j),
      psiExponent t owner (hP.mapSimplex s) i j h = psiExponent t₁ owner₁ s i j h := fun i j h => by
    unfold psiExponent
    rw [hP.edge_mapSimplex, ho]
    simp only [hP.mapSimplex_injective.eq_iff]
    split_ifs
    · exact hP.dualWeight_image _
    · rfl
  unfold tetrahedronLabel
  simp only [hψ, hP.sign_eq s (hP.mapSimplex s) rfl]

variable {ribbonAt₁ : Fin G₁.diagram.graph.ribbons ≃ t₁.toTriangulation.Simplex 2}
  {couponAt₁ : Fin G₁.diagram.graph.coupons ≃ t₁.toTriangulation.Simplex 3}
  {ribbonAt : Fin G.diagram.graph.ribbons ≃ t.toTriangulation.Simplex 2}
  {couponAt : Fin G.diagram.graph.coupons ≃ t.toTriangulation.Simplex 3}
  (hr : ∀ ρ, ribbonAt (ι ρ) = hP.mapSimplex (ribbonAt₁ ρ))
  (hc : ∀ c, couponAt (κ c) = hP.mapSimplex (couponAt₁ c))

include hG hr hc in
/-- The lines at a coupon of a part. -/
theorem legs_map
    (h₁ : ∀ c top, (G₁.diagram.graph.legs c top).map (fun b => ribbonAt₁ b.1) =
        (legFaces (t₁.sign (couponAt₁ c)) top).map (couponAt₁ c).face ∧
      ∀ b ∈ G₁.diagram.graph.legs c top, G₁.diagram.graph.upward b (!top) = true)
    (c : Fin G₁.diagram.graph.coupons) (top : Bool) :
    (G.diagram.graph.legs (κ c) top).map (fun b => ribbonAt b.1) =
        (legFaces (t.sign (couponAt (κ c))) top).map (couponAt (κ c)).face ∧
      ∀ b ∈ G.diagram.graph.legs (κ c) top, G.diagram.graph.upward b (!top) = true := by
  constructor
  · have hface : (hP.mapSimplex (couponAt₁ c)).face = hP.mapSimplex ∘ (couponAt₁ c).face :=
      funext fun i => hP.face_mapSimplex _ i
    rw [hG.legs, List.map_map, hc, hP.sign_eq _ (hP.mapSimplex (couponAt₁ c)) rfl, hface]
    exact ((List.map_congr_left fun b _ => hr b.1).trans List.map_map.symm).trans
      ((congrArg (List.map hP.mapSimplex) (h₁ c top).1).trans List.map_map)
  · intro b hb
    rw [hG.legs] at hb
    obtain ⟨b₀, hb₀, rfl⟩ := List.mem_map.1 hb
    have h := (h₁ c top).2 b₀ hb₀
    unfold RibbonGraphB.upward at h ⊢
    rw [hG.dir]
    exact h

include hG hc in
/-- A coupon of a part lies across its tetrahedron. -/
theorem isAcrossTetrahedron
    (h₁ : ∀ (h : G₁.nhd.Nonempty) (c), IsAcrossTetrahedron (t₁.sign (couponAt₁ c))
      fun i q => D.localCoord t₁ G₁ h (couponAt₁ c) i (G₁.diagram.plaque c q))
    (h : G.nhd.Nonempty) (c : Fin G₁.diagram.graph.coupons) :
    IsAcrossTetrahedron (t.sign (couponAt (κ c)))
      fun i q => D.localCoord t G h (couponAt (κ c)) i (G.diagram.plaque (κ c) q) := by
  intro q hq
  have hw : ∀ q ∈ unitSquare, G₁.diagram.plaque c q ∈ G₁.nhd := fun q hq =>
    G₁.support_subset_nhd
      ⟨G₁.diagram.plaque_mem_support c hq, G₁.diagram.plaque_mem_openCube c q hq⟩
  have hn : G₁.nhd.Nonempty := ⟨_, hw q hq⟩
  have hsq := (G₁.diagram.plaque_mem_openCube c q hq).1
  have he : ∀ i, (fun q => D.localCoord t G h (couponAt (κ c)) i (G.diagram.plaque (κ c) q))
      =ᶠ[𝓝 q] fun q => D.localCoord t₁ G₁ hn (couponAt₁ c) i (G₁.diagram.plaque c q) := by
    intro i
    rw [hc, hG.plaque]
    exact ((G₁.diagram.plaque_contDiff c).continuous.tendsto q).eventually
      (localCoord_eventuallyEq hP hG h hn (hw q hq) hsq (couponAt₁ c) i)
  obtain ⟨hpos, hd⟩ := h₁ hn c q hq
  refine ⟨fun i => lt_of_lt_of_eq (hpos i) (he i).eq_of_nhds.symm, fun z hz => ?_⟩
  simp only [Filter.EventuallyEq.fderiv_eq ((he 1).fun_add (he 2)),
    Filter.EventuallyEq.fderiv_eq ((he 0).fun_add (he 2))]
  rw [hc,
    hP.sign_eq _ (hP.mapSimplex (couponAt₁ c)) rfl]
  exact hd z hz

include hG hr in
/-- A ribbon of a part stays in the star of its triangle. -/
theorem strand_mem_star
    (h₁ : ∀ (h : G₁.nhd.Nonempty) (ρ), ∀ u ∈ Icc (0 : ℝ) 1, G₁.diagram.strand ρ u ∈ openCube →
      IsInStar (ribbonAt₁ ρ).1
          (coordinates t₁.toTriangulation (G₁.chart h (G₁.diagram.strand ρ u))) ∧
        ∃ s : t₁.toTriangulation.Simplex 3, (ribbonAt₁ ρ).1 ⊆ s.1 ∧
          G₁.chart h (G₁.diagram.strand ρ u) ∈ t₁.toTriangulation.simplex s.1)
    (h : G.nhd.Nonempty) (ρ : Fin G₁.diagram.graph.ribbons) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hcube : G.diagram.strand (ι ρ) u ∈ openCube) :
    IsInStar (ribbonAt (ι ρ)).1
        (coordinates t.toTriangulation (G.chart h (G.diagram.strand (ι ρ) u))) ∧
      ∃ s : t.toTriangulation.Simplex 3, (ribbonAt (ι ρ)).1 ⊆ s.1 ∧
        G.chart h (G.diagram.strand (ι ρ) u) ∈ t.toTriangulation.simplex s.1 := by
  simp only [hG.strand] at hcube ⊢
  have hs := G₁.diagram.strand_mem_support ρ hu
  have hc₁ := (tube_mem_openCube_iff hG hs).1 hcube
  have hn := G₁.support_subset_nhd ⟨hs, hc₁⟩
  obtain ⟨hstar, s, hsub, hmem⟩ := h₁ ⟨_, hn⟩ ρ u hu hc₁
  rw [(hG.chart _ hn hc₁.1).2 h ⟨_, hn⟩, hr]
  refine ⟨fun v hv => ?_, hP.mapSimplex s, Finset.image_subset_image hsub,
    (hP.mem_simplex_iff _ _).2 hmem⟩
  obtain ⟨v₀, hv₀, rfl⟩ := Finset.mem_image.1 hv
  rw [hP.coordinates_apply_vertex]
  exact hstar v₀ hv₀

include hG hr hc in
/-- A ribbon of a part runs through a tetrahedron as in the part. -/
theorem strand_through
    (h₁ : ∀ (h : G₁.nhd.Nonempty) (ρ) (s : t₁.toTriangulation.Simplex 3) (i : Fin 4),
      s.face i = ribbonAt₁ ρ →
      let P := {u | u ∈ Icc (0 : ℝ) 1 ∧ G₁.diagram.strand ρ u ∈ openCube ∧
        G₁.chart h (G₁.diagram.strand ρ u) ∈ t₁.toTriangulation.simplex s.1}
      let l := fun j u => D.localCoord t₁ G₁ h s j (G₁.diagram.strand ρ u)
      ∀ u ∈ P, IsTowardsFace (t₁.sign s) i (fun j => l j u)
          (outward (G₁.diagram.graph.dir ρ) * derivWithin (l i) P u) ∧
        (∀ c, couponAt₁ c = s → ∀ q ∈ unitSquare,
          IsBesideCoupon (fun j => l j u)
            (fun j => D.localCoord t₁ G₁ h s j (G₁.diagram.plaque c q))
            (G₁.diagram.strand ρ u = G₁.diagram.plaque c q)) ∧
        (IsInStar Finset.univ (fun j => l j u) →
          let d := coordVelocity (D.localCoord t₁ G₁ h s) (G₁.diagram.strand ρ u)
          IsFramedBySheets (t₁.sign s) i
            (∃ c, G₁.diagram.strand ρ u ∈ G₁.diagram.plaque c '' unitSquare)
            (outward (G₁.diagram.graph.dir ρ) • d (deriv (G₁.diagram.strand ρ) u))
            (d (G₁.diagram.framing ρ u))))
    (h : G.nhd.Nonempty) (ρ : Fin G₁.diagram.graph.ribbons) (s : t.toTriangulation.Simplex 3)
    (i : Fin 4) (hi : s.face i = ribbonAt (ι ρ)) :
    let P := {u | u ∈ Icc (0 : ℝ) 1 ∧ G.diagram.strand (ι ρ) u ∈ openCube ∧
      G.chart h (G.diagram.strand (ι ρ) u) ∈ t.toTriangulation.simplex s.1}
    let l := fun j u => D.localCoord t G h s j (G.diagram.strand (ι ρ) u)
    ∀ u ∈ P, IsTowardsFace (t.sign s) i (fun j => l j u)
        (outward (G.diagram.graph.dir (ι ρ)) * derivWithin (l i) P u) ∧
      (∀ c, couponAt c = s → ∀ q ∈ unitSquare,
        IsBesideCoupon (fun j => l j u) (fun j => D.localCoord t G h s j (G.diagram.plaque c q))
          (G.diagram.strand (ι ρ) u = G.diagram.plaque c q)) ∧
      (IsInStar Finset.univ (fun j => l j u) →
        let d := coordVelocity (D.localCoord t G h s) (G.diagram.strand (ι ρ) u)
        IsFramedBySheets (t.sign s) i
          (∃ c, G.diagram.strand (ι ρ) u ∈ G.diagram.plaque c '' unitSquare)
          (outward (G.diagram.graph.dir (ι ρ)) • d (deriv (G.diagram.strand (ι ρ)) u))
          (d (G.diagram.framing (ι ρ) u))) := by
  obtain ⟨s, rfl, -⟩ := hP.exists_of_subset s (ribbonAt₁ ρ)
    (hr ρ ▸ hi ▸ Finset.erase_subset _ _)
  have hi₁ : s.face i = ribbonAt₁ ρ :=
    hP.mapSimplex_injective ((hP.face_mapSimplex s i).symm.trans (hi.trans (hr ρ)))
  intro P l u hu
  have hpt : ∀ {v}, v ∈ Icc (0 : ℝ) 1 → Block.tube (fun _ => m) (G₁.diagram.strand ρ v) ∈ openCube →
      G₁.diagram.strand ρ v ∈ openCube ∧ G₁.diagram.strand ρ v ∈ G₁.nhd := fun hv hcube =>
    have hs := G₁.diagram.strand_mem_support ρ hv
    have hc₁ := (tube_mem_openCube_iff hG hs).1 hcube
    ⟨hc₁, G₁.support_subset_nhd ⟨hs, hc₁⟩⟩
  have hu' : Block.tube (fun _ => m) (G₁.diagram.strand ρ u) ∈ openCube := by
    have := hu.2.1
    rwa [hG.strand] at this
  have hn : G₁.nhd.Nonempty := ⟨_, (hpt hu.1 hu').2⟩
  have hPeq : P = {v | v ∈ Icc (0 : ℝ) 1 ∧ G₁.diagram.strand ρ v ∈ openCube ∧
      G₁.chart hn (G₁.diagram.strand ρ v) ∈ t₁.toTriangulation.simplex s.1} := by
    ext v
    simp only [P, Set.mem_ofPred_eq, hG.strand]
    constructor
    · rintro ⟨hv, hvc, hvs⟩
      obtain ⟨hc₁, hm⟩ := hpt hv hvc
      rw [(hG.chart _ hm hc₁.1).2 h hn] at hvs
      exact ⟨hv, hc₁, (hP.mem_simplex_iff _ _).1 hvs⟩
    · rintro ⟨hv, hvc, hvs⟩
      have hm := G₁.support_subset_nhd ⟨G₁.diagram.strand_mem_support ρ hv, hvc⟩
      refine ⟨hv, Block.tube_const_mem_openCube hG.app_mem hvc, ?_⟩
      rw [(hG.chart _ hm hvc.1).2 h hn]
      exact (hP.mem_simplex_iff _ _).2 hvs
  have hl : ∀ j, EqOn (l j) (fun v => D.localCoord t₁ G₁ hn s j (G₁.diagram.strand ρ v)) P := by
    intro j v hv
    rw [hPeq] at hv
    simp only [l, hG.strand]
    exact localCoord_tube hP hG h hn
      (G₁.support_subset_nhd ⟨G₁.diagram.strand_mem_support ρ hv.1, hv.2.1⟩) hv.2.1.1 s j
  have hx : (fun j => l j u) = fun j => D.localCoord t₁ G₁ hn s j (G₁.diagram.strand ρ u) :=
    funext fun j => hl j hu
  obtain ⟨htow, hbes, hfr⟩ := h₁ hn ρ s i hi₁ u (hPeq ▸ hu)
  rw [hP.sign_eq s (hP.mapSimplex s) rfl, hG.dir, hx, derivWithin_congr (hl i) (hl i hu), hPeq]
  refine ⟨htow, fun c' hc' q hq => ?_, fun hstar => ?_⟩
  · obtain ⟨c, rfl⟩ : ∃ c, κ c = c' := ⟨couponAt₁.symm s, couponAt.injective (by
      rw [hc, couponAt₁.apply_symm_apply, hc'])⟩
    have hcs : couponAt₁ c = s := hP.mapSimplex_injective ((hc c).symm.trans hc')
    have hm := G₁.support_subset_nhd
      ⟨G₁.diagram.plaque_mem_support c hq, G₁.diagram.plaque_mem_openCube c q hq⟩
    simp only [hG.plaque, hG.strand,
      localCoord_tube hP hG h hn hm (G₁.diagram.plaque_mem_openCube c q hq).1 s]
    exact fun ha hb => congrArg _ (hbes c hcs q hq ha hb)
  · obtain ⟨hc₁, hm⟩ := hpt hu.1 hu'
    have hd : deriv (fun v => Block.tube (fun _ => m) (G₁.diagram.strand ρ v)) u =
        m.linTube (deriv (G₁.diagram.strand ρ) u) :=
      Block.deriv_tube_const_comp m
        (((G₁.diagram.strand_contDiff ρ).differentiable (by simp)).differentiableAt)
    simp only [hG.strand, hG.framing, hd, coordVelocity_tube hP hG h hn hm hc₁.1]
    obtain ⟨h3, h4⟩ := hfr hstar
    refine ⟨h3, fun ⟨c', q, hq, he⟩ => h4 ?_⟩
    obtain ⟨e, top, hleg, -⟩ := G.diagram.strand_plaque (ι ρ) c' u q hu.1 hq
      (by rw [hG.strand]; exact he.symm)
    obtain ⟨c, rfl⟩ := hG.mem_range ρ e c' top hleg
    exact ⟨c, q, hq, Block.tube_const_injective hG.det_ne (by rw [← he, hG.plaque])⟩

end IsGraphPart

variable {S₂ S₂' : BordismB.ExtendedSurface} {W₂ : BordismB S₂.surface S₂'.surface}
  {τ₂ : OrderedTriangulation S₂.surface} {τ₂' : OrderedTriangulation S₂'.surface}
  {t₁ : BordismTriangulation W₁ τ₁ τ₁'} {t₂ : BordismTriangulation W₂ τ₂ τ₂'}
  {t : BordismTriangulation W τ τ'}
  {α : Fin t₁.toTriangulation.numVertices → Fin t.toTriangulation.numVertices}
  {β : Fin t₂.toTriangulation.numVertices → Fin t.toTriangulation.numVertices}
  {f₁ : W₁.carrier → W.carrier} {f₂ : W₂.carrier → W.carrier}

/-- The simplices of the two parts of a triangulation are all simplices, once each. -/
theorem bijective_mapSimplex (hP₁ : IsPart t₁ t α f₁) (hP₂ : IsPart t₂ t β f₂)
    (hv : Bijective (Sum.elim α β)) (d : ℕ) :
    Bijective (Sum.elim (hP₁.mapSimplex (d := d)) (hP₂.mapSimplex (d := d))) := by
  refine ⟨hP₁.mapSimplex_injective.sumElim hP₂.mapSimplex_injective fun r₁ r₂ e => ?_, fun s => ?_⟩
  · obtain ⟨v, hv₁⟩ := t₁.toTriangulation.nonempty_of_mem _ r₁.2.1
    have hm : α v ∈ (hP₂.mapSimplex r₂).1 := e ▸ Finset.mem_image_of_mem α hv₁
    obtain ⟨u, -, hu⟩ := Finset.mem_image.1 hm
    exact Sum.inl_ne_inr (hv.1 (a₁ := .inl v) (a₂ := .inr u) hu.symm)
  · obtain ⟨v, hvs⟩ := t.toTriangulation.nonempty_of_mem _ s.2.1
    obtain ⟨v | v, rfl⟩ := hv.2 v
    · obtain ⟨r, hr, he⟩ := hP₁.exists_of_mem _ s.2.1 v hvs
      exact ⟨.inl ⟨r, hr, (Finset.card_image_of_injective _ hP₁.strictMono.injective).symm.trans
        (he ▸ s.2.2)⟩, Subtype.ext he⟩
    · obtain ⟨r, hr, he⟩ := hP₂.exists_of_mem _ s.2.1 v hvs
      exact ⟨.inr ⟨r, hr, (Finset.card_image_of_injective _ hP₂.strictMono.injective).symm.trans
        (he ▸ s.2.2)⟩, Subtype.ext he⟩

variable {G₁ : CobordismGraph (S := D.dualSurface S₁ τ₁) (S' := D.dualSurface S₁' τ₁') W₁}
  {G₂ : CobordismGraph (S := D.dualSurface S₂ τ₂) (S' := D.dualSurface S₂' τ₂') W₂}
  {G : CobordismGraph (S := D.dualSurface S τ) (S' := D.dualSurface S' τ') W}
  {m₁ m₂ : Block} {ι₁ : Fin G₁.diagram.graph.ribbons → Fin G.diagram.graph.ribbons}
  {ι₂ : Fin G₂.diagram.graph.ribbons → Fin G.diagram.graph.ribbons}
  {κ₁ : Fin G₁.diagram.graph.coupons → Fin G.diagram.graph.coupons}
  {κ₂ : Fin G₂.diagram.graph.coupons → Fin G.diagram.graph.coupons}

/-- **A graph made of two dual graphs is dual**, to a triangulation made of their two. -/
theorem isDualGraph_of_parts (hP₁ : IsPart t₁ t α f₁) (hP₂ : IsPart t₂ t β f₂)
    (hv : Bijective (Sum.elim α β)) (hG₁ : IsGraphPart G₁ G f₁ m₁ ι₁ κ₁)
    (hG₂ : IsGraphPart G₂ G f₂ m₂ ι₂ κ₂) (hι : Bijective (Sum.elim ι₁ ι₂))
    (hκ : Bijective (Sum.elim κ₁ κ₂)) (h₁ : D.IsDualGraph t₁ G₁) (h₂ : D.IsDualGraph t₂ G₂) :
    D.IsDualGraph t G := by
  obtain ⟨r₁, c₁, o₁, hsub₁, hcol₁, hlab₁, hleg₁, hacr₁, hst₁, hth₁⟩ := h₁
  obtain ⟨r₂, c₂, o₂, hsub₂, hcol₂, hlab₂, hleg₂, hacr₂, hst₂, hth₂⟩ := h₂
  let S : ∀ d, (t₁.toTriangulation.Simplex d ⊕ t₂.toTriangulation.Simplex d) ≃
      t.toTriangulation.Simplex d :=
    fun d => Equiv.ofBijective _ (bijective_mapSimplex hP₁ hP₂ hv d)
  let R := (Equiv.ofBijective _ hι).symm.trans ((r₁.sumCongr r₂).trans (S 2))
  let K := (Equiv.ofBijective _ hκ).symm.trans ((c₁.sumCongr c₂).trans (S 3))
  let o := fun e => S 3 (((S 1).symm e).map o₁ o₂)
  have hr₁ : ∀ ρ, R (ι₁ ρ) = hP₁.mapSimplex (r₁ ρ) := fun ρ => by
    have e : (Equiv.ofBijective _ hι).symm (ι₁ ρ) = .inl ρ :=
      (Equiv.ofBijective _ hι).symm_apply_eq.2 rfl
    simp only [R, Equiv.trans_apply, e]
    rfl
  have hr₂ : ∀ ρ, R (ι₂ ρ) = hP₂.mapSimplex (r₂ ρ) := fun ρ => by
    have e : (Equiv.ofBijective _ hι).symm (ι₂ ρ) = .inr ρ :=
      (Equiv.ofBijective _ hι).symm_apply_eq.2 rfl
    simp only [R, Equiv.trans_apply, e]
    rfl
  have hk₁ : ∀ c, K (κ₁ c) = hP₁.mapSimplex (c₁ c) := fun c => by
    have e : (Equiv.ofBijective _ hκ).symm (κ₁ c) = .inl c :=
      (Equiv.ofBijective _ hκ).symm_apply_eq.2 rfl
    simp only [K, Equiv.trans_apply, e]
    rfl
  have hk₂ : ∀ c, K (κ₂ c) = hP₂.mapSimplex (c₂ c) := fun c => by
    have e : (Equiv.ofBijective _ hκ).symm (κ₂ c) = .inr c :=
      (Equiv.ofBijective _ hκ).symm_apply_eq.2 rfl
    simp only [K, Equiv.trans_apply, e]
    rfl
  have ho₁ : ∀ e, o (hP₁.mapSimplex e) = hP₁.mapSimplex (o₁ e) := fun e => by
    have h : (S 1).symm (hP₁.mapSimplex e) = .inl e := (S 1).symm_apply_eq.2 rfl
    simp only [o, h]
    rfl
  have ho₂ : ∀ e, o (hP₂.mapSimplex e) = hP₂.mapSimplex (o₂ e) := fun e => by
    have h : (S 1).symm (hP₂.mapSimplex e) = .inr e := (S 1).symm_apply_eq.2 rfl
    simp only [o, h]
    rfl
  refine ⟨R, K, o, fun e => ?_, fun ρ => ?_, fun c => ?_, fun c top => ?_, fun h c => ?_,
    fun h ρ u hu hcube => ?_, fun h ρ s i hi => ?_⟩
  · obtain ⟨e | e, rfl⟩ := (bijective_mapSimplex hP₁ hP₂ hv 1).2 e
    · simp only [Sum.elim_inl, ho₁]
      exact Finset.image_subset_image (hsub₁ e)
    · simp only [Sum.elim_inr, ho₂]
      exact Finset.image_subset_image (hsub₂ e)
  · obtain ⟨ρ | ρ, rfl⟩ := hι.2 ρ
    exacts [(hG₁.ribbon ρ).trans (hcol₁ ρ), (hG₂.ribbon ρ).trans (hcol₂ ρ)]
  · obtain ⟨c | c, rfl⟩ := hκ.2 c
    · simp only [Sum.elim_inl, hG₁.coupon, hk₁,
        IsGraphPart.tetrahedronLabel_mapSimplex hP₁ ho₁, hlab₁]
    · simp only [Sum.elim_inr, hG₂.coupon, hk₂,
        IsGraphPart.tetrahedronLabel_mapSimplex hP₂ ho₂, hlab₂]
  · obtain ⟨c | c, rfl⟩ := hκ.2 c
    exacts [IsGraphPart.legs_map hP₁ hG₁ hr₁ hk₁ hleg₁ c top,
      IsGraphPart.legs_map hP₂ hG₂ hr₂ hk₂ hleg₂ c top]
  · obtain ⟨c | c, rfl⟩ := hκ.2 c
    exacts [IsGraphPart.isAcrossTetrahedron hP₁ hG₁ hk₁ hacr₁ h c,
      IsGraphPart.isAcrossTetrahedron hP₂ hG₂ hk₂ hacr₂ h c]
  · obtain ⟨ρ | ρ, rfl⟩ := hι.2 ρ
    exacts [IsGraphPart.strand_mem_star hP₁ hG₁ hr₁ hst₁ h ρ hu hcube,
      IsGraphPart.strand_mem_star hP₂ hG₂ hr₂ hst₂ h ρ hu hcube]
  · obtain ⟨ρ | ρ, rfl⟩ := hι.2 ρ
    exacts [IsGraphPart.strand_through hP₁ hG₁ hr₁ hk₁ hth₁ h ρ s i hi,
      IsGraphPart.strand_through hP₂ hG₂ hr₂ hk₂ hth₂ h ρ s i hi]

end FieldTheoryResults.Orbifold

end
