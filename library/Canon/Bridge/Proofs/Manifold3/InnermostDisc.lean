import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.BoundaryDisc
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.InnermostDisc
import Canon.Other.Proofs.Lemmas.Manifold.Boundary.Sum
import Canon.Other.Proofs.Lemmas.Manifold.ProductLine

/-!
# Innermost boundary discs and bicollars of topological surfaces

For a properly embedded topological surface in a compact 3-manifold, a boundary circle bounding a
disc in the boundary gives an innermost such disc; and a bicollar can be turned so that its
positive side over the boundary circles of a disc component stays off that disc.

## Main results

* `Canon.IsProperlyEmbeddedSurface.exists_innermostDisc`.
* `Canon.IsProperlyEmbeddedSurface.exists_disc_eq`: a surface with such a disc and the loop
  condition is a disc.
* `Canon.IsProperlyEmbeddedSurface.exists_bicollar_outside`.
-/

noncomputable section

open Set Metric Topology

namespace Canon

variable {M : Type*} [TopologicalSpace M] {S : Set M}

/-- The boundary points of a surface are those of the surface in the boundary. -/
theorem IsProperlyEmbeddedSurface.mem_boundary_iff (hS : IsProperlyEmbeddedSurface S) (x : S) :
    x ∈ manifoldBoundary 2 S ↔ (x : M) ∈ manifoldBoundary 3 M := by
  refine ⟨fun hx => (hS.boundary_eq.subset ⟨x, hx, rfl⟩).2, fun hx => ?_⟩
  obtain ⟨y, hy, hyx⟩ := hS.boundary_eq.superset ⟨x.2, hx⟩
  rwa [← Subtype.ext hyx]

/-- Over a surface, a bicollar point lies in the boundary exactly when its foot does. -/
theorem IsProperlyEmbeddedSurface.bicollar_mem_boundary_iff (hS : IsProperlyEmbeddedSurface S)
    {c : S × Ioo (-1 : ℝ) 1 → M} (hc : IsOpenEmbedding c) (p : S × Ioo (-1 : ℝ) 1) :
    c p ∈ manifoldBoundary 3 M ↔ (p.1 : M) ∈ manifoldBoundary 3 M := by
  let φ : ℝ ≃ₜ Ioo (-1 : ℝ) 1 := (orderIsoIooNegOneOne ℝ).toHomeomorph
  have h := mem_manifoldBoundary_iff_of_isOpenEmbedding (n := 3)
    (hc.comp ((Homeomorph.refl S).prodCongr φ).isOpenEmbedding) (p.1, φ.symm p.2)
  rw [hS.isSurface.mem_manifoldBoundary_prod_real_iff, hS.mem_boundary_iff] at h
  simpa using h

/-- Two circles in the trace of a surface on the boundary with a common point are equal. -/
theorem IsProperlyEmbeddedSurface.range_eq_connectedComponentIn [T2Space M] [CompactSpace M]
    (hS : IsProperlyEmbeddedSurface S) (c : C(Circle, manifoldBoundary 3 M))
    (hc : Function.Injective c) (hcS : ∀ u, (c u : M) ∈ S) :
    range c = connectedComponentIn (Subtype.val ⁻¹' S) (c 1) := by
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  obtain ⟨d, hd, hdr⟩ := hS.exists_boundary_circle (z := c 1) (hcS 1)
  have hsub : range c ⊆ range d := hdr ▸
    (isPreconnected_range c.continuous).subset_connectedComponentIn
    (mem_range_self 1) (range_subset_iff.2 hcS)
  choose b hb using fun u => hsub (mem_range_self u)
  have hbc : Continuous b := hd.continuous_iff.2 (by
    rw [show d ∘ b = c from funext hb]; exact c.continuous)
  have hbi : Function.Injective b := fun u v huv => hc (by rw [← hb, ← hb, huv])
  have hint : ∀ x : Circle, x ∈ manifoldInterior 1 Circle := fun x => by
    rw [manifoldInterior_eq_univ_of_chartedSpace]; trivial
  have hopen : IsOpen (range b) :=
    (isOpenMap_of_injective_interior hint hint hbc hbi).isOpen_range
  have huniv := (IsClopen.eq_univ ⟨(isCompact_range hbc).isClosed, hopen⟩ (range_nonempty b))
  rw [← hdr]
  refine hsub.antisymm ?_
  rintro _ ⟨v, rfl⟩
  obtain ⟨u, hu⟩ : v ∈ range b := huniv ▸ mem_univ v
  exact ⟨u, by rw [← hb, hu]⟩

/-- A properly embedded surface meets the boundary in finitely many components. -/
theorem IsProperlyEmbeddedSurface.finite_boundaryPieces [T2Space M] [CompactSpace M]
    (hS : IsProperlyEmbeddedSurface S) :
    (connectedComponentIn (Subtype.val ⁻¹' S) ''
      (Subtype.val ⁻¹' S : Set (manifoldBoundary 3 M))).Finite := by
  set K : Set (manifoldBoundary 3 M) := Subtype.val ⁻¹' S
  have : CompactSpace (manifoldBoundary 3 M) := isCompact_iff_compactSpace.1
    isClosed_manifoldBoundary.isCompact
  have : CompactSpace K := isCompact_iff_compactSpace.1
    (hS.isClosed.preimage continuous_subtype_val).isCompact
  have hK : HasArcs K := hS.hasArcs_preimage_boundary
  have := hK.locallyConnectedSpace
  have hfin : Finite (ConnectedComponents K) := inferInstance
  let r := Function.surjInv (ConnectedComponents.surjective_coe (α := K))
  refine (finite_range fun q : ConnectedComponents K =>
    connectedComponentIn K (r q : manifoldBoundary 3 M)).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨ConnectedComponents.mk ⟨x, hx⟩, ?_⟩
  have h' : connectedComponent (r (ConnectedComponents.mk ⟨x, hx⟩)) =
      connectedComponent (⟨x, hx⟩ : K) :=
    ConnectedComponents.coe_eq_coe.1 (Function.surjInv_eq _ _)
  dsimp only
  rw [connectedComponentIn_eq_image hx, connectedComponentIn_eq_image (Subtype.prop _), ← h']

/-- If a boundary circle of a surface bounds a disc in the boundary, some disc in the boundary
meets the surface exactly in its rim. -/
theorem IsProperlyEmbeddedSurface.exists_innermostDisc [T2Space M] [CompactSpace M]
    (hS : IsProperlyEmbeddedSurface S)
    (hsur : IsTopologicalManifoldWithBoundary 2 (manifoldBoundary 3 M))
    {z : manifoldBoundary 3 M} (hz : (z : M) ∈ S)
    (hdisc : BoundsDiscIn univ (connectedComponentIn (Subtype.val ⁻¹' S) z)) :
    ∃ g : planeDisc → M, IsBoundaryDisc S g := by
  set K : Set (manifoldBoundary 3 M) := Subtype.val ⁻¹' S
  let inside : (planeDisc → manifoldBoundary 3 M) → Set (manifoldBoundary 3 M) :=
    fun g => g '' {p | ‖p.1‖ < 1}
  let P : Set (Set (Set (manifoldBoundary 3 M))) :=
    {A | ∃ g w, IsEmbedding g ∧ w ∈ K ∧ g '' {p | ‖p.1‖ = 1} = connectedComponentIn K w ∧
      A = connectedComponentIn K '' (K ∩ inside g)}
  have hP : P.Finite := hS.finite_boundaryPieces.finite_subsets.subset (by
    rintro _ ⟨g, w, -, -, -, rfl⟩; exact image_mono inter_subset_left)
  obtain ⟨g₀, hg₀, -, hg₀r⟩ := hdisc
  obtain ⟨A, hA⟩ := hP.exists_minimal ⟨_, g₀, z, hg₀, hz, hg₀r, rfl⟩
  obtain ⟨g, w, hg, hw, hgr, rfl⟩ := hA.prop
  refine ⟨fun p => g p, IsEmbedding.subtypeVal.comp hg,
    range_subset_iff.2 fun p => (g p).2, ?_⟩
  suffices hempty : K ∩ inside g = ∅ by
    ext p
    refine ⟨fun hp => ((mem_closedBall_zero_iff.1 p.2).eq_or_lt).resolve_right fun h =>
      eq_empty_iff_forall_notMem.1 hempty _ ⟨hp, mem_image_of_mem g h⟩, fun hp => ?_⟩
    exact (connectedComponentIn_subset K w) (hgr ▸ mem_image_of_mem g hp)
  refine eq_empty_iff_forall_notMem.2 ?_
  rintro _ ⟨haK, q, hq, rfl⟩
  -- the circle through such a point bounds a disc with fewer circles inside
  obtain ⟨c, hc, hcr⟩ := hS.exists_boundary_circle (z := g q) haK
  set C := connectedComponentIn K (g q)
  have hoff : ∀ x ∈ C, x ∉ g '' {p | ‖p.1‖ = 1} := by
    intro x hxC hxw
    rw [hgr] at hxw
    have hqw : g q ∈ connectedComponentIn K w := by
      rw [connectedComponentIn_eq hxw, ← connectedComponentIn_eq hxC]
      exact mem_connectedComponentIn haK
    obtain ⟨p, hp, hpq⟩ := hgr.superset hqw
    exact hq.ne (hg.injective hpq ▸ hp)
  have hCg : C ⊆ inside g := by
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union
      (isOpen_image_openDisc hsur hg.continuous hg.injective).1
      (isCompact_range hg.continuous).isClosed.isOpen_compl
      (disjoint_left.2 fun x hx hx' => hx' (image_subset_range _ _ hx)) (fun x hx => ?_)
      ⟨g q, mem_connectedComponentIn haK, mem_image_of_mem g hq⟩
    refine (em (x ∈ range g)).imp ?_ id
    rintro ⟨p, rfl⟩
    exact mem_image_of_mem g ((mem_closedBall_zero_iff.1 p.2).lt_of_ne fun h =>
      hoff _ hx (mem_image_of_mem g h))
  choose b hb1 hb using fun u => hCg (hcr ▸ mem_range_self u)
  have hbc : Continuous b := hg.continuous_iff.2 (by
    rw [show g ∘ b = c from funext hb]; exact c.continuous)
  obtain ⟨F, hF, -, hFr⟩ := boundsDiscIn_univ_closedBall hbc
    fun u v h => hc.injective (by rw [← hb, ← hb, h])
  have hFb : ∀ p, ‖(F p).1‖ < 1 := fun p => by
    rcases (mem_closedBall_zero_iff.1 p.2).eq_or_lt with hp | hp
    · obtain ⟨u, hu⟩ := hFr.subset (mem_image_of_mem F hp)
      exact hu ▸ hb1 u
    · exact (mem_closedBall_zero_iff.1 (F p).2).lt_of_ne fun h1 =>
        mem_manifoldBoundary_closedBall_iff.2 h1 ((isOpen_image_openDisc
          isTopologicalManifoldWithBoundary_closedBall hF.continuous hF.injective).2
          (mem_image_of_mem F hp))
  have hrim : (g ∘ F) '' {p | ‖p.1‖ = 1} = C := by
    rw [image_comp, hFr, ← range_comp, show g ∘ b = c from funext hb, hcr]
  have hsub : connectedComponentIn K '' (K ∩ inside (g ∘ F)) ⊆
      connectedComponentIn K '' (K ∩ inside g) := image_mono <| by
    rintro x ⟨hxK, p, -, rfl⟩
    exact ⟨hxK, mem_image_of_mem g (hFb p)⟩
  have hle := hA.le_of_le ⟨g ∘ F, g q, hg.comp hF, haK, hrim, rfl⟩ hsub
  obtain ⟨x, ⟨hxK, p, hp, rfl⟩, hxC⟩ :=
    hle (mem_image_of_mem (connectedComponentIn K) ⟨haK, mem_image_of_mem g hq⟩)
  obtain ⟨p', hp', he⟩ := hrim.superset (hxC ▸ mem_connectedComponentIn hxK)
  rw [(hg.comp hF).injective he] at hp'
  exact (show ‖p.1‖ < 1 from hp).ne hp'

/-- A connected surface with the loop condition and a boundary disc meeting it in the rim is a
disc with the same rim. -/
theorem IsProperlyEmbeddedSurface.exists_disc_eq [T2Space M] (hS : IsProperlyEmbeddedSurface S)
    (hc : IsPreconnected S) {g : planeDisc → M} (hg : IsBoundaryDisc S g)
    (hb : BoundsDiscIn S (discRim g)) :
    ∃ f : planeDisc → M, IsEmbedding f ∧ range f = S ∧
      f '' {p | ‖p.1‖ = 1} = discRim g ∧ ∀ p, f p ∈ manifoldBoundary 3 M ↔ ‖p.1‖ = 1 := by
  obtain ⟨f, hf, hfS, hfrim⟩ := hb
  have hrimb : ∀ p : planeDisc, ‖p.1‖ = 1 → f p ∈ manifoldBoundary 3 M := fun p hp => by
    obtain ⟨q, -, hq⟩ := hfrim.subset (mem_image_of_mem f hp)
    exact hq ▸ hg.range_subset (mem_range_self q)
  let f' : planeDisc → S := fun p => ⟨f p, hfS (mem_range_self p)⟩
  have hf' : IsEmbedding f' := hf.codRestrict S fun p => hfS (mem_range_self p)
  have hopen : IsOpenMap f' := isOpenMap_of_injective_boundary
    isTopologicalManifoldWithBoundary_closedBall hS.isSurface hf'.continuous hf'.injective
    fun p hp => (hS.mem_boundary_iff (f' p)).2 (hrimb p (mem_manifoldBoundary_closedBall_iff.1 hp))
  have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.1 hc
  have : PreconnectedSpace planeDisc := isPreconnected_iff_preconnectedSpace.1
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).isPreconnected
  have huniv : range f' = univ := IsClopen.eq_univ
    ⟨(isCompact_range hf'.continuous).isClosed, hopen.isOpen_range⟩ ⟨_, ⟨0, by simp⟩, rfl⟩
  refine ⟨f, hf, hfS.antisymm fun x hx => ?_, hfrim, fun p => ⟨fun hp => ?_, hrimb p⟩⟩
  · obtain ⟨p, hp⟩ : (⟨x, hx⟩ : S) ∈ range f' := huniv ▸ mem_univ _
    exact ⟨p, congrArg Subtype.val hp⟩
  · exact ((mem_closedBall_zero_iff.1 p.2).eq_or_lt).resolve_right fun h =>
      (hS.mem_boundary_iff (f' p)).2 hp ((isOpen_image_openDisc hS.isSurface hf'.continuous
        hf'.injective).2 (mem_image_of_mem f' h))

/-- A disc in a surface without boundary covers a neighbourhood only of points of its inside. -/
theorem norm_lt_one_of_mem_interior_range {X : Type*} [TopologicalSpace X]
    (hX : ∀ x : X, x ∈ manifoldInterior 2 X) {g : planeDisc → X} (hg : IsEmbedding g)
    {p : planeDisc} (hp : g p ∈ interior (range g)) : ‖p.1‖ < 1 := by
  set V := interior (range g)
  let e : V → planeDisc := fun v => hg.toHomeomorph.symm ⟨v, interior_subset v.2⟩
  have he : Continuous e := hg.toHomeomorph.symm.continuous.comp
    (continuous_subtype_val.subtype_mk _)
  have hei : Function.Injective fun v => (e v).1 := fun v w h => Subtype.ext
    (congrArg Subtype.val (hg.toHomeomorph.symm.injective (Subtype.ext h) :) :)
  have hV : ∀ v : V, v ∈ manifoldInterior 2 V := fun v => not_not.1 fun h =>
    (mem_manifoldBoundary_iff_of_isOpenEmbedding isOpen_interior.isOpenEmbedding_subtypeVal v).2 h
      (hX v)
  have hE : ∀ y : EuclideanSpace ℝ (Fin 2), y ∈ manifoldInterior 2 (EuclideanSpace ℝ (Fin 2)) :=
    fun y => by rw [manifoldInterior_eq_univ_of_chartedSpace]; trivial
  have hopen := (isOpenMap_of_injective_interior hV hE (continuous_subtype_val.comp he)
    hei).isOpen_range
  have hball : range (fun v => (e v).1) ⊆ ball 0 1 := by
    rw [← interior_closedBall (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero]
    exact interior_maximal (range_subset_iff.2 fun v => (e v).2) hopen
  have hep : e ⟨g p, hp⟩ = p := hg.toHomeomorph.symm_apply_apply p
  exact mem_ball_zero_iff.1 (hball ⟨⟨g p, hp⟩, congrArg Subtype.val hep⟩)

/-- A bicollar of a disc component can be turned so that its positive side over the rim stays off
a given disc in the boundary with the same rim. -/
theorem IsProperlyEmbeddedSurface.exists_bicollar_outside [T2Space M]
    (hS : IsProperlyEmbeddedSurface S) (h2 : IsTwoSided S)
    (hsur : IsTopologicalManifoldWithBoundary 2 (manifoldBoundary 3 M))
    (hint : ∀ a : manifoldBoundary 3 M, a ∈ manifoldInterior 2 (manifoldBoundary 3 M))
    {f g : planeDisc → M} (hf : IsEmbedding f) (hfS : range f = S)
    (hfb : ∀ p, f p ∈ manifoldBoundary 3 M ↔ ‖p.1‖ = 1) (hg : IsBoundaryDisc S g)
    (hfrim : f '' {p | ‖p.1‖ = 1} = discRim g) :
    ∃ c : S × Ioo (-1 : ℝ) 1 → M, IsOpenEmbedding c ∧ (∀ x : S, c (x, ⟨0, by simp⟩) = x) ∧
      ∀ p : S × Ioo (-1 : ℝ) 1, (p.1 : M) ∈ manifoldBoundary 3 M → 0 < (p.2 : ℝ) →
        c p ∉ range g := by
  obtain ⟨c, hc, hc0⟩ := h2
  let T := manifoldBoundary 3 M
  let g' : planeDisc → T := fun p => ⟨g p, hg.range_subset (mem_range_self p)⟩
  have hg' : IsEmbedding g' := hg.isEmbedding.codRestrict T fun p =>
    hg.range_subset (mem_range_self p)
  have hW := (isOpen_image_openDisc hsur hg'.continuous hg'.injective).1
  -- the part over the rim on the side of a given sign
  let fS : planeDisc → S := fun p => ⟨f p, hfS.subset (mem_range_self p)⟩
  let ι : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → planeDisc :=
    inclusion sphere_subset_closedBall
  have hι : ∀ u, f (ι u) ∈ T := fun u => (hfb _).2 (mem_sphere_zero_iff_norm.1 u.2)
  let band : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × Ioo (-1 : ℝ) 1 → T :=
    fun q => ⟨c (fS (ι q.1), q.2), (hS.bicollar_mem_boundary_iff hc _).2 (hι q.1)⟩
  have hband : Continuous band := (hc.continuous.comp
    ((hf.continuous.comp ((continuous_inclusion sphere_subset_closedBall).comp
      continuous_fst)).subtype_mk _ |>.prodMk
      continuous_snd)).subtype_mk _
  have hlift : ∀ p : S × Ioo (-1 : ℝ) 1, (p.1 : M) ∈ T → ∃ u, fS (ι u) = p.1 := fun p hp => by
    obtain ⟨q, hq⟩ := hfS.superset p.1.2
    have hq1 : ‖q.1‖ = 1 := (hfb q).1 (hq ▸ hp)
    exact ⟨⟨q.1, mem_sphere_zero_iff_norm.2 hq1⟩, Subtype.ext hq⟩
  have hrim : ∀ q, g q ∈ S ↔ ‖q.1‖ = 1 := fun q => by
    rw [← mem_preimage, hg.preimage_eq]; rfl
  have hoff : ∀ q, (q.2 : ℝ) ≠ 0 → band q ∈ g' '' {p | ‖p.1‖ < 1} ∨ band q ∉ range g' := by
    intro q hq
    refine (em (band q ∈ range g')).imp ?_ id
    rintro ⟨p, hp⟩
    refine ⟨p, ((mem_closedBall_zero_iff.1 p.2).eq_or_lt).resolve_left fun h => hq ?_, hp⟩
    have hval : g p = c (fS (ι q.1), q.2) := congrArg Subtype.val hp
    have hS' : c (fS (ι q.1), q.2) ∈ S := hval ▸ (hrim p).2 h
    have := hc.injective (hc0 ⟨_, hS'⟩)
    exact congrArg Subtype.val (Prod.ext_iff.1 this).2.symm
  have hside : ∀ J : Set (Ioo (-1 : ℝ) 1), IsPreconnected J → (∀ t ∈ J, (t : ℝ) ≠ 0) →
      band '' (univ ×ˢ J) ⊆ g' '' {p | ‖p.1‖ < 1} ∨ band '' (univ ×ˢ J) ⊆ (range g')ᶜ := by
    intro J hJ hJ0
    have hconn : IsPreconnected (band '' (univ ×ˢ J)) := by
      refine IsPreconnected.image (IsPreconnected.prod ?_ hJ) _ hband.continuousOn
      have := isPreconnected_iff_preconnectedSpace.1 (isPathConnected_sphere
        (E := EuclideanSpace ℝ (Fin 2)) (by rw [← Module.finrank_eq_rank]; simp) 0
          zero_le_one).isConnected.isPreconnected
      exact isPreconnected_univ
    refine hconn.subset_or_subset hW (isCompact_range hg'.continuous).isClosed.isOpen_compl
      (disjoint_left.2 fun x hx hx' => hx' (image_subset_range _ _ hx)) ?_
    rintro _ ⟨q, hq, rfl⟩
    exact hoff q (hJ0 _ hq.2)
  set Jp : Set (Ioo (-1 : ℝ) 1) := {t | 0 < (t : ℝ)} with hJp
  set Jm : Set (Ioo (-1 : ℝ) 1) := {t | (t : ℝ) < 0} with hJm
  have hpre : ∀ J : Set (Ioo (-1 : ℝ) 1), ∀ a b : ℝ, Subtype.val '' J = Ioo a b →
      IsPreconnected J := fun J a b h =>
    IsInducing.subtypeVal.isPreconnected_image.1 (h ▸ isPreconnected_Ioo)
  have hpp : IsPreconnected Jp := hpre _ 0 1 (by
    ext t; exact ⟨fun ⟨s, hs, hst⟩ => hst ▸ ⟨hs, s.2.2⟩,
      fun ht => ⟨⟨t, by linarith [ht.1], ht.2⟩, ht.1, rfl⟩⟩)
  have hpm : IsPreconnected Jm := hpre _ (-1) 0 (by
    ext t; exact ⟨fun ⟨s, hs, hst⟩ => hst ▸ ⟨s.2.1, hs⟩,
      fun ht => ⟨⟨t, ht.1, by linarith [ht.2]⟩, ht.2, rfl⟩⟩)
  have hnot : ¬ (band '' (univ ×ˢ Jp) ⊆ g' '' {p | ‖p.1‖ < 1} ∧
      band '' (univ ×ˢ Jm) ⊆ g' '' {p | ‖p.1‖ < 1}) := by
    rintro ⟨hp, hm⟩
    have hsub : (Subtype.val ⁻¹' range c : Set T) ⊆ range g' := by
      rintro a ⟨⟨x, t⟩, hxt⟩
      have hx : (x : M) ∈ T := (hS.bicollar_mem_boundary_iff hc (x, t)).1 (hxt ▸ a.2)
      obtain ⟨u, hu⟩ := hlift (x, t) hx
      have ha : a = band (u, t) := Subtype.ext (by
        show (a : M) = c (fS (ι u), t)
        rw [hu, ← hxt])
      rcases lt_trichotomy (t : ℝ) 0 with h | h | h
      · exact ha ▸ image_subset_range _ _ (hm ⟨(u, t), ⟨trivial, h⟩, rfl⟩)
      · have h0 : t = ⟨0, by simp⟩ := Subtype.ext h
        subst h0
        rw [hc0] at hxt
        have haS : (a : M) ∈ S := hxt ▸ x.2
        obtain ⟨q, hq⟩ := hfS.superset haS
        have hq1 : ‖q.1‖ = 1 := (hfb q).1 (hq ▸ a.2)
        have hmem : f q ∈ range g := image_subset_range _ _ (hfrim.subset (mem_image_of_mem f hq1))
        obtain ⟨p, hp'⟩ := hmem
        exact ⟨p, Subtype.ext (hp'.trans hq)⟩
      · exact ha ▸ image_subset_range _ _ (hp ⟨(u, t), ⟨trivial, h⟩, rfl⟩)
    obtain ⟨q₀, hq₀⟩ : ∃ q : planeDisc, ‖q.1‖ = 1 :=
      ⟨⟨EuclideanSpace.single 0 1, by simp⟩, by simp⟩
    have hin : g' q₀ ∈ interior (range g') :=
      interior_maximal hsub (hc.isOpen_range.preimage continuous_subtype_val)
        ⟨(⟨g q₀, (hrim q₀).2 hq₀⟩, ⟨0, by simp⟩), hc0 _⟩
    exact (norm_lt_one_of_mem_interior_range hint hg' hin).ne hq₀
  have key : band '' (univ ×ˢ Jp) ⊆ (range g')ᶜ ∨ band '' (univ ×ˢ Jm) ⊆ (range g')ᶜ := by
    rcases hside Jp hpp (fun t ht => (show 0 < (t : ℝ) from ht).ne') with h | h
    · rcases hside Jm hpm (fun t ht => (show (t : ℝ) < 0 from ht).ne) with h' | h'
      · exact absurd ⟨h, h'⟩ hnot
      · exact Or.inr h'
    · exact Or.inl h
  rcases key with h | h
  · refine ⟨c, hc, hc0, fun p hp ht hmem => ?_⟩
    obtain ⟨q, hq⟩ := hmem
    obtain ⟨u, hu⟩ := hlift p hp
    refine h ⟨(u, p.2), ⟨trivial, ht⟩, rfl⟩ ⟨q, Subtype.ext (hq.trans ?_)⟩
    show c p = c (fS (ι u), p.2)
    rw [hu]
  · let neg : Ioo (-1 : ℝ) 1 ≃ₜ Ioo (-1 : ℝ) 1 :=
      (Homeomorph.neg ℝ).subtype fun t => by
        simp only [mem_Ioo, Homeomorph.coe_neg]
        constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
    refine ⟨c ∘ Prod.map id neg, hc.comp ((Homeomorph.refl S).prodCongr neg).isOpenEmbedding,
      fun x => ?_, fun p hp ht hmem => ?_⟩
    · have : neg ⟨0, by simp⟩ = ⟨0, by simp⟩ := Subtype.ext (by simp [neg])
      show c (x, neg ⟨0, by simp⟩) = x
      rw [this, hc0]
    · obtain ⟨q, hq⟩ := hmem
      obtain ⟨u, hu⟩ := hlift p hp
      refine h ⟨(u, neg p.2), ⟨trivial, ?_⟩, rfl⟩ ⟨q, Subtype.ext (hq.trans ?_)⟩
      · show -(p.2 : ℝ) < 0
        linarith
      · show c (p.1, neg p.2) = c (fS (ι u), neg p.2)
        rw [hu]

end Canon
