/-
A torus with injective core gives a developing state that its group carries.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.TorusKind.ConedLevel
import Canon.Diagram.MoveBound.Proofs.Tower.TorusKind.DoubledLevel
import Canon.Diagram.MoveBound.Proofs.Tower.TorusKind.TorusLevel
import Canon.Lemmas.FundamentalGroup.FreeLoopValue
import Canon.Lemmas.LowDimensionalTopology.Tower.Carried.BodyState
import Canon.Lemmas.LowDimensionalTopology.Tower.Carried.CarriedLevel
import Canon.Lemmas.LowDimensionalTopology.Tower.Carried.CollarPlaces
import Canon.Lemmas.LowDimensionalTopology.Tower.Carried.ConedBody
import Canon.Lemmas.LowDimensionalTopology.Tower.Carried.PlaceTransfer
import Canon.Lemmas.LowDimensionalTopology.Tower.ManifoldFrontier
import Canon.Lemmas.NormalSurfaces.Haken.Trace.Coordinates
import Canon.Lemmas.NormalSurfaces.Haken.Trace.Develops
import Canon.Lemmas.NormalSurfaces.Haken.Trace.NotSpherical
import Canon.Manifold3.Hierarchy.Proofs.First.DoubleGluing

/-!
# The first state of a collared torus

A torus with a collar in the interior of a triangulated three-manifold in space, injective on
fundamental groups, is a smooth level.  Read on the coned gluing and on the double of the manifold
it traces states, the second develops and is no union of spheres, so the first develops for the
translations of the manifold, is no union of spheres, and is carried by the group of the torus.

Route: only the double is a closed manifold, so development and sphericity are taken from its
state; the group that carries the state is read off directly in the collar.

## Main results

* `LowDimensionalTopology.Tower.exists_torusState`.
-/

open Filter Function Set Topology NormalSurfaces NormalSurfaces.Haken
open NormalSurfaces.Haken.Hierarchy (sideCopy sideCopy_sideOf sideOf sideOf_sideCopy)
open NormalSurfaces.Retriangulate TetrahedralGluing
open Port (IsPLManifoldSet)
open TopManifold (IsTopologicalManifold)
open LowDimensionalTopology.Tower.Carried (IsCarried)

noncomputable section

namespace LowDimensionalTopology.Tower

/-- Euclidean three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A map of a thickened torus is injective on fundamental groups when it is on the core. -/
theorem injective_map_collar {X : Type} [TopologicalSpace X]
    (chat : C((Circle × Circle) × ℝ, X)) (core : C(Circle × Circle, X))
    (hcore : ∀ p, core p = chat (p, 0)) (hinj : ∀ p, Injective (FundamentalGroup.map core p))
    (q : (Circle × Circle) × ℝ) : Injective (FundamentalGroup.map chat q) := by
  let pr : C((Circle × Circle) × ℝ, Circle × Circle) := ⟨Prod.fst, continuous_fst⟩
  let zero : C(Circle × Circle, (Circle × Circle) × ℝ) := ⟨fun p => (p, 0), by fun_prop⟩
  let H : (zero.comp pr).Homotopy (ContinuousMap.id _) :=
    { toFun := fun r => (r.2.1, (r.1 : ℝ) * r.2.2)
      continuous_toFun := by fun_prop
      map_zero_left := fun r => by simp [zero, pr]
      map_one_left := fun r => by simp }
  obtain rfl : core = chat.comp zero := ContinuousMap.ext hcore
  let H' : ((chat.comp zero).comp pr).Homotopy chat :=
    ((ContinuousMap.Homotopy.refl chat).comp H).cast (ContinuousMap.ext fun _ => rfl)
      (ContinuousMap.ext fun _ => rfl)
  intro a b h
  rw [FundamentalGroup.map_eq_mulEquivOfPath_evalAt H' q,
    FundamentalGroup.map_eq_mulEquivOfPath_evalAt H' q] at h
  have h' := (MulEquiv.injective _) h
  rw [FundamentalGroup.map_comp_apply (chat.comp zero) pr q a,
    FundamentalGroup.map_comp_apply (chat.comp zero) pr q b] at h'
  exact FundamentalGroup.map_injective_of_homotopic_id (g := zero) ⟨H⟩ q (hinj _ h')

/-- **A collared torus in a triangulated manifold in space with injective core gives a state of the
coned gluing that develops, is no union of spheres and is carried by the group of the torus.** -/
theorem exists_torusState [DecidableEq E3] {K : Geometry.SimplicialComplex ℝ E3}
    (hK : K.faces.Finite) (hX : IsPLManifoldSet 3 K.space)
    (hman : IsTopologicalManifold 3 K.space) [PathConnectedSpace K.space] (x₀ : K.space)
    {c : (Circle × Circle) × ℝ → E3} (hc : IsOpenEmbedding c) (hcK : range c ⊆ interior K.space)
    (core : C(Circle × Circle, K.space)) (hcore : ∀ p, (core p : E3) = c (p, 0))
    (hinj : ∀ p, Injective (FundamentalGroup.map core p)) (p₁ : Path (core (1, 1)) x₀) :
    ∃ (N : ℕ) (Q : State (conedGluing hK hX) N),
      Q.Develops (conedTranslation hK hX x₀) ∧ ¬ Q.IsSpherical ∧
      IsCarried Q.endPerm Q.sidePerm Q.sheetPerm
        (fun φ => conedTranslation hK hX x₀ (φ.tetrahedron, φ.face))
        ((FundamentalGroup.map core (1, 1)).range.map
          (FundamentalGroup.fundamentalGroupMulEquivOfPath p₁).toMonoidHom) := by
  classical
  have hPi := isConvexPieces_conedPiece hK hX
  -- the smooth level
  obtain ⟨c', F, C, t₀, hc', hrange, hF, -, hCc, hoff, hlevel, hrise⟩ := exists_torusLevel hc hK
  have hFc := hF.continuous
  have hcone : ∀ t, (∃ i, conedVertex hK hX t i = none) →
      ∃ v ≠ 0, ∀ y ∈ conedPiece hK hX t, F y = v := fun t ht =>
    hoff _ (hPi.convex t).isPreconnected (disjoint_left.2 fun y hy hyC =>
      notMem_interior_of_conedPiece hK hX ht hy (hcK (hCc hyC)))
  have hzc : ∀ y, F y = 0 → ∃ q, c q = y := fun y hy => by
    obtain ⟨p, -, hp⟩ := (hlevel y).1 hy
    exact hrange.subset ⟨p, hp⟩
  -- the level on the coned gluing
  obtain ⟨f, pt, hf, hread, hpt, hreal, hptp, hface⟩ :=
    exists_conedLevel hK hX hFc hcone fun p hp hpK => hrise p hp (by convert hpK)
  -- the body and the double
  obtain ⟨m, n, body, pos, V, hbody, hpos, hV, hset, hlabel, hfull, hψex⟩ :=
    exists_conedBody hK hX
  have hXc : IsCompact (⋃ s, (fun z : stdSimplex ℝ (Fin 4) => placeMap V s z) '' Set.univ) :=
    isCompact_iUnion fun s => isCompact_univ.image
      ((placeMap V s).continuous_of_finiteDimensional.comp continuous_subtype_val)
  generalize hXdef : (⋃ s, (fun z : stdSimplex ℝ (Fin 4) => placeMap V s z) '' Set.univ) = X
    at hψex hXc
  obtain ⟨ψ, hψ⟩ := hψex
  have : CompactSpace X := isCompact_iff_compactSpace.1 hXc
  have : PathConnectedSpace X := ψ.symm.surjective.pathConnectedSpace ψ.symm.continuous
  have : CompactSpace K.space := ψ.compactSpace
  have hbdX : ∀ x ∈ TopManifold.boundary 3 X, (ψ x : E3) ∉ interior K.space := fun x hx =>
    fun hint => ((boundary_eq_preimage_frontier hman).subset
      ((TopManifold.mem_boundary_iff_of_isOpenEmbedding ψ.isOpenEmbedding x).2 hx)).2 hint
  have hbX : (TopManifold.boundary 3 X).Nonempty := by
    have hne : (frontier K.space).Nonempty := nonempty_iff_ne_empty.2 fun e => by
      rcases isClopen_iff.1 (isClopen_iff_frontier_eq_empty.2 e) with h | h
      · exact notMem_empty _ (h.subset x₀.2)
      · exact noncompact_univ E3 
          (by simpa [h] using isCompact_iff_compactSpace.2 ‹CompactSpace K.space›)
    obtain ⟨y, hy⟩ := hne
    have hyK : y ∈ K.space :=
      (isCompact_iff_compactSpace.2 ‹CompactSpace K.space›).isClosed.frontier_subset hy
    refine ⟨ψ.symm ⟨y, hyK⟩,
      (TopManifold.mem_boundary_iff_of_isOpenEmbedding ψ.isOpenEmbedding _).1 ?_⟩
    rw [ψ.apply_symm_apply]
    exact (boundary_eq_preimage_frontier hman).ge hy
  obtain ⟨g, fold, i₀, i₁, -, hgpc, -, hsl, hsame, -, hplace, hsecfold, hsec, hcov, hglue⟩ :=
    Hierarchy.exists_doubleGluing hV hset hXdef.symm (hman.of_homeomorph ψ.symm) hbX
  have := g.t2Space_space
  -- the torus in the body
  let chat : C((Circle × Circle) × ℝ, K.space) :=
    ⟨fun q => ⟨c q, interior_subset (hcK (mem_range_self q))⟩, hc.continuous.subtype_mk _⟩
  let Φ : (Circle × Circle) × ℝ ≃ₜ (Circle × Circle) × ℝ :=
    (hc'.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hrange)).trans
      hc.isEmbedding.toHomeomorph.symm
  have hΦ : ∀ q, c (Φ q) = c' q := fun q =>
    congrArg Subtype.val (hc.isEmbedding.toHomeomorph.apply_symm_apply _)
  let lift : C(Circle × Circle, (Circle × Circle) × ℝ) := ⟨fun p => (p, t₀), by fun_prop⟩
  let k : C(Circle × Circle, X) :=
    (ψ.symm : C(K.space, X)).comp (chat.comp ((Φ : C(_, _)).comp lift))
  have hk : ∀ p, (ψ (k p) : E3) = c' (p, t₀) := fun p =>
    (congrArg Subtype.val (ψ.apply_symm_apply _)).trans (hΦ _)
  have hkemb : IsEmbedding k := (k.continuous.isClosedEmbedding fun p q h => congrArg Prod.fst
    (hc'.injective ((hk p).symm.trans ((congrArg (fun x => (ψ x : E3)) h).trans (hk q))))
    ).isEmbedding
  let L := Fintype.linearCombination ℝ pos
  let FN : (Fin n → ℝ) → ℝ := fun x => F (L x)
  have hFN : ∀ x : X, FN x.1 = F (ψ x) := fun x => congrArg F (hψ x).symm
  have hkrange : range k = {x : X | FN x.1 = 0} := by
    refine Set.ext fun x => ⟨?_, fun hx => ?_⟩
    · rintro ⟨p, rfl⟩
      exact (hFN _).trans ((hlevel _).2 ⟨_, rfl, (hk p).symm⟩)
    · obtain ⟨⟨p, t⟩, rfl, hp⟩ := (hlevel _).1 ((hFN x).symm.trans hx)
      exact ⟨p, ψ.injective (Subtype.ext ((hk p).trans hp))⟩
  have hkinj : ∀ p, Injective (FundamentalGroup.map k p) := fun p a b h => by
    simp only [k, FundamentalGroup.map_comp_apply] at h
    refine FundamentalGroup.map_injective_of_homotopic_id (f := lift)
      (g := ⟨Prod.fst, continuous_fst⟩) ⟨ContinuousMap.Homotopy.refl _⟩ p ?_
    refine FundamentalGroup.map_injective_of_homotopic_id
      (f := (Φ : C((Circle × Circle) × ℝ, (Circle × Circle) × ℝ)))
      (g := (Φ.symm : C((Circle × Circle) × ℝ, (Circle × Circle) × ℝ)))
      ⟨(ContinuousMap.Homotopy.refl (ContinuousMap.id _)).cast
        (ContinuousMap.ext fun q => (Φ.symm_apply_apply q).symm) rfl⟩ _ ?_
    refine injective_map_collar chat core (fun p => Subtype.ext (hcore p)) hinj _ ?_
    exact FundamentalGroup.map_injective_of_homotopic_id (f := (ψ.symm : C(K.space, X)))
      (g := (ψ : C(X, K.space))) ⟨(ContinuousMap.Homotopy.refl (ContinuousMap.id _)).cast
        (ContinuousMap.ext fun q => (ψ.apply_symm_apply q).symm) rfl⟩ _ h
  have hrise' : ∀ s, ∀ z ∈ stdSimplex ℝ (Fin 4), FN (placeMap V s z) = 0 →
      HasRisingDirection (FN ∘ placeMap V s) z := fun s z hz h0 => by
    have hFV : FN ∘ placeMap V s = F ∘ Fintype.linearCombination ℝ (pos ∘ V s) :=
      funext fun w => congrArg F (linearCombination_placeMap V pos s w)
    rw [hFV]
    refine hrise _ (hpos.comp (hV s)) ?_ z hz ((congrFun hFV z).symm.trans h0)
    convert realVertices_mem_faces hK hX (body s) using 1
    ext b
    simp [mem_realVertices hK hX, hlabel]
  have hbd : ∀ x ∈ TopManifold.boundary 3 X, FN x.1 ≠ 0 := fun x hx h0 => by
    obtain ⟨q, hq⟩ := hzc _ ((hFN x).symm.trans h0)
    exact hbdX x hx (hcK ⟨q, hq⟩)
  obtain ⟨hf', hinj', hlpc, hob⟩ := doubledLevel_spec (F := FN) hplace hsec hcov hglue
    (hFc.comp L.continuous_of_finiteDimensional) hrise' k hkemb hkrange hkinj hbd
  have hloop := homotopic_refl_of_isPi1Injective hinj'
  obtain ⟨N, hN'⟩ := exists_isFine hf'
  -- the two readings agree on the body
  have hptb : ∀ s z, (pt (body s) z : E3) = Fintype.linearCombination ℝ (pos ∘ V s) z := fun s z =>
    hptp (body s) _ (hlabel s) z
  have hfoldb : ∀ k s z, (fold (Quot.mk g.Glued ⟨sideCopy k s, z⟩) : Fin n → ℝ) =
      placeMap V s z := fun k s z => by
    cases k
    exacts [(hplace s z).1, (hplace s z).2]
  have hψpt : ∀ k s z, ψ (fold (Quot.mk g.Glued ⟨sideCopy k s, z⟩)) = pt (body s) z :=
    fun k s z => Subtype.ext (by rw [hψ, hfoldb, linearCombination_placeMap, hptb])
  have hreadb : ∀ k s, readTetrahedron (fun y => FN (fold y)) (sideCopy k s) =
      readTetrahedron f (body s) := fun k s => funext fun z => by
    rw [hread, ← hψpt k]
    exact hFN _
  have hN : IsFine (conedGluing hK hX) f N := by
    refine ⟨fun t p h => ?_, fun t x y hxy j s hs s' hs' h1 h2 e1 e2 => ?_⟩
    · obtain ⟨s, rfl⟩ := hfull t (hreal _ _ h)
      exact hN'.ne_zero (sideCopy false s) p ((congrFun (hreadb false s) _).trans h)
    · obtain ⟨u, rfl⟩ := hfull t (hreal _ _ e1)
      exact hN'.unique (sideCopy false u) x y hxy j s hs s' hs' h1 h2
        ((congrFun (hreadb false u) _).trans e1) ((congrFun (hreadb false u) _).trans e2)
  set Q := traceState hf hN
  set Q' := traceState hf' hN'
  have hall : ∀ φ : Q.Crossing, ∃ s, body s = φ.tetrahedron := fun φ =>
    hfull _ (hreal _ _ (crossingParam_spec hf hN φ).2.1)
  have hQpts : ∀ k s, Q'.pts (sideCopy k s) = Q.pts (body s) := fun k s =>
    Set.ext fun p => by
      show 0 < readTetrahedron _ (sideCopy k s) _ ↔ 0 < readTetrahedron f (body s) _
      rw [hreadb k s]
  have hQrel : ∀ k s a p q, Q'.rel (sideCopy k s, a) p q ↔ Q.rel (body s, a) p q := by
    intro k s a p q
    have hside : faceSide (fun y => FN (fold y)) (sideCopy k s, a) (Ioi 0) =
        faceSide f (body s, a) (Ioi 0) := by
      unfold faceSide
      rw [hreadb k s]
    show _ ∧ _ ∧ JoinedIn _ _ _ ↔ _ ∧ _ ∧ JoinedIn _ _ _
    rw [hside]
  have hbglue : ∀ (k : Bool) (φ : Q.Crossing) s, body s = φ.tetrahedron → ∃ s',
      ((conedGluing hK hX).partner (φ.tetrahedron, φ.face)).1 = body s' ∧
        g.partner (sideCopy k s, φ.face) =
          (sideCopy k s', ((conedGluing hK hX).partner (φ.tetrahedron, φ.face)).2) ∧
        g.vertexMap (sideCopy k s, φ.face) =
          (conedGluing hK hX).vertexMap (φ.tetrahedron, φ.face) := by
    intro k φ s hs
    obtain ⟨s', hs'⟩ := hall φ.sheetFlip
    have hs'' : ((conedGluing hK hX).partner (φ.tetrahedron, φ.face)).1 = body s' := hs'.symm
    have hπ : ∀ b, b ≠ φ.face →
        V s' ((conedGluing hK hX).vertexMap (φ.tetrahedron, φ.face) b) = V s b := fun b hb => by
      have h := conedVertex_vertexMap hK hX (f := (φ.tetrahedron, φ.face)) hb
      rw [hs'', ← hs, hlabel, hlabel, Option.some.injEq] at h
      rw [← hs]
      exact hpos h
    have hne : s' ≠ s := fun e => conedGluing_partner_fst_ne hK hX (φ.tetrahedron, φ.face)
      (hs''.trans (e ▸ hs))
    have hsub : triangleSet V s φ.face ⊆ tetraSet V s' := fun v hv => by
      obtain ⟨b, hb, rfl⟩ := (mem_triangleSet V).1 hv
      exact (mem_tetraSet V).2 ⟨_, hπ b hb⟩
    have hpart : (g.partner (sideCopy k s, φ.face)).1 = sideCopy k s' := by
      cases k
      exacts [(hsame s φ.face s' hne hsub).1, (hsame s φ.face s' hne hsub).2]
    obtain ⟨h1, h2⟩ := vertexMap_eq_of_fold (fun y => fold y) (fun x : X => x.1)
      (hfoldb k s) (hfoldb k s') hpart (hV s') hπ
    exact ⟨s', hs'', h2.trans (Prod.ext rfl ((conedGluing hK hX).vertexMap_self _)), h1⟩
  refine ⟨N, Q, ?_, ?_, ?_⟩
  · -- development from the double
    let i₀' : C(K.space, g.space) := i₀.comp (ψ.symm : C(K.space, X))
    let back : C(g.space, K.space) := (ψ : C(X, K.space)).comp fold
    have hback : ∀ y, back (i₀' y) = y := fun y =>
      (congrArg ψ (hsec _).1).trans (ψ.apply_symm_apply y)
    have himg : ∀ s z, i₀' (pt (body s) z) = Quot.mk g.Glued ⟨sideCopy false s, z⟩ := fun s z => by
      show i₀ (ψ.symm (pt (body s) z)) = _
      rw [← hψpt false s z, ψ.symm_apply_apply]
      exact (hsecfold s z).1
    obtain ⟨U, hU⟩ := exists_placeTransfer hPi x₀ i₀' body (sideCopy false)
      (fun s => pt (body s)) (fun s z => hpt (body s) z) himg
    refine develops_of_body (Q' := Q') hbody (fun s u h => congrArg Prod.snd
        ((sideOf_sideCopy false s).symm.trans ((congrArg sideOf h).trans
          (sideOf_sideCopy false u))))
      (hQpts false) (hQrel false) hall (hbglue false) (FundamentalGroup.map i₀' x₀)
      (FundamentalGroup.mapOfEq back (hback x₀)) (fun a => ?_) U ?_
      (develops_traceState hf' hN' (i₀' x₀) hsl hloop)
    · obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath a)
      rw [show a = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) from hγ.symm,
        FundamentalGroup.mapOfEq_apply]
      exact congrArg Path.Homotopic.Quotient.mk
        (Path.ext (funext fun r => hback (γ r)) : ((γ.map i₀'.continuous).map back.continuous).cast
          (hback x₀).symm (hback x₀).symm = γ)
    · intro φ s s' hs hs'
      obtain ⟨u, hu, hpart, hvm⟩ := hbglue false φ s hs
      obtain rfl : s' = u := hbody (hs'.trans hu)
      have hz : (faceCentre φ.face : Fin 4 → ℝ) φ.face = 0 := faceCentre_apply_self _
      have hglued : gluedPoint g (sideCopy false s, φ.face) (faceCentre φ.face) =
          ⟨sideCopy false s', (gluedPoint (conedGluing hK hX) (φ.tetrahedron, φ.face)
            (faceCentre φ.face)).2⟩ := by
        show (⟨(g.partner (sideCopy false s, φ.face)).1,
          relabelPoint (g.vertexMap (sideCopy false s, φ.face))⁻¹ (faceCentre φ.face)⟩ :
            Σ _ : Fin (m + m), stdSimplex ℝ (Fin 4)) = _
        rw [hpart, hvm]
        rfl
      have heq : pt (body s) (faceCentre φ.face) = pt (body s') (gluedPoint (conedGluing hK hX)
          (φ.tetrahedron, φ.face) (faceCentre φ.face)).2 := by
        rw [← hψpt false, ← hψpt false, ← hglued]
        exact congrArg (fun y => ψ (fold y)) 
          (mk_gluedPoint (g := g) (f := (sideCopy false s, φ.face)) hz)
      show shift (i₀' x₀) ⟨sideCopy false s, faceCentre φ.face⟩
        (gluedPoint g (sideCopy false s, φ.face) (faceCentre φ.face)) = _
      rw [hglued, hU s s' _ _ heq, hs', hs]
      rfl
  · -- two copies are no union of spheres
    exact not_isSpherical_of_bodies (Q' := Q') hbody sideCopy
      ⟨fun p q h => by
        have := congrArg sideOf h
        rwa [sideOf_sideCopy, sideOf_sideCopy] at this,
        fun u => ⟨sideOf u, sideCopy_sideOf u⟩⟩
      hQpts hQrel hall hbglue (not_isSpherical_traceState hf' hN' hsl hloop hob)
  · -- the places in the collar
    obtain ⟨d, hd⟩ := exists_collarPlaces x₀ chat core (fun p => Subtype.ext (hcore p)) p₁
    refine isCarried_traceState hf hN _
      (fun a => hPi.place x₀ a.1 (pt a.1 a.2) * d (invFun c (pt a.1 a.2 : E3)))
      (fun t z h0 => ?_) fun φ z hz h0 => ?_
    · obtain ⟨q, hq⟩ := hzc _ ((hread t z).symm.trans h0)
      obtain ⟨r, hr, hball⟩ :=
        Metric.mem_nhds_iff.1 (hc.isOpen_range.mem_nhds (⟨q, hq⟩ : (pt t z : E3) ∈ range c))
      have hnear : ∀ᶠ z' in 𝓝 z, (pt t z' : E3) ∈ Metric.ball (pt t z : E3) r :=
        (continuous_subtype_val.comp (pt t).continuous).continuousAt.eventually_mem
          (Metric.ball_mem_nhds _ hr)
      filter_upwards [hnear] with z' hz' _
      obtain ⟨q', hq'⟩ := hball hz'
      let seg := hPi.pieceSegment (hpt t z) (hpt t z')
      have hin : ∀ s, (seg s : E3) ∈ range c := fun s => hball (hPi.pieceSegment_mem
        (hpt t z) (hpt t z') (convex_ball _ _) (Metric.mem_ball_self hr) hz' s)
      let e := hc.isEmbedding.toHomeomorph
      let δ : Path q q' :=
        { toFun := fun s => e.symm ⟨seg s, hin s⟩
          continuous_toFun := e.symm.continuous.comp
            ((continuous_subtype_val.comp seg.continuous).subtype_mk _)
          source' := e.symm_apply_eq.2 (Subtype.ext (by simp [seg, e, hq]))
          target' := e.symm_apply_eq.2 (Subtype.ext (by simp [seg, e, hq'])) }
      have hzq : pt t z = chat q := Subtype.ext hq.symm
      have hzq' : pt t z' = chat q' := Subtype.ext hq'.symm
      have hseg : basedClass x₀ seg = basedClass x₀ (δ.map chat.continuous) :=
        (congrArg (basedClass x₀) (Path.ext (funext fun s => Subtype.ext
          (congrArg Subtype.val (e.apply_symm_apply ⟨seg s, hin s⟩)).symm) :
          seg = (δ.map chat.continuous).cast hzq hzq')).trans (basedClass_cast x₀ hzq hzq' _)
      show (hPi.place x₀ t (pt t z) * d (invFun c (pt t z : E3)))⁻¹ *
        (hPi.place x₀ t (pt t z') * d (invFun c (pt t z' : E3))) ∈ _
      rw [← hPi.place_mul_segment x₀ (hpt t z) (hpt t z'), hseg, ← hq, ← hq',
        leftInverse_invFun hc.injective q, leftInverse_invFun hc.injective q', mul_inv_rev]
      convert hd q q' δ using 1
      group
    · have e := hface φ.1 φ.2 z hz h0
      set z' := gluedPoint (conedGluing hK hX) φ z
      show hPi.place x₀ φ.1 (pt φ.1 z) * d (invFun c (pt φ.1 z : E3)) =
        hPi.pieceShift x₀ φ.1 z'.1 *
          (hPi.place x₀ z'.1 (pt z'.1 z'.2) * d (invFun c (pt z'.1 z'.2 : E3)))
      rw [show pt z'.1 z'.2 = pt φ.1 z from e.symm,
        hPi.pieceShift_eq x₀ (hpt φ.1 z) (e ▸ hpt _ z'.2 : (pt φ.1 z : E3) ∈ _)]
      group

end LowDimensionalTopology.Tower
