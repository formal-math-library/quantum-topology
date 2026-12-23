/-
The pattern of an essential disc in a placed complex.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.DiscPattern.Count
import Canon.Diagram.MoveBound.Proofs.Tower.DiscPattern.Rim
import Canon.Other.Proofs.Lemmas.Manifold.PL.DiscZeroSet
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.LoopBridge.Disc
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The pattern of an essential disc

In a subdivision of a placed complex that has the disc and the polytopes, polygons and edges as
subcomplexes, the disc, proper or in the boundary, is pushed to one side as a piece of a zero set.
The piece leaves a disc in the pattern sense with at most two points on an edge for each flat part
of the disc, and the straight polygon through its points on the lakes is essential in whatever
sense the rim was: for any map on the given part of the boundary.

## Main results

* `LowDimensionalTopology.Tower.exists_discPattern`.
-/

open Set Canon Canon.TriangleSurface NormalSurfaces.Knottedness PatternedComplex

noncomputable section

namespace LowDimensionalTopology.Tower

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : PatternedComplex} {pos : Fin Q.size → E} {L : Finset (E →ᴬ[ℝ] ℝ)} {U V R : Set E}

omit [FiniteDimensional ℝ E] in
/-- A set closed for the cells is a union of cells. -/
theorem isCellUnion_of_isSignClosed (hU : IsSignClosed L U) (hb : Bornology.IsBounded U)
    (hV : IsSignClosed L V) (hVU : V ⊆ U) : IsCellUnion (signComplex L U) V :=
  ⟨by rwa [hU.space_signComplex hb], fun _ hs h => convexHull_subset_of_openFace_inter hV hs h⟩

/-- A proper disc, or a disc in the boundary, that is closed for the cells is pushed to a piece
whose crossed edges leave it. -/
theorem exists_pushed_piece {j : (Fin 2 → ℝ) → E}
    (hX : IsPLManifoldSet 3 (signComplex L U).space)
    (hR : ∃ W, IsOpen W ∧ R = plBoundary 3 (signComplex L U).space ∩ W)
    (hj : IsPLDiscIn (signComplex L U).space R j ∨ IsPiecewiseAffineOn j (plBall 2) ∧
      InjOn j (plBall 2) ∧ j '' plBall 2 ⊆ plBoundary 3 (signComplex L U).space)
    (hD : IsSignClosed L (j '' plBall 2))
    {Y : Type*} [TopologicalSpace Y] (ρ : C(R, Y)) (hess : IsEssential R ρ (j '' plSphere 1)) :
    ∃ (h : E → ℝ) (j' : (Fin 2 → ℝ) → E), (∀ v, h v ≠ 0) ∧
      IsPLDiscIn (signComplex L U).space R j' ∧
      IsEssential R ρ (j' '' plSphere 1) ∧
      IsZeroPiece (signComplex L U) h (j' '' plBall 2) ∧
      ∀ a ∈ (signComplex L U).faces, IsCrossed h a →
        (∃ u ∈ a, u ∈ j '' plBall 2) ∧ Disjoint (openFace a) (j '' plBall 2) := by
  classical
  set K := signComplex L U
  set S := j '' plBall 2
  have hK : K.faces.Finite := finite_faces_signComplex L U
  obtain ⟨hpl, hinj, hSK⟩ : IsPiecewiseAffineOn j (plBall 2) ∧ InjOn j (plBall 2) ∧ S ⊆ K.space :=
    hj.elim (fun h => ⟨h.isPiecewiseAffineOn, h.injOn, h.mapsTo.image_subset⟩)
      fun h => ⟨h.1, h.2.1, fun y hy => (h.2.2 hy).1⟩
  obtain ⟨K₂, hK₂, hsp, hmem⟩ := exists_subcomplex_space hK hSK
    fun s hs h => convexHull_subset_of_openFace_inter hD hs h
  obtain ⟨hT, hrimT, hsimp⟩ := isDisc_topFaces_of_image_eq hK₂ hpl hinj hsp.symm
  set T := topFaces hK₂ 2
  have hS : ∀ s ∈ simplices T, s ∈ K.faces ∧ convexHull ℝ (s : Set E) ⊆ S := fun s hs => by
    rw [hsimp, hK₂.mem_toFinset] at hs
    exact (hmem s).1 hs
  have hin : ∀ s ∈ K.faces, (s : Set E) ⊆ S → ∃ t ∈ T, s ⊆ t := fun s hs hsS => by
    have hs₂ : s ∈ simplices T := by
      rw [hsimp, hK₂.mem_toFinset, hmem]
      exact ⟨hs, convexHull_subset_of_vertices hD hs hsS⟩
    exact (mem_simplices.1 hs₂).2
  have hTK : ∀ t ∈ T, t ∈ K.faces ∧ convexHull ℝ (t : Set E) ⊆ S := fun t ht =>
    (hmem t).1 ((mem_topFaces hK₂).1 ht).1
  have hvert : ∀ v ∈ vertices T, v ∈ S := fun v hv => by
    obtain ⟨t, ht, hvt⟩ := mem_vertices.1 hv
    exact (hTK t ht).2 (subset_convexHull ℝ _ hvt)
  have hbd : (∀ s ∈ simplices T,
      convexHull ℝ (s : Set E) ⊆ plBoundary 3 K.space ↔ s ∈ simplices (boundary T)) ∨
      ∀ t ∈ T, convexHull ℝ (t : Set E) ⊆ plBoundary 3 K.space := by
    refine hj.imp (fun hj s hs => ?_) fun h t ht => (hTK t ht).2.trans h.2.2
    obtain ⟨hsK, hsS⟩ := hS s hs
    refine ⟨fun hsb => ?_, fun hsb => ?_⟩
    · obtain ⟨y, hy⟩ := openFace_nonempty (K.nonempty_of_mem_faces hsK)
      have hy' := openFace_subset_convexHull s hy
      obtain ⟨e, he, hye⟩ := mem_iUnion₂.1
        (hrimT.superset (hj.inter_plBoundary.subset ⟨hsS hy', hsb hy'⟩))
      obtain ⟨-, t, ht, het⟩ := mem_edges.1 (TriangleSurface.mem_boundary.1 he).1
      exact mem_simplices.2 ⟨K.nonempty_of_mem_faces hsK, e, he, face_subset_of_mem hsK
        (K.down_closed (hTK t ht).1 het
          (Finset.coe_nonempty.1 ((convexHull_nonempty_iff (𝕜 := ℝ)).1 ⟨y, hye⟩))) hy hye⟩
    · obtain ⟨-, e, he, hse⟩ := mem_simplices.1 hsb
      exact fun y hy => (hj.inter_plBoundary.superset (hrimT.subset
        (mem_iUnion₂.2 ⟨e, he, convexHull_mono (Finset.coe_subset.2 hse) hy⟩))).2
  obtain ⟨ε, hε, hpush⟩ := exists_pushed_disc hK hX hT (fun t ht => (hTK t ht).1)
    (fun s hs hsT => hin s hs fun v hv => hvert v (hsT hv)) hbd hR ρ
    (hrimT.symm ▸ hess)
  set h : E → ℝ := fun v => if v ∈ vertices T then ε / 2 else -1 with hh
  obtain ⟨j', hj', hess', hV⟩ := hpush h (fun v hv => by simp [h, hv, hε])
    (fun b _ hb => by simp [h, hb]) (fun v hv b _ hb => by simp [h, hv, hb, hε])
  have hne : ∀ v, h v ≠ 0 := fun v => by simp only [h]; split_ifs <;> simp [hε.ne']
  refine ⟨h, j', hne, hj', hess',
    ⟨hK, hne, (isCompact_plBall 2).image_of_continuousOn hj'.isPiecewiseAffineOn.1, hV⟩,
    fun a ha hc => ?_⟩
  obtain ⟨⟨p, hp, hp'⟩, q, hq, hq'⟩ := hc
  have hsign : ∀ v, (0 < h v ↔ v ∈ vertices T) := fun v => by
    by_cases hv : v ∈ vertices T <;> simp [h, hv, hε]
  have hleave : ∀ u ∈ a, h u < 0 → Disjoint (openFace a) S := fun u hu hu' =>
    Set.disjoint_left.2 fun x hx hxS => by
      have hsub := convexHull_subset_of_openFace_inter hD ha ⟨x, hx, hxS⟩
      obtain ⟨t, ht, hat⟩ := hin a ha ((subset_convexHull ℝ _).trans hsub)
      exact hu'.not_gt ((hsign u).2 (mem_vertices.2 ⟨t, ht, hat hu⟩))
  exact ⟨⟨p, hp, hvert p ((hsign p).1 hp')⟩, hleave q hq hq'⟩

omit [FiniteDimensional ℝ E] in
/-- The rim of a disc is connected. -/
theorem isConnected_image_plSphere {j : (Fin 2 → ℝ) → E}
    (hj : IsPiecewiseAffineOn j (plBall 2)) : IsConnected (j '' plSphere 1) := by
  obtain ⟨e, -, he⟩ := exists_homeomorph_disc_plBall
  rw [← he]
  refine ((isConnected_sphere ?_ 0 zero_le_one).image e e.continuous.continuousOn).image j ?_
  · rw [← Module.finrank_eq_rank]
    simp
  · rw [he]
    exact hj.1.mono (plSphere_subset_plBall 1)

/-- **The pattern of an essential disc in a placed complex.** -/
theorem exists_discPattern (hQ : IsPlaced Q pos) (hZ : IsPLManifoldSet 3 (placedSpace Q pos))
    (hR : ∃ U, IsOpen U ∧ R = plBoundary 3 (placedSpace Q pos) ∩ U)
    {B : Fin Q.size → Prop}
    (hB : ∀ d, Q.kind d ≠ .glued → (facet Q pos d ∩ R).Nonempty → Q.kind d = .lake ∧ B d)
    (hconv : ∀ d, Q.kind d = .lake → Convex ℝ (facet Q pos d ∩ R))
    {j : (Fin 2 → ℝ) → E} (hj : IsPLDiscIn (placedSpace Q pos) R j ∨
      IsPiecewiseAffineOn j (plBall 2) ∧ InjOn j (plBall 2) ∧
        j '' plBall 2 ⊆ plBoundary 3 (placedSpace Q pos))
    {Y : Type*} [TopologicalSpace Y] (ρ : C(R, Y)) (hess : IsEssential R ρ (j '' plSphere 1))
    {ι : Type*} [Fintype ι] {tri : ι → Finset E}
    (hS : j '' plBall 2 = ⋃ i, convexHull ℝ (tri i : Set E)) :
    ∃ (D : Q.Pattern) (x : Point D.count → E) (n : ℕ) (r : ℕ → Point D.count) (g : C(Circle, R)),
      D.IsDisc ∧ 0 < n ∧ (∀ d, D.count d ≤ 2 * Fintype.card ι) ∧
      (∀ p : Point D.count,
        x p ∈ openEdge Q pos p.1 ∧ x (D.flipPoint p) = x p ∧ x (D.gluePoint p) = x p) ∧
      (∀ p : Point D.count, Q.kind p.1 = .lake → B p.1) ∧
      (∀ i, r (i + n) = r i ∧ Q.kind (r i).1 = .lake ∧ x (r (i + 1)) = x (D.arc (r i)) ∧
        r (i + 1) ≠ D.arc (r i) ∧
          StateCircles.circleSetoid D.flipPoint D.gluePoint (D.arc (r i)) (r (i + 1))) ∧
      (∀ p : Point D.count, Q.kind p.1 = .lake → ∃ i, p = r i ∨ p = D.arc (r i)) ∧
      (∀ i : ℕ, ∀ t ∈ Icc (0 : ℝ) 1, (g (Circle.exp (2 * Real.pi * ((i + t) / n))) : E) =
        (1 - t) • x (r i) + t • x (D.arc (r i))) ∧
      ¬ (ρ.comp g).Nullhomotopic := by
  classical
  let seg : Fin Q.size → Finset E := fun d => {pos d, pos (Q.flip d)}
  let reg : Fin Q.size → Finset E := fun d =>
    (Finset.univ.filter fun e => Q.SameRegion d e).image pos
  let cel : Fin Q.size → Finset E := fun d =>
    (Finset.univ.filter fun e => Q.cellSetoid d e).image pos
  obtain ⟨L, hL⟩ := exists_isSignClosed_convexHull
    (S := range seg ∪ range reg ∪ range cel ∪ range tri) (((Set.finite_range seg).union
      (Set.finite_range reg)).union (Set.finite_range cel) |>.union (Set.finite_range tri))
  have hseg : ∀ d, IsSignClosed L (segment ℝ (pos d) (pos (Q.flip d))) := fun d => by
    rw [← convexHull_pair, ← Finset.coe_pair]
    exact hL _ (.inl (.inl (.inl ⟨d, rfl⟩)))
  have hreg : ∀ d, IsSignClosed L (facet Q pos d) := fun d => by
    have := hL _ (.inl (.inl (.inr ⟨d, rfl⟩)))
    simpa [reg, facet, regionCorners] using this
  have hcel : ∀ d, IsSignClosed L (cellBody Q pos d) := fun d => by
    have := hL _ (.inl (.inr ⟨d, rfl⟩))
    simpa [cel, cellBody, cellCorners] using this
  have hU : IsSignClosed L (placedSpace Q pos) := by
    have := IsSignClosed.biUnion (S := (univ : Set (Fin Q.size))) fun d _ => hcel d
    simpa [placedSpace] using this
  have hball : IsSignClosed L (j '' plBall 2) := by
    have := IsSignClosed.biUnion (S := (univ : Set ι)) fun i _ => hL (tri i) (.inr ⟨i, rfl⟩)
    simpa [hS] using this
  have hb : Bornology.IsBounded (placedSpace Q pos) :=
    (isCompact_iUnion fun d => isCompact_cellBody).isBounded
  have hsp := hU.space_signComplex hb
  have hcell : ∀ d, cellBody Q pos d ⊆ placedSpace Q pos := subset_iUnion (cellBody Q pos)
  have hfac : ∀ d, facet Q pos d ⊆ placedSpace Q pos := fun d =>
    (facet_subset_cellBody (Setoid.refl' _ _)).trans (hcell d)
  rw [← hsp] at hR hj hZ
  obtain ⟨h, j', -, hj', hess', hP, hcross⟩ := exists_pushed_piece hZ hR hj hball ρ hess
  set K := signComplex L (placedSpace Q pos)
  have C : IsPlacedCut Q pos K h (j' '' plBall 2) :=
    ⟨hQ, hZ, hP, hsp, fun d => isCellUnion_of_isSignClosed hU hb (hcel d) (hcell d),
      fun d => isCellUnion_of_isSignClosed hU hb (hreg d) (hfac d),
      fun d => isCellUnion_of_isSignClosed hU hb (hseg d)
        ((hQ.segment_subset_facet (Equiv.Perm.SameCycle.refl _ _)).trans (hfac d))⟩
  have hdisc := convex_plBall 2
  have : CompactSpace (plBall 2) := isCompact_iff_compactSpace.1 (isCompact_plBall 2)
  have : ContractibleSpace (plBall 2) := hdisc.contractibleSpace ⟨0, by simp [plBall]⟩
  have : LocallyPathConnectedSpace (plBall 2) := hdisc.locallyPathConnectedSpace
  let e : plBall 2 ≃ₜ (j' '' plBall 2 : Set E) := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.Set.imageOfInjOn j' (plBall 2) hj'.injOn)
    ((continuousOn_iff_continuous_domRestrict.1 hj'.isPiecewiseAffineOn.1).subtype_mk _)
  have : ContractibleSpace (j' '' plBall 2 : Set E) := e.symm.contractibleSpace
  have : LocallyPathConnectedSpace (j' '' plBall 2 : Set E) :=
    e.symm.isOpenEmbedding.locallyPathConnectedSpace
  have hrim : j' '' plBall 2 ∩ plBoundary 3 K.space ⊆ R :=
    hj'.inter_plBoundary.subset.trans hj'.rim_subset
  have hconn := isConnected_image_plSphere hj'.isPiecewiseAffineOn
  have hnull : ∀ {S : Set E} (hS' : S ⊆ R), S = j' '' plSphere 1 →
      ¬ (ρ.comp (⟨inclusion hS', continuous_inclusion hS'⟩ : C(S, R))).Nullhomotopic := by
    rintro S hS' rfl
    exact hess'.2
  rw [← hj'.inter_plBoundary] at hconn
  obtain ⟨D, x, n, r, g, hD, hn, hle, hrest⟩ := C.exists_rimPattern hrim hB ρ hconv
    hconn.isPreconnected hconn.nonempty (hnull hrim hj'.inter_plBoundary)
  refine ⟨D, x, n, r, g, hD, hn, fun d => (hle d).trans
    (C.count_le (A := fun i => convexHull ℝ (tri i : Set E)) (fun i => convex_convexHull ℝ _)
      (fun a ha _ => ?_) d), hrest⟩
  obtain ⟨haK, hac, -⟩ := C.piece.mem_faces.1 ha
  obtain ⟨⟨u, hu, huS⟩, hdis⟩ := hcross a haK hac
  rw [hS] at huS hdis
  obtain ⟨i, hi⟩ := mem_iUnion.1 huS
  exact ⟨u, hu, i, hi, fun k => hdis.mono_right (subset_iUnion_of_subset k subset_rfl)⟩

end LowDimensionalTopology.Tower
