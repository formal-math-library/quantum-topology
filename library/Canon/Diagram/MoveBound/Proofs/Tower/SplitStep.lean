/-
A split link is split by a bounded homeomorphism.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.LeastSphere
import Canon.Diagram.MoveBound.Proofs.Tower.LeastSphere.Bound
import Canon.Diagram.MoveBound.Proofs.Tower.Alexander.Standard
import Canon.Diagram.MoveBound.Proofs.Tower.PatternSides
import Canon.Diagram.MoveBound.Proofs.Tower.PatternSphere
import Canon.Diagram.MoveBound.Proofs.Tower.SphereCut
import Canon.Diagram.MoveBound.Proofs.Tower.SphereCut.Ball
import Canon.Diagram.MoveBound.Proofs.Tower.SplitParts
import Canon.Diagram.MoveBound.Proofs.Tower.SplitSphere
import Canon.Lemmas.LowDimensionalTopology.Tower.LinkBall

/-!
# A bounded splitting

If polygons are split then a sphere of boundedly many triangles separates two of them, and its
straightening puts some of them inside a simplex and the others outside.

## Main results

* `LowDimensionalTopology.Tower.exists_split_step`, `LowDimensionalTopology.Tower.exists_isPLWithin_of_unsplit_parts`.
-/

open Set Bornology Reidemeister Diagram Geometry Canon Canon.TetraComplex Canon.Triangulation

noncomputable section

namespace LowDimensionalTopology.Tower

/-- A finite family closed under faces and meeting in faces is a complex with its hull as space. -/
theorem exists_complex_of_finset (T : Finset (Finset (EuclideanSpace ℝ (Fin 3))))
    (hT : ∀ s ∈ T, s.Nonempty ∧ s.card ≤ 4 ∧
      AffineIndependent ℝ ((↑) : s → EuclideanSpace ℝ (Fin 3)) ∧ ∀ u ⊆ s, u.Nonempty → u ∈ T)
    (hglue : ∀ s ∈ T, ∀ u ∈ T, convexHull ℝ (s : Set _) ∩ convexHull ℝ (u : Set _) ⊆
      convexHull ℝ ((s : Set (EuclideanSpace ℝ (Fin 3))) ∩ u)) :
    ∃ K : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)), K.faces = (T : Set _) ∧
      K.space = ⋃ s ∈ T, convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))) := by
  refine ⟨{ faces := (T : Set _)
            isRelLowerSet_faces := fun s hs =>
              ⟨(hT s hs).1, fun u hu hne => (hT s hs).2.2.2 u hu hne⟩
            indep := fun hs => (hT _ hs).2.2.1
            inter_subset_convexHull := fun hs ht => hglue _ hs _ ht }, rfl, rfl⟩

/-- A vertex of the complex is a numbered vertex. -/
theorem exists_numbered {K : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))}
    {T : Triangulation K.space} {ι : Fin T.numVertices ↪ EuclideanSpace ℝ (Fin 3)}
    (hface : ∀ s, s ∈ T.complex.faces ↔ s.map ι ∈ K.faces)
    (hT : ∀ x, (T.spaceHomeo x : EuclideanSpace ℝ (Fin 3)) = ∑ i, x.1 i • ι i)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : {x} ∈ K.faces) : ∃ p, ι p = x := by
  obtain ⟨⟨w, hw⟩, hwx⟩ := T.spaceHomeo.surjective
    ⟨x, SimplicialComplex.convexHull_subset_space hx (subset_convexHull ℝ _ (by simp))⟩
  rw [T.space_geometricComplex] at hw
  obtain ⟨s, hs, hws⟩ := mem_iUnion₂.1 hw
  have hsum : (∑ i, w i • ι i) = ∑ i ∈ s, w i • ι i :=
    (Finset.sum_subset (Finset.subset_univ s) fun i _ hi => by rw [hws.2 i hi, zero_smul]).symm
  have hmem : x ∈ convexHull ℝ (s.map ι : Set (EuclideanSpace ℝ (Fin 3))) := by
    rw [show x = ∑ i ∈ s, w i • ι i from
      ((congrArg Subtype.val hwx).symm.trans (hT _)).trans hsum, Finset.coe_map]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ => hws.1.1 i)
      ((Finset.sum_subset (Finset.subset_univ s) fun i _ hi => hws.2 i hi).trans hws.1.2)
      fun i hi => subset_convexHull ℝ _ (mem_image_of_mem _ hi)
  have h2 := K.inter_subset_convexHull hx ((hface s).1 hs)
    ⟨subset_convexHull ℝ _ (by simp), hmem⟩
  by_contra hne
  push Not at hne
  rw [Finset.coe_singleton, singleton_inter_eq_empty.2 (by simp [hne]),
    convexHull_empty] at h2
  exact h2

/-- An end of a segment inside a simplex inside the segment is a vertex of the simplex. -/
theorem mem_of_end {a b : EuclideanSpace ℝ (Fin 3)} {s : Finset (EuclideanSpace ℝ (Fin 3))}
    (hs : convexHull ℝ (s : Set _) ⊆ segment ℝ a b) (ha : a ∈ convexHull ℝ (s : Set _)) :
    a ∈ s := by
  rcases eq_or_ne a b with rfl | hab
  · rw [segment_same] at hs
    obtain ⟨x, hx⟩ : s.Nonempty := by
      by_contra hn
      rw [Finset.not_nonempty_iff_eq_empty.1 hn, Finset.coe_empty, convexHull_empty] at ha
      exact ha
    exact (hs (subset_convexHull ℝ _ hx) : x = a) ▸ hx
  by_contra hn
  have hconv : Convex ℝ (AffineMap.lineMap (k := ℝ) a b '' Ioc (0 : ℝ) 1) :=
    (convex_Ioc (0 : ℝ) 1).affine_image _
  have hsub : (s : Set _) ⊆ AffineMap.lineMap (k := ℝ) a b '' Ioc (0 : ℝ) 1 := fun x hx => by
    have hx' := hs (subset_convexHull ℝ _ hx)
    rw [segment_eq_image_lineMap] at hx'
    obtain ⟨t, ht, rfl⟩ := hx'
    refine ⟨t, ⟨ht.1.lt_of_ne fun h0 => hn ?_, ht.2⟩, rfl⟩
    rwa [← h0, AffineMap.lineMap_apply_zero] at hx
  obtain ⟨t, ht, hta⟩ := convexHull_min hsub hconv ha
  exact ht.1.ne'
    (AffineMap.lineMap_injective ℝ hab (hta.trans (AffineMap.lineMap_apply_zero a b).symm))

/-- There are at most as many kinds of disc as sets of vertices. -/
theorem card_discParts_le {V : Type*} [LinearOrder V] (s : Finset V) :
    (discParts s).card ≤ 2 ^ s.card :=
  (Finset.card_filter_le _ _).trans (Finset.card_powerset s).le

/-- **A split link is split by a bounded homeomorphism.** -/
theorem exists_split_step
    (halexander : ∀ T : Finset (Finset (EuclideanSpace ℝ (Fin 3))),
      (∀ t ∈ T, AffineIndependent ℝ ((↑) : t → EuclideanSpace ℝ (Fin 3))) →
      (∀ s ∈ T, ∀ t ∈ T, convexHull ℝ (s : Set _) ∩ convexHull ℝ (t : Set _) ⊆
        convexHull ℝ ((s : Set (EuclideanSpace ℝ (Fin 3))) ∩ t)) →
      TriangleSurface.IsSurface T → TriangleSurface.boundary T = ∅ → TriangleSurface.IsConnected T →
      TriangleSurface.eulerChar T = 2 →
      IsStandardSphere (iteratedExp 30 (T.card + 30))
        (⋃ t ∈ T, convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin 3)))))
    {l μ : ℕ} [NeZero μ] (v : Fin l × ZMod μ → EuclideanSpace ℝ (Fin 3))
    (hs : ¬ IsUnsplit v) :
    ∃ (h : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)) (S : Finset (Fin l))
      (b : AffineBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 3))),
      HasPieces (iteratedExp 40 (l * μ + 40)) h ∧ IsBounded {x | h x ≠ x} ∧ S.Nonempty ∧
      S ≠ Finset.univ ∧
      (∀ i ∈ S, ∀ t, h (polyCurve v i t) ∈ interior (convexHull ℝ (range b))) ∧
      ∀ i ∉ S, ∀ t, h (polyCurve v i t) ∉ convexHull ℝ (range b) := by
  classical
  obtain ⟨i, j, c, hc, hoff, hij⟩ : ∃ i j, IsApart v i j := by
    simpa [isUnsplit_iff] using hs
  obtain ⟨bB, F, hcurve, hFcard, hF, hFglue, hFspace, -, hedge⟩ := exists_linkBall v
  obtain ⟨K, hKf, hKs⟩ := exists_complex_of_finset F hF hFglue
  rw [← hFspace] at hKs
  have hK : K.faces.Finite := hKf ▸ F.finite_toSet
  have hconv : Convex ℝ K.space := hKs ▸ convex_convexHull ℝ _
  have hne : (interior K.space).Nonempty := ⟨_, hKs ▸ hcurve i 0⟩
  obtain ⟨T, ι, hface, hT, hpseudo, ⟨ε, hε⟩, hex, hX, htets⟩ :=
    exists_ballTriangulation hK hconv hne
  -- the vertices of the polygons are vertices
  have hnum : ∀ a, ∃ p, ι p = v a := fun a => by
    obtain ⟨s, hs, -, hsX, has⟩ := hedge a (v a) (left_mem_segment ℝ _ _)
    refine exists_numbered hface hT ?_
    rw [hKf, Finset.mem_coe]
    exact (hF s hs).2.2.2 _ (Finset.singleton_subset_iff.2 (mem_of_end hsX has))
      (Finset.singleton_nonempty _)
  have hstart : ∀ a : Fin l, polyCurve v a 0 = v (a, 0) := fun a => by
    rw [show (0 : ℝ) = ((0 : ℤ) : ℝ) + 0 by simp, polyCurve_intCast_add v a 0 (by simp)]
    simp [edgePoint]
  obtain ⟨p, hp⟩ := hnum (i, 0)
  obtain ⟨q, hq⟩ := hnum (j, 0)
  -- the sphere of a zero piece
  set L := ⋃ a, range (polyCurve v a) with hL
  obtain ⟨K', h₀, D, W, hsub, hD, hsc, hlpc, hDint, hDL, -, hfr, hxW, hyW, hsign⟩ :=
    exists_separating_zeroPiece hK hKs (convex_convexHull ℝ _)
      ((finite_range bB).isCompact_convexHull ℝ) (L := L)
      (isCompact_iUnion fun a => isCompact_range_polyCurve v a)
      (iUnion_subset fun a => range_subset_iff.2 (hcurve a)) hc
      (fun y hy => by
        obtain ⟨a, t, ht⟩ := mem_iUnion.1 hy
        exact hoff a _ ⟨y, rfl⟩ t ht)
      (mem_iUnion_of_mem i (mem_range_self (0 : ℝ))) (mem_iUnion_of_mem j (mem_range_self (0 : ℝ)))
      hij
  have := hsc
  have := hlpc
  have : PreconnectedSpace K.space :=
    isPreconnected_iff_preconnectedSpace.1 hconv.isPreconnected
  obtain ⟨chain, hchain, hbd⟩ := exists_chain hX p q
  set ν := T.tetraComplex.edges.filter fun e =>
    convexHull ℝ (e.map ι : Set (EuclideanSpace ℝ (Fin 3))) ⊆ L with hν
  have hclosed : IsClosed K.space := hKs ▸ ((finite_range bB).isClosed_convexHull ℝ)
  have hM : IsTopologicalManifoldWithBoundary 3 K.space :=
    isTopologicalManifoldWithBoundary_of_convex hconv hclosed hne
      (hKs ▸ ((finite_range bB).isCompact_convexHull ℝ).isBounded)
  obtain ⟨P, hP, hR, hPc, hvv, hprim⟩ := exists_vertex_sphere hpseudo hε hex hchain
    (exists_isOddSphere_of_zeroPiece hK hface hT hM hsub hD (hKs ▸ hDint) hfr hsign
      (hp ▸ hstart i ▸ hxW) (hq ▸ hstart j ▸ hyW) hchain hbd (ν := ν)
      fun e he => hDL.mono_right (Finset.mem_filter.1 he).2)
  have hemb := isEmbeddedAt_ballTriangulation hT
  obtain ⟨S₂, hcard, hind, hint, hsurf, hb, hconn, hchi, hspace⟩ :=
    exists_patternSphere hpseudo hemb hR hP.isAcyclic hPc hP.closed
  obtain ⟨h, b, hh, hbdd, himg⟩ := halexander S₂ hind hint hsurf hb hconn hchi
  rw [← hspace] at himg
  -- the polygons miss the sphere
  have hmiss : ∀ a t, polyCurve v a t ∉ patternSpace ι P := fun a t hz => by
    obtain ⟨d, hd⟩ := mem_iUnion.1 (range_polyCurve_subset v a (mem_range_self t))
    obtain ⟨s, hs, hs2, hsX, hzs⟩ := hedge (a, d) _ hd
    obtain ⟨r, hr, hrs⟩ : ∃ r ∈ T.complex.faces, r.map ι = s := by
      have hsub : ∀ x ∈ s, ∃ p, ι p = x := fun x hx => exists_numbered hface hT (by
        rw [hKf, Finset.mem_coe]
        exact (hF s hs).2.2.2 _ (Finset.singleton_subset_iff.2 hx) (Finset.singleton_nonempty _))
      have hmap : (s.preimage ι ι.injective.injOn).map ι = s := by
        ext x
        simp only [Finset.mem_map, Finset.mem_preimage]
        exact ⟨fun ⟨p, hp, e⟩ => e ▸ hp, fun hx => ⟨_, (hsub x hx).choose_spec.symm ▸ hx,
          (hsub x hx).choose_spec⟩⟩
      exact ⟨_, (hface _).2 (by rw [hmap, hKf]; exact hs), hmap⟩
    obtain ⟨t₀, ht₀, hrt⟩ := exists_tet_superset hX hr
    refine disjoint_left.1 (disjoint_patternSpace_face hemb hR ht₀ hrt fun y hy hyr => ?_) hz
      (by rwa [← Finset.coe_map, hrs])
    have hy2 := P.card_fst hy
    have hr2 : r.card ≤ 2 := by rwa [← Finset.card_map ι, hrs]
    have hre : y.1 = r := Finset.eq_of_subset_of_card_le hyr (by omega)
    refine count_ne_zero hy (hP.avoids _ (Finset.mem_filter.2 ⟨P.mem_edges y hy, ?_⟩))
    rw [hre, hrs]
    refine hsX.trans ((segment_subset_iff ℝ).2 fun α β hα hβ hαβ => ?_)
    exact mem_iUnion_of_mem a ⟨(d.val : ℕ) + β, by
      rw [polyCurve_val_add v (a, d) ⟨hβ, by linarith⟩, edgePoint, show α = 1 - β by linarith]⟩
  -- the points of the pattern are inside the ball
  have hinner : ∀ y ∈ P.pts, T.tetraComplex.realize ι (place y) ∈
      interior (⋃ s ∈ T.tetraComplex.tets, convexHull ℝ (ι '' (s : Set _))) := fun y hy => by
    have hcover : K.space ⊆ ⋃ s ∈ T.tetraComplex.tets, convexHull ℝ (ι '' (s : Set _)) :=
      fun z hz => by
      obtain ⟨⟨w, hw⟩, hwz⟩ := T.spaceHomeo.surjective ⟨z, hz⟩
      rw [T.space_geometricComplex] at hw
      obtain ⟨r, hr, hws⟩ := mem_iUnion₂.1 hw
      obtain ⟨t₀, ht₀, hrt⟩ := exists_tet_superset hX hr
      refine mem_iUnion₂.2 ⟨t₀, ht₀, ?_⟩
      rw [show z = _ from (congrArg Subtype.val hwz).symm, hT]
      show ∑ i, w i • ι i ∈ _
      rw [← Finset.sum_subset (Finset.subset_univ t₀) fun u _ hu => by
        rw [hws.2 u fun h => hu (hrt h), zero_smul]]
      exact (convex_convexHull ℝ _).sum_mem (fun u _ => hws.1.1 u)
        ((Finset.sum_subset (Finset.subset_univ t₀) fun u _ hu => hws.2 u fun h => hu (hrt h)).trans
          hws.1.2) fun u hu => subset_convexHull ℝ _ (mem_image_of_mem _ hu)
    refine interior_mono hcover ?_
    obtain ⟨t₀, ht₀, hyt, -⟩ := T.tetraComplex.mem_edges.1 (P.mem_edges y hy)
    have hw : PLDisc.IsWeight y.1 (place y) := isWeight_place (P.card_fst hy)
    have hwu : (∑ u, place y u) = 1 :=
      (Finset.sum_subset (Finset.subset_univ y.1) fun u _ hu => hw.eq_zero u hu).symm.trans
        hw.sum_eq
    have hz : place y ∈ T.geometricComplex.space := by
      rw [T.space_geometricComplex]
      exact mem_iUnion₂.2 ⟨t₀, (mem_tets T).1 ht₀ |>.1,
        ⟨hw.nonneg, hwu⟩, fun u hu => hw.eq_zero u fun h => hu (hyt h)⟩
    have hzeq : T.tetraComplex.realize ι (place y) =
        (T.spaceHomeo ⟨_, hz⟩ : EuclideanSpace ℝ (Fin 3)) := by
      rw [hT]
      exact Finset.sum_subset (Finset.subset_univ _) fun u _ hu => by
        show place y u • ι u = 0
        rw [hw.eq_zero u fun h => hu (Finset.mem_biUnion.2 ⟨t₀, ht₀, hyt h⟩), zero_smul]
    by_contra hn
    rw [hzeq] at hn
    have hfront : (T.spaceHomeo ⟨_, hz⟩).1 ∈ frontier K.space :=
      ⟨subset_closure (T.spaceHomeo ⟨_, hz⟩).2, hn⟩
    have hpl : place y ∈ plBoundary 3 T.geometricComplex.space :=
      (T.mem_plBoundary_iff hM ⟨_, hz⟩).2
        ((mem_manifoldBoundary_convex_iff hconv hclosed hne _).2 hfront)
    obtain ⟨G, hG, hyG⟩ := exists_isBoundaryTriangle_of_mem_plBoundary hX hpl
    refine count_ne_zero hy (hP.closed y.1 ⟨G, Finset.mem_filter.2 ⟨hG.1, fun u hu => ?_⟩, hG⟩)
    by_contra huG
    exact (place_pos hu).ne' (hyG.2 u huG)
  -- two sides
  set I := h ⁻¹' interior (convexHull ℝ (range b)) with hI
  set O := h ⁻¹' (convexHull ℝ (range b))ᶜ with hO
  have hside : ∀ a t, polyCurve v a t ∈ I ∨ polyCurve v a t ∈ O := fun a t => by
    by_contra hn
    rw [not_or] at hn
    have hfr : h (polyCurve v a t) ∈ frontier (convexHull ℝ (range b)) :=
      ⟨subset_closure (not_not.1 hn.2), hn.1⟩
    rw [← himg] at hfr
    obtain ⟨z, hz, hze⟩ := hfr
    exact hmiss a t (h.injective hze ▸ hz)
  have hone : ∀ a t, polyCurve v a t ∈ I ↔ polyCurve v a 0 ∈ I := fun a t => by
    have hsub := (isPreconnected_range_polyCurve v a).subset_or_subset
      (isOpen_interior.preimage h.continuous)
      (((finite_range b).isClosed_convexHull ℝ).isOpen_compl.preimage h.continuous)
      (disjoint_left.2 fun x hx hx' => hx' (interior_subset hx)) (range_subset_iff.2 (hside a))
    rcases hsub with hs | hs
    · exact iff_of_true (hs (mem_range_self t)) (hs (mem_range_self (0 : ℝ)))
    · exact iff_of_false (fun hx => hs (mem_range_self t) (interior_subset hx))
        fun hx => hs (mem_range_self (0 : ℝ)) (interior_subset hx)
  have hdiff : ¬ (polyCurve v i 0 ∈ I ↔ polyCurve v j 0 ∈ I) := by
    rw [hstart, hstart, ← hp, ← hq]
    intro hiff
    set g : Fin T.numVertices → ZMod 2 := fun u => if ι u ∈ I then 1 else 0
    have hne' : (interior (convexHull ℝ (range b))).Nonempty :=
      ⟨_, b.centroid_mem_interior_convexHull⟩
    have hbc : IsClosed (convexHull ℝ (range b)) := (finite_range b).isClosed_convexHull ℝ
    have hpre : patternSpace ι P = h ⁻¹' frontier (convexHull ℝ (range b)) := by
      rw [← himg, h.preimage_image]
    have hun : I ∪ O = (patternSpace ι P)ᶜ := by
      rw [hpre, hI, hO, ← preimage_union, ← preimage_compl, compl_frontier_eq_union_interior,
        interior_compl, hbc.closure_eq]
    have hIS : patternSpace ι P ⊆ closure I := by
      rw [hpre, hI, ← h.preimage_closure,
        (convex_convexHull ℝ _).closure_interior_eq_closure_of_nonempty_interior hne',
        hbc.closure_eq]
      exact preimage_mono hbc.frontier_subset
    have hOS : patternSpace ι P ⊆ closure O := by
      rw [hpre, hO, ← h.preimage_closure, frontier_eq_closure_inter_closure]
      exact preimage_mono inter_subset_right
    have hedge2 : ∀ e ∈ chain, (P.count e : ZMod 2) = ∑ u ∈ e, g u := fun e he => by
      obtain ⟨he', he2⟩ := (mem_edges_iff hX).1 (hchain he)
      obtain ⟨a, a', haa, rfl⟩ := Finset.card_eq_two.1 he2
      have hiff' := mem_iff_mem_iff_even_count hemb hR (hchain he) haa (fun y hy hye => ?_)
        (isOpen_interior.preimage h.continuous) (hbc.isOpen_compl.preimage h.continuous)
        (disjoint_left.2 fun x hx hx' => hx' (interior_subset hx)) hun hIS hOS
      · rw [Finset.sum_pair haa]
        rw [← hI] at hiff'
        by_cases h1 : ι a ∈ I <;> by_cases h2 : ι a' ∈ I <;>
          simp only [g, h1, h2, if_true, if_false]
        all_goals simp only [h1, h2, true_iff, false_iff, iff_false, not_true_eq_false] at hiff'
        · rw [ZMod.natCast_eq_zero_iff_even.2 hiff', CharTwo.add_self_eq_zero]
        · rw [ZMod.natCast_eq_one_iff_odd.2 (Nat.not_even_iff_odd.1 hiff'), add_zero]
        · rw [ZMod.natCast_eq_one_iff_odd.2 (Nat.not_even_iff_odd.1 hiff'), zero_add]
        · rw [ZMod.natCast_eq_zero_iff_even.2 hiff', add_zero]
      · exact hinner y hy
    refine one_ne_zero (α := ZMod 2) ?_
    rw [← hP.odd, Pattern.countOn_eq_sum_count, Nat.cast_sum, Finset.sum_congr rfl hedge2, hbd g,
      show g q = g p by simp only [g, hiff], CharTwo.add_self_eq_zero]
  refine ⟨h, Finset.univ.filter fun a => polyCurve v a 0 ∈ I, b,
    hh.mono ?_, hbdd, ?_, ?_, fun a ha t => ?_,
    fun a ha t hmem => ?_⟩
  · set n := l * μ + 40 with hn
    have hn0 : 0 < n := by omega
    have hbound : S₂.card ≤ 2 * (T.numTetrahedra * (16 * 2 ^ (7 * T.numTetrahedra))) := by
      refine hcard.trans (Nat.mul_le_mul_left 2 ((Finset.sum_le_card_nsmul _ _
        (16 * 2 ^ (7 * T.numTetrahedra)) fun s hs => ?_).trans (le_of_eq ?_)))
      · rw [hR.card_curvesIn hs]
        refine (Finset.sum_le_card_nsmul _ _ _ fun U hU =>
          le_two_pow_of_isPrimitive hR.isAdmissible_coord hvv hprim hs hU).trans ?_
        rw [smul_eq_mul]
        refine Nat.mul_le_mul_right _ ((card_discParts_le s).trans ?_)
        rw [((mem_tets T).1 hs).2]
        norm_num
      · rfl
    have ht : T.numTetrahedra ≤ iteratedExp 4 n := by
      refine htets.trans ?_
      rw [show hK.toFinset = F from Finset.ext fun s => by simp [hKf]]
      refine hFcard.trans (iteratedExp_pow_le (k := 1) hn0 ?_ ?_)
      · rw [iteratedExp_succ, iteratedExp_zero]
        calc 128 * (l * μ + 1) + 2 ≤ 128 * n := by omega
          _ ≤ 2 ^ 7 * 2 ^ (n - 7) := Nat.mul_le_mul_left _ (by
            have : n - 7 < 2 ^ (n - 7) := Nat.lt_two_pow_self
            have : 8 * (n - 7) ≤ 2 ^ (n - 7) := by
              obtain ⟨z, hz⟩ : ∃ z, n - 7 = z + 6 := ⟨n - 13, by omega⟩
              rw [hz, pow_add]
              have : z < 2 ^ z := Nat.lt_two_pow_self
              omega
            omega)
          _ = 2 ^ n := by rw [← pow_add]; congr 1; omega
      · rw [iteratedExp_succ, iteratedExp_zero]
        exact (show 12 ≤ n by omega).trans Nat.lt_two_pow_self.le
    set t := T.numTetrahedra
    have hexp : 8 * t + 11 ≤ iteratedExp 7 n :=
      iteratedExp_linear_le hn0 ((show 8 ≤ n by omega).trans (self_le_iteratedExp _ _)) ht
        ((show 11 ≤ n by omega).trans (self_le_iteratedExp _ _))
    have hS : S₂.card + 30 ≤ iteratedExp 8 n := by
      rw [iteratedExp_succ 7]
      refine le_trans ?_ (Nat.pow_le_pow_right (by norm_num) hexp)
      have h₁ : t ≤ 2 ^ t := Nat.lt_two_pow_self.le
      have h₂ : 2 * (t * (16 * 2 ^ (7 * t))) ≤ 2 ^ (8 * t + 5) :=
        calc 2 * (t * (16 * 2 ^ (7 * t))) ≤ 2 * (2 ^ t * (16 * 2 ^ (7 * t))) := by gcongr
          _ = 2 ^ (8 * t + 5) := by ring
      have h₃ : 2 ^ (8 * t + 11) = 64 * 2 ^ (8 * t + 5) := by ring
      have h₄ : 0 < 2 ^ (8 * t + 5) := by positivity
      omega
    calc iteratedExp 30 (S₂.card + 30) ≤ iteratedExp 30 (iteratedExp 8 n) :=
          iteratedExp_mono_right _ hS
      _ = iteratedExp (30 + 8) n := (iteratedExp_add _ _ _).symm
      _ ≤ iteratedExp 40 n := iteratedExp_le_iteratedExp (by norm_num) le_rfl
  · by_contra hn
    simp only [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff, Finset.mem_univ,
      true_implies] at hn
    exact hdiff (iff_of_false (@hn i) (@hn j))
  · intro hn
    have := fun a => (Finset.eq_univ_iff_forall.1 hn a)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact hdiff (iff_of_true (this i) (this j))
  · exact (hone a t).2 (Finset.mem_filter.1 ha).2
  · refine ha (Finset.mem_filter.2 ⟨Finset.mem_univ a, (hone a t).1 ?_⟩)
    exact (hside a t).resolve_right fun hO => hO hmem

/-- **Bounded homeomorphisms of the unsplit sublinks give one of the link**, once polyhedral spheres
are standard with a bound. -/
theorem exists_isPLWithin_of_unsplit_parts
    (halexander : ∀ T : Finset (Finset (EuclideanSpace ℝ (Fin 3))),
      (∀ t ∈ T, AffineIndependent ℝ ((↑) : t → EuclideanSpace ℝ (Fin 3))) →
      (∀ s ∈ T, ∀ t ∈ T, convexHull ℝ (s : Set _) ∩ convexHull ℝ (t : Set _) ⊆
        convexHull ℝ ((s : Set (EuclideanSpace ℝ (Fin 3))) ∩ t)) →
      TriangleSurface.IsSurface T → TriangleSurface.boundary T = ∅ → TriangleSurface.IsConnected T →
      TriangleSurface.eulerChar T = 2 →
      IsStandardSphere (iteratedExp 30 (T.card + 30))
        (⋃ t ∈ T, convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin 3)))))
    {k m m' : ℕ} [NeZero m] [NeZero m'] {v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)}
    {w : Fin k × ZMod m' → EuclideanSpace ℝ (Fin 3)}
    {H : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)} {N : ℕ}
    (hv : IsEmbedded (cyclicNext (Fin k) m) v) (hw : IsEmbedded (cyclicNext (Fin k) m') w)
    (hi : IsImage H v w)
    (hparts : ∀ (l : ℕ) (σ : Fin l ↪ Fin k), 0 < l →
      IsUnsplit (fun a : Fin l × ZMod m => v (σ a.1, a.2)) →
      ∃ h : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3), IsPLWithin N h ∧
        IsImage h (fun a : Fin l × ZMod m => v (σ a.1, a.2))
          (fun a : Fin l × ZMod m' => w (σ a.1, a.2))) :
    ∃ h : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3),
      IsPLWithin (iteratedExp ((k * m + k * m' + 10) ^ 8) (k * m + k * m' + N)) h ∧
        IsImage h v w :=
  exists_isPLWithin_of_splitting (fun _ _ _ u _ hu => exists_split_step halexander u hu)
    hv hw hi hparts

end LowDimensionalTopology.Tower
