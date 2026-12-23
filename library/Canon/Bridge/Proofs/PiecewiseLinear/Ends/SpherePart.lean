import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Basic
import Canon.Other.Proofs.Lemmas.Manifold.PL.CappedSide
import Canon.Other.Proofs.Lemmas.Manifold.PL.DiscImage

/-!
# The two parts of a boundary sphere cut along a circle

The boundary of a polyhedral three-manifold is connected of Euler characteristic two and is the
union of two parts which meet in a connected graph of Euler characteristic zero, dense from both
sides.  Then both parts are discs and the graph is their common rim.

* `Canon.Ends.isPLCell_sphereParts`
-/

noncomputable section

open Set Topology Geometry

namespace Canon.Ends

open TriangleSurface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : SimplicialComplex ℝ E} {A D : Set E}

omit [NormedSpace ℝ E] in
/-- In a connected set with more than one point the complement of finitely many points is dense. -/
theorem subset_closure_sdiff_finite {X : Set E} (hX : IsPreconnected X) (hne : X.Nontrivial)
    {V : Set E} (hV : V.Finite) : X ⊆ closure (X \ V) := by
  intro x hx
  by_contra hn
  have hc : IsClosed (closure (X \ V) ∪ (V \ {x})) :=
    isClosed_closure.union (hV.subset sdiff_subset).isClosed
  obtain ⟨y, hy, hyx⟩ := hne.exists_ne x
  obtain ⟨z, -, hz, hzc⟩ := isPreconnected_closed_iff.1 hX {x} _ isClosed_singleton hc
    (fun z hz ↦ by
      by_cases h : z = x
      · exact .inl h
      · by_cases hzV : z ∈ V
        · exact .inr (.inr ⟨hzV, h⟩)
        · exact .inr (.inl (subset_closure ⟨hz, hzV⟩)))
    ⟨x, hx, rfl⟩ ⟨y, hy, by
      by_cases hyV : y ∈ V
      · exact .inr ⟨hyV, hyx⟩
      · exact .inl (subset_closure ⟨hy, hyV⟩)⟩
  rw [mem_singleton_iff] at hz
  subst hz
  exact hzc.elim hn fun h ↦ h.2 rfl

variable [FiniteDimensional ℝ E]

/-- No triangle lies in the meet of two parts of the boundary which is dense from one of them. -/
theorem not_triangle_subset_inter (hK : K.faces.Finite) (hX : IsPLManifoldSet 3 K.space)
    (hAD : A ∪ D = plBoundary 3 K.space) (hAcl : A ∩ D ⊆ closure (A \ D)) {t : Finset E}
    (ht : t ∈ K.faces) (h3 : t.card = 3) : ¬ convexHull ℝ (t : Set E) ⊆ A ∩ D := by
  classical
  intro hsub
  obtain ⟨x, hx⟩ := openFace_nonempty (K.nonempty_of_mem_faces ht)
  have hxR := hsub (openFace_subset_convexHull t hx)
  obtain ⟨U, hU, hxU, hstar⟩ := exists_star_nhds hK ht hx
  obtain ⟨y, hyU, hyA, hyD⟩ := mem_closure_iff.1 (hAcl hxR) U hU hxU
  obtain ⟨r, hr, htr, hyr⟩ := hstar y ⟨(hAD.subset (.inl hyA)).1, hyU⟩
  obtain ⟨b, hb, hrb⟩ := exists_boundaryTriangle_superset hK hX hr hyr (hAD.subset (.inl hyA))
  have hbc := ((mem_boundaryTriangles_topFaces hK).1 hb).2.1
  rw [show t = r from Finset.eq_of_subset_of_card_le htr
    ((Finset.card_le_card hrb).trans (by rw [hbc, h3]))] at hsub
  exact hyD (hsub (openFace_subset_convexHull r hyr)).2

/-- **Both parts of a sphere cut along a circle are discs.** -/
theorem isPLCell_sphereParts (hK : K.faces.Finite) (hX : IsPLManifoldSet 3 K.space)
    (hA : IsCellUnion K A) (hD : IsCellUnion K D) (hAD : A ∪ D = plBoundary 3 K.space)
    (hconn : IsPreconnected (plBoundary 3 K.space))
    (hχ : cellEulerSum hK (plBoundary 3 K.space) = 2)
    (hR : _root_.IsConnected (A ∩ D)) (hR2 : (A ∩ D).Nontrivial)
    (hR0 : cellEulerSum hK (A ∩ D) = 0)
    (hAcl : A ∩ D ⊆ closure (A \ D)) (hDcl : A ∩ D ⊆ closure (D \ A)) :
    IsPLCell 1 A (A ∩ D) ∧ IsPLCell 1 D (A ∩ D) := by
  classical
  have key : ∀ {A D : Set E}, IsCellUnion K A → IsCellUnion K D →
      A ∪ D = plBoundary 3 K.space → _root_.IsConnected (A ∩ D) → (A ∩ D).Nontrivial →
      cellEulerSum hK (A ∩ D) = 0 → A ∩ D ⊆ closure (A \ D) → A ∩ D ⊆ closure (D \ A) →
      cellEulerSum hK A ≤ 1 ∧ (cellEulerSum hK A = 1 → IsPLCell 1 A (A ∩ D)) := by
    intro A D hA hD hAD hR hR2 hR0 hAcl hDcl
    obtain ⟨hle, hj⟩ := cappedSide_spec hK hX hA hD hAD.le
      ⟨univ, isOpen_univ, by rw [univ_inter]; exact hAD⟩ (hAD ▸ hconn) hR hR0
      (fun t ht h3 ↦ not_triangle_subset_inter hK hX hAD hAcl ht h3) hAcl hDcl
    refine ⟨hle, fun h1 ↦ ?_⟩
    obtain ⟨j, hj⟩ := hj h1
    refine ⟨j, hj, ?_⟩
    obtain ⟨L, hL, hLs, hLf⟩ := exists_subcomplex_space hK hA.subset hA.convexHull_subset
    obtain ⟨hdisc, hrim, hsimp⟩ := isDisc_topFaces_of_image_eq hL hj.isPiecewiseAffineOn
      hj.bijOn.injOn (hj.bijOn.image_eq.trans hLs.symm)
    obtain ⟨hS, hSb⟩ := isSurface_boundaryTriangles (isThreeManifoldComplex_topFaces hK hX)
      (hasVertexLinks_topFaces hK hX)
    set T := topFaces hL 2
    set S := boundaryTriangles (topFaces hK 3)
    have hSK : ∀ b ∈ S, b ∈ K.faces ∧ b.card = 3 := fun b hb ↦
      ⟨((mem_boundaryTriangles_topFaces hK).1 hb).1,
        ((mem_boundaryTriangles_topFaces hK).1 hb).2.1⟩
    have hT : ∀ τ ∈ T, τ ∈ K.faces ∧ τ.card = 3 ∧ convexHull ℝ (τ : Set E) ⊆ A := fun τ hτ ↦
      ⟨((hLf τ).1 ((mem_topFaces hL).1 hτ).1).1, ((mem_topFaces hL).1 hτ).2,
        ((hLf τ).1 ((mem_topFaces hL).1 hτ).1).2⟩
    have hTS : T ⊆ S := fun τ hτ ↦ by
      obtain ⟨hτK, hτc, hτA⟩ := hT τ hτ
      obtain ⟨x, hx⟩ := openFace_nonempty (K.nonempty_of_mem_faces hτK)
      obtain ⟨b, hb, hτb⟩ := exists_boundaryTriangle_superset hK hX hτK hx
        (hAD.subset (.inl (hτA (openFace_subset_convexHull τ hx))))
      exact Finset.eq_of_subset_of_card_le hτb (by rw [(hSK b hb).2, hτc]) ▸ hb
    have hdeg : ∀ {e}, e ∈ edges S → degree S e = 2 := fun he ↦
      degree_eq_two hS.degree_le (Finset.mem_sdiff.2 ⟨he, by simp [hSb]⟩)
    rw [← hrim]
    refine Subset.antisymm (iUnion₂_subset fun e he ↦ subset_inter ?_ ?_) ?_
    · obtain ⟨-, τ, hτ, heτ⟩ := mem_edges.1 (boundary_subset_edges he)
      exact (convexHull_mono (Finset.coe_subset.2 heτ)).trans (hT τ hτ).2.2
    · -- the other triangle at a rim edge lies in the other part
      obtain ⟨heT, hd⟩ := mem_boundary.1 he
      obtain ⟨b, hb, hbT⟩ : ∃ b ∈ S.filter (e ⊆ ·), b ∉ T.filter (e ⊆ ·) := by
        by_contra! h
        have h2 := Finset.card_le_card h
        have hd2 := hdeg (edges_mono hTS heT)
        rw [degree] at hd hd2
        omega
      obtain ⟨hb, heb⟩ := Finset.mem_filter.1 hb
      obtain ⟨x, hx⟩ := openFace_nonempty (K.nonempty_of_mem_faces (hSK b hb).1)
      refine (convexHull_mono (Finset.coe_subset.2 heb)).trans
        (hD.convexHull_subset b (hSK b hb).1 ⟨x, hx, ?_⟩)
      refine (hAD.superset (convexHull_subset_plBoundary hK hX hb
        (openFace_subset_convexHull b hx))).resolve_left fun hxA ↦ hbT (Finset.mem_filter.2
          ⟨(mem_topFaces hL).2 ⟨(hLf b).2 ⟨(hSK b hb).1,
            hA.convexHull_subset b (hSK b hb).1 ⟨x, hx, hxA⟩⟩, (hSK b hb).2⟩, heb⟩)
    -- off finitely many vertices the graph runs along rim edges
    set V : Set E := {x | ({x} : Finset E) ∈ K.faces}
    have hV : V.Finite := hK.preimage (Finset.singleton_injective.injOn)
    refine (subset_closure_sdiff_finite hR.isPreconnected hR2 hV).trans
      (closure_minimal ?_ (isClosed_biUnion_finset fun e _ ↦
        e.finite_toSet.isClosed_convexHull ℝ))
    rintro x ⟨hxR, hxV⟩
    obtain ⟨e, he, hxe⟩ := exists_face_mem_openFace K (hA.subset hxR.1)
    have heR := (hA.inter hD).convexHull_subset e he ⟨x, hxe, hxR⟩
    have h1 : e.card ≠ 1 := fun h1 ↦ by
      obtain ⟨y, rfl⟩ := Finset.card_eq_one.1 h1
      rw [openFace_singleton, mem_singleton_iff] at hxe
      exact hxV (hxe ▸ he)
    have h3 : e.card ≤ 2 := by
      by_contra! h
      obtain ⟨u, hu, hu3⟩ := Finset.exists_subset_card_eq (show 3 ≤ e.card by omega)
      exact not_triangle_subset_inter hK hX hAD hAcl
        (K.down_closed he hu (Finset.card_pos.1 (by omega))) hu3
        ((convexHull_mono (Finset.coe_subset.2 hu)).trans heR)
    have h2 : e.card = 2 := by
      have := (K.nonempty_of_mem_faces he).card_pos
      omega
    have heL : e ∈ simplices T := hsimp.symm.subset
      (hL.mem_toFinset.2 ((hLf e).2 ⟨he, heR.trans inter_subset_left⟩))
    obtain ⟨-, τ, hτ, heτ⟩ := mem_simplices.1 heL
    refine mem_iUnion₂.2 ⟨e, mem_boundary.2 ⟨mem_edges.2 ⟨h2, τ, hτ, heτ⟩, ?_⟩,
      openFace_subset_convexHull e hxe⟩
    obtain ⟨U, hU, hxU, hstar⟩ := exists_star_nhds hK he hxe
    obtain ⟨y, hyU, hyD, hyA⟩ := mem_closure_iff.1 (hDcl hxR) U hU hxU
    obtain ⟨r, hr, her, hyr⟩ := hstar y ⟨(hAD.subset (.inr hyD)).1, hyU⟩
    obtain ⟨b, hb, hrb⟩ := exists_boundaryTriangle_superset hK hX hr hyr (hAD.subset (.inr hyD))
    have hbT : b ∉ T := fun h ↦ hyA ((hT b h).2.2
      (convexHull_mono (Finset.coe_subset.2 hrb) (openFace_subset_convexHull r hyr)))
    have hlt : (T.filter (e ⊆ ·)).card < (S.filter (e ⊆ ·)).card :=
      Finset.card_lt_card ((Finset.ssubset_iff_of_subset (Finset.filter_subset_filter _ hTS)).2
        ⟨b, Finset.mem_filter.2 ⟨hb, her.trans hrb⟩, fun h ↦ hbT (Finset.mem_filter.1 h).1⟩)
    have hd2 := hdeg (edges_mono hTS (mem_edges.2 ⟨h2, τ, hτ, heτ⟩))
    have hpos : 0 < (T.filter (e ⊆ ·)).card :=
      Finset.card_pos.2 ⟨τ, Finset.mem_filter.2 ⟨hτ, heτ⟩⟩
    rw [degree] at hd2 ⊢
    omega
  obtain ⟨hA1, hAc⟩ := key hA hD hAD hR hR2 hR0 hAcl hDcl
  obtain ⟨hD1, hDc⟩ := key hD hA (union_comm A D ▸ hAD) (inter_comm A D ▸ hR)
    (inter_comm A D ▸ hR2) (inter_comm A D ▸ hR0) (inter_comm A D ▸ hDcl)
    (inter_comm A D ▸ hAcl)
  have hsum := hA.cellEulerSum_union_add_inter hD hK
  rw [hAD, hχ, hR0] at hsum
  exact ⟨hAc (by omega), inter_comm A D ▸ hDc (by omega)⟩

end Canon.Ends
