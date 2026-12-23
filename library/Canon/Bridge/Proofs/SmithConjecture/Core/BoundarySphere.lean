/-
Boundary components of positive Euler characteristic of polyhedral 3-manifolds.
-/
import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Components
import Canon.Other.Proofs.Lemmas.Manifold.PL.CappedSide
import Canon.Other.Proofs.Lemmas.Manifold.PL.EulerStar
import Canon.Other.Proofs.Lemmas.Manifold.PL.RoundSphere
import Canon.Other.Proofs.Lemmas.Manifold.PL.TriangleSphere
import Canon.Other.Proofs.Lemmas.Topology.SphereConnectivity

/-!
# Spheres in the boundary of a polyhedral 3-manifold

The boundary of an open and closed piece of a polyhedral 3-manifold has twice the Euler
characteristic of the piece. A connected component of the boundary with Euler characteristic at
least two is a sphere, hence simply connected.

## Main results

* `SmithConjecture.cellEulerSum_inter_plBoundary`: the parity.
* `SmithConjecture.simplyConnectedSpace_of_boundaryPart`: the sphere.
-/

open Set Topology Geometry

namespace SmithConjecture

open Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {K : SimplicialComplex ℝ E} {A C : Set E}

/-- The boundary of an open and closed piece of a polyhedral 3-manifold has twice the Euler
characteristic of the piece. -/
theorem cellEulerSum_inter_plBoundary (hK : K.faces.Finite) (hX : IsPLManifoldSet 3 K.space)
    (hA : IsCellUnion K A) (hAo : ∃ U, IsOpen U ∧ A = U ∩ K.space) :
    cellEulerSum hK (A ∩ plBoundary 3 K.space) = 2 * cellEulerSum hK A := by
  classical
  obtain ⟨U, hU, hAU⟩ := hAo
  have hAc : IsClosed A := (hA.isCompact hK).isClosed
  set B := plBoundary 3 K.space
  have hB := isCellUnion_plBoundary hK hX
  set F := hK.toFinset.filter fun s : Finset E ↦ convexHull ℝ (s : Set E) ⊆ A with hF
  have hFf : ∀ {s}, s ∈ F ↔ s ∈ K.faces ∧ convexHull ℝ (s : Set E) ⊆ A := fun {s} ↦ by
    simp [hF]
  let sign : Finset E → ℤ := fun s ↦ (-1) ^ (s.card - 1)
  -- the star of a face of the piece
  have hstar : ∀ s ∈ F, ∑ t ∈ F.filter (s ⊆ ·), sign t =
      if convexHull ℝ (s : Set E) ⊆ B then 0 else -1 := by
    intro s hs
    obtain ⟨hsK, hsA⟩ := hFf.1 hs
    obtain ⟨y, hy⟩ := openFace_nonempty (K.nonempty_of_mem_faces hsK)
    obtain ⟨V, f, hf, hyV⟩ := hX y (openFace_subset_space hsK hy)
    have hall : F.filter (s ⊆ ·) = hK.toFinset.filter (s ⊆ ·) := by
      ext t
      simp only [Finset.mem_filter, hFf, hK.mem_toFinset]
      refine ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun ⟨ht, hst⟩ ↦ ⟨⟨ht, fun z hz ↦ ?_⟩, hst⟩⟩
      by_contra hzA
      have hyt := convexHull_mono (Finset.coe_subset.2 hst) (openFace_subset_convexHull s hy)
      obtain ⟨w, hw, hwU, hwA⟩ := (convex_convexHull ℝ _).isPreconnected U Aᶜ hU
        hAc.isOpen_compl (fun w _ ↦ (em (w ∈ A)).imp (fun h ↦ (hAU.subset h).1) id)
        ⟨y, hyt, (hAU.subset (hsA (openFace_subset_convexHull s hy))).1⟩ ⟨z, hz, hzA⟩
      exact hwA (hAU.superset ⟨hwU, K.convexHull_subset_space ht hw⟩)
    rw [hall, euler_star_eq hK hf hsK hy hyV]
    by_cases hyB : y ∈ B
    · rw [if_pos hyB, if_pos (hB.convexHull_subset s hsK ⟨y, hy, hyB⟩)]
    · rw [if_neg hyB, if_neg fun h ↦ hyB (h (openFace_subset_convexHull s hy))]
      norm_num
  -- every face has one more non-empty subsets of odd size than of even size
  have hsub : ∀ t ∈ F, ∑ s ∈ F.filter (· ⊆ t), sign s = 1 := by
    intro t ht
    obtain ⟨htK, htA⟩ := hFf.1 ht
    have hfilt : F.filter (· ⊆ t) = t.powerset.erase ∅ := by
      ext s
      simp only [Finset.mem_filter, hFf, Finset.mem_erase, Finset.mem_powerset]
      exact ⟨fun h ↦ ⟨(K.nonempty_of_mem_faces h.1.1).ne_empty, h.2⟩, fun ⟨h0, hst⟩ ↦
        ⟨⟨K.down_closed htK hst (Finset.nonempty_iff_ne_empty.2 h0),
          (convexHull_mono (Finset.coe_subset.2 hst)).trans htA⟩, hst⟩⟩
    have h0 : ∑ s ∈ t.powerset, (-1 : ℤ) ^ s.card = 0 := by
      rw [Finset.sum_powerset_neg_one_pow_card, if_neg (K.nonempty_of_mem_faces htK).ne_empty]
    rw [← Finset.sum_erase_add _ _ (Finset.empty_mem_powerset t), Finset.card_empty, pow_zero] at h0
    rw [hfilt, show (1 : ℤ) = -(∑ s ∈ t.powerset.erase ∅, (-1 : ℤ) ^ s.card) by linarith,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    obtain ⟨k, hk⟩ : ∃ k, s.card = k + 1 := ⟨s.card - 1, by
      have := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 (Finset.mem_erase.1 hs).1)
      omega⟩
    simp [sign, hk, pow_succ]
  have key : ∑ t ∈ F, sign t * ∑ s ∈ F.filter (· ⊆ t), sign s =
      ∑ s ∈ F, sign s * ∑ t ∈ F.filter (s ⊆ ·), sign t := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm' (s := F) (t := fun t ↦ F.filter (· ⊆ t)) (t' := F)
      (s' := fun s ↦ F.filter (s ⊆ ·)) (fun t s ↦ by simp only [Finset.mem_filter]; tauto)]
    simp only [mul_comm]
  rw [Finset.sum_congr rfl fun t ht ↦ by rw [hsub t ht, mul_one],
    Finset.sum_congr rfl fun s (hs : s ∈ F) ↦ congrArg (sign s * ·) (hstar s hs)] at key
  simp only [mul_ite, mul_zero, mul_neg, mul_one] at key
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_neg_distrib,
    ← Finset.sum_filter_add_sum_filter_not F
      (fun s : Finset E ↦ convexHull ℝ (s : Set E) ⊆ B) sign] at key
  have hAB : cellEulerSum hK (A ∩ B) =
      ∑ s ∈ F.filter (fun s : Finset E ↦ convexHull ℝ (s : Set E) ⊆ B), sign s := by
    refine Finset.sum_congr ?_ fun s _ ↦ rfl
    ext s
    simp [hF, and_assoc]
  have hAs : cellEulerSum hK A = ∑ s ∈ F, sign s := rfl
  rw [hAB, hAs, ← Finset.sum_filter_add_sum_filter_not F
    (fun s : Finset E ↦ convexHull ℝ (s : Set E) ⊆ B) sign]
  linarith

open TriangleSurface in
/-- A connected component of the boundary with Euler characteristic at least two is a sphere. -/
theorem simplyConnectedSpace_of_boundaryPart (hK : K.faces.Finite)
    (hX : IsPLManifoldSet 3 K.space) (hC : C ⊆ plBoundary 3 K.space) (hCc : IsClosed C)
    (hCo : ∃ U, IsOpen U ∧ C = U ∩ plBoundary 3 K.space) (hconn : _root_.IsConnected C)
    (hχ : 2 ≤ cellEulerSum hK C) : SimplyConnectedSpace C := by
  classical
  obtain ⟨hS₀, hS₀b⟩ := isSurface_boundaryTriangles (isThreeManifoldComplex_topFaces hK hX)
    (hasVertexLinks_topFaces hK hX)
  have hCcell := (isCellUnion_plBoundary hK hX).of_clopen hC hCc hCo
  obtain ⟨U, hU, hCU⟩ := hCo
  set S := (boundaryTriangles (topFaces hK 3)).filter
    fun t : Finset E ↦ convexHull ℝ (t : Set E) ⊆ C with hSdef
  have hSK : ∀ t ∈ S, t ∈ K.faces ∧ t.card = 3 := fun t ht ↦
    let h := (mem_boundaryTriangles_topFaces hK).1 (Finset.mem_filter.1 ht).1
    ⟨h.1, h.2.1⟩
  have hall : ∀ t ∈ boundaryTriangles (topFaces hK 3), (convexHull ℝ (t : Set E) ∩ C).Nonempty →
      convexHull ℝ (t : Set E) ⊆ C := by
    intro t ht ⟨v, hvt, hvC⟩ z hz
    by_contra hn
    obtain ⟨w, hw, hwU, hwn⟩ := (convex_convexHull ℝ _).isPreconnected U Cᶜ hU
      hCc.isOpen_compl (fun w _ ↦ (em (w ∈ C)).imp (fun h ↦ (hCU.subset h).1) id)
      ⟨v, hvt, (hCU.subset hvC).1⟩ ⟨z, hz, hn⟩
    exact hwn (hCU.superset ⟨hwU, convexHull_subset_plBoundary hK hX ht hw⟩)
  have hsat : IsSaturated (boundaryTriangles (topFaces hK 3)) S := by
    refine ⟨Finset.filter_subset _ _, fun t ht v hvt hv ↦ Finset.mem_filter.2 ⟨ht, ?_⟩⟩
    obtain ⟨u, hu, hvu⟩ := mem_vertices.1 hv
    exact hall t ht ⟨v, subset_convexHull ℝ _ hvt,
      (Finset.mem_filter.1 hu).2 (subset_convexHull ℝ _ hvu)⟩
  have hS : IsSurface S := hsat.isSurface hS₀
  have hSb : boundary S = ∅ := Finset.eq_empty_of_forall_notMem fun e he ↦ by
    simpa [hS₀b] using ((hsat.mem_boundary_iff).1 he).1
  have hunion : ⋃ t ∈ S, convexHull ℝ (t : Set E) = C := by
    refine subset_antisymm (iUnion₂_subset fun t ht ↦ (Finset.mem_filter.1 ht).2) fun y hy ↦ ?_
    obtain ⟨s, hs, hys⟩ := exists_face_mem_openFace K (hC hy).1
    obtain ⟨t, ht, hst⟩ := exists_boundaryTriangle_superset hK hX hs hys (hC hy)
    have hyt := convexHull_mono (Finset.coe_subset.2 hst) (openFace_subset_convexHull s hys)
    exact mem_iUnion₂.2 ⟨t, Finset.mem_filter.2 ⟨ht, hall t ht ⟨y, hyt, hy⟩⟩, hyt⟩
  obtain ⟨a, ha⟩ := hconn.nonempty
  obtain ⟨t₀, ht₀, hat₀⟩ := mem_iUnion₂.1 (hunion.superset ha)
  have hTconn : TriangleSurface.IsConnected S := by
    set T := component S t₀
    have hT := hS.isSaturated_component t₀
    suffices T = S from this ▸ isConnected_component ht₀
    refine hT.1.antisymm fun u hu ↦ ?_
    by_contra huT
    have hcl : ∀ R : Finset (Finset E), IsClosed (⋃ t ∈ R, convexHull ℝ (t : Set E)) := fun R ↦
      R.finite_toSet.isClosed_biUnion fun t _ ↦ t.finite_toSet.isClosed_convexHull ℝ
    obtain ⟨b, hb⟩ := openFace_nonempty (K.nonempty_of_mem_faces (hSK u hu).1)
    obtain ⟨z, -, hz₁, hz₂⟩ := isPreconnected_closed_iff.1 hconn.isPreconnected
      _ _ (hcl T) (hcl (S \ T)) (fun z hz ↦ by
        obtain ⟨t, ht, hzt⟩ := mem_iUnion₂.1 (hunion.superset hz)
        rcases em (t ∈ T) with htT | htT
        exacts [.inl (mem_iUnion₂.2 ⟨t, htT, hzt⟩),
          .inr (mem_iUnion₂.2 ⟨t, Finset.mem_sdiff.2 ⟨ht, htT⟩, hzt⟩)])
      ⟨a, ha, mem_iUnion₂.2 ⟨t₀, mem_component.2 ⟨ht₀, .refl⟩, hat₀⟩⟩
      ⟨b, hunion.subset (mem_iUnion₂.2 ⟨u, hu, openFace_subset_convexHull u hb⟩),
        mem_iUnion₂.2 ⟨u, Finset.mem_sdiff.2 ⟨hu, huT⟩, openFace_subset_convexHull u hb⟩⟩
    obtain ⟨s, hsT, hzs⟩ := mem_iUnion₂.1 hz₁
    obtain ⟨t, htT, hzt⟩ := mem_iUnion₂.1 hz₂
    obtain ⟨ht, htnT⟩ := Finset.mem_sdiff.1 htT
    obtain ⟨v, hvs, hvt⟩ := convexHull_nonempty_iff.1
      ⟨z, K.inter_subset_convexHull (hSK s (hT.1 hsT)).1 (hSK t ht).1 ⟨hzs, hzt⟩⟩
    exact htnT (hT.2 t ht v hvt (mem_vertices.2 ⟨s, hsT, hvs⟩))
  have hsimp : simplices S = hK.toFinset.filter
      (fun s : Finset E ↦ convexHull ℝ (s : Set E) ⊆ C) := by
    ext s
    rw [mem_simplices, Finset.mem_filter, hK.mem_toFinset]
    refine ⟨fun ⟨hne, t, ht, hst⟩ ↦ ⟨K.down_closed (hSK t ht).1 hst hne,
      (convexHull_mono (Finset.coe_subset.2 hst)).trans (Finset.mem_filter.1 ht).2⟩,
      fun ⟨hs, hsC⟩ ↦ ?_⟩
    obtain ⟨y, hy⟩ := openFace_nonempty (K.nonempty_of_mem_faces hs)
    obtain ⟨t, ht, hyt⟩ := mem_iUnion₂.1 (hunion.superset (hsC (openFace_subset_convexHull s hy)))
    exact ⟨K.nonempty_of_mem_faces hs, t, ht, face_subset_of_mem hs (hSK t ht).1 hy hyt⟩
  have hsum : cellEulerSum hK C = eulerChar S := by
    rw [← neg_inj, ← alternatingCount_simplices_triangles hS.card_eq, alternatingCount, hsimp,
      cellEulerSum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    obtain ⟨k, hk⟩ : ∃ k, s.card = k + 1 := ⟨s.card - 1, by
      have := (K.nonempty_of_mem_faces (hK.mem_toFinset.1 (Finset.mem_filter.1 hs).1)).card_pos
      omega⟩
    simp [hk, pow_succ]
  have h2 : eulerChar S = 2 :=
    le_antisymm (by simpa [hSb] using eulerChar_le hS.card_eq hS.degree_le hTconn) (hsum ▸ hχ)
  obtain ⟨j, hj⟩ := exists_bijOn_plSphere_of_eulerChar (fun t ht ↦ (hSK t ht).1) hS hSb hTconn h2
  rw [hunion] at hj
  have : CompactSpace (plSphere 2) := isCompact_iff_compactSpace.1 (isCompact_plSphere 2)
  let e : plSphere 2 ≃ C := hj.bijOn.equiv j
  have hec : Continuous e :=
    (continuousOn_iff_continuous_domRestrict.1 hj.isPiecewiseAffineOn.1).subtype_mk _
  have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    simplyConnectedSpace_sphere (by simp)
  exact ((Continuous.homeoOfEquivCompactToT2 (f := e) hec).symm.trans
    (plSphereHomeomorph 2)).toHomotopyEquiv.simplyConnectedSpace

end SmithConjecture
