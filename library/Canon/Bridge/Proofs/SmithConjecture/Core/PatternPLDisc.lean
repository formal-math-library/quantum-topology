/-
The surfaces of disc patterns as piecewise-linear discs.
-/
import Canon.Bridge.Proofs.SmithConjecture.Core.Union
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedExterior.NormalDisc
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedExterior.Tetrahedra

/-!
# Surfaces of disc patterns

The surface of a reduced connected acyclic pattern with an arc in the boundary is a polyhedral disc
that meets the boundary in its rim, the arcs of the boundary triangles. It meets an edge only in
places of points. Two connected parts of one reduced pattern are equal or have disjoint surfaces.

## Main results

* `SmithConjecture.Engine.exists_isPLDiscIn_discSpace`: the disc.
* `SmithConjecture.Engine.discSpace_eq_or_disjoint`: connected parts are equal or apart.
-/

open Set Canon Canon.TetraComplex Canon.TetraComplex.Pattern

noncomputable section

namespace SmithConjecture.Engine

variable {V : Type*} [LinearOrder V] {K : TetraComplex V} {P U Q R : K.Pattern} {z : V → ℝ}

/-- A point of the surface is spanned by points of one curve whose edges carry it. -/
theorem exists_support (hR : P.IsReduced) (hz : z ∈ P.discSpace) :
    ∃ s ∈ K.tets, ∃ C ∈ P.curvesIn s, ∃ A ⊆ C, A.Nonempty ∧
      z ∈ convexHull ℝ (place '' (A : Set (Finset V × ℤ))) ∧ ∀ y ∈ A, ∀ v ∈ y.1, z v ≠ 0 := by
  classical
  simp only [discSpace, mem_iUnion] at hz
  obtain ⟨t, ht, hz⟩ := hz
  obtain ⟨s, hs, C, hC, htC⟩ := mem_disc.1 ht
  obtain ⟨w, hw, rfl⟩ := PLDisc.exists_weight_of_mem_convexHull hz
  obtain ⟨hwA, heA⟩ := hw.restrict (x := place) (Finset.filter_subset (fun y ↦ w y ≠ 0) t)
    fun y hy hyA ↦ by_contra fun h ↦ hyA (Finset.mem_filter.2 ⟨hy, h⟩)
  obtain ⟨y, hy, hy0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hw.sum_eq ▸ one_ne_zero)
  refine ⟨s, hs, C, hC, _, (Finset.filter_subset _ t).trans
    ((hR.isTriangulation_cells hs hC).basic.1 t htC).1, ⟨y, Finset.mem_filter.2 ⟨hy, hy0⟩⟩,
    heA ▸ hwA.sum_mem_convexHull _, fun a ha v hv h0 ↦ ?_⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h0
  exact mul_ne_zero (Finset.mem_filter.1 ha).2 (place_pos hv).ne'
    ((Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ mul_nonneg (hw.nonneg b) (place_nonneg b v)).1 h0
      a (Finset.mem_filter.1 ha).1)

/-- The surface meets an edge only at places of points. -/
theorem discSpace_inter_closedSimplex_subset [Fintype V] (hR : P.IsReduced) {e : Finset V}
    (he : e.card ≤ 2) : P.discSpace ∩ closedSimplex e ⊆ place '' (P.pts : Set (Finset V × ℤ)) := by
  rintro z ⟨hz, hze⟩
  obtain ⟨s, hs, C, hC, A, hAC, ⟨y, hy⟩, hzA, hsupp⟩ := exists_support hR hz
  obtain ⟨hmem, huniq, -, -⟩ := hR.curve_edges hs hC
  have hsub : ∀ a ∈ A, a.1 = e := fun a ha ↦
    Finset.eq_of_subset_of_card_le (fun v hv ↦ by_contra fun h ↦ hsupp a ha v hv (hze.2 v h))
      (he.trans_eq (P.card_fst (hmem a (hAC ha)).1).symm)
  have hA : A = {y} := Finset.eq_singleton_iff_unique_mem.2
    ⟨hy, fun a ha ↦ huniq a (hAC ha) y (hAC hy) ((hsub a ha).trans (hsub y hy).symm)⟩
  rw [hA, Finset.coe_singleton, image_singleton, convexHull_singleton] at hzA
  exact ⟨y, (hmem y (hAC hy)).1, hzA.symm⟩

/-- The triangles of a part are triangles of the whole pattern. -/
theorem disc_subset_of_part (hsub : Q.pts ⊆ U.pts) (hp : Q.partner = U.partner) :
    Q.disc ⊆ U.disc := by
  intro t ht
  obtain ⟨s, hs, C, hC, htC⟩ := mem_disc.1 ht
  rw [eq_ofClosed hsub hp, curvesIn_ofClosed hs] at hC
  exact mem_disc.2 ⟨s, hs, C, (Finset.mem_filter.1 hC).1, htC⟩

/-- A connected part inside another lies in it. -/
theorem pts_subset_of_part (hQ : Q.IsConnected) (hp : Q.partner = R.partner) {y : Finset V × ℤ}
    (hyQ : y ∈ Q.pts) (hyR : y ∈ R.pts) : Q.pts ⊆ R.pts := fun w hw ↦ by
  have hconst := hQ.2 (fun a ↦ if a ∈ R.pts then 1 else 0) (fun F x hi ↦ by
    refine if_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩ rfl rfl
    · have := R.partner_mem F hi.1 _ h hi.partner.2.2
      rwa [← hp, hi.partner_partner] at this
    · exact hp ▸ R.partner_mem F hi.1 x h hi.2.2) y hyQ w hw
  simpa [hyR] using hconst

/-- **Connected parts of a reduced pattern are equal or have disjoint surfaces.** -/
theorem discSpace_eq_or_disjoint (hU : U.IsReduced) (hQ : Q.pts ⊆ U.pts)
    (hQp : Q.partner = U.partner) (hQc : Q.IsConnected) (hR : R.pts ⊆ U.pts)
    (hRp : R.partner = U.partner) (hRc : R.IsConnected) :
    Q.discSpace = R.discSpace ∨ Disjoint Q.discSpace R.discSpace := by
  classical
  refine or_iff_not_imp_right.2 fun h ↦ ?_
  obtain ⟨z, hzQ, hzR⟩ := not_disjoint_iff.1 h
  simp only [discSpace, mem_iUnion] at hzQ hzR
  obtain ⟨t, ht, hzt⟩ := hzQ
  obtain ⟨t', ht', hzt'⟩ := hzR
  have hz := hU.isEmbedded_disc_place.convexHull_inter t (disc_subset_of_part hQ hQp ht) t'
    (disc_subset_of_part hR hRp ht') ⟨hzt, hzt'⟩
  obtain ⟨y, hy⟩ : (t ∩ t').Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro h0
    simp [h0] at hz
  have mem : ∀ {X : K.Pattern} {u : Finset (Finset V × ℤ)}, u ∈ X.disc → X.IsReduced →
      ∀ a ∈ u, a ∈ X.pts := fun hu hX a ha ↦ by
    obtain ⟨s, hs, C, hC, huC⟩ := mem_disc.1 hu
    exact ((hX.curve_edges hs hC).1 a (((hX.isTriangulation_cells hs hC).basic.1 _ huC).1 ha)).1
  have hQR : Q.IsReduced ∧ R.IsReduced := by
    rw [eq_ofClosed hQ hQp, eq_ofClosed hR hRp]
    exact ⟨hU.ofClosed, hU.ofClosed⟩
  have hyQ := mem ht hQR.1 y (Finset.mem_inter.1 hy).1
  have hyR := mem ht' hQR.2 y (Finset.mem_inter.1 hy).2
  have hpts := Finset.Subset.antisymm (pts_subset_of_part hQc (hQp.trans hRp.symm) hyQ hyR)
    (pts_subset_of_part hRc (hRp.trans hQp.symm) hyR hyQ)
  have hQR' : Q = R := by
    cases Q
    cases R
    cases hpts
    cases hQp
    cases hRp
    rfl
  rw [hQR']

section Triangulation

variable {M : Type*} [TopologicalSpace M] {T : Triangulation M} {P : T.tetraComplex.Pattern}

open TriangleSurface in
/-- **The surface of a disc pattern** is a disc meeting the boundary in its rim. -/
theorem exists_isPLDiscIn_discSpace (hX : IsPLManifoldSet 3 T.geometricComplex.space)
    (hK : T.tetraComplex.IsPseudoManifold) (hR : P.IsReduced) (hc : P.IsConnected)
    (ha : P.IsAcyclic)
    (hb : ∃ F x, P.IsIncidence F x ∧ T.tetraComplex.IsBoundaryTriangle F) :
    ∃ j, IsPLDiscIn T.geometricComplex.space (plBoundary 3 T.geometricComplex.space) j ∧
      j '' plBall 2 = P.discSpace ∧ ∀ F x, P.IsIncidence F x →
        T.tetraComplex.IsBoundaryTriangle F →
          segment ℝ (place x) (place (P.partner F x)) ⊆ j '' plSphere 1 := by
  classical
  have hg := hR.isEmbedded_disc_place
  obtain ⟨j, hj, hjs⟩ := (Triangulation.isDisc_disc hK hR ha hc hb).exists_bijOn_plBall
    hg.affineIndependent hg.convexHull_inter
  have himg : j '' plBall 2 = P.discSpace := hj.bijOn.image_eq
  have harc : ∀ {F x}, P.IsIncidence F x →
      segment ℝ (place x) (place (P.partner F x)) =
        convexHull ℝ (place '' (({x, P.partner F x} : Finset _) : Set _)) := fun _ ↦ by
    rw [Finset.coe_pair, image_pair, convexHull_pair]
  have hrim : ∀ F x, P.IsIncidence F x → T.tetraComplex.IsBoundaryTriangle F →
      segment ℝ (place x) (place (P.partner F x)) ⊆ j '' plSphere 1 := fun F x hi hF ↦ by
    rw [hjs, harc hi]
    exact subset_biUnion_of_mem (u := fun e : Finset (Finset (Fin T.numVertices) × ℤ) ↦
      convexHull ℝ (place (V := Fin T.numVertices) '' (e : Set (Finset (Fin T.numVertices) × ℤ))))
      (Finset.mem_coe.2 (hR.mem_boundary_disc.2 ⟨F, x, hi, hF, rfl⟩))
  have hle : j '' plSphere 1 ⊆ j '' plBall 2 ∩ plBoundary 3 T.geometricComplex.space := by
    refine subset_inter (image_mono (plSphere_subset_plBall 1)) ?_
    rw [hjs]
    refine iUnion₂_subset fun e he ↦ ?_
    obtain ⟨F, x, hi, hF, rfl⟩ := hR.mem_boundary_disc.1 he
    refine (convexHull_min ?_ (Triangulation.convex_closedSimplex F)).trans
      (Triangulation.closedSimplex_subset_plBoundary hX hF)
    rintro _ ⟨y, hy, rfl⟩
    have hi' : y.1 ⊆ F ∧ y ∈ P.pts := by
      rcases Finset.mem_insert.1 hy with rfl | hy
      exacts [⟨hi.2.2, hi.2.1⟩, Finset.mem_singleton.1 hy ▸ ⟨hi.partner.2.2, hi.partner.2.1⟩]
    exact closedSimplex_mono hi'.1 (Triangulation.mem_closedSimplex_iff_isWeight.2
      (isWeight_place (P.card_fst hi'.2)))
  refine ⟨j, ⟨hj.isPiecewiseAffineOn, hj.bijOn.injOn, fun q hq ↦
    Triangulation.discSpace_subset_space hR (hj.bijOn.mapsTo hq),
    Subset.antisymm ?_ hle, fun q hq ↦ (hle hq).2⟩, himg, hrim⟩
  rintro z ⟨hz, hzb⟩
  rw [himg] at hz
  obtain ⟨F, hF, hzF⟩ := Triangulation.exists_isBoundaryTriangle_of_mem_plBoundary hX hzb
  obtain ⟨s, hs, C, hC, A, hAC, ⟨y, hy⟩, hzA, hsupp⟩ := exists_support hR hz
  obtain ⟨hmem, huniq, -, -⟩ := hR.curve_edges hs hC
  have hF' : ∀ a ∈ A, P.IsIncidence F a := fun a ha' ↦
    ⟨hF.1, (hmem a (hAC ha')).1, fun v hv ↦ by_contra fun h ↦ hsupp a ha' v hv (hzF.2 v h)⟩
  refine hrim F y (hF' y hy) hF ?_
  rw [harc (hF' y hy)]
  refine convexHull_mono (image_mono (Finset.coe_subset.2 fun a ha' ↦ ?_)) hzA
  rcases eq_or_ne a y with rfl | hne
  · exact Finset.mem_insert_self _ _
  have hFs : F ⊆ s := by
    have hsub : y.1 ∪ a.1 ⊆ F ∩ s := Finset.subset_inter
      (Finset.union_subset (hF' y hy).2.2 (hF' a ha').2.2)
      (Finset.union_subset (hmem y (hAC hy)).2 (hmem a (hAC ha')).2)
    have h2y := P.card_fst (hmem y (hAC hy)).1
    have h2a := P.card_fst (hmem a (hAC ha')).1
    have hlt : y.1.card < (y.1 ∪ a.1).card := Finset.card_lt_card ⟨Finset.subset_union_left,
      fun h ↦ hne (huniq a (hAC ha') y (hAC hy) (Finset.eq_of_subset_of_card_le
        (Finset.subset_union_right.trans h) (by omega)))⟩
    have h3 := card_of_mem_triangles hF.1
    have := Finset.card_le_card hsub
    exact (Finset.eq_of_subset_of_card_le (Finset.inter_subset_left (s₁ := F) (s₂ := s))
      (by omega)).ge.trans Finset.inter_subset_right
  rw [hR.eq_partner hs hC hF.1 hFs (hAC hy) (hAC ha') hne.symm (hF' y hy).2.2 (hF' a ha').2.2]
  exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

end Triangulation

end SmithConjecture.Engine
