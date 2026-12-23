/-
The halved complex of a three-sphere as a manifold with boundary.
-/
import Canon.Diagram.MoveBound.Proofs.HalvedComplex.Basic
import Canon.Diagram.MoveBound.Proofs.HalvedComplex.JoinSpace
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.Surface
import Canon.Other.Proofs.Lemmas.Manifold.Stellar.Linearize
import Canon.Other.Proofs.Lemmas.Manifold.PL.Superlevel
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedExterior.Orientation
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.Polyhedral

/-!
# The halved complex of a sphere

The barycentric subdivision of a complex has the same space as the complex.  Where this is a
three-sphere the halved complex is a superlevel set in it, hence an oriented three-manifold with
boundary; its boundary consists of the simplices in which no vertex has an empty first member.

## Main definitions

* `LowDimensionalTopology.subdivisionHomeo`, `LowDimensionalTopology.halvedHomeo`.

## Main results

* `LowDimensionalTopology.isTopologicalManifoldWithBoundary_halved`, `LowDimensionalTopology.mem_plBoundary_halved`.
* `LowDimensionalTopology.isBoundaryTriangle_halved_iff`.
* `LowDimensionalTopology.exists_isOrientation_halved`.
-/

open Canon Finset

namespace LowDimensionalTopology

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {J L : Finset (Finset ι)}

/-- The linear map of the subdivision onto the complex. -/
noncomputable def subdivisionMap (J : Finset (Finset ι)) (y : Fin J.card → ℝ) (i : ι) : ℝ :=
  ∑ j with i ∈ subdivisionFace J j, y j / (subdivisionFace J j).card

/-- The subdivision maps onto the complex, one to one. -/
theorem bijOn_subdivisionMap (hne : ∀ σ ∈ J, σ.Nonempty)
    (hdown : ∀ σ ∈ J, ∀ τ ⊆ σ, τ.Nonempty → τ ∈ J) :
    Set.BijOn (subdivisionMap J) (geometricRealization (subdivisionComplex J))
      (faceSpace J) := by
  classical
  have hcard : ∀ j, (0 : ℝ) < (subdivisionFace J j).card := fun j =>
    Nat.cast_pos.2 (hne _ (subdivisionFace_mem j)).card_pos
  -- the weights of the chain of a point
  let z (y : Fin J.card → ℝ) (σ : Finset ι) : ℝ :=
    ∑ j with subdivisionFace J j = σ, y j / (subdivisionFace J j).card
  have hz : ∀ y j, z y (subdivisionFace J j) = y j / (subdivisionFace J j).card := fun y j =>
    sum_eq_single j (fun k hk hne' => absurd (subdivisionFace_injective (mem_filter.1 hk).2) hne')
      (by simp)
  have hzsum : ∀ y i, ∑ σ with i ∈ σ, z y σ = subdivisionMap J y i := fun y i => by
    rw [subdivisionMap, ← sum_fiberwise ({j | i ∈ subdivisionFace J j} : Finset _)
      (subdivisionFace J), sum_filter]
    refine sum_congr rfl fun σ _ => ?_
    split_ifs with hi
    · exact sum_congr (Finset.ext fun j => by simp +contextual [hi]) fun _ _ => rfl
    · refine (sum_eq_zero fun j hj => ?_).symm
      simp only [mem_filter, mem_univ, true_and] at hj
      exact absurd (hj.2 ▸ hj.1) hi
  have hzchain : ∀ y ∈ geometricRealization (subdivisionComplex J),
      (∀ σ, 0 ≤ z y σ) ∧ IsChain (· ⊆ ·) {σ | z y σ ≠ 0} ∧ z y ∅ = 0 := fun y hy => by
    obtain ⟨⟨h0, -⟩, hc⟩ := mem_realization_subdivision.1 hy
    refine ⟨fun σ => sum_nonneg fun j _ => div_nonneg (h0 j) (hcard j).le,
      hc.mono fun σ hσ => ?_, sum_eq_zero fun j hj => ?_⟩
    · obtain ⟨j, hj, hne'⟩ := exists_ne_zero_of_sum_ne_zero hσ
      exact ⟨j, fun e => hne' (by rw [e, zero_div]), (mem_filter.1 hj).2⟩
    · exact absurd (mem_filter.1 hj).2 (hne _ (subdivisionFace_mem j)).ne_empty
  refine ⟨fun y hy => ?_, fun y hy y' hy' e => ?_, fun x hx => ?_⟩
  · obtain ⟨h0, hc, he⟩ := hzchain y hy
    obtain ⟨⟨hy0, hy1⟩, -⟩ := mem_realization_subdivision.1 hy
    refine (mem_faceSpace_iff hdown (s := ({i | subdivisionMap J y i ≠ 0} : Finset ι)) (by simp)).2
      ⟨⟨fun i => sum_nonneg fun j _ => div_nonneg (hy0 j) (hcard j).le, ?_⟩, ?_⟩
    · rw [← hy1]
      simp only [subdivisionMap, sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [← sum_filter, sum_const, filter_mem_eq_inter, univ_inter, nsmul_eq_mul,
        mul_div_cancel₀ _ (hcard j).ne']
    · obtain ⟨j₀, hj₀⟩ : ∃ j, y j ≠ 0 := by
        by_contra h
        push Not at h
        simp [h] at hy1
      obtain ⟨s, hs, hmax⟩ := ({σ | z y σ ≠ 0} : Finset (Finset ι)).exists_max_image Finset.card
        ⟨subdivisionFace J j₀, by simp [hz, hj₀, (hcard j₀).ne']⟩
      simp only [mem_filter, mem_univ, true_and] at hs hmax
      rw [support_eq_of_chain (x := subdivisionMap J y) h0 (hzsum y) hs fun σ hσ =>
        (hc.total hσ hs).elim id fun h => (eq_of_subset_of_card_le h (hmax σ hσ)).ge]
      obtain ⟨j, hj, -⟩ := exists_ne_zero_of_sum_ne_zero hs
      exact (mem_filter.1 hj).2 ▸ subdivisionFace_mem j
  · obtain ⟨h0, hc, he⟩ := hzchain y hy
    obtain ⟨h0', hc', he'⟩ := hzchain y' hy'
    have := chain_weights_unique h0 h0' hc hc' he he' fun i => by rw [hzsum, hzsum, e]
    funext j
    have hj := congrFun this (subdivisionFace J j)
    rw [hz, hz, div_left_inj' (hcard j).ne'] at hj
    exact hj
  · obtain ⟨⟨hx0, hx1⟩, hxJ⟩ :=
      (mem_faceSpace_iff hdown (s := ({i | x i ≠ 0} : Finset ι)) (by simp)).1 hx
    obtain ⟨u, hu0, huc, hus, husum⟩ := exists_chain_weights x hx0
    have hJ : ∀ σ, u σ ≠ 0 → σ ∈ J := fun σ hσ =>
      hdown _ hxJ σ (hus σ hσ).2 (hus σ hσ).1
    let y : Fin J.card → ℝ := fun j => (subdivisionFace J j).card * u (subdivisionFace J j)
    have key : ∀ f : Finset ι → ℝ, ∑ j, f (subdivisionFace J j) * u (subdivisionFace J j) =
        ∑ σ, f σ * u σ := fun f => by
      rw [← sum_image (f := fun σ => f σ * u σ) subdivisionFace_injective.injOn]
      refine sum_subset (subset_univ _) fun σ _ hσ => ?_
      rw [by_contra fun h => hσ (let ⟨j, hj⟩ := exists_subdivisionFace_eq (hJ σ h)
        mem_image.2 ⟨j, mem_univ j, hj⟩), mul_zero]
    refine ⟨y, mem_realization_subdivision.2 ⟨⟨fun j => mul_nonneg (Nat.cast_nonneg _) (hu0 _), ?_⟩,
      huc.mono ?_⟩, funext fun i => ?_⟩
    · simp only [y, key fun σ => (σ.card : ℝ)]
      rw [← hx1, sum_congr rfl fun i _ => (husum i).symm, sum_comm' (t' := univ)
        (s' := fun σ : Finset ι => σ) (by simp)]
      simp
    · rintro _ ⟨j, hj, rfl⟩
      exact right_ne_zero_of_mul hj
    · rw [← husum i, subdivisionMap, sum_filter, sum_filter]
      convert key (fun σ => if i ∈ σ then 1 else 0) using 1
      · refine sum_congr rfl fun j _ => ?_
        simp only [y]
        split_ifs <;> simp [mul_div_cancel_left₀ _ (hcard j).ne']
      · simp

omit [Fintype ι] in
/-- The map of the subdivision is continuous. -/
@[fun_prop]
theorem continuous_subdivisionMap (J : Finset (Finset ι)) : Continuous (subdivisionMap J) := by
  unfold subdivisionMap
  fun_prop

/-- A continuous bijection of a compact subset onto a subset of a Hausdorff space. -/
noncomputable def bijOnHomeo {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {f : X → Y} {s : Set X} {t : Set Y} (hf : Continuous f) (hs : IsCompact s)
    (h : Set.BijOn f s t) : s ≃ₜ t :=
  have := isCompact_iff_compactSpace.1 hs
  Continuous.homeoOfEquivCompactToT2 (f := h.equiv f) (hf.continuousOn.mapsToRestrict h.mapsTo)

/-- The subdivision has the space of the complex. -/
noncomputable def subdivisionHomeo (hne : ∀ σ ∈ J, σ.Nonempty)
    (hdown : ∀ σ ∈ J, ∀ τ ⊆ σ, τ.Nonempty → τ ∈ J) :
    geometricRealization (subdivisionComplex J) ≃ₜ faceSpace J :=
  bijOnHomeo (continuous_subdivisionMap J) (Stellar.isCompact_geometricRealization _)
    (bijOn_subdivisionMap hne hdown)

/-- The halved complex is the part of weight at most one half on `L`. -/
noncomputable def halvedHomeo (hne : ∀ σ ∈ J, σ.Nonempty) (hLJ : L ⊆ J)
    (hL : ∀ σ ∈ L, ∀ τ ∈ J, τ ⊆ σ → τ ∈ L) :
    geometricRealization (halvedComplex J L) ≃ₜ
      {y ∈ geometricRealization (subdivisionComplex J) | weightOn J L y ≤ 1 / 2} :=
  bijOnHomeo (continuous_halvedMap J L) (Stellar.isCompact_geometricRealization _)
    (bijOn_halvedMap hne hLJ hL)

omit [Fintype ι] in
/-- The weight on `L` of an image is half the weight of the vertices with non-empty first
member. -/
theorem two_mul_weightOn_halvedMap (hne : ∀ σ ∈ J, σ.Nonempty) (hLJ : L ⊆ J)
    (x : Fin (halvedVertices J L).card → ℝ) :
    2 * weightOn J L (halvedMap J L x) = ∑ v with (halvedPair J L v).1 ≠ ∅, x v := by
  rw [weightOn, mul_sum, sum_filter]
  simp only [halvedMap, mul_sum]
  rw [← sum_filter, sum_comm, sum_filter]
  refine sum_congr rfl fun v _ => ?_
  obtain ⟨h₁, -, h₃, -⟩ := halvedPair_spec v
  have hu : ∀ i, subdivisionFace J i ∈ L →
      (if (halvedPair J L v).2 = subdivisionFace J i then (1 : ℝ) else 0) = 0 := fun i hi =>
    if_neg fun e : (halvedPair J L v).2 = subdivisionFace J i => h₃ (e ▸ hi)
  rw [sum_filter, halvedFactor]
  by_cases ha : (halvedPair J L v).1 = ∅
  · rw [if_pos ha, if_neg (not_not.2 ha)]
    refine sum_eq_zero fun i _ => ?_
    by_cases hi : subdivisionFace J i ∈ L
    · rw [if_pos hi, hu i hi, if_neg fun h₄ => (hne _ (subdivisionFace_mem i)).ne_empty
        (h₄.symm.trans ha)]
      ring
    · rw [if_neg hi]
  · obtain ⟨i, hi⟩ := exists_subdivisionFace_eq (hLJ (h₁.resolve_left ha))
    have hiL : subdivisionFace J i ∈ L := hi ▸ h₁.resolve_left ha
    rw [if_neg ha, if_pos ha, sum_eq_single i (fun j _ hji => ?_) (by simp)]
    · rw [if_pos hiL, if_pos hi.symm, hu i hiL]
      ring
    · by_cases hj : subdivisionFace J j ∈ L
      · rw [if_pos hj, hu j hj, if_neg fun h₄ => hji
          (subdivisionFace_injective (hi.trans h₄).symm)]
        ring
      · rw [if_neg hj]

omit [Fintype ι] in
/-- A point of the halved complex has weight one half exactly when all its vertices have non-empty
first members. -/
theorem weightOn_halvedMap_eq_half_iff (hne : ∀ σ ∈ J, σ.Nonempty) (hLJ : L ⊆ J)
    {x : Fin (halvedVertices J L).card → ℝ}
    (hx : x ∈ geometricRealization (halvedComplex J L)) :
    weightOn J L (halvedMap J L x) = 1 / 2 ↔ ∀ v, x v ≠ 0 → (halvedPair J L v).1 ≠ ∅ := by
  obtain ⟨⟨hx0, hx1⟩, -⟩ := mem_realization_halved.1 hx
  have h2 := two_mul_weightOn_halvedMap hne hLJ x
  rw [← sum_filter_add_sum_filter_not univ (fun v => (halvedPair J L v).1 ≠ ∅) x] at hx1
  have hz := sum_eq_zero_iff_of_nonneg
    (s := ({v | ¬ (halvedPair J L v).1 ≠ ∅} : Finset _)) fun v _ => hx0 v
  constructor
  · intro h v hv he
    exact hv (hz.1 (by linarith) v (by simpa using he))
  · intro h
    have := hz.2 fun v hv => by_contra fun hv' => (mem_filter.1 hv).2 (h v hv')
    linarith

variable (hne : ∀ σ ∈ J, σ.Nonempty) (hdown : ∀ σ ∈ J, ∀ τ ⊆ σ, τ.Nonempty → τ ∈ J)
  (hLJ : L ⊆ J) (hL : ∀ σ ∈ L, ∀ τ ∈ J, τ ⊆ σ → τ ∈ L)

omit [Fintype ι] in
/-- One less the weight on `L`, as the map with these values at the vertices. -/
theorem vertexMap_one_sub_weightOn {K : Geometry.SimplicialComplex ℝ (Fin J.card → ℝ)}
    {y : Fin J.card → ℝ} (hy : y ∈ K.space) :
    vertexMap K (fun w => 1 - weightOn J L w) y = 1 - weightOn J L y := by
  obtain ⟨t, ht, hyt⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hy
  obtain ⟨-, -, h1, hb⟩ := bary_spec ht hyt
  rw [vertexMap_eq_sum ht hyt]
  simp only [smul_eq_mul, mul_sub, sum_sub_distrib, mul_one, h1]
  congr 1
  conv_rhs => rw [← hb]
  simp only [weightOn, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
  rw [sum_comm]

include hne hdown in
/-- Where the complex is a three-sphere, the part of weight at most one half on `L` is a polyhedral
three-manifold, bounded by the level one half. -/
theorem isPLManifoldSet_lowWeight
    (e : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ faceSpace J) :
    IsPLManifoldSet 3
        {y ∈ geometricRealization (subdivisionComplex J) | weightOn J L y ≤ 1 / 2} ∧
      plBoundary 3 {y ∈ geometricRealization (subdivisionComplex J) | weightOn J L y ≤ 1 / 2} =
        {y ∈ geometricRealization (subdivisionComplex J) | weightOn J L y = 1 / 2} := by
  set T := subdivisionTriangulation J
  set K := T.geometricComplex
  have hspace : K.space = geometricRealization (subdivisionComplex J) := T.space_geometricComplex
  let φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ K.space :=
    (e.trans (subdivisionHomeo hne hdown).symm).trans
    (Homeomorph.setCongr hspace).symm
  have hS : IsTopologicalManifoldWithBoundary 3
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    (isOrientableManifold_sphere (n := 3)).1
  have hPL := isPLManifoldSet_of_isTopologicalManifoldWithBoundary T.finite_faces_geometricComplex
    (hS.of_homeomorph φ)
  have hbd : plBoundary 3 K.space = ∅ := Set.eq_empty_of_forall_notMem fun y hy => by
    have h := (mem_plBoundary_iff_mem_manifoldBoundary hPL ⟨y, hy.1⟩).1 hy
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    have h' := (OpenPartialHomeomorph.mem_manifoldBoundary_iff φ.symm.toOpenPartialHomeomorph
      (Set.mem_univ (⟨y, hy.1⟩ : K.space))).1 h
    rw [manifoldBoundary_eq_empty_iff.2 manifoldInterior_eq_univ_of_chartedSpace] at h'
    exact h'
  have hval : ∀ y ∈ K.space,
      vertexMap K (fun w => 1 - weightOn J L w) y = 1 - weightOn J L y :=
    fun y hy => vertexMap_one_sub_weightOn hy
  obtain ⟨h₁, h₂⟩ := isPLManifoldSet_superlevel (n := 3) T.finite_faces_geometricComplex
    (P := fun w => 1 - weightOn J L w) (c := 1 / 2) (by
      rintro _ ⟨s, -, rfl⟩ w hw
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hw
      change Fin J.card at i
      have : weightOn J L (unitVertex i) = if subdivisionFace J i ∈ L then 1 else 0 := by
        simp [weightOn, unitVertex_apply]
      show (1 : ℝ) - weightOn J L (unitVertex i) ≠ 1 / 2
      rw [this]
      split_ifs <;> norm_num)
    fun y hy _ => hPL y hy
  have hset : {y ∈ K.space | (1 : ℝ) / 2 ≤ vertexMap K (fun w => 1 - weightOn J L w) y} =
      {y ∈ geometricRealization (subdivisionComplex J) | weightOn J L y ≤ 1 / 2} := by
    ext y
    simp only [Set.mem_ofPred_eq, ← hspace]
    refine and_congr_right fun hy => ?_
    rw [hval y hy]
    constructor <;> intro h <;> linarith
  rw [hset] at h₁ h₂
  refine ⟨h₁, h₂.trans ?_⟩
  rw [hbd, Set.empty_inter, Set.union_empty]
  ext y
  simp only [Set.mem_ofPred_eq, ← hspace]
  refine and_congr_right fun hy => ?_
  rw [hval y hy]
  constructor <;> intro h <;> linarith

include hne hdown hLJ hL in
/-- **The halved complex of a sphere is a three-manifold with boundary.** -/
theorem isTopologicalManifoldWithBoundary_halved
    (e : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ faceSpace J) :
    IsTopologicalManifoldWithBoundary 3 (geometricRealization (halvedComplex J L)) := by
  refine IsTopologicalManifoldWithBoundary.of_homeomorph ⟨inferInstance, inferInstance, fun y => ?_⟩
    (halvedHomeo hne hLJ hL).symm
  obtain ⟨U, f, hf, hyU⟩ := (isPLManifoldSet_lowWeight hne hdown e).1 y.1 y.2
  obtain ⟨c, hc, -⟩ := hf.exists_halfSpace_chart y
  exact ⟨c, hc ▸ hyU⟩

include hne hdown hLJ hL in
/-- Its space is a polyhedral manifold, so every face is in a tetrahedron. -/
theorem isPLManifoldSet_halved (e : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ faceSpace J) :
    IsPLManifoldSet 3 (halvedTriangulation J L).geometricComplex.space :=
  (halvedTriangulation J L).isPLManifoldSet_geometricComplex
    (isTopologicalManifoldWithBoundary_halved hne hdown hLJ hL e)

include hne hdown hLJ hL in
/-- **The boundary consists of the points whose vertices all have non-empty first members.** -/
theorem mem_plBoundary_halved (e : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ faceSpace J)
    {x : Fin (halvedVertices J L).card → ℝ} :
    x ∈ plBoundary 3 (halvedTriangulation J L).geometricComplex.space ↔
      x ∈ geometricRealization (halvedComplex J L) ∧
        ∀ v, x v ≠ 0 → (halvedPair J L v).1 ≠ ∅ := by
  set T := halvedTriangulation J L
  have hspace : T.geometricComplex.space = geometricRealization (halvedComplex J L) :=
    T.space_geometricComplex
  have key : ∀ hx : x ∈ geometricRealization (halvedComplex J L),
      x ∈ plBoundary 3 T.geometricComplex.space ↔ ∀ v, x v ≠ 0 → (halvedPair J L v).1 ≠ ∅ := by
    intro hx
    obtain ⟨hlow, hbd⟩ := isPLManifoldSet_lowWeight hne hdown (L := L) e
    refine Iff.trans ?_ (weightOn_halvedMap_eq_half_iff hne hLJ hx)
    refine (T.mem_plBoundary_iff (isTopologicalManifoldWithBoundary_halved hne hdown hLJ hL e)
      ⟨x, hspace.symm ▸ hx⟩).trans ((OpenPartialHomeomorph.mem_manifoldBoundary_iff
        (halvedHomeo hne hLJ hL).toOpenPartialHomeomorph (Set.mem_univ _)).trans
      ((mem_plBoundary_iff_mem_manifoldBoundary hlow _).symm.trans ?_))
    rw [hbd]
    exact ⟨fun h => h.2, fun h => ⟨((bijOn_halvedMap hne hLJ hL).mapsTo hx).1, h⟩⟩
  exact ⟨fun h => ⟨hspace ▸ h.1, (key (hspace ▸ h.1)).1 h⟩, fun h => (key h.1).2 h.2⟩

include hne hdown hLJ hL in
/-- **The boundary triangles are those without an empty first member.** -/
theorem isBoundaryTriangle_halved_iff
    (e : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ faceSpace J)
    {F : Finset (Fin (halvedVertices J L).card)} :
    (halvedTriangulation J L).tetraComplex.IsBoundaryTriangle F ↔
      F ∈ (halvedTriangulation J L).tetraComplex.triangles ∧
        ∀ v ∈ F, (halvedPair J L v).1 ≠ ∅ := by
  set T := halvedTriangulation J L
  have hX := isPLManifoldSet_halved hne hdown hLJ hL e
  refine ⟨fun h => ⟨h.1, fun v hv => ?_⟩, fun ⟨hF, ha⟩ => ?_⟩
  · exact ((mem_plBoundary_halved hne hdown hLJ hL e).1
      (Triangulation.closedSimplex_subset_plBoundary hX h
        (⟨single_mem_stdSimplex ℝ v, fun u hu => by
          simp [unitVertex_apply, show u ≠ v from fun h => hu (h ▸ hv)]⟩ :
            unitVertex v ∈ closedSimplex F))).2 v (by simp [unitVertex_apply])
  · obtain ⟨hFf, hF3⟩ := (Triangulation.mem_triangles_iff hX).1 hF
    obtain ⟨x, hx⟩ := openFace_nonempty (s := F.map unitVertex)
      ((T.complex.isRelLowerSet_faces hFf).1.map)
    have hxF : x ∈ closedSimplex F :=
      convexHull_map_unitVertex F ▸ openFace_subset_convexHull _ hx
    have hxb : x ∈ plBoundary 3 T.geometricComplex.space :=
      (mem_plBoundary_halved hne hdown hLJ hL e).2 ⟨Set.mem_biUnion hFf hxF,
        fun v hv => ha v (by_contra fun h => hv (hxF.2 v h))⟩
    obtain ⟨G, hG, hFG⟩ := Triangulation.exists_isBoundaryTriangle_superset hX hFf hx hxb
    have hG3 := ((Triangulation.mem_triangles_iff hX).1 hG.1).2
    exact eq_of_subset_of_card_le hFG (hG3.trans hF3.symm).le ▸ hG

include hne hdown hLJ hL in
/-- **Its tetrahedra are oriented.** -/
theorem exists_isOrientation_halved
    (e : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ faceSpace J) :
    ∃ ε, (halvedTriangulation J L).tetraComplex.IsOrientation ε :=
  (halvedTriangulation J L).exists_isOrientation_of_injective
    (g := fun x => e.symm (subdivisionHomeo hne hdown ⟨(halvedHomeo hne hLJ hL x).1,
      (halvedHomeo hne hLJ hL x).2.1⟩))
    (isOrientableManifold_sphere (n := 3)) (by fun_prop) fun x y h => by
      have h' := congrArg Subtype.val ((subdivisionHomeo hne hdown).injective (e.symm.injective h))
      exact (halvedHomeo hne hLJ hL).injective (Subtype.ext h')

end LowDimensionalTopology
