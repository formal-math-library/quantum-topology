/-
The tetrahedra of a `C¹` triangulation of a three-manifold and their differentials.
-/
import Canon.EulerStructure.Canonical
import Canon.Lemmas.Triangulation.Realization
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Tetrahedra of a `C¹` triangulation read in `ℝ³`

A tetrahedron of a triangulation with the vertices `v 0, …, v 3` is parametrised by the corner
simplex of `ℝ³`, on which differentials within the simplex are unique.  The differential of this
parametrisation is bijective and determines every differential within a face.

## Main definitions and results

* `EulerVect.corner`, `EulerVect.cornerCoord`, `EulerVect.cornerSimplex`: the parametrisation.
* `EulerVect.simplexParam`, `EulerVect.simplexDeriv`: the map to `M` and its differential.
* `EulerVect.eq_simplexDeriv_apply`: differentials within the faces.
-/

open Set Function AbstractSimplicialComplex
open scoped Manifold ContDiff Topology

noncomputable section

namespace EulerVect

/-- The space `ℝ³`. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

variable {n : ℕ}

/-- The linear part of the parametrisation of the tetrahedron with vertices `v`. -/
def cornerLin (v : Fin 4 → Fin n) : E3 →L[ℝ] (Fin n → ℝ) :=
  ∑ i : Fin 3, (EuclideanSpace.proj i).smulRight
    (Pi.single (v i.succ) (1 : ℝ) - Pi.single (v 0) 1)

/-- The parametrisation of the tetrahedron with vertices `v` by the corner simplex. -/
def corner (v : Fin 4 → Fin n) (z : E3) : Fin n → ℝ :=
  Pi.single (v 0) 1 + cornerLin v z

/-- The coordinates at the vertices `v 1, v 2, v 3`. -/
def cornerCoord (v : Fin 4 → Fin n) : (Fin n → ℝ) →L[ℝ] E3 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun i : Fin 3 => ContinuousLinearMap.proj (v i.succ)

/-- The value of the linear part. -/
theorem cornerLin_apply (v : Fin 4 → Fin n) (z : E3) (j : Fin n) :
    cornerLin v z j = ∑ i : Fin 3,
      z i * ((Pi.single (v i.succ) 1 : Fin n → ℝ) j - (Pi.single (v 0) 1 : Fin n → ℝ) j) := by
  simp [cornerLin, Finset.sum_apply]

/-- The value of the coordinates. -/
theorem cornerCoord_apply (v : Fin 4 → Fin n) (y : Fin n → ℝ) (i : Fin 3) :
    cornerCoord v y i = y (v i.succ) := by
  simp [cornerCoord]

/-- The parametrisation is smooth. -/
theorem contDiff_corner (v : Fin 4 → Fin n) {k : WithTop ℕ∞} : ContDiff ℝ k (corner v) :=
  contDiff_const.add (cornerLin v).contDiff

/-- The coordinates invert the linear part. -/
theorem cornerCoord_cornerLin {v : Fin 4 → Fin n} (hv : Injective v) (z : E3) :
    cornerCoord v (cornerLin v z) = z := by
  ext i
  rw [cornerCoord_apply, cornerLin_apply,
    Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)]
  · simp [hv.eq_iff, Fin.succ_ne_zero]
  · simp [hv.eq_iff, Fin.succ_ne_zero, Fin.succ_inj, Ne.symm hj]

/-- On the vectors with sum zero which vanish off the vertices the linear part inverts the
coordinates. -/
theorem cornerLin_cornerCoord {v : Fin 4 → Fin n} (hv : Injective v) {d : Fin n → ℝ}
    (hd : ∀ j, j ∉ Finset.univ.image v → d j = 0) (h0 : ∑ j, d j = 0) :
    cornerLin v (cornerCoord v d) = d := by
  have h4 : d (v 0) + ∑ i : Fin 3, d (v i.succ) = 0 := by
    rw [← h0, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image v)) fun j _ hj => hd j hj,
      Finset.sum_image hv.injOn]
    exact (Fin.sum_univ_succ (f := fun k => d (v k))).symm
  funext j
  rw [cornerLin_apply]
  simp only [cornerCoord_apply]
  by_cases hj : j ∈ Finset.univ.image v
  · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hj
    induction k using Fin.cases with
    | zero =>
      simp only [Pi.single_apply, hv.eq_iff, (Fin.succ_ne_zero _).symm, if_false, if_true,
        zero_sub, mul_neg, mul_one, Finset.sum_neg_distrib]
      linarith
    | succ i =>
      rw [Finset.sum_eq_single i (fun l _ hl => ?_) (by simp)]
      · simp [hv.eq_iff, Fin.succ_ne_zero]
      · simp [hv.eq_iff, Fin.succ_ne_zero, Fin.succ_inj, Ne.symm hl]
  · rw [hd j hj, Finset.sum_eq_zero fun l _ => ?_]
    have h : ∀ k, j ≠ v k := fun k e => hj (Finset.mem_image.2 ⟨k, Finset.mem_univ _, e.symm⟩)
    simp [h]

/-- The linear part vanishes off the vertices. -/
theorem cornerLin_eq_zero_of_notMem {v : Fin 4 → Fin n} (z : E3) {j : Fin n}
    (hj : j ∉ Finset.univ.image v) : cornerLin v z j = 0 := by
  have h : ∀ k, j ≠ v k := fun k e => hj (Finset.mem_image.2 ⟨k, Finset.mem_univ _, e.symm⟩)
  simp [cornerLin_apply, h]

/-- The linear part has sum zero. -/
theorem sum_cornerLin (v : Fin 4 → Fin n) (z : E3) : ∑ j, cornerLin v z j = 0 := by
  simp only [cornerLin_apply]
  rw [Finset.sum_comm]
  simp [← Finset.mul_sum]

/-- The coordinates of a vertex `v 0`. -/
theorem cornerCoord_single_zero {v : Fin 4 → Fin n} (hv : Injective v) :
    cornerCoord v (Pi.single (v 0) 1) = 0 := by
  ext i
  simp [cornerCoord_apply, hv.eq_iff, Fin.succ_ne_zero]

/-- The coordinates of a parametrised point. -/
theorem cornerCoord_corner {v : Fin 4 → Fin n} (hv : Injective v) (z : E3) :
    cornerCoord v (corner v z) = z := by
  rw [corner, map_add, cornerCoord_single_zero hv, cornerCoord_cornerLin hv, zero_add]

/-- The parametrisation inverts the coordinates on the closed face. -/
theorem corner_cornerCoord {v : Fin 4 → Fin n} (hv : Injective v) {y : Fin n → ℝ}
    (hy : y ∈ closedFace (Finset.univ.image v)) : corner v (cornerCoord v y) = y := by
  have h := cornerLin_cornerCoord hv (d := y - Pi.single (v 0) 1)
    (fun j hj => by
      have h' : v 0 ≠ j := fun e => hj (e ▸ Finset.mem_image_of_mem v (Finset.mem_univ 0))
      simp [hy.2 j hj, h'.symm])
    (by simp [Finset.sum_sub_distrib, hy.1.2])
  rw [map_sub, cornerCoord_single_zero hv, sub_zero] at h
  rw [corner, h, add_sub_cancel]

/-- The corner simplex: the coordinates of the closed face. -/
def cornerSimplex (v : Fin 4 → Fin n) : Set E3 :=
  cornerCoord v '' closedFace (Finset.univ.image v)

/-- The corner simplex is parametrised into the closed face. -/
theorem mapsTo_corner {v : Fin 4 → Fin n} (hv : Injective v) :
    MapsTo (corner v) (cornerSimplex v) (closedFace (Finset.univ.image v)) := by
  rintro _ ⟨y, hy, rfl⟩
  rwa [corner_cornerCoord hv hy]

/-- The corner simplex is convex. -/
theorem convex_cornerSimplex (v : Fin 4 → Fin n) : Convex ℝ (cornerSimplex v) :=
  (convex_closedFace _).linear_image (cornerCoord v).toLinearMap

/-- The corner simplex has interior points. -/
theorem interior_cornerSimplex_nonempty {v : Fin 4 → Fin n} (hv : Injective v) :
    (interior (cornerSimplex v)).Nonempty := by
  set O : Set E3 := (⋂ i, {z : E3 | 0 < z i}) ∩ {z : E3 | ∑ i, z i < 1} with hO
  have hOo : IsOpen O := (isOpen_iInter_of_finite fun i =>
    isOpen_lt continuous_const (EuclideanSpace.proj i).continuous).inter
      (isOpen_lt (by fun_prop) continuous_const)
  have hsub : O ⊆ cornerSimplex v := by
    rintro z ⟨hpos, hsum⟩
    rw [mem_iInter] at hpos
    simp only [Set.mem_ofPred_eq] at hpos hsum
    refine ⟨corner v z, ⟨⟨fun j => ?_, ?_⟩, fun j hj => ?_⟩, cornerCoord_corner hv z⟩
    · show 0 ≤ corner v z j
      rw [corner, Pi.add_apply, cornerLin_apply]
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      have h1 : 0 ≤ ∑ i : Fin 3, z i * (Pi.single (v i.succ) 1 : Fin n → ℝ) j :=
        Finset.sum_nonneg fun i _ => mul_nonneg (hpos i).le (by
          rw [Pi.single_apply]; split_ifs <;> norm_num)
      have h2 : 0 ≤ (Pi.single (v 0) 1 : Fin n → ℝ) j := by
        rw [Pi.single_apply]; split_ifs <;> norm_num
      nlinarith
    · simp [corner, Finset.sum_add_distrib, sum_cornerLin]
    · have h : j ≠ v 0 := fun e => hj (e ▸ Finset.mem_image_of_mem v (Finset.mem_univ 0))
      simp [corner, cornerLin_eq_zero_of_notMem z hj, h]
  refine ⟨WithLp.toLp 2 fun _ => 1 / 4, interior_maximal hsub hOo ⟨mem_iInter.2 fun i => ?_, ?_⟩⟩
  · simp
  · norm_num [Fin.sum_univ_three]

/-- Differentials within the corner simplex are unique. -/
theorem uniqueDiffOn_cornerSimplex {v : Fin 4 → Fin n} (hv : Injective v) :
    UniqueDiffOn ℝ (cornerSimplex v) :=
  uniqueDiffOn_convex (convex_cornerSimplex v) (interior_cornerSimplex_nonempty hv)

variable {M : Type*} [TopologicalSpace M] [Nonempty M] (T : TriangulationB M)

/-- The homeomorphism of a triangulation on `Fin n → ℝ`. -/
def extendMap : (Fin T.numVertices → ℝ) → M :=
  Function.extend Subtype.val T.toHomeomorph fun _ => Classical.arbitrary M

/-- On the realisation `extendMap` is the homeomorphism. -/
theorem extendMap_apply (y : T.complex.stdRealization) : extendMap T y = T.toHomeomorph y :=
  Subtype.val_injective.extend_apply _ _ y

/-- The parametrisation of the tetrahedron with vertices `v` in `M`. -/
def simplexParam (v : Fin 4 → Fin T.numVertices) (z : E3) : M :=
  extendMap T (corner v z)

variable [ChartedSpace E3 M]

/-- The differential of the parametrisation. -/
def simplexDeriv (v : Fin 4 → Fin T.numVertices) (z : E3) : E3 →L[ℝ] E3 :=
  mfderivWithin 𝓘(ℝ, E3) 𝓘(ℝ, E3) (simplexParam T v) (cornerSimplex v) z

variable [IsManifold 𝓘(ℝ, E3) 1 M] {T} {v : Fin 4 → Fin T.numVertices}

/-- The parametrisation of a tetrahedron is of class `C¹`. -/
theorem contMDiffOn_simplexParam (hT : T.IsOfClass 𝓘(ℝ, E3) 1) (hv : Injective v)
    (hs : Finset.univ.image v ∈ T.complex.faces) :
    ContMDiffOn 𝓘(ℝ, E3) 𝓘(ℝ, E3) 1 (simplexParam T v) (cornerSimplex v) := by
  obtain ⟨g, hg, hgc, -⟩ := hT.2 _ hs
  refine (hgc.comp (contDiff_corner v).contMDiff.contMDiffOn (mapsTo_corner hv)).congr
    fun z hz => ?_
  have hmem : corner v z ∈ T.complex.stdRealization :=
    closedFace_subset_realization _ hs (mapsTo_corner hv hz)
  rw [simplexParam, comp_apply, hg ⟨_, hmem⟩ (mapsTo_corner hv hz)]
  exact extendMap_apply T ⟨_, hmem⟩

/-- The differential of a tetrahedron. -/
theorem hasMFDerivWithinAt_simplexParam (hT : T.IsOfClass 𝓘(ℝ, E3) 1) (hv : Injective v)
    (hs : Finset.univ.image v ∈ T.complex.faces) {z : E3} (hz : z ∈ cornerSimplex v) :
    HasMFDerivWithinAt 𝓘(ℝ, E3) 𝓘(ℝ, E3) (simplexParam T v) (cornerSimplex v) z
      (simplexDeriv T v z) :=
  ((contMDiffOn_simplexParam hT hv hs z hz).mdifferentiableWithinAt one_ne_zero).hasMFDerivWithinAt

/-- A derivative within a face of a tetrahedron is the differential of the tetrahedron on the
directions of the face. -/
theorem eq_simplexDeriv_apply (hT : T.IsOfClass 𝓘(ℝ, E3) 1) (hv : Injective v)
    (hs : Finset.univ.image v ∈ T.complex.faces) {t : Finset (Fin T.numVertices)}
    (ht : t ⊆ Finset.univ.image v) {g : (Fin T.numVertices → ℝ) → M}
    (hg : ∀ y : T.complex.stdRealization,
      (y : Fin T.numVertices → ℝ) ∈ closedFace t → g y = T.toHomeomorph y)
    {y : Fin T.numVertices → ℝ} (hy : y ∈ closedFace t)
    {L : (Fin T.numVertices → ℝ) →L[ℝ] E3}
    (hL : HasMFDerivWithinAt 𝓘(ℝ, Fin T.numVertices → ℝ) 𝓘(ℝ, E3) g (closedFace t) y L)
    {d : Fin T.numVertices → ℝ} (hd : ∀ j, j ∉ t → d j = 0) (hd0 : ∑ j, d j = 0) :
    L d = simplexDeriv T v (cornerCoord v y) (cornerCoord v d) := by
  classical
  have hts : closedFace t ⊆ closedFace (Finset.univ.image v) := closedFace_mono ht
  have hπ : MapsTo (cornerCoord v) (closedFace t) (cornerSimplex v) := fun x hx =>
    mem_image_of_mem _ (hts hx)
  have hgp : ∀ x ∈ closedFace t, g x = simplexParam T v (cornerCoord v x) := fun x hx => by
    have hmem : x ∈ T.complex.stdRealization := closedFace_subset_realization _ hs (hts hx)
    rw [simplexParam, corner_cornerCoord hv (hts hx), hg ⟨x, hmem⟩ hx]
    exact (extendMap_apply T ⟨x, hmem⟩).symm
  have h2 : HasMFDerivWithinAt 𝓘(ℝ, Fin T.numVertices → ℝ) 𝓘(ℝ, E3) g (closedFace t) y
      ((simplexDeriv T v (cornerCoord v y)).comp (cornerCoord v)) :=
    ((hasMFDerivWithinAt_simplexParam hT hv hs (hπ hy)).comp y
      (cornerCoord v).hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt hπ).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem self_mem_nhdsWithin hgp) (hgp y hy)
  have h1 := hL.2
  have h2' := h2.2
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
    id_eq, preimage_id_eq, modelWithCornersSelf_coe, range_id, inter_univ] at h1 h2'
  have hdir : ∀ x ∈ closedFace t,
      L (x - y) = simplexDeriv T v (cornerCoord v y) (cornerCoord v (x - y)) := fun x hx => by
    let L₂ : (Fin T.numVertices → ℝ) →L[ℝ] E3 :=
      (simplexDeriv T v (cornerCoord v y)).comp (cornerCoord v)
    have h1' : HasFDerivWithinAt
        (writtenInExtChartAt 𝓘(ℝ, Fin T.numVertices → ℝ) 𝓘(ℝ, E3) y g) L (closedFace t) y := h1
    have h2'' : HasFDerivWithinAt
        (writtenInExtChartAt 𝓘(ℝ, Fin T.numVertices → ℝ) 𝓘(ℝ, E3) y g) L₂ (closedFace t) y := h2'
    exact h1'.unique_on h2''
      (mem_tangentConeAt_of_segment_subset ((convex_closedFace t).segment_subset hy hx))
  have hsum : d = ∑ i ∈ t, d i • (Pi.single i 1 - y) := by
    funext l
    have h0 : ∑ i ∈ t, d i = 0 :=
      (Finset.sum_subset (Finset.subset_univ t) fun i _ hi => hd i hi).trans hd0
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_sub,
      Finset.sum_sub_distrib, ← Finset.sum_mul, h0, zero_mul, sub_zero, Pi.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
    split_ifs with hl
    · rfl
    · exact hd l hl
  rw [hsum]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [hdir _ (single_mem_closedFace hi)]

/-- The differential of a tetrahedron is bijective. -/
theorem bijective_simplexDeriv (hT : T.IsOfClass 𝓘(ℝ, E3) 1) (hv : Injective v)
    (hs : Finset.univ.image v ∈ T.complex.faces) {z : E3} (hz : z ∈ cornerSimplex v) :
    Bijective (simplexDeriv T v z) := by
  obtain ⟨g, hg, hgc, hinj⟩ := hT.2 _ hs
  obtain ⟨y, hy, rfl⟩ := hz
  let L : (Fin T.numVertices → ℝ) →L[ℝ] E3 := mfderivWithin
    𝓘(ℝ, Fin T.numVertices → ℝ) 𝓘(ℝ, E3) g (closedFace (Finset.univ.image v)) y
  have hL : HasMFDerivWithinAt 𝓘(ℝ, Fin T.numVertices → ℝ) 𝓘(ℝ, E3) g
      (closedFace (Finset.univ.image v)) y L :=
    ((hgc y hy).mdifferentiableWithinAt one_ne_zero).hasMFDerivWithinAt
  have hi : Injective (simplexDeriv T v (cornerCoord v y)) := by
    refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
    rw [← cornerCoord_cornerLin hv w] at hw ⊢
    rw [← eq_simplexDeriv_apply hT hv hs subset_rfl hg hy hL
      (fun j hj => cornerLin_eq_zero_of_notMem w hj) (sum_cornerLin v w)] at hw
    have h : cornerLin v w = 0 := hinj y hy L hL _
      (fun j hj => cornerLin_eq_zero_of_notMem w hj) (sum_cornerLin v w) hw
    rw [h, map_zero]
  exact ⟨hi, (LinearMap.injective_iff_surjective
    (f := (simplexDeriv T v (cornerCoord v y)).toLinearMap)).1 hi⟩

end EulerVect
