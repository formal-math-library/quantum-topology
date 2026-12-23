/-
The tetrahedron, subdivided at its centre.
-/
import Canon.Lemmas.ComplementaryLemmas.TetrahedronBall.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The tetrahedron, subdivided at its centre

On each simplex of the subdivision of the tetrahedron at its centre the map onto the closed unit
ball agrees with a smooth map of `ℝ⁴` whose derivative is injective on the plane of the
tetrahedron.

## Main definitions and results

* `ComplementaryLemmas.TetrahedronBall.piece`: the smooth maps.
* `ComplementaryLemmas.TetrahedronBall.fderiv_piece_injective`: their derivatives are injective.
* `ComplementaryLemmas.TetrahedronBall.subdivision`: the subdivision of the tetrahedron at its centre.
* `ComplementaryLemmas.TetrahedronBall.exists_least`: on each of its simplices one of the coordinates is
  the least.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Manifold
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace ComplementaryLemmas.TetrahedronBall

/-- Up to a multiple of the centre, `lift` inverts `toSpace`. -/
theorem lift_toSpace' (p : EuclideanSpace ℝ (Fin 4)) : lift (toSpace p) = p - (∑ i, p i) • centre :=
    by
  ext i
  fin_cases i <;> simp [toSpace_apply, lift_apply, Fin.sum_univ_four] <;> ring

/-! ### The smooth pieces -/

/-- The square of the scaling factor where the coordinate `i` is the least. -/
def pieceSize (i : Fin 4) (p : EuclideanSpace ℝ (Fin 4)) : ℝ := ‖toSpace p‖ ^ 2 + 4 * p i

/-- The map onto the ball where the coordinate `i` is the least. -/
def piece (i : Fin 4) (p : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 3) :=
    (√(pieceSize i p))⁻¹ • toSpace p

/-- Where the coordinate `i` is the least, `pieceSize i` is the square of the scaling factor. -/
theorem pieceSize_eq {i : Fin 4} {p : EuclideanSpace ℝ (Fin 4)} (h : ∀ j, p i ≤ p j) :
    pieceSize i p = size p := by
  rw [pieceSize, size, least_eq_iff.2 h]

/-- Where the coordinate `i` is the least, `piece i` is the map onto the ball. -/
theorem piece_eq {i : Fin 4} {p : EuclideanSpace ℝ (Fin 4)} (h : ∀ j, p i ≤ p j) :
    piece i p = toBall p := by
  rw [piece, toBall, pieceSize_eq h]

/-- The derivative of the square of the scaling factor. -/
def pieceSizeDeriv (i : Fin 4) (p : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
  2 • (innerSL ℝ (toSpace p)).comp toSpace + (4 : ℝ) • EuclideanSpace.proj i

/-- The values of the derivative. -/
theorem pieceSizeDeriv_apply (i : Fin 4) (p v : EuclideanSpace ℝ (Fin 4)) :
    pieceSizeDeriv i p v = 2 * ⟪toSpace p, toSpace v⟫ + 4 * v i := by
  simp [pieceSizeDeriv]

/-- `pieceSizeDeriv` is the derivative of `pieceSize`. -/
theorem hasFDerivAt_pieceSize (i : Fin 4) (p : EuclideanSpace ℝ (Fin 4)) :
    HasFDerivAt (pieceSize i) (pieceSizeDeriv i p) p :=
  (toSpace.hasFDerivAt (x := p)).norm_sq.add
    ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.const_mul (4 : ℝ))

/-- `pieceSize` is smooth. -/
theorem contDiff_pieceSize (i : Fin 4) : ContDiff ℝ ∞ (pieceSize i) := by
  unfold pieceSize
  exact (toSpace.contDiff.norm_sq ℝ).add
    (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff)

/-- The pieces are smooth where they are defined. -/
theorem contDiffAt_piece {i : Fin 4} {p : EuclideanSpace ℝ (Fin 4)} (hp : 0 < pieceSize i p) :
    ContDiffAt ℝ ∞ (piece i) p := by
  have h : ContDiffAt ℝ ∞ (fun q => (√(pieceSize i q))⁻¹) p :=
    ((contDiff_pieceSize i).contDiffAt.sqrt hp.ne').inv (Real.sqrt_pos.2 hp).ne'
  exact h.smul toSpace.contDiff.contDiffAt

/-- The derivative of a smooth piece. -/
theorem hasFDerivAt_piece {i : Fin 4} {p : EuclideanSpace ℝ (Fin 4)} (hp : 0 < pieceSize i p) :
    HasFDerivAt (piece i) ((√(pieceSize i p))⁻¹ • toSpace +
      (-(2 * pieceSize i p * √(pieceSize i p))⁻¹ •
        pieceSizeDeriv i p).smulRight (toSpace p)) p := by
  have hr := Real.sqrt_pos.2 hp
  have h1 : HasFDerivAt (fun q => (√(pieceSize i q))⁻¹)
      (-(2 * pieceSize i p * √(pieceSize i p))⁻¹ • pieceSizeDeriv i p) p := by
    have h2 := ((hasFDerivAt_pieceSize i p).sqrt hp.ne')
    have h3 := (hasDerivAt_inv hr.ne').comp_hasFDerivAt p h2
    refine h3.congr_fderiv ?_
    rw [smul_smul]
    congr 1
    rw [Real.sq_sqrt hp.le]
    field_simp
  exact h1.smul toSpace.hasFDerivAt

/-- The derivative of a smooth piece is injective along the tetrahedron. -/
theorem fderiv_piece_injective {i : Fin 4} {p : EuclideanSpace ℝ (Fin 4)} (hp : p ∈ complex.space)
    (hs : 0 < pieceSize i p) {v : EuclideanSpace ℝ (Fin 4)} (hv : ∑ j, v j = 0) (h :
        fderiv ℝ (piece i) p v = 0) :
    v = 0 := by
  obtain ⟨h0, h1⟩ := (mem_space p).1 hp
  have hr := Real.sqrt_pos.2 hs
  have hsq := Real.sq_sqrt hs.le
  set Q := pieceSize i p with hQ
  set r := √Q with hr'
  rw [(hasFDerivAt_piece hs).fderiv] at h
  set D := pieceSizeDeriv i p with hD
  have h2 : r⁻¹ • toSpace v + (-(2 * Q * r)⁻¹ * D v) • toSpace p = 0 := h
  have h3 : r⁻¹ • v + (-(2 * Q * r)⁻¹ * D v) • (p - centre) = 0 := by
    have h4 := congrArg lift h2
    simpa only [map_add, map_smul, lift_toSpace', hv, h1, zero_smul, sub_zero, one_smul,
      map_zero] using h4
  have h4 : v = ((2 * Q)⁻¹ * D v) • (p - centre) := by
    have h5 := congrArg (r • ·) h3
    simp only [smul_add, smul_smul, smul_zero, mul_inv_cancel₀ hr.ne', one_smul] at h5
    have h6 : r * (-(2 * Q * r)⁻¹ * D v) = -((2 * Q)⁻¹ * D v) := by field_simp
    rw [h6, neg_smul] at h5
    exact eq_of_sub_eq_zero (by rwa [sub_eq_add_neg])
  have h5 : D (p - centre) = 2 * ‖toSpace p‖ ^ 2 + 4 * p i - 1 := by
    rw [hD, pieceSizeDeriv_apply, map_sub, toSpace_centre, sub_zero, real_inner_self_eq_norm_sq]
    simp
    ring
  have h6 : D v = (2 * Q)⁻¹ * D v * D (p - centre) := by
    conv_lhs => rw [h4]
    rw [map_smul, smul_eq_mul]
  have h7 : D v = 0 := by
    have h8 : D v * (2 * Q - D (p - centre)) = 0 := by
      field_simp at h6
      linarith
    rcases mul_eq_zero.1 h8 with h9 | h9
    · exact h9
    · rw [h5, hQ, pieceSize] at h9
      linarith [h0 i]
  rw [h4, h7, mul_zero, zero_smul]

/-! ### The subdivision -/

/-- The vertices of the tetrahedron. -/
def vertex (i : Fin 4) : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single i 1

/-- The four vertices are different. -/
theorem vertex_injective : Function.Injective vertex := fun i j h => by
  by_contra hij
  have := congrArg (fun p : EuclideanSpace ℝ (Fin 4) => p i) h
  simp [vertex, hij] at this

/-- The vertices come from the vertices of the standard simplex. -/
theorem coords_single (i : Fin 4) : coords (Finsupp.single i 1) = vertex i := by
  ext j
  by_cases h : j = i
  · subst h; simp [vertex]
  · simp [vertex, h]

open scoped Classical in
/-- The faces of the tetrahedron are the nonempty sets of vertices. -/
theorem mem_faces (t : Finset (EuclideanSpace ℝ (Fin 4))) :
    t ∈ complex.faces ↔ ∃ u : Finset (Fin 4), u.Nonempty ∧ u.image vertex = t := by
  rw [complex, mem_faces_imageOfInjOn]
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨u, hu, rfl⟩ := exists_image_single_eq_of_mem_faces_onFinsupp hs
    refine ⟨u, hu, ?_⟩
    rw [Finset.image_image]
    exact Finset.image_congr fun i _ => (coords_single i).symm
  · rintro ⟨u, hu, rfl⟩
    refine ⟨u.image fun i => Finsupp.single i 1,
      (image_single_mem_faces_onFinsupp _ u).2 hu, ?_⟩
    rw [Finset.image_image]
    exact Finset.image_congr fun i _ => coords_single i

/-- The weights of the centre of the tetrahedron. -/
def centreWeights : EuclideanSpace ℝ (Fin 4) →₀ ℝ := ∑ i, Finsupp.single (vertex i) 4⁻¹

/-- The weights of the centre are `1/4`. -/
theorem centreWeights_vertex (i : Fin 4) : centreWeights (vertex i) = 4⁻¹ := by
  simp [centreWeights, Finsupp.single_apply, vertex_injective.eq_iff]

open scoped Classical in
/-- The weights of the centre do not vanish on the vertices. -/
theorem support_centreWeights : centreWeights.support = Finset.univ.image vertex := by
  ext p
  rw [Finsupp.mem_support_iff]
  constructor
  · intro h
    by_contra hp
    refine h ?_
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hp
    simp [centreWeights, hp]
  · intro h
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
    rw [centreWeights_vertex]
    norm_num

/-- The weights of the centre are barycentric weights on the tetrahedron. -/
theorem centreWeights_mem : centreWeights ∈ weights complex.faces := by
  classical
  refine ⟨?_, fun p => ?_, ?_⟩
  · rw [support_centreWeights]
    exact (mem_faces _).2 ⟨Finset.univ, Finset.univ_nonempty, rfl⟩
  · simp only [centreWeights, Finsupp.finsetSum_apply, Finsupp.single_apply]
    exact Finset.sum_nonneg fun i _ => by split <;> norm_num
  · simp [centreWeights]

/-- The weights of the centre give the centre. -/
theorem linearCombination_centreWeights :
    Finsupp.linearCombination ℝ id centreWeights = centre := by
  simp only [centreWeights, map_sum, Finsupp.linearCombination_single, id]
  ext j
  fin_cases j <;> simp [vertex, Fin.sum_univ_four]

open scoped Classical in
/-- The subdivision of the tetrahedron at its centre. -/
def subdivision : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 4)) :=
    complex.starring centreWeights_mem

/-- The subdivision has the same polyhedron. -/
theorem space_subdivision : subdivision.space = complex.space :=
  space_starring _ _

/-- On each simplex of the subdivision one of the coordinates is the least. -/
theorem exists_least {t : Finset (EuclideanSpace ℝ (Fin 4))} (ht : t ∈ subdivision.faces) :
    ∃ i : Fin 4, ∀ p ∈ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin 4))), ∀ j, p i ≤ p j := by
  classical
  have hconv : ∀ i : Fin 4, Convex ℝ {p : EuclideanSpace ℝ (Fin 4) | ∀ j, p i ≤ p j} := by
    intro i p hp q hq a b ha hb _ j
    simpa using add_le_add (mul_le_mul_of_nonneg_left (hp j) ha)
      (mul_le_mul_of_nonneg_left (hq j) hb)
  have hmiss : ∀ u : Finset (EuclideanSpace ℝ (Fin 4)), ¬centreWeights.support ⊆ u →
      (∀ p ∈ u, ∃ j, vertex j = p) →
      ∃ i : Fin 4, ∀ p ∈ u, ∀ j, p i ≤ p j := by
    intro u hu hv
    rw [support_centreWeights] at hu
    obtain ⟨p, hp, hpu⟩ := Finset.not_subset.1 hu
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hp
    refine ⟨i, fun q hq j => ?_⟩
    obtain ⟨k, rfl⟩ := hv q hq
    have hik : i ≠ k := fun h => hpu (h ▸ hq)
    by_cases hjk : j = k <;> simp [vertex, hik, hjk]
  rcases ht with ⟨ht, hl⟩ | ⟨u, ⟨hl, hu⟩, rfl⟩
  · obtain ⟨w, -, rfl⟩ := (mem_faces t).1 ht
    obtain ⟨i, hi⟩ := hmiss _ hl fun p hp => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hp
      exact ⟨j, rfl⟩
    exact ⟨i, fun p hp => convexHull_min (fun q hq => hi q hq) (hconv i) hp⟩
  · obtain ⟨w, -, hw⟩ := (mem_faces _).1 hu
    obtain ⟨i, hi⟩ := hmiss _ hl fun p hp => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (hw ▸ Finset.mem_union_left _ hp)
      exact ⟨j, rfl⟩
    refine ⟨i, fun p hp => convexHull_min (fun q hq => ?_) (hconv i) hp⟩
    rw [linearCombination_centreWeights, Finset.coe_insert] at hq
    rcases hq with rfl | hq
    · exact fun j => le_of_eq rfl
    · exact hi q hq

/-- A linear combination of differences of points of the tetrahedron has coordinate sum `0`. -/
theorem sum_eq_zero_of_mem_vectorSpan {t : Finset (EuclideanSpace ℝ (Fin 4))} (ht :
    (t : Set (EuclideanSpace ℝ (Fin 4))) ⊆ complex.space) {v : EuclideanSpace ℝ (Fin 4)}
    (hv : v ∈ vectorSpan ℝ (t : Set (EuclideanSpace ℝ (Fin 4)))) : ∑ i, v i = 0 := by
  have h : vectorSpan ℝ (t : Set (EuclideanSpace ℝ (Fin 4))) ≤
      LinearMap.ker (∑ i :
          Fin 4, (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).toLinearMap) :=
          by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨p, hp, q, hq, rfl⟩
    have h1 := ((mem_space p).1 (ht hp)).2
    have h2 := ((mem_space q).1 (ht hq)).2
    simp [h1, h2]
  simpa using h hv

end ComplementaryLemmas.TetrahedronBall
