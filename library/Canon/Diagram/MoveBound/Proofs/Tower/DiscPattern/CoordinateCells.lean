/-
The sign cells of the coordinates in a listed space.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.PolyhedronImage
import Canon.Manifold3.SphereRecognition.Proofs.SpanComplex
import Canon.Other.Proofs.Lemmas.Manifold.PL.CrossedFaces
import Canon.Other.Proofs.Lemmas.Manifold.PL.SignComplex

/-!
# Cells of the coordinates

Points of the standard simplex with one set of nonzero coordinates make one cell of the coordinate
functions and the sum of all, so the complex of the cells has at most as many faces as there are
sets of sets of coordinates, and the zeros of a map in one of its faces are few hulls of four
points.

## Main definitions

* `LowDimensionalTopology.Tower.coordinateForms`.

## Main results

* `LowDimensionalTopology.Tower.isSignClosed_coordinateForms`,
  `LowDimensionalTopology.Tower.card_faces_coordinateForms_le`.
* `LowDimensionalTopology.Tower.mem_openFace_unitVertex_iff`.
* `LowDimensionalTopology.Tower.exists_hulls_zeroCell`, `LowDimensionalTopology.Tower.exists_hulls_of_isZeroPiece`.
-/

open Set Canon NormalSurfaces

noncomputable section

namespace LowDimensionalTopology.Tower

variable {N : ℕ}

/-- The coordinates and the sum of all less one. -/
def coordinateForms (N : ℕ) : Finset ((Fin N → ℝ) →ᴬ[ℝ] ℝ) :=
  open Classical in
  insert ((∑ i, ContinuousLinearMap.proj i : (Fin N → ℝ) →L[ℝ] ℝ).toContinuousAffineMap -
      ContinuousAffineMap.const ℝ _ 1)
    (Finset.univ.image fun i => (ContinuousLinearMap.proj (R := ℝ) i :
      (Fin N → ℝ) →L[ℝ] ℝ).toContinuousAffineMap)

/-- A face of the cell of a point of the simplex is in the simplex with fewer coordinates used. -/
theorem mem_stdSimplex_of_isSignFace {y z : Fin N → ℝ} (hy : y ∈ stdSimplex ℝ (Fin N))
    (h : Canon.IsSignFace (Canon.signVector (coordinateForms N) z)
      (Canon.signVector (coordinateForms N) y)) :
    z ∈ stdSimplex ℝ (Fin N) ∧ ∀ i, z i ≠ 0 → y i ≠ 0 := by
  classical
  have hi : ∀ i, SignType.sign (z i) = 0 ∨ SignType.sign (z i) = SignType.sign (y i) := fun i =>
    h ⟨(ContinuousLinearMap.proj (R := ℝ) i : (Fin N → ℝ) →L[ℝ] ℝ).toContinuousAffineMap,
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩
  have hs : SignType.sign (∑ i, z i - 1) = 0 ∨
      SignType.sign (∑ i, z i - 1) = SignType.sign (∑ i, y i - 1) := by
    simpa [Canon.signVector] using h ⟨_, Finset.mem_insert_self _ _⟩
  rw [hy.2, sub_self, sign_zero, or_self, sign_eq_zero_iff, sub_eq_zero] at hs
  refine ⟨⟨fun i => ?_, hs⟩, fun i hz hyi => ?_⟩
  · rcases hi i with h | h
    · exact (sign_eq_zero_iff.1 h).ge
    · exact not_lt.1 fun hlt => (hy.1 i).not_gt
        (sign_eq_neg_one_iff.1 (h.symm.trans (sign_neg hlt)))
  · rcases hi i with h | h
    · exact hz (sign_eq_zero_iff.1 h)
    · rw [hyi, sign_zero, sign_eq_zero_iff] at h
      exact hz h

/-- A part of the simplex that grows down the coordinates is closed for the cells. -/
theorem isSignClosed_coordinateForms {U : Set (Fin N → ℝ)} (hU : U ⊆ stdSimplex ℝ (Fin N))
    (h : ∀ y ∈ U, ∀ z ∈ stdSimplex ℝ (Fin N), (∀ i, z i ≠ 0 → y i ≠ 0) → z ∈ U) :
    Canon.IsSignClosed (coordinateForms N) U := fun y hy z hz =>
  have := mem_stdSimplex_of_isSignFace (hU hy) hz
  h y hy z this.1 this.2

/-- Points of the simplex with the same coordinates used are in one cell. -/
theorem signVector_eq_of_support {y z : Fin N → ℝ} (hy : y ∈ stdSimplex ℝ (Fin N))
    (hz : z ∈ stdSimplex ℝ (Fin N)) (h : ∀ i, y i ≠ 0 ↔ z i ≠ 0) :
    Canon.signVector (coordinateForms N) y = Canon.signVector (coordinateForms N) z := by
  classical
  funext ℓ
  change SignType.sign (ℓ.1 y) = SignType.sign (ℓ.1 z)
  obtain ⟨ℓ, hℓ⟩ := ℓ
  rcases Finset.mem_insert.1 hℓ with rfl | hℓ
  · simp [hy.2, hz.2]
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hℓ
    show SignType.sign (y i) = SignType.sign (z i)
    rcases (hy.1 i).lt_or_eq with hi | hi
    · rw [sign_pos hi, sign_pos ((hz.1 i).lt_of_ne ((h i).1 hi.ne').symm)]
    · rw [← hi, not_ne_iff.1 fun hn => (h i).2 hn hi.symm]

/-- There are few faces of the complex of the cells in the simplex. -/
theorem card_faces_coordinateForms_le {U : Set (Fin N → ℝ)} (hU : U ⊆ stdSimplex ℝ (Fin N))
    (hfin : (Canon.signComplex (coordinateForms N) U).faces.Finite) :
    hfin.toFinset.card ≤ 2 ^ 2 ^ N := by
  classical
  set Vs := hfin.toFinset.biUnion id
  have hV : Vs.card ≤ 2 ^ N := by
    have hmem : ∀ v ∈ Vs, v ∈ U ∧ Canon.cellCentre (coordinateForms N) v = v := fun v hv => by
      obtain ⟨s, hs, hvs⟩ := Finset.mem_biUnion.1 hv
      exact (hfin.mem_toFinset.1 hs).2.1 v hvs
    refine (Finset.card_le_card_of_injOn (fun v => Finset.univ.filter fun i => v i ≠ 0)
      (fun v _ => Finset.mem_univ _) fun u hu v hv h => ?_).trans (by simp)
    rw [← (hmem u hu).2, ← (hmem v hv).2]
    refine Canon.cellCentre_congr (signVector_eq_of_support (hU (hmem u hu).1) (hU (hmem v hv).1)
      fun i => ?_)
    simpa using (Finset.ext_iff.1 h) i
  refine (Finset.card_le_card (t := Vs.powerset) fun s hs => Finset.mem_powerset.2
    fun v hv => Finset.mem_biUnion.2 ⟨s, hs, hv⟩).trans ?_
  rw [Finset.card_powerset]
  exact Nat.pow_le_pow_right two_pos hV

/-- The open face on unit vectors is the part of the simplex that uses just these coordinates. -/
theorem mem_openFace_unitVertex_iff {x : Fin N → ℝ} {u : Finset (Fin N)} :
    x ∈ openFace (u.map unitVertex) ↔ x ∈ stdSimplex ℝ (Fin N) ∧ ∀ i, x i ≠ 0 ↔ i ∈ u := by
  classical
  have hto : ∀ {x : Fin N → ℝ} {u : Finset (Fin N)}, x ∈ openFace (u.map unitVertex) →
      x ∈ stdSimplex ℝ (Fin N) ∧ ∀ i, x i ≠ 0 ↔ i ∈ u := by
    intro x u hx
    have hmem := openFace_subset_convexHull _ hx
    rw [convexHull_map_unitVertex] at hmem
    obtain ⟨w, hw, -, rfl⟩ := hx
    refine ⟨hmem.1, fun i => ⟨fun h => by_contra fun hi => h (hmem.2 i hi), fun hi => ?_⟩⟩
    rw [Finset.sum_map, Finset.sum_apply, Finset.sum_eq_single i (fun b _ hb => by
      simp [unitVertex_apply, hb.symm]) fun h => absurd hi h]
    simpa [unitVertex_apply] using (hw _ (Finset.mem_map_of_mem _ hi)).ne'
  refine ⟨hto, fun ⟨hx, hsupp⟩ => ?_⟩
  have hhull : x ∈ convexHull ℝ (↑(u.map unitVertex) : Set (Fin N → ℝ)) := by
    rw [convexHull_map_unitVertex]
    exact ⟨hx, fun i hi => not_ne_iff.1 fun h => hi ((hsupp i).1 h)⟩
  obtain ⟨f, hf, -, hxf⟩ := exists_mem_openFace hhull
  obtain ⟨v, hv, rfl⟩ := Finset.subset_map_iff.1 hf
  rwa [show u = v from Finset.ext fun i => (hsupp i).symm.trans ((hto hxf).2 i)]

/-- The zeros in a face of four corners at most are few hulls of four points. -/
theorem exists_hulls_zeroCell {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Geometry.SimplicialComplex ℝ E} {h : E → ℝ} {s : Finset E}
    (hs : s ∈ K.faces) (hs4 : s.card ≤ 4) :
    ∃ k ≤ 200 ^ 12, ∃ T : Fin k → Fin 4 → E,
      zeroCell K h s = ⋃ i, convexHull ℝ (range (T i)) := by
  classical
  obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces hs
  let e := Fintype.equivFin s
  let Q : Fin 4 → E := fun i => if hi : (i : ℕ) < Fintype.card s then e.symm ⟨i, hi⟩ else v
  have hQ : range Q = (s : Set E) := by
    refine Subset.antisymm (range_subset_iff.2 fun i => ?_) fun y hy => ?_
    · simp only [Q]
      split_ifs
      exacts [Subtype.prop _, hv]
    · refine ⟨⟨e ⟨y, hy⟩, (e ⟨y, hy⟩).2.trans_le (by simpa using hs4)⟩, ?_⟩
      simp only [Q]
      rw [dif_pos (e ⟨y, hy⟩).2, Fin.eta, e.symm_apply_apply]
  obtain ⟨α, c, hα⟩ := exists_affineMap_corners Q
  rw [hQ] at hα
  obtain ⟨g, hg⟩ := exists_affine_interpolation (K.indep hs) h
  obtain ⟨k, hk, T, hT⟩ := isPolyhedronWith_slice c (g.toAffineMap.comp α)
  refine ⟨k, hk, fun i l => α (T i l), ?_⟩
  have hzero : zeroCell K h s = convexHull ℝ (s : Set E) ∩ g ⁻¹' {0} := by
    ext x
    exact and_congr_right fun hx => by
      rw [mem_ofPred_eq, vertexMap_eq_affine hs hx hg, mem_preimage, mem_singleton_iff]
  rw [hzero, ← hα, ← image_inter_preimage,
    show α ⁻¹' (g ⁻¹' {0}) = {x | (g.toAffineMap.comp α) x = 0} from rfl, hT, image_iUnion]
  refine iUnion_congr fun i => ?_
  rw [AffineMap.image_convexHull, ← range_comp]
  rfl

/-- A piece of the zeros in a complex of four corners a face is few hulls of four points. -/
theorem exists_hulls_of_isZeroPiece {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Geometry.SimplicialComplex ℝ E} {h : E → ℝ} {D : Set E}
    (P : IsZeroPiece K h D) (h4 : ∀ s ∈ K.faces, s.card ≤ 4) {B : ℕ}
    (hB : P.finite.toFinset.card ≤ B) :
    ∃ m ≤ B * 200 ^ 12, ∃ T : Fin m → Fin 4 → E, D = ⋃ i, convexHull ℝ (range (T i)) := by
  classical
  have hs : ∀ s : P.faces, (s : Finset E) ∈ K.faces := fun s => (P.mem_faces.1 s.2).1
  choose k hk T hT using fun s => exists_hulls_zeroCell (h := h) (hs s) (h4 _ (hs s))
  let e := Fintype.equivFin (Σ s : P.faces, Fin (k s))
  refine ⟨_, ?_, fun i => T (e.symm i).1 (e.symm i).2, ?_⟩
  · rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    refine (Finset.sum_le_card_nsmul _ _ _ fun s _ => hk s).trans ?_
    rw [smul_eq_mul, Finset.card_univ, Fintype.card_coe]
    exact Nat.mul_le_mul_right _ ((Finset.card_le_card (Finset.filter_subset _ _)).trans hB)
  · refine Subset.antisymm (fun x hx => ?_) (iUnion_subset fun i => ?_)
    · obtain ⟨s, hs', hxs⟩ := P.exists_mem_faces hx
      obtain ⟨i, hi⟩ := mem_iUnion.1 ((hT ⟨s, hs'⟩).subset
        ⟨openFace_subset_convexHull s hxs, (P.mem_space hx).2⟩)
      refine mem_iUnion.2 ⟨e ⟨⟨s, hs'⟩, i⟩, ?_⟩
      dsimp only
      rwa [Equiv.symm_apply_apply]
    · exact ((subset_iUnion _ _).trans (hT (e.symm i).1).superset).trans
        (P.mem_faces.1 (e.symm i).1.2).2.2

end LowDimensionalTopology.Tower
