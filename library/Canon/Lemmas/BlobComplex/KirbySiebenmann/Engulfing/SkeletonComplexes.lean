/-
Complexes around the skeleta of a cubical model.
-/
import Canon.Lemmas.BlobComplex.KirbySiebenmann.Engulfing.PlanarComplex
import Canon.Lemmas.StatementNotions.PLTopology.Embeddings

/-!
# Complexes around the skeleta of a cubical model

Let a compact manifold have a piecewise-linear model in which the coordinates are compared with the
multiples of `1 / 2`.  The points with few other coordinates form sets of small dimension, which lie
in finite complexes with small simplices.

* `KirbySiebenmann.isThin_setOf_ncard_le`: the dimension.
* `KirbySiebenmann.exists_complex_of_ncard_le`: the complexes.
-/

open Set Topology PLBlob PLTopology

namespace KirbySiebenmann

variable {n : ℕ}

/-- The points of a bounded set with at most `p` coordinates that are not multiples of `1 / 2` lie
in finitely many affine subspaces of dimension `p`. -/
theorem isThin_setOf_ncard_le {Q : Set (Fin n → ℝ)} (hQ : Bornology.IsBounded Q) (p : ℕ) :
    IsThin p {x ∈ Q | {i | ∀ k : ℤ, x i ≠ k / 2}.ncard ≤ p} := by
  classical
  obtain ⟨B, hB⟩ := hQ.exists_norm_le
  let Z : Finset (Fin n → ℤ) := Finset.Icc (fun _ => -⌈2 * B⌉ - 1) fun _ => ⌈2 * B⌉ + 1
  let A (q : (Fin n → ℤ) × Finset (Fin n)) : AffineSubspace ℝ (Fin n → ℝ) :=
    .mk' (fun i => (q.1 i : ℝ) / 2)
      (.span ℝ (q.2.image fun i => Pi.single i 1 : Finset (Fin n → ℝ)))
  refine ⟨(Z ×ˢ Finset.univ.filter fun s => s.card ≤ p).image A, ?_, fun x hx => ?_⟩
  · rintro _ ha
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 ha
    rw [AffineSubspace.direction_mk']
    exact (finrank_span_finset_le_card _).trans (Finset.card_image_le.trans
      (Finset.mem_filter.1 (Finset.mem_product.1 hq).2).2)
  · let s : Finset (Fin n) := Finset.univ.filter fun i => ∀ k : ℤ, x i ≠ k / 2
    have hxB (i : Fin n) : |x i| ≤ B := (norm_le_pi_norm x i).trans (hB x hx.1)
    have hround (i : Fin n) : round (2 * x i) ∈ Icc (-⌈2 * B⌉ - 1) (⌈2 * B⌉ + 1) := by
      have h1 := abs_le.1 (abs_sub_round (2 * x i))
      have h2 := abs_le.1 (hxB i)
      have h3 := Int.le_ceil (2 * B)
      constructor
      · have : ((-⌈2 * B⌉ - 1 : ℤ) : ℝ) ≤ round (2 * x i) := by
          push_cast
          linarith
        exact_mod_cast this
      · have : (round (2 * x i) : ℝ) ≤ (⌈2 * B⌉ + 1 : ℤ) := by
          push_cast
          linarith
        exact_mod_cast this
    refine mem_iUnion₂.2 ⟨A (fun i => round (2 * x i), s), Finset.mem_image_of_mem _
      (Finset.mk_mem_product (Finset.mem_Icc.2 ⟨fun i => (hround i).1, fun i => (hround i).2⟩)
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)), ?_⟩
    · rw [← Set.ncard_coe_finset]
      simpa [s] using hx.2
    · refine AffineSubspace.mem_mk'.2 ?_
      have h : x - (fun i => (round (2 * x i) : ℝ) / 2) =
          ∑ i ∈ s, (x i - round (2 * x i) / 2) • Pi.single i (1 : ℝ) := by
        ext j
        by_cases hj : j ∈ s
        · simp [Finset.sum_apply, Pi.single_apply, hj]
        · obtain ⟨k, hk⟩ : ∃ k : ℤ, x j = k / 2 := by simpa [s] using hj
          simp [Finset.sum_apply, Pi.single_apply, hj, hk, mul_div_cancel₀]
      rw [vsub_eq_sub, h]
      exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _
        (Submodule.subset_span (Finset.mem_image_of_mem _ hi))

/-- The points of a compact manifold whose coordinates in a piecewise-linear model `Q` lie in a
closed set `S` of points with at most `p` coordinates that are not multiples of `1 / 2` lie in a
finite complex of dimension at most `p` with small simplices. -/
theorem exists_complex_of_ncard_le {k : ℕ} (W : Manifold k) {Q : Set (Fin n → ℝ)}
    (e : PLHomeo W.carrier Q) {ε : ℝ} (hε : 0 < ε) {p : ℕ} {S : Set (Fin n → ℝ)} (hS : IsClosed S)
    (hp : ∀ y ∈ Q, y ∈ S → {i | ∀ j : ℤ, y i ≠ j / 2}.ncard ≤ p) :
    ∃ K : Geometry.SimplicialComplex ℝ (Fin W.ambientDim → ℝ),
      K.faces.Finite ∧ K.space ⊆ W.carrier ∧ (∀ x : W, (e x).1 ∈ S → x.1 ∈ K.space) ∧
        ∀ s ∈ K.faces, s.card ≤ p + 1 ∧ ∀ x ∈ convexHull ℝ (s : Set (Fin W.ambientDim → ℝ)),
          ∀ y ∈ convexHull ℝ (s : Set (Fin W.ambientDim → ℝ)), dist x y < ε := by
  classical
  have hQ : IsCompact Q := isCompact_iff_compactSpace.2
    (have := isCompact_iff_compactSpace.1 W.isCompact; e.toHomeomorph.compactSpace)
  let f (y : Fin n → ℝ) : Fin W.ambientDim → ℝ := if hy : y ∈ Q then (e.symm ⟨y, hy⟩).1 else 0
  have hf (y : Q) : f y = e.symm y := dif_pos y.2
  have hfQ : IsPLOn f (Q ∩ S) :=
    (isPLOn_of_isCompact hQ ((isPL_iff_isPLOn hf).1 e.symm.isPL)).mono inter_subset_left
  have hthin : IsThin p (f '' (Q ∩ S)) :=
    ((isThin_setOf_ncard_le hQ.isBounded p).mono fun y hy => ⟨hy.1, hp y hy.1 hy.2⟩).image hfQ
  have hXW : f '' (Q ∩ S) ⊆ W.carrier := by
    rintro _ ⟨y, hy, rfl⟩
    exact hf ⟨y, hy.1⟩ ▸ (e.symm ⟨y, hy.1⟩).2
  obtain ⟨K, hK, hXK, hKW, hcard, hdiam⟩ := hthin.exists_complex W.isCompact
    (isSemilinear_of_isLocallyCube W.isCompact W.isLocallyCube)
    ((hQ.inter_right hS).image_of_continuousOn hfQ.1) hXW
    (c := fun x : Fin W.ambientDim → ℝ => Metric.ball x (ε / 2)) (fun _ => Metric.isOpen_ball)
    fun x _ => mem_iUnion.2 ⟨x, Metric.mem_ball_self (half_pos hε)⟩
  refine ⟨K, hK, hKW, fun x hx => hXK ⟨e x, ⟨(e x).2, hx⟩, by simp [hf]⟩, fun s hs =>
    ⟨hcard s hs, fun x hx y hy => ?_⟩⟩
  obtain ⟨z, hz⟩ := hdiam s hs
  exact (dist_triangle_right x y z).trans_lt
    ((add_lt_add (hz hx) (hz hy)).trans_eq (add_halves ε))

end KirbySiebenmann
