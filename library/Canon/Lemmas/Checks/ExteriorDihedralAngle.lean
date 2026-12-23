/-
The exterior dihedral angles of a tetrahedron are the angles between outer normals of its faces.
-/
import Canon.Geometry.Tetrahedron
import Mathlib.LinearAlgebra.AffineSpace.Independent

/-!
# Exterior dihedral angles

An outer normal of a face of a tetrahedron in `ℝ³` is orthogonal to the face and points away from
the opposite vertex.  The exterior dihedral angle at an edge is the angle between outer normals of
the two faces that meet in the edge.

* `Checks.Tetrahedron.exists_isOuterNormal`: the faces of a tetrahedron have outer normals.
* `Checks.Tetrahedron.euclideanExteriorAngle_eq_angle`: the angle between them.
-/

open InnerProductGeometry Tetrahedron Real
open scoped RealInnerProductSpace

namespace Checks.Tetrahedron

/-- A vector is an outer normal of the face opposite to the vertex `i`: it is orthogonal to the
edges of the face and points away from the vertex. -/
structure IsOuterNormal (p : Fin 4 → EuclideanSpace ℝ (Fin 3)) (i : Fin 4)
    (n : EuclideanSpace ℝ (Fin 3)) : Prop where
  /-- It is orthogonal to the edges of the face. -/
  inner_edge : ∀ j k, j ≠ i → k ≠ i → ⟪n, p j - p k⟫ = 0
  /-- It points away from the vertex. -/
  inner_neg : ∀ j, j ≠ i → ⟪n, p i - p j⟫ < 0

/-- Every face of a tetrahedron has an outer normal. -/
theorem exists_isOuterNormal {p : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hp : AffineIndependent ℝ p)
    (i : Fin 4) : ∃ n, IsOuterNormal p i n := by
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := vectorSpan ℝ (p '' {i}ᶜ)
  obtain ⟨j₀, hj₀⟩ : ∃ j : Fin 4, j ≠ i := exists_ne i
  have hW : ∀ j k, j ≠ i → k ≠ i → p j - p k ∈ W := fun j k hj hk =>
    vsub_mem_vectorSpan ℝ ⟨j, hj, rfl⟩ ⟨k, hk, rfl⟩
  have hi : p i - p j₀ ∉ W := by
    intro h
    have h1 : p i ∈ affineSpan ℝ (p '' {i}ᶜ) := by
      have := AffineSubspace.vadd_mem_of_mem_direction (s := affineSpan ℝ (p '' {i}ᶜ))
        (by rw [direction_affineSpan]; exact h) (mem_affineSpan ℝ ⟨j₀, hj₀, rfl⟩)
      simpa using this
    exact (hp.mem_affineSpan_iff i _).1 h1 rfl
  have h0 : ∀ j k, j ≠ i → k ≠ i → ⟪-Wᗮ.starProjection (p i - p j₀), p j - p k⟫ = 0 :=
    fun j k hj hk => by
      rw [inner_neg_left, Submodule.inner_left_of_mem_orthogonal (hW j k hj hk)
        (Submodule.starProjection_apply_mem _ _), neg_zero]
  refine ⟨_, h0, fun j hj => ?_⟩
  rw [← sub_add_sub_cancel (p i) (p j₀) (p j), inner_add_right, h0 _ _ hj₀ hj, add_zero,
    inner_neg_left, neg_lt_zero]
  refine (pow_pos (norm_pos_iff.2 fun h => hi ?_) 2).trans_eq
    (Submodule.re_inner_starProjection_eq_normSq Wᗮ (p i - p j₀)).symm
  rw [Submodule.orthogonalProjectionOnto_eq_zero_iff, Submodule.orthogonal_orthogonal] at h
  exact h

/-- In the plane orthogonal to a vector `u` of three-space let `n` be orthogonal to `c` and `m` to
`d`, each pointing away from the other one.  Then `n` and `m` make the complementary angle of `c`
and `d`. -/
theorem angle_eq_pi_sub_angle {u c d n m : EuclideanSpace ℝ (Fin 3)} (hu : u ≠ 0)
    (hc : ⟪u, c⟫ = 0) (hd : ⟪u, d⟫ = 0) (hn : ⟪u, n⟫ = 0) (hm : ⟪u, m⟫ = 0) (hnc : ⟪n, c⟫ = 0)
    (hnd : ⟪n, d⟫ < 0) (hmd : ⟪m, d⟫ = 0) (hmc : ⟪m, c⟫ < 0) :
    angle n m = π - angle c d := by
  have hc0 : c ≠ 0 := by rintro rfl; simp at hmc
  have hn0 : n ≠ 0 := by rintro rfl; simp at hnd
  have hm0 : m ≠ 0 := by rintro rfl; simp at hmc
  have hd0 : d ≠ 0 := by rintro rfl; simp at hnd
  have hcu := (real_inner_comm u c).trans hc
  have hnu := (real_inner_comm u n).trans hn
  have hcn := (real_inner_comm n c).trans hnc
  have hv : Orthonormal ℝ ![‖u‖⁻¹ • u, ‖c‖⁻¹ • c, ‖n‖⁻¹ • n] := by
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · fin_cases i <;> simp [norm_smul, hu, hc0, hn0]
    · fin_cases i <;> fin_cases j <;>
        simp [real_inner_smul_left, real_inner_smul_right, hc, hn, hnc, hcu, hnu, hcn] at hij ⊢
  let b : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) := OrthonormalBasis.mk hv (by
    rw [← hv.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)])
  have b0 : b 0 = ‖u‖⁻¹ • u := by simp [b]
  have b1 : b 1 = ‖c‖⁻¹ • c := by simp [b]
  have b2 : b 2 = ‖n‖⁻¹ • n := by simp [b]
  have key : ∀ x y, ⟪u, x⟫ = 0 →
      ⟪x, y⟫ = ⟪c, x⟫ * ⟪c, y⟫ / ‖c‖ ^ 2 + ⟪n, x⟫ * ⟪n, y⟫ / ‖n‖ ^ 2 := by
    intro x y hx
    rw [← b.sum_inner_mul_inner x y, Fin.sum_univ_three, b0, b1, b2, real_inner_comm (‖u‖⁻¹ • u) x,
      real_inner_comm (‖c‖⁻¹ • c) x, real_inner_comm (‖n‖⁻¹ • n) x]
    simp only [real_inner_smul_left, hx]
    ring
  have h1 := key d m hd
  have h2 := key d d hd
  have h3 := key m m hm
  rw [(real_inner_comm m d).trans hmd] at h1
  rw [real_inner_self_eq_norm_sq] at h2 h3
  have hc1 : 0 < ‖c‖ := norm_pos_iff.2 hc0
  have hn1 : 0 < ‖n‖ := norm_pos_iff.2 hn0
  have hm1 : 0 < ‖m‖ := norm_pos_iff.2 hm0
  have hd1 : 0 < ‖d‖ := norm_pos_iff.2 hd0
  obtain ⟨A, hA⟩ : ∃ A, A = ⟪c, d⟫ / ‖c‖ := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = ⟪n, d⟫ / ‖n‖ := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = ⟪c, m⟫ / ‖c‖ := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = ⟪n, m⟫ / ‖n‖ := ⟨_, rfl⟩
  have hB0 : B < 0 := hB ▸ div_neg_of_neg_of_pos hnd hn1
  have hC0 : C < 0 := hC ▸ div_neg_of_neg_of_pos ((real_inner_comm m c).trans_lt hmc) hc1
  have e1 : A * C + B * D = 0 := by rw [hA, hB, hC, hD, h1]; field_simp
  have e2 : ‖d‖ ^ 2 = A ^ 2 + B ^ 2 := by rw [hA, hB, h2]; field_simp
  have e3 : ‖m‖ ^ 2 = C ^ 2 + D ^ 2 := by rw [hC, hD, h3]; field_simp
  have ht : 0 < B / C := div_pos_of_neg_of_neg hB0 hC0
  have eA : A = -(B / C * D) := by
    field_simp [hC0.ne]
    linear_combination e1
  have ed : ‖d‖ = B / C * ‖m‖ := by
    refine (sq_eq_sq₀ hd1.le (mul_pos ht hm1).le).1 ?_
    rw [mul_pow, e2, e3, eA]
    field_simp [hC0.ne]
    ring
  rw [angle, angle, ← arccos_neg, ← div_div, ← div_div, ← hA, ← hD, ed, eA]
  congr 1
  field_simp [hC0.ne, hB0.ne]

/-- **The exterior dihedral angle** at an edge is the angle between outer normals of the two faces
that meet there, which are opposite to the two ends of the opposite edge. -/
theorem euclideanExteriorAngle_eq_angle {p : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hp : AffineIndependent ℝ p) (e : Fin 6) {n m : EuclideanSpace ℝ (Fin 3)}
    (hn : IsOuterNormal p (edgeEnds (e + 3)).2 n) (hm : IsOuterNormal p (edgeEnds (e + 3)).1 m) :
    euclideanExteriorAngle p e = angle n m := by
  obtain ⟨h1, h2, h3, h4, h5⟩ : (edgeEnds e).1 ≠ (edgeEnds e).2 ∧
      (edgeEnds e).1 ≠ (edgeEnds (e + 3)).1 ∧ (edgeEnds e).1 ≠ (edgeEnds (e + 3)).2 ∧
      (edgeEnds e).2 ≠ (edgeEnds (e + 3)).1 ∧ (edgeEnds e).2 ≠ (edgeEnds (e + 3)).2 := by
    clear hn hm; decide +revert
  have h6 : (edgeEnds (e + 3)).1 ≠ (edgeEnds (e + 3)).2 := by clear hn hm; decide +revert
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := ℝ ∙ (p (edgeEnds e).2 - p (edgeEnds e).1)
  have hW : ∀ v, ⟪p (edgeEnds e).2 - p (edgeEnds e).1, v⟫ = 0 → ∀ x,
      ⟪v, Wᗮ.starProjection x⟫ = ⟪v, x⟫ := fun v hv x => by
    rw [← Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.2
      (Submodule.mem_orthogonal_singleton_iff_inner_right.2 hv)]
  have hP : ∀ x, ⟪p (edgeEnds e).2 - p (edgeEnds e).1, Wᗮ.starProjection x⟫ = 0 := fun x =>
    Submodule.inner_right_of_mem_orthogonal (Submodule.mem_span_singleton_self _)
      (Submodule.starProjection_apply_mem _ x)
  have hn0 := (real_inner_comm _ _).trans (hn.inner_edge _ _ h5 h3)
  have hm0 := (real_inner_comm _ _).trans (hm.inner_edge _ _ h4 h2)
  exact (angle_eq_pi_sub_angle (sub_ne_zero.2 (hp.injective.ne h1.symm)) (hP _) (hP _) hn0 hm0
    ((hW n hn0 _).trans (hn.inner_edge _ _ h6 h3)) ((hW n hn0 _).trans_lt (hn.inner_neg _ h3))
    ((hW m hm0 _).trans (hm.inner_edge _ _ h6.symm h2))
    ((hW m hm0 _).trans_lt (hm.inner_neg _ h2))).symm

end Checks.Tetrahedron
