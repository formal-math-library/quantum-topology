/-
A homeomorphism of a truncated tetrahedron that is not affine on a face.
-/
import Canon.Lemmas.ComparisonTheorems.IdealTriangulation.Barycentric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn

/-!
# A truncated tetrahedron bent along one face

A truncated tetrahedron has a homeomorphism onto itself that moves points of one hexagonal face
within this face, and fixes every point of the other three.  On the first face it is not affine.

## Main results

* `ComparisonTheorems.IdealTriangulation.exists_homeomorph_ne_affineMap`
-/

open Set

namespace ComparisonTheorems.IdealTriangulation

/-- A small Lipschitz displacement along a fixed direction is a homeomorphism of the space. -/
theorem exists_homeomorph_add_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {ψ : E → ℝ} {K : NNReal} (hψ : LipschitzWith K ψ) (d : E) :
    ∃ ε > 0, ∃ φ : E ≃ₜ E, ∀ x, φ x = x + (ε * ψ x) • d := by
  obtain ⟨ε, hε, hd⟩ : ∃ ε > 0, ε * (K * ‖d‖) ≤ 2⁻¹ := by
    refine ⟨(2 * (K * ‖d‖ + 1))⁻¹, by positivity, ?_⟩
    rw [inv_mul_le_iff₀ (by positivity)]
    linarith
  have h : ApproximatesLinearOn (fun x => x + (ε * ψ x) • d)
      (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) univ 2⁻¹ := fun x _ y _ => by
    have h₁ : x + (ε * ψ x) • d - (y + (ε * ψ y) • d) - (x - y) = (ε * (ψ x - ψ y)) • d := by
      module
    have h₂ : |ψ x - ψ y| ≤ K * ‖x - y‖ := by
      simpa [Real.dist_eq, dist_eq_norm] using hψ.dist_le_mul x y
    calc ‖x + (ε * ψ x) • d - (y + (ε * ψ y) • d) - (x - y)‖ = ε * |ψ x - ψ y| * ‖d‖ := by
          rw [h₁, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hε]
      _ ≤ ε * (K * ‖x - y‖) * ‖d‖ := by gcongr
      _ = ε * (K * ‖d‖) * ‖x - y‖ := by ring
      _ ≤ 2⁻¹ * ‖x - y‖ := by gcongr
  refine ⟨ε, hε, h.toHomeomorph _ ?_, fun x => rfl⟩
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact Or.inl hE
  · have h₁ : ‖((ContinuousLinearEquiv.refl ℝ E).symm : E →L[ℝ] E)‖₊ = 1 :=
      NNReal.eq ContinuousLinearMap.norm_id
    rw [h₁]
    norm_num

variable (v : AffineBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 3)))

/-- There is a homeomorphism of the space that preserves one coordinate and moves the points with
all other coordinates greater than `1 / 4`, and no others. -/
theorem exists_homeomorph_ne_self :
    ∃ φ : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3),
      (∀ x, v.coord 3 (φ x) = v.coord 3 x) ∧
        ∀ x, φ x ≠ x ↔ ∀ a ≠ 3, 1 / 4 < v.coord a x := by
  obtain ⟨K₀, h₀⟩ := (v.coord 0).lipschitzWith_of_finiteDimensional
  obtain ⟨K₁, h₁⟩ := (v.coord 1).lipschitzWith_of_finiteDimensional
  obtain ⟨K₂, h₂⟩ := (v.coord 2).lipschitzWith_of_finiteDimensional
  obtain ⟨ε, hε, φ, hφ⟩ := exists_homeomorph_add_smul
    ((((h₀.min h₁).min h₂).max_const (1 / 4)).sub (LipschitzWith.const (1 / 4))) (v 0 - v 1)
  refine ⟨φ, fun x => ?_, fun x => ?_⟩
  · rw [hφ, add_comm, ← vadd_eq_add, AffineMap.map_vadd, map_smul, ← vsub_eq_sub (v 0),
      AffineMap.linearMap_vsub, v.coord_apply_ne (by decide), v.coord_apply_ne (by decide)]
    simp
  · have h : v 0 - v 1 ≠ 0 := sub_ne_zero.2 (v.ind.injective.ne (by decide))
    have h' : (∀ a ≠ (3 : Fin 4), 1 / 4 < v.coord a x) ↔
        1 / 4 < min (min (v.coord 0 x) (v.coord 1 x)) (v.coord 2 x) := by
      simp [Fin.forall_fin_succ, and_assoc]
    rw [hφ, h', ne_eq, add_eq_left, smul_eq_zero_iff_left h, mul_eq_zero_iff_left hε.ne',
      sub_eq_zero, max_eq_right_iff, not_le]

/-- A point with three coordinates greater than `1 / 4` lies in the truncated tetrahedron when the
fourth is not negative. -/
theorem mem_iff_of_forall_lt {x : EuclideanSpace ℝ (Fin 3)} (hx : ∀ a ≠ 3, 1 / 4 < v.coord a x) :
    (x ∈ convexHull ℝ (range v) ∧ ∀ a, v.coord a x ≤ 2 / 3) ↔ 0 ≤ v.coord 3 x := by
  have h := v.sum_coord_apply_eq_one x
  rw [Fin.sum_univ_four] at h
  have h₀ := hx 0 (by decide)
  have h₁ := hx 1 (by decide)
  have h₂ := hx 2 (by decide)
  refine ⟨fun h => mem_convexHull_iff.1 h.1 3, fun h₃ => ⟨mem_convexHull_iff.2 ?_, ?_⟩⟩ <;>
  · intro a
    fin_cases a <;> dsimp <;> linarith

/-- A truncated tetrahedron can be bent along its last face. -/
theorem exists_homeomorph_ne_affineMap_last {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : ∀ x, x ∈ P ↔ x ∈ convexHull ℝ (range v) ∧ ∀ a, v.coord a x ≤ 2 / 3) :
    ∃ φ : P ≃ₜ P, (∀ x : P, v.coord 3 (φ x) = v.coord 3 x) ∧
      (∀ x : P, ∀ a ≠ 3, v.coord a x = 0 → φ x = x) ∧
      ∀ A : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3),
        ∃ x : P, v.coord 3 x = 0 ∧ (φ x : EuclideanSpace ℝ (Fin 3)) ≠ A x := by
  obtain ⟨φ, h, hφ⟩ := exists_homeomorph_ne_self v
  have h' x : x ∈ P ↔ φ x ∈ P := by
    by_cases hx : φ x = x
    · rw [hx]
    · rw [hP, hP, mem_iff_of_forall_lt v ((hφ x).1 hx), ← h x,
        mem_iff_of_forall_lt v ((hφ (φ x)).1 (φ.injective.ne hx))]
  have hfix x a (ha : a ≠ 3) (hx : v.coord a x ≤ 1 / 4) : φ x = x :=
    not_not.1 fun hne => hx.not_gt ((hφ x).1 hne a ha)
  refine ⟨φ.subtype h', fun x => h x, fun x a ha hx => Subtype.ext (hfix x a ha ?_), fun A => ?_⟩
  · rw [hx]
    norm_num
  · by_contra! hA
    let p (s : ℝ) : EuclideanSpace ℝ (Fin 3) := baryPoint v ![1 / 3, 1 / 3 + s, 1 / 3 - s, 0]
    have hp s a : v.coord a (p s) = ![1 / 3, 1 / 3 + s, 1 / 3 - s, 0] a :=
      coord_baryPoint (by simp [Fin.sum_univ_four]; ring) a
    have hA' s (hs : |s| ≤ 1 / 6) : φ (p s) = A (p s) := by
      refine hA ⟨p s, (hP _).2 ⟨mem_convexHull_iff.2 fun a => ?_, fun a => ?_⟩⟩ (hp s 3) <;>
      · rw [hp]
        rw [abs_le] at hs
        fin_cases a <;> simp <;> linarith
    have h₁ : φ (p (1 / 6)) = p (1 / 6) :=
      hfix _ 2 (by decide) (by rw [hp]; simp; norm_num)
    have h₂ : φ (p (-(1 / 6))) = p (-(1 / 6)) :=
      hfix _ 1 (by decide) (by rw [hp]; simp; norm_num)
    have h₃ : p 0 = midpoint ℝ (p (1 / 6)) (p (-(1 / 6))) := by
      refine v.ext_elem fun a => ?_
      rw [AffineMap.map_midpoint, hp, hp, hp, midpoint_eq_smul_add]
      fin_cases a <;> norm_num
    refine (hφ (p 0)).2 (fun a ha => ?_) ?_
    · rw [hp]
      fin_cases a <;> first | exact absurd rfl ha | norm_num
    · rw [hA' 0 (by norm_num), h₃, AffineMap.map_midpoint, ← hA' _ (by norm_num [abs_le]),
        ← hA' _ (by norm_num [abs_le]), h₁, h₂]

/-- **A truncated tetrahedron can be bent along one face.**  The other three faces are fixed. -/
theorem exists_homeomorph_ne_affineMap {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : ∀ x, x ∈ P ↔ x ∈ convexHull ℝ (range v) ∧ ∀ a, v.coord a x ≤ 2 / 3) (a : Fin 4) :
    ∃ φ : P ≃ₜ P, (∀ x : P, v.coord a (φ x) = v.coord a x) ∧
      (∀ x : P, ∀ b ≠ a, v.coord b x = 0 → φ x = x) ∧
      ∀ A : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3),
        ∃ x : P, v.coord a x = 0 ∧ (φ x : EuclideanSpace ℝ (Fin 3)) ≠ A x := by
  have hv b : (v.reindex (Equiv.swap 3 a)).coord b = v.coord (Equiv.swap 3 a b) := by
    rw [v.coord_reindex, Equiv.symm_swap]
  have h := exists_homeomorph_ne_affineMap_last (v.reindex (Equiv.swap 3 a)) (P := P) fun x => by
    simp only [hP, hv, AffineBasis.coe_reindex, EquivLike.range_comp,
      (Equiv.swap 3 a).forall_congr_right (q := fun b => v.coord b x ≤ 2 / 3)]
  simp only [hv, Equiv.swap_apply_left] at h
  obtain ⟨φ, h₁, h₂, h₃⟩ := h
  refine ⟨φ, h₁, fun x b hb hx => h₂ x (Equiv.swap 3 a b) ?_ ?_, h₃⟩
  · rwa [ne_eq, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]
  · rwa [Equiv.swap_apply_self]

end ComparisonTheorems.IdealTriangulation
