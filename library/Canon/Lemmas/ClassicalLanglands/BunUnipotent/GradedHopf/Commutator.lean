import Canon.Lemmas.ClassicalLanglands.BunUnipotent.GradedHopf.Exponential

/-!
# Commutators in a positively graded group

## Main results

* `PositiveGradedBialgebra.Generators.coord_mul_sub_coord_mul`: the coordinates of a commutator in
  the first degree where they do not vanish.
-/

noncomputable section

open HopfAlgebra TensorProduct

universe u w

namespace PositiveGradedBialgebra.Generators

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {X : Type w}
  [AddCommGroup X] [DecidableEq X] {deg : X →+ ℤ} {𝒜 : X → Submodule k H} [GradedAlgebra 𝒜]
  {I : Type u} [Fintype I] (G : Generators (k := k) 𝒜 I) (hA : IsPositiveGrading deg 𝒜)
  {R : Type u} [CommRing R] [Algebra k R] {n : ℤ} {x : Points k H R} (hx : x ∈ G.level hA n)
include hx

/-- A point of level `n` is linear on functions of degree at most `n`. -/
theorem pointHom_eq_sum {y : X} (hy : y ≠ 0) (hyn : deg y ≤ n) {h : H} (hh : h ∈ 𝒜 y) :
    pointHom x h = ∑ j, PointDerivation.toForm k H (G.dualVector hA j) h • G.coord x j := by
  classical
  have h1 : 𝒜 y ≤ LinearMap.eqLocus (pointHom x).toLinearMap (∑ j,
      LinearMap.toSpanSingleton k R (G.coord x j) ∘ₗ
        PointDerivation.toForm k H (G.dualVector hA j)) := by
    refine (G.le_sup y hy).trans (sup_le (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_))
    · rintro _ ⟨p, q, rfl, hp, hq, a, ha, b, hb, rfl⟩
      have h2 : pointHom x (a * b) = 0 := by
        by_cases ha0 : a = 0
        · rw [ha0, zero_mul, map_zero]
        have h3 := hA.deg_pos hp ha ha0
        rw [map_add] at hyn
        rw [map_mul, Agree.eq_of_mem G hA hx (by omega) hb, pointHom_one, hA.counit_eq_zero hq hb,
          map_zero, mul_zero]
      simp [h2, PointDerivation.toForm_mul, hA.counit_eq_zero hp ha, hA.counit_eq_zero hq hb]
    · rintro _ ⟨i, rfl, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_eqLocus, LinearMap.sum_apply, Finset.sum_eq_single i
        (fun j _ hj => by simp [G.toForm_dualVector_of_ne hA j hj.symm]) (by simp)]
      simp [G.toForm_dualVector_self, coord]
  simpa using h1 hh

/-- **The commutator** of a point of level `n` with any point, in the next degree. -/
theorem coord_mul_sub_coord_mul (g : Points k H R) {i : I} (hi : deg (G.degree i) = n + 1) :
    G.coord (x * g) i - G.coord (g * x) i = ∑ j, ∑ a with deg (G.degree a) = 1,
      PointDerivation.toForm k H ⁅G.dualVector hA j, G.dualVector hA a⁆ (G.elem i) •
        (G.coord x j * G.coord g a) := by
  classical
  have key {y z : X} (hy : y ≠ 0) (hz : z ≠ 0) (hyz : y + z = G.degree i) {b c : H} (hb : b ∈ 𝒜 y)
      (hc : c ∈ 𝒜 z) : pointHom x b * pointHom g c = ∑ j, ∑ a with deg (G.degree a) = 1,
        (PointDerivation.toForm k H (G.dualVector hA j) b *
          PointDerivation.toForm k H (G.dualVector hA a) c) • (G.coord x j * G.coord g a) := by
    by_cases hb0 : b = 0
    · simp [hb0]
    by_cases hc0 : c = 0
    · simp [hc0]
    have h1 := hA.deg_pos hy hb hb0
    have h2 := hA.deg_pos hz hc hc0
    rw [← hyz, map_add] at hi
    have h3 {a : I} (ha : PointDerivation.toForm k H (G.dualVector hA a) c ≠ 0) : G.degree a = z :=
      by_contra fun h => ha (G.dualVector_mem hA a z (Ne.symm h) c hc)
    by_cases h4 : deg z = 1
    · have h5 : pointHom g c = ∑ a with deg (G.degree a) = 1,
          PointDerivation.toForm k H (G.dualVector hA a) c • G.coord g a := by
        rw [Finset.sum_filter_of_ne fun a _ ha => by rw [h3 (left_ne_zero_of_smul ha), h4]]
        exact G.pointHom_eq_sum hA (n := 1) (by simp [G.level_eq_top hA]) hz h4.le hc
      rw [h5, G.pointHom_eq_sum hA hx hy (by omega) hb, Finset.sum_mul_sum]
      simp only [smul_mul_smul_comm]
    · rw [Agree.eq_of_mem G hA hx (by omega) hb, pointHom_one, hA.counit_eq_zero hy hb, map_zero,
        zero_mul]
      refine (Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun a ha => ?_).symm
      rw [not_ne_iff.1 fun h => h4 (h3 h ▸ (Finset.mem_filter.1 ha).2), mul_zero, zero_smul]
  let L (x g : Points k H R) : H ⊗[k] H →ₗ[k] R :=
    (Algebra.TensorProduct.lift (pointHom x) (pointHom g) fun _ _ => Commute.all _ _).toLinearMap
  let M (ξ η : PointDerivation k H) : H ⊗[k] H →ₗ[k] k := LinearMap.mul' k k ∘ₗ
    TensorProduct.map (PointDerivation.toForm k H ξ) (PointDerivation.toForm k H η)
  have h1 : ∀ s ∈ reducedTensorSpan 𝒜 (G.degree i), L x g s - L g x s =
      ∑ j, ∑ a with deg (G.degree a) = 1, (M (G.dualVector hA j) (G.dualVector hA a) s -
        M (G.dualVector hA a) (G.dualVector hA j) s) • (G.coord x j * G.coord g a) := by
    intro s hs
    induction hs using Submodule.span_induction with
    | mem s hs =>
      obtain ⟨y, z, hyz, hy, hz, a, ha, b, hb, rfl⟩ := hs
      have h2 : L x g (a ⊗ₜ b) - L g x (a ⊗ₜ b) =
        pointHom x a * pointHom g b - pointHom x b * pointHom g a := by simp [L, mul_comm]
      rw [h2, key hy hz hyz ha hb, key hz hy ((add_comm z y).trans hyz) hb ha]
      simp only [← Finset.sum_sub_distrib, ← sub_smul]
      simp [M, mul_comm]
    | zero => simp
    | add s t _ _ hs ht =>
      simp only [map_add, add_sub_add_comm, hs, ht, add_smul, Finset.sum_add_distrib]
    | smul c s _ hs =>
      simp only [map_smul, ← smul_sub, hs, Finset.smul_sum, smul_assoc]
  have h2 := h1 _ (hA.comul_sub_mem (G.degree_ne_zero i) (G.elem_mem i))
  have h3 : L x g (1 ⊗ₜ G.elem i + G.elem i ⊗ₜ 1) = L g x (1 ⊗ₜ G.elem i + G.elem i ⊗ₜ 1) := by
    simp [L, add_comm]
  have h4 (ξ η : PointDerivation k H) : M ξ η (1 ⊗ₜ G.elem i + G.elem i ⊗ₜ 1) = 0 := by
    simp [M, PointDerivation.toForm_one]
  simp only [map_sub, h3, h4, sub_zero, sub_sub_sub_cancel_right] at h2
  simp only [coord, pointHom_mul]
  exact h2

end PositiveGradedBialgebra.Generators
