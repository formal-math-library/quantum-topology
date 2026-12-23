/-
The singular vector field of the torus triangulated by cubes cut into simplices.
-/
import Canon.Lemmas.EulerStructure.TorusGridField
import Canon.Lemmas.Triangulation.TorusKuhn
import Mathlib.Algebra.Order.Chebyshev

/-!
# The singular field of the torus cut into cubes and simplices

For the triangulation `TorusKuhn.homeomorph d` of the torus `ℝᵈ / ℤᵈ`, the image of the vector
with components `y k * (∑ l, y l ^ 2 - y k)` under the differential of the triangulation is a
vector field on the torus, continuous across the simplices.  Its coefficient in the direction `j`
is a third of the cyclic sum of the weights of `y` and of this vector in the coordinate `j`
(`TorusKuhn.singularCoeff`).

All the points at which the coefficients are equal to one non-positive number, and in particular
all the zeros, have the coordinates `(i + f) / 3` with `f = 0` or `1 / 2ᵈ ≤ f ≤ 1`: so they avoid
the hyperplanes `x j = i / 3 + f` for `0 < f < 1 / (3 * 2ᵈ)`, whose complement is a family of
open cubes (`TorusKuhn.eq_zero_or_le_of_singularCoeff_eq`).
-/

open Set Topology
open scoped Manifold

namespace TorusKuhn

open AbstractSimplicialComplex Manifold.FlatTorus

variable {d : ℕ}

/-- The singular field of the standard simplex at the point `y`. -/
def singular (y : Fin (3 ^ d) → ℝ) : Fin (3 ^ d) → ℝ := fun k => y k * (∑ l, y l ^ 2 - y k)

/-- The singular field vanishes in the coordinates that vanish. -/
theorem singular_apply_of_eq_zero {y : Fin (3 ^ d) → ℝ} (k : Fin (3 ^ d)) (h : y k = 0) :
    singular y k = 0 := by
  rw [singular, h, zero_mul]

/-- On the hyperplane of coordinates of sum one the singular field has sum zero. -/
theorem sum_singular {y : Fin (3 ^ d) → ℝ} (hy : ∑ k, y k = 1) : ∑ k, singular y k = 0 := by
  unfold singular
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hy, one_mul, ← sq, sub_self]

/-- The barycentric coordinates of a point of the torus. -/
noncomputable def barycentric (q : Manifold.FlatTorus d) : Fin (3 ^ d) → ℝ :=
  ((homeomorph d).symm q).1

/-- The barycentric coordinates of the image of a point `y` are `y`. -/
theorem barycentric_homeomorph (y : (complex d).stdRealization) :
    barycentric (homeomorph d y) = y :=
  congrArg Subtype.val ((homeomorph d).symm_apply_apply y)

/-- The coefficients, in the coordinate frame, of the singular field of the triangulated torus. -/
noncomputable def singularCoeff (q : Manifold.FlatTorus d) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j =>
    cyclicArea (weight (barycentric q) j) (weight (singular (barycentric q)) j) / 3

/-- The coefficients of the singular field are continuous. -/
theorem continuous_singularCoeff :
    Continuous (singularCoeff : Manifold.FlatTorus d → EuclideanSpace ℝ (Fin d)) := by
  have hy : Continuous (barycentric : Manifold.FlatTorus d → Fin (3 ^ d) → ℝ) :=
    continuous_subtype_val.comp (homeomorph d).symm.continuous
  have hsing : Continuous (singular : (Fin (3 ^ d) → ℝ) → Fin (3 ^ d) → ℝ) :=
    continuous_pi fun k => (continuous_apply k).mul ((continuous_finsetSum _ fun l _ =>
      (continuous_apply l).pow 2).sub (continuous_apply k))
  have hb : Continuous fun q : Manifold.FlatTorus d => singular (barycentric q) := hsing.comp hy
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => (continuous_finsetSum _ fun p _ =>
    (((continuous_apply p).comp ((continuous_weight j).comp hy)).mul
      ((continuous_apply (p + 1)).comp ((continuous_weight j).comp hb))).sub
    (((continuous_apply (p + 1)).comp ((continuous_weight j).comp hy)).mul
      ((continuous_apply p).comp ((continuous_weight j).comp hb)))).div_const 3)

/-- At a point of the cube of `b`, the coefficients of the singular field are the image of the
singular vector under the linear part of the affine map of the cube. -/
theorem singularCoeff_eq_cubeLinear (y : (complex d).stdRealization) {b : Fin d → Fin 3}
    (hb : IsCubePoint b y.1) :
    singularCoeff (homeomorph d y) = cubeLinear b (singular y) := by
  have hy := (complex d).realization_subset_stdSimplex y.2
  have hw := hb.mono (w' := singular y.1) singular_apply_of_eq_zero
  ext j
  rw [cubeLinear_apply]
  show cyclicArea _ _ / 3 = _
  rw [barycentric_homeomorph, cyclicArea_eq (hb.weight_add_two j) (hw.weight_add_two j)
    ((sum_weight _ j).trans hy.2) ((sum_weight _ j).trans (sum_singular hy.2))]

/-- **The singular field of the triangulated torus**: on every closed simplex it is the image of
the singular vector under every derivative of the triangulation within the simplex. -/
theorem singularCoeff_eq {s : Finset (Fin (3 ^ d))} (hs : s ∈ (complex d).faces)
    {g : (Fin (3 ^ d) → ℝ) → Manifold.FlatTorus d}
    (hg : ∀ y : (complex d).stdRealization, (y : Fin (3 ^ d) → ℝ) ∈ closedFace s →
      g y = homeomorph d y)
    (y : (complex d).stdRealization) (hy : (y : Fin (3 ^ d) → ℝ) ∈ closedFace s)
    {L : TangentSpace 𝓘(ℝ, Fin (3 ^ d) → ℝ) (y : Fin (3 ^ d) → ℝ) →L[ℝ] TangentSpace (𝓡 d) (g y)}
    (hL : HasMFDerivWithinAt 𝓘(ℝ, Fin (3 ^ d) → ℝ) (𝓡 d) g (closedFace s) y L) :
    singularCoeff (g y) =
      L (fun k => (y : Fin (3 ^ d) → ℝ) k *
        (∑ l, (y : Fin (3 ^ d) → ℝ) l ^ 2 - (y : Fin (3 ^ d) → ℝ) k)) := by
  obtain ⟨b, hb, h1⟩ := homeomorph_eq hs
  have hgp : ∀ w ∈ closedFace s, g w = proj (cubeAffine b w) := fun w hw =>
    (hg ⟨w, (complex d).closedFace_subset_realization hs hw⟩ hw).trans (h1 _ hw)
  have h2 := hasMFDerivWithinAt_apply hgp hy hL
    (fun k hk => singular_apply_of_eq_zero k (hy.2 k hk)) (sum_singular hy.1.2)
  rw [hg y hy, singularCoeff_eq_cubeLinear y (hb _ hy.2)]
  exact h2.symm

/-- At most `2 ^ d` barycentric coordinates of a point are not zero, so their squares add up to
at least `1 / 2 ^ d`. -/
theorem IsCubePoint.one_div_two_pow_le_sum_sq {b : Fin d → Fin 3} {y : Fin (3 ^ d) → ℝ}
    (hb : IsCubePoint b y) (hy : y ∈ stdSimplex ℝ (Fin (3 ^ d))) :
    1 / 2 ^ d ≤ ∑ l, y l ^ 2 := by
  rw [div_le_iff₀ (by positivity)]
  have h1 := hb.sum_eq (f := y) fun _ hk => hk
  have h2 := hb.sum_eq (f := fun k => y k ^ 2) fun k hk => by simp [hk]
  have h3 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Finset (Fin d))))
    (f := fun S => y (cubeVertex b S))
  rw [← h1, ← h2, hy.2, one_pow] at h3
  simpa [mul_comm] using h3

/-- **Where the coefficients are equal and not positive.**  If all coefficients of the singular
field at the image of a point `x` are equal to `κ ≤ 0`, every coordinate of `3 x` is, up to an
integer, `0` or between `1 / 2ᵈ` and `1`. -/
theorem eq_zero_or_le_of_singularCoeff_eq {x : EuclideanSpace ℝ (Fin d)} {κ : ℝ} (hκ : κ ≤ 0)
    (h : ∀ j, singularCoeff (proj x) j = κ) (j : Fin d) :
    ∃ (n : ℤ) (f : ℝ), 3 * x j = n + f ∧ (f = 0 ∨ 1 / 2 ^ d ≤ f ∧ f ≤ 1) := by
  classical
  obtain ⟨y, hyx⟩ := (homeomorph d).surjective (proj x)
  obtain ⟨b, hb⟩ := exists_isCubePoint y.2
  have hy := (complex d).realization_subset_stdSimplex y.2
  have hw := hb.mono (w' := singular y.1) singular_apply_of_eq_zero
  have hu : ∀ i, weight (singular y.1) i (b i + 1) = 3 * κ := fun i => by
    have h1 := h i
    rw [← hyx, singularCoeff_eq_cubeLinear y hb, cubeLinear_apply] at h1
    linarith
  -- the singular vector is carried by the lowest and the highest vertex of the cube
  let w' : Fin (3 ^ d) → ℝ := singular y.1 -
    ((3 * κ) • Pi.single (cubeVertex b Finset.univ) (1 : ℝ) -
      (3 * κ) • Pi.single (cubeVertex b ∅) (1 : ℝ))
  have hval : ∀ k, k ≠ cubeVertex b Finset.univ → k ≠ cubeVertex b ∅ →
      w' k = singular y.1 k := fun k h1 h2 => by simp [w', h1, h2]
  have hw' : IsCubePoint b w' := by
    refine ⟨fun k hk => ?_, fun S T hS hT => ?_⟩
    · by_cases h1 : k = cubeVertex b Finset.univ
      · exact ⟨_, h1⟩
      by_cases h2 : k = cubeVertex b ∅
      · exact ⟨_, h2⟩
      rw [hval k h1 h2] at hk
      exact hw.exists_set k hk
    · by_cases hS1 : S = ∅
      · exact Or.inl (hS1 ▸ Finset.empty_subset T)
      by_cases hT1 : T = ∅
      · exact Or.inr (hT1 ▸ Finset.empty_subset S)
      by_cases hS2 : S = Finset.univ
      · exact Or.inr (hS2 ▸ Finset.subset_univ T)
      by_cases hT2 : T = Finset.univ
      · exact Or.inl (hT2 ▸ Finset.subset_univ S)
      rw [hval _ ((cubeVertex_injective b).ne hS2) ((cubeVertex_injective b).ne hS1)] at hS
      rw [hval _ ((cubeVertex_injective b).ne hT2) ((cubeVertex_injective b).ne hT1)] at hT
      exact hw.chain S T hS hT
  have hzero : w' = 0 := by
    refine hw'.eq_zero (fun i => ?_) ?_
    · rw [hw'.weight_add_one]
      have e1 := hu i
      rw [hw.weight_add_one] at e1
      rw [Finset.sum_congr rfl (g := fun S => (if i ∈ S then singular y.1 (cubeVertex b S) else 0) -
        if S = Finset.univ then 3 * κ else 0) fun S _ => ?_]
      · rw [Finset.sum_sub_distrib, e1, Finset.sum_ite_eq' Finset.univ Finset.univ,
          if_pos (Finset.mem_univ _), sub_self]
      · by_cases hi : i ∈ S
        · have hS : S ≠ ∅ := Finset.ne_empty_of_mem hi
          by_cases hu' : S = Finset.univ <;>
            simp [w', hi, hu', (cubeVertex_injective b).eq_iff, Pi.single_apply, hS]
          simp [(Finset.univ_nonempty_iff.2 ⟨i⟩).ne_empty]
        · have hu' : S ≠ Finset.univ := fun e => hi (e ▸ Finset.mem_univ i)
          simp [hi, hu']
    · simp [w', Finset.sum_sub_distrib, sum_singular hy.2, ← Finset.mul_sum]
  set σ : ℝ := ∑ l, y.1 l ^ 2 with hσ
  have hσ' : 1 / 2 ^ d ≤ σ := hb.one_div_two_pow_le_sum_sq hy
  -- the entries at the vertices other than the lowest
  have hentry : ∀ S : Finset (Fin d), S ≠ ∅ →
      y.1 (cubeVertex b S) = 0 ∨ σ ≤ y.1 (cubeVertex b S) := fun S hS => by
    rcases (hy.1 (cubeVertex b S)).eq_or_lt with h0 | h0
    · exact Or.inl h0.symm
    refine Or.inr ?_
    have h1 := congrFun hzero (cubeVertex b S)
    have h2 : singular y.1 (cubeVertex b S) ≤ 0 := by
      by_cases hu' : S = Finset.univ
      · subst hu'
        simp [w', (cubeVertex_injective b).eq_iff, hS] at h1
        linarith
      · rw [hval _ ((cubeVertex_injective b).ne hu') ((cubeVertex_injective b).ne hS)] at h1
        exact h1.le
    have h3 : y.1 (cubeVertex b S) * (σ - y.1 (cubeVertex b S)) ≤ 0 := h2
    by_contra h4
    push Not at h4
    nlinarith [mul_pos h0 (sub_pos.2 h4)]
  set f : ℝ := weight y.1 j (b j + 1) with hf
  have hxy : proj x = proj (cubeAffine b y.1) := hyx.symm.trans (toTorus_eq y hb)
  obtain ⟨n, hn⟩ := proj_eq_proj_iff.1 hxy j
  rw [cubeAffine_apply] at hn
  refine ⟨((b j : ℕ) : ℤ) - 3 * n, f, by push_cast; linarith, ?_⟩
  have hf1 : f ≤ 1 := by
    rw [← (weight_mem_stdSimplex hy j).2]
    exact Finset.single_le_sum (fun i _ => (weight_mem_stdSimplex hy j).1 i) (Finset.mem_univ _)
  by_cases hex : ∃ S, j ∈ S ∧ y.1 (cubeVertex b S) ≠ 0
  · obtain ⟨S, hjS, hS⟩ := hex
    refine Or.inr ⟨?_, hf1⟩
    refine hσ'.trans (((hentry S (Finset.ne_empty_of_mem hjS)).resolve_left hS).trans ?_)
    rw [hf, hb.weight_add_one]
    have := Finset.single_le_sum (f := fun T => if j ∈ T then y.1 (cubeVertex b T) else 0)
      (fun T _ => by split_ifs <;> [exact hy.1 _; exact le_rfl]) (Finset.mem_univ S)
    rwa [if_pos hjS] at this
  · push Not at hex
    refine Or.inl ?_
    rw [hf, hb.weight_add_one]
    exact Finset.sum_eq_zero fun S _ => by
      split_ifs with hjS
      · exact hex S hjS
      · rfl

end TorusKuhn
