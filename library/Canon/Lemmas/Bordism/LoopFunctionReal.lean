/-
The loop functions of a unitary surface theory have real coefficients on real pure tensors.
-/
import Canon.Lemmas.Bordism.LoopFunction
import Canon.Lemmas.Bordism.LoopSurfaceOpposite

/-!
# The loop functions are real

Let `T` be a unitary topological quantum field theory in two dimensions and `H = T.H circle`,
with its involution `x ↦ x*` (`BordismB.UnitarySurfaceTheory.circleStar`).  The mirror image of
a connected surface of genus `g` with `n` boundary circles is a surface of the same kind, so the
partition function `Z_{g,n}` is carried to itself by the involution of the space of `n` circles.
In terms of inner products with pure tensors: the inner product of `x₁* ⊗ ⋯ ⊗ xₙ*` with
`Z_{g,n}` is the complex conjugate of that of `x₁ ⊗ ⋯ ⊗ xₙ`.  In particular the coefficients of
`Z_{g,n}` in a basis of vectors with `x* = x` are real.

## Main results

* `BordismB.UnitarySurfaceTheory.star_tensor`: the map `y ↦ y*` of a disjoint union is the
  tensor product of those of the parts.
* `BordismB.UnitarySurfaceTheory.star_unit_symm_one`: the map `y ↦ y*` of the empty manifold
  carries the vector `1` to the vector `1`.
* `BordismB.UnitarySurfaceTheory.exists_star_pureTensor`: the map `y ↦ y*` of `n` circles
  carries `x₁ ⊗ ⋯ ⊗ xₙ` to `x₁* ⊗ ⋯ ⊗ xₙ*`, read through the reflections of the circles.
* `BordismB.UnitarySurfaceTheory.inner_pureTensor_circleStar_loopFunction`:
  `⟨x₁* ⊗ ⋯ ⊗ xₙ*, Z_{g,n}⟩` is the complex conjugate of `⟨x₁ ⊗ ⋯ ⊗ xₙ, Z_{g,n}⟩`.
* `BordismB.UnitarySurfaceTheory.inner_pureTensor_loopFunction_im`: the inner product of
  `x₁ ⊗ ⋯ ⊗ xₙ` with `Z_{g,n}` is real if `xᵢ* = xᵢ` for all `i`.
-/

open scoped Manifold ContDiff TensorProduct ComplexConjugate

namespace BordismB

open ClosedOrientedManifold

/-- Two diffeomorphisms from a manifold without points are equal. -/
theorem diffeomorph_eq_of_isEmpty {M N : ClosedOrientedManifold 1} [IsEmpty M.carrier]
    (f g : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ N.carrier) : f = g :=
  Diffeomorph.ext fun x => isEmptyElim x

namespace UnitarySurfaceTheory

variable (T : UnitarySurfaceTheory)

/-- **The map `y ↦ y*` of a disjoint union is the tensor product of the maps of the parts**:
`(x ⊗ y)* = x* ⊗ y*`, where the disjoint union of the manifolds with the opposite orientations is
read as the disjoint union with the opposite orientation. -/
theorem star_tensor (M N : ClosedOrientedManifold 1) (x : T.H M) (y : T.H N) :
    T.star (M.sum N) (T.tensor M N (x ⊗ₜ[ℂ] y)) =
      T.U (M := M.reverse.sum N.reverse) (N := (M.sum N).reverse)
        (Diffeomorph.refl (𝓡 1) (M.carrier ⊕ N.carrier) ∞) (preserves_refl_reverse_sum M N)
        (T.tensor M.reverse N.reverse (T.star M x ⊗ₜ[ℂ] T.star N y)) := by
  refine eq_of_sub_eq_zero (T.pairing_right_injective (M.sum N) _ fun z => ?_)
  obtain ⟨t, rfl⟩ := (T.tensor M N).surjective z
  rw [map_sub, sub_eq_zero]
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | tmul a b =>
    rw [T.pairing_star, T.inner_tensor, T.pairing_tensor, T.pairing_star, T.pairing_star]
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]

/-- The identity of the empty set preserves orientation from the empty manifold to the empty
manifold with the opposite orientation. -/
theorem preserves_refl_empty_reverse :
    (empty 1).orientation.Preserves (empty 1).reverse.orientation
      (Diffeomorph.refl (𝓡 1) (empty 1).carrier ∞) :=
  fun x => isEmptyElim x

/-- **The map `y ↦ y*` of the empty manifold carries the vector `1` to the vector `1`**, the
empty manifold with the opposite orientation being read as the empty manifold. -/
theorem star_unit_symm_one :
    T.star (empty 1) (T.unit.symm 1) =
      T.U (M := empty 1) (N := (empty 1).reverse) (Diffeomorph.refl (𝓡 1) (empty 1).carrier ∞)
        preserves_refl_empty_reverse (T.unit.symm 1) := by
  have hunit : T.unit (T.unit.symm 1) = 1 := T.unit.apply_symm_apply 1
  have hz : ∀ z : T.H (empty 1), z = T.unit z • T.unit.symm 1 := fun z => by
    rw [← map_smul, smul_eq_mul, mul_one, LinearIsometryEquiv.symm_apply_apply]
  generalize T.unit.symm 1 = e at hunit hz ⊢
  have hr := preserves_refl_empty_reverse
  generalize he' : T.U (M := empty 1) (N := (empty 1).reverse)
    (Diffeomorph.refl (𝓡 1) (empty 1).carrier ∞) hr e = e'
  -- the vector `1 ⊗ 1` of the space of `∅ ⊔ ∅`
  have hX : T.U (sumEmpty (empty 1)) (preserves_sumEmpty (empty 1))
      (T.tensor (empty 1) (empty 1) (e ⊗ₜ[ℂ] e)) = e := by
    rw [T.U_sumEmpty, hunit, one_smul]
  have h₁ := T.U_sumCongr (M := empty 1) (N := (empty 1).reverse) (M' := empty 1)
    (N' := (empty 1).reverse) (Diffeomorph.refl (𝓡 1) (empty 1).carrier ∞) hr
    (Diffeomorph.refl (𝓡 1) (empty 1).carrier ∞) hr e e
  rw [he'] at h₁
  have h₂ := T.U_trans (M := (empty 1).sum (empty 1))
    (N := (empty 1).reverse.sum (empty 1).reverse) (P := ((empty 1).sum (empty 1)).reverse)
    (sumCongr (Diffeomorph.refl (𝓡 1) (empty 1).carrier ∞)
      (Diffeomorph.refl (𝓡 1) (empty 1).carrier ∞)) (preserves_sumCongr hr hr)
    (Diffeomorph.refl (𝓡 1) ((empty 1).carrier ⊕ (empty 1).carrier) ∞)
    (preserves_refl_reverse_sum (empty 1) (empty 1)) (T.tensor (empty 1) (empty 1) (e ⊗ₜ[ℂ] e))
  rw [h₁] at h₂
  have h₃ := T.U_trans (M := (empty 1).sum (empty 1)) (N := ((empty 1).sum (empty 1)).reverse)
    (P := (empty 1).reverse) _ (preserves_trans (preserves_sumCongr hr hr)
      (preserves_refl_reverse_sum (empty 1) (empty 1))) (sumEmpty (empty 1))
    (preserves_reverse (preserves_sumEmpty (empty 1)))
    (T.tensor (empty 1) (empty 1) (e ⊗ₜ[ℂ] e))
  rw [h₂] at h₃
  have h₄ := T.U_trans (M := (empty 1).sum (empty 1)) (N := empty 1) (P := (empty 1).reverse)
    (sumEmpty (empty 1)) (preserves_sumEmpty (empty 1))
    (Diffeomorph.refl (𝓡 1) (empty 1).carrier ∞) hr (T.tensor (empty 1) (empty 1) (e ⊗ₜ[ℂ] e))
  rw [hX, he'] at h₄
  -- the number `(1, 1)` is its own square
  have : IsEmpty ((empty 1).sum (empty 1)).carrier :=
    inferInstanceAs (IsEmpty ((empty 1).carrier ⊕ (empty 1).carrier))
  have hsq : T.pairing (empty 1) e e' * T.pairing (empty 1) e e' = T.pairing (empty 1) e e' := by
    rw [← T.pairing_tensor (empty 1) (empty 1) e e e' e',
      ← T.pairing_U (sumEmpty (empty 1)) (preserves_sumEmpty (empty 1)), hX]
    exact congrArg (T.pairing (empty 1) e)
      (h₃.symm.trans ((T.U_congr _ _ (diffeomorph_eq_of_isEmpty _ _) _).trans h₄))
  have hne : T.pairing (empty 1) e e' ≠ 0 := by
    intro h0
    have he'0 : e' = 0 := T.pairing_right_injective (empty 1) e' fun z => by
      rw [hz z, map_smul, LinearMap.smul_apply, h0, smul_zero]
    have he0 : e = 0 := by
      rw [← he'] at he'0
      exact (T.U (M := empty 1) (N := (empty 1).reverse)
        (Diffeomorph.refl (𝓡 1) (empty 1).carrier ∞) hr).injective
          (he'0.trans (map_zero _).symm)
    rw [he0, map_zero] at hunit
    exact zero_ne_one hunit
  have hone : T.pairing (empty 1) e e' = 1 :=
    mul_right_cancel₀ hne (hsq.trans (one_mul _).symm)
  have hee : inner ℂ e e = (1 : ℂ) := by
    have h := T.unit.inner_map_map e e
    rw [hunit] at h
    rw [← h]
    simp
  refine eq_of_sub_eq_zero (T.pairing_right_injective (empty 1) _ fun z => ?_)
  rw [map_sub, sub_eq_zero, T.pairing_star, hz z, map_smul, LinearMap.smul_apply, hone,
    inner_smul_right, hee]
  rfl

/-- **The map `y ↦ y*` of `n` circles carries `x₁ ⊗ ⋯ ⊗ xₙ` to `x₁* ⊗ ⋯ ⊗ xₙ*`**, the `n`
circles with the opposite orientation being read as `n` circles through an
orientation-preserving diffeomorphism, the reflection of each circle. -/
theorem exists_star_pureTensor (n : ℕ) :
    ∃ (τ : (BraidRep.tensorPow circle n).carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯
        (BraidRep.tensorPow circle n).reverse.carrier)
      (hτ : (BraidRep.tensorPow circle n).orientation.Preserves
        (BraidRep.tensorPow circle n).reverse.orientation τ),
      ∀ x : Fin n → T.H circle, T.star (BraidRep.tensorPow circle n) (T.pureTensor x) =
        T.U τ hτ (T.pureTensor fun i => T.circleStar (x i)) := by
  induction n with
  | zero => exact ⟨_, preserves_refl_empty_reverse, fun _ => T.star_unit_symm_one⟩
  | succ n ih =>
    obtain ⟨τ, hτ, h⟩ := ih
    refine ⟨(sumCongr circleInv τ).trans
        (Diffeomorph.refl (𝓡 1) (circle.carrier ⊕ (BraidRep.tensorPow circle n).carrier) ∞),
      preserves_trans (preserves_sumCongr preserves_circleInv hτ)
        (preserves_refl_reverse_sum circle (BraidRep.tensorPow circle n)), fun x => ?_⟩
    have hx : T.star circle (x 0) =
        T.U circleInv preserves_circleInv (T.circleStar (x 0)) :=
      (LinearIsometryEquiv.apply_symm_apply _ _).symm
    refine (T.star_tensor circle (BraidRep.tensorPow circle n) (x 0)
      (T.pureTensor (Fin.tail x))).trans ?_
    refine Eq.trans ?_ (T.U_trans (M := circle.sum (BraidRep.tensorPow circle n))
      (N := circle.reverse.sum (BraidRep.tensorPow circle n).reverse)
      (P := (circle.sum (BraidRep.tensorPow circle n)).reverse) (sumCongr circleInv τ)
      (preserves_sumCongr preserves_circleInv hτ) _
      (preserves_refl_reverse_sum circle (BraidRep.tensorPow circle n))
      (T.pureTensor fun i => T.circleStar (x i))).symm
    refine congrArg _ ?_
    rw [h, hx]
    exact (T.U_sumCongr circleInv preserves_circleInv τ hτ (T.circleStar (x 0))
      (T.pureTensor fun i => T.circleStar (Fin.tail x i))).symm

/-- **The inner product of `x₁* ⊗ ⋯ ⊗ xₙ*` with the loop function `Z_{g,n}` is the complex
conjugate of that of `x₁ ⊗ ⋯ ⊗ xₙ`**: the mirror image of a connected surface of genus `g` with
`n` boundary circles is again such a surface. -/
theorem inner_pureTensor_circleStar_loopFunction (g : ℕ) {n : ℕ} (x : Fin n → T.H circle) :
    inner ℂ (T.pureTensor fun i => T.circleStar (x i)) (T.loopFunction g n) =
      conj (inner ℂ (T.pureTensor x) (T.loopFunction g n)) := by
  obtain ⟨τ, hτ, h⟩ := T.exists_star_pureTensor n
  rw [← (T.U τ hτ).inner_map_map, ← h, ← T.star_loopFunction g n τ hτ, T.inner_star_star,
    inner_conj_symm]

/-- **The loop functions are real**: the inner product of `x₁ ⊗ ⋯ ⊗ xₙ` with the loop function
`Z_{g,n}` is a real number if `xᵢ* = xᵢ` for all `i`.  In particular the coefficients `q_{ij}`
and `C_{ijk}` in an orthonormal basis of vectors with `x* = x` are real. -/
theorem inner_pureTensor_loopFunction_im (g : ℕ) {n : ℕ} (x : Fin n → T.H circle)
    (hx : ∀ i, T.circleStar (x i) = x i) :
    (inner ℂ (T.pureTensor x) (T.loopFunction g n)).im = 0 := by
  have h := T.inner_pureTensor_circleStar_loopFunction g x
  simp only [hx] at h
  exact Complex.conj_eq_iff_im.1 h.symm

end UnitarySurfaceTheory

end BordismB
