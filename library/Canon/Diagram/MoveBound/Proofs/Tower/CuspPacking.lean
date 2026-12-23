/-
Cusp data give groups normalised for the packing bounds.
-/
import Canon.Bridge.Proofs.Hyperbolic.Space
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Packing.Cusp
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.CuspData
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEightRigidity
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Topology

/-!
# The normalised group of a cusp

In a frame `g i * T w` at the cusp `i` of cusp data the matrices over the group form a discrete
subgroup of `SL(2, ℂ)` whose elements fixing infinity are the signed translations by `ℤ + ℤ τ i`.

## Main results

* `LowDimensionalTopology.Tower.discreteTopology_frameGroup`
* `LowDimensionalTopology.Tower.isNormalised_frameGroup`
-/

open Canon Canon.UpperHalfSpace3 Hyperbolic Metric Set
open scoped MatrixGroups

noncomputable section

namespace LowDimensionalTopology.Tower

variable {ι : Type*} {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}

/-- The matrices over a group of isometries, in the frame `a`. -/
def frameGroup (Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)) (a : SL(2, ℂ)) :
    Subgroup SL(2, ℂ) :=
  Γ.comap (toIsometryEquiv.comp (MulAut.conj a).toMonoidHom)

/-- Membership in the group of a frame. -/
theorem mem_frameGroup {a A : SL(2, ℂ)} :
    A ∈ frameGroup Γ a ↔ toIsometryEquiv (a * A * a⁻¹) ∈ Γ :=
  Iff.rfl

variable {g : ι → SL(2, ℂ)} {h : ι → ℝ} {m l : ι → Γ} {τ : ι → ℂ}

/-- The lattice of a cusp is made of its translations in the frame of the cusp. -/
theorem toIsometryEquiv_conj_translation (hD : IsCuspData Γ g h m l τ) (i : ι) (a b : ℤ) :
    toIsometryEquiv (g i * translationMatrix (a + b * τ i) * (g i)⁻¹) =
      ((m i ^ a * l i ^ b : Γ) : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) := by
  have key : ∀ (γ : Γ) (v : ℂ), (∀ p : UpperHalfSpace3,
      γ • g i • p = g i • translationMatrix v • p) →
      (γ : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) =
        toIsometryEquiv (MulAut.conj (g i) (translationMatrix v)) := by
    intro γ v hγ
    refine IsometryEquiv.ext fun q => ?_
    show γ • q = _
    rw [MulAut.conj_apply, toIsometryEquiv_apply, mul_smul, mul_smul, ← hγ, smul_inv_smul]
  let T : Multiplicative ℂ →* SL(2, ℂ) :=
    MonoidHom.mk' (fun v => translationMatrix v.toAdd) fun v v' => translationMatrix_add _ _
  have hT : ∀ (v : ℂ) (k : ℤ), translationMatrix v ^ k = translationMatrix (k * v) := fun v k => by
    rw [← zsmul_eq_mul]
    exact (map_zpow T (Multiplicative.ofAdd v) k).symm
  rw [Subgroup.coe_mul, Subgroup.coe_zpow, Subgroup.coe_zpow, key (m i) 1 (hD.meridian_smul i),
    key (l i) (τ i) (hD.longitude_smul i), ← map_zpow toIsometryEquiv, ← map_zpow toIsometryEquiv,
    ← map_mul toIsometryEquiv, ← map_zpow (MulAut.conj (g i)), ← map_zpow (MulAut.conj (g i)),
    ← map_mul (MulAut.conj (g i)), hT, hT, mul_one, ← translationMatrix_add, MulAut.conj_apply]

/-- **The group of a frame is discrete.** -/
theorem discreteTopology_frameGroup (hD : IsCuspData Γ g h m l τ) (a : SL(2, ℂ)) :
    DiscreteTopology (frameGroup Γ a) := by
  refine (discreteTopology_iff_finite_closedBall_inter _).2 fun c r => ?_
  have := hD.properlyDiscontinuous
  refine ((ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := Γ)
    (isCompact_closedBall (a • UpperHalfSpace.toOther c) r)
    (isCompact_closedBall (a • UpperHalfSpace.toOther c) r)).image fun γ : Γ =>
      isometryGroupEquiv.symm ((toIsometryEquiv a)⁻¹ * γ.1 * toIsometryEquiv a)).subset ?_
  rintro _ ⟨⟨B, hB, rfl⟩, y, ⟨x, hx, rfl⟩, hy⟩
  refine ⟨⟨_, mem_frameGroup.1 hB⟩,
    ⟨a • UpperHalfSpace.toOther (moebius B x), ⟨a • UpperHalfSpace.toOther x, ?_, ?_⟩, ?_⟩, ?_⟩
  · rwa [mem_closedBall, dist_smul, IsometryEquiv.dist_eq]
  · show toIsometryEquiv (a * B * a⁻¹) (a • UpperHalfSpace.toOther x) = _
    rw [toIsometryEquiv_apply, ← mul_smul, inv_mul_cancel_right, mul_smul,
      ← UpperHalfSpace.toOther_smul]
    rfl
  · rwa [mem_closedBall, dist_smul, IsometryEquiv.dist_eq]
  · show isometryGroupEquiv.symm
      ((toIsometryEquiv a)⁻¹ * toIsometryEquiv (a * B * a⁻¹) * toIsometryEquiv a) = moebius B
    rw [MulEquiv.symm_apply_eq, isometryGroupEquiv_moebius, map_mul, map_mul, map_inv]
    group

/-- **The normalised group at a cusp.**  In the frame `g i * T w` the group is normalised with the
lattice of the cusp. -/
theorem isNormalised_frameGroup (hD : IsCuspData Γ g h m l τ) (i : ι) (w : ℂ) :
    CuspPacking.IsNormalised (frameGroup Γ (g i * translationMatrix w)) (τ i) := by
  set a := g i * translationMatrix w
  have hconj : ∀ v : ℂ, a * translationMatrix v * a⁻¹ = g i * translationMatrix v * (g i)⁻¹ :=
    fun v => by
      have hc : translationMatrix w * translationMatrix v =
          translationMatrix v * translationMatrix w := by
        rw [← translationMatrix_add, ← translationMatrix_add, add_comm]
      simp only [a, _root_.mul_inv_rev]
      rw [mul_assoc (g i), hc]
      group
  have hheight : ∀ q : UpperHalfSpace3, ((g i)⁻¹ • a • q).height = q.height := fun q => by
    rw [mul_smul, inv_smul_smul, translationMatrix_smul_height]
  -- what fixes infinity is a translation of the lattice up to sign
  have hfix : ∀ A ∈ frameGroup Γ a, A 1 0 = 0 →
      ∃ k n : ℤ, A = translationMatrix (k + n * τ i) ∨ A = -translationMatrix (k + n * τ i) := by
    intro A hA h10
    set N := Complex.normSq (A 1 1)
    have hN : 0 < N := Complex.normSq_pos.2 fun h0 => by
      have := A.2
      rw [Matrix.det_fin_two, h10, h0] at this
      simp at this
    have hh : 0 < h i := hD.height_pos i
    let p : UpperHalfSpace3 := ⟨0, h i + h i * N, by positivity⟩
    have hsmul : (⟨_, hA⟩ : Γ) • a • p = a • A • p := by
      show toIsometryEquiv (a * A * a⁻¹) (a • p) = _
      rw [toIsometryEquiv_apply, ← mul_smul, inv_mul_cancel_right, mul_smul]
    obtain ⟨-, k, n, hkn⟩ := hD.eq_of_height_le i i ⟨_, hA⟩ (a • p)
      (by
        rw [hheight]
        exact le_add_of_nonneg_right (by positivity))
      (by
        rw [hsmul, hheight, smul_def]
        simp only [UpperHalfSpace3.poincareExtension, heightFactor, h10, p]
        simp only [zero_mul, zero_add, map_zero, add_zero]
        rw [le_div_iff₀ hN]
        exact le_add_of_nonneg_left hh.le)
    refine ⟨k, n, eq_or_eq_neg_of_toIsometryEquiv_eq
      ((MulAut.conj (toIsometryEquiv a)).injective ?_)⟩
    simp only [MulAut.conj_apply, ← map_inv, ← map_mul, hconj,
      toIsometryEquiv_conj_translation hD]
    exact congrArg Subtype.val hkn
  refine ⟨hD.tau_im_ne_zero i, ⟨1, one_pow 2, mem_frameGroup.2 ?_⟩, fun A hA h10 => ?_,
    fun A hA h10 h00 => ?_⟩
  · rw [show Jorgensen.jordanBlock 1 (one_pow 2) = translationMatrix 1 from
      Subtype.ext (by simp [Jorgensen.jordanBlock, translationMatrix_coe]), hconj,
      show (1 : ℂ) = ((1 : ℤ) : ℂ) + ((0 : ℤ) : ℂ) * τ i by simp,
      toIsometryEquiv_conj_translation hD]
    exact SetLike.coe_mem _
  · obtain ⟨k, n, rfl | rfl⟩ := hfix A hA h10 <;> simp [translationMatrix_coe]
  · obtain ⟨k, n, rfl | rfl⟩ := hfix A hA h10
    · exact ⟨k, n, by simp [translationMatrix_coe]⟩
    · norm_num [translationMatrix_coe] at h00

end LowDimensionalTopology.Tower
