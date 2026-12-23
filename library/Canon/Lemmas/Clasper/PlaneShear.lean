/-
Shears of `ℝ × ℂ` along a linear functional: diffeomorphisms that preserve the orientation.
-/
import Canon.Lemmas.Clasper.EdgeTree

/-!
# Shears of `ℝ × ℂ`

A shear moves the point `p` by a vector `Φ (u p)` that depends smoothly on the value at `p` of a
linear functional `u` and lies in the kernel of `u`.  Shears are diffeomorphisms of `ℝ × ℂ`, the
inverse being the shear by `-Φ`, and they preserve the orientation.  Graph claspers can be moved
by them, and the shears by the multiples `t • Φ` form a smooth family.

## Main definitions and results

* `Clasper.shearAlong u Φ`: the shear `p ↦ p + Φ (u p)`.
* `Clasper.shearAlong_neg_shearAlong`, `Clasper.injective_shearAlong`,
  `Clasper.isEmbedding_shearAlong`: the shear by `-Φ` undoes the shear by `Φ`.
* `Clasper.det_id_add_smulRight`: the determinant of the identity plus a map of rank one.
* `Clasper.preserves_shearAlong`: a shear preserves the standard orientation of `ℝ × ℂ`.
* `Clasper.contMDiff_shearAlong_smul`: the shears by `t • Φ` depend smoothly on `t` and the
  point together.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Clasper

/-- The shear of `ℝ × ℂ` along the linear functional `u` by the curve `Φ`: the point `p` is
moved by the vector `Φ (u p)`. -/
def shearAlong (u : ℝ × ℂ →L[ℝ] ℝ) (Φ : ℝ → ℝ × ℂ) (p : ℝ × ℂ) : ℝ × ℂ := p + Φ (u p)

variable {u : ℝ × ℂ →L[ℝ] ℝ} {Φ : ℝ → ℝ × ℂ}

/-- A shear by vectors in the kernel of the functional does not change the value of the
functional. -/
theorem apply_shearAlong (hu : ∀ s, u (Φ s) = 0) (p : ℝ × ℂ) : u (shearAlong u Φ p) = u p := by
  rw [shearAlong, map_add, hu, add_zero]

/-- The shear by `-Φ` undoes the shear by `Φ`. -/
theorem shearAlong_neg_shearAlong (hu : ∀ s, u (Φ s) = 0) (p : ℝ × ℂ) :
    shearAlong u (fun s => -Φ s) (shearAlong u Φ p) = p := by
  show shearAlong u Φ p + -Φ (u (shearAlong u Φ p)) = p
  rw [apply_shearAlong hu, shearAlong, add_neg_cancel_right]

/-- The shear by `Φ` undoes the shear by `-Φ`. -/
theorem shearAlong_shearAlong_neg (hu : ∀ s, u (Φ s) = 0) (p : ℝ × ℂ) :
    shearAlong u Φ (shearAlong u (fun s => -Φ s) p) = p := by
  have h := shearAlong_neg_shearAlong (u := u) (Φ := fun s => -Φ s)
    (fun s => by rw [map_neg, hu, neg_zero]) p
  simpa only [neg_neg] using h

/-- A shear by a smooth curve is smooth. -/
theorem contDiff_shearAlong (hΦ : ContDiff ℝ ∞ Φ) : ContDiff ℝ ∞ (shearAlong u Φ) :=
  contDiff_id.add (hΦ.comp u.contDiff)

/-- A shear by a smooth curve is a smooth map of the manifold `ℝ × ℂ`. -/
theorem contMDiff_shearAlong (hΦ : ContDiff ℝ ∞ Φ) :
    ContMDiff 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ (shearAlong u Φ) :=
  (contDiff_shearAlong hΦ).contMDiff

/-- A shear is injective. -/
theorem injective_shearAlong (hu : ∀ s, u (Φ s) = 0) : Function.Injective (shearAlong u Φ) :=
  Function.LeftInverse.injective (shearAlong_neg_shearAlong hu)

/-- A shear by a continuous curve is a topological embedding. -/
theorem isEmbedding_shearAlong (hΦ : Continuous Φ) (hu : ∀ s, u (Φ s) = 0) :
    Topology.IsEmbedding (shearAlong u Φ) :=
  (Homeomorph.mk ⟨shearAlong u Φ, shearAlong u fun s => -Φ s, shearAlong_neg_shearAlong hu,
    shearAlong_shearAlong_neg hu⟩ (continuous_id.add (hΦ.comp u.continuous))
    (continuous_id.add (hΦ.neg.comp u.continuous))).isEmbedding

/-- A shear takes its values in the interior of the model space, which has no boundary. -/
theorem shearAlong_mem_interior (u : ℝ × ℂ →L[ℝ] ℝ) (Φ : ℝ → ℝ × ℂ) (p : ℝ × ℂ) :
    shearAlong u Φ p ∈ 𝓘(ℝ, ℝ × ℂ).interior (ℝ × ℂ) := by
  rw [ModelWithCorners.interior_eq_univ]
  exact mem_univ _

/-- The determinant of the identity plus a map of rank one. -/
theorem det_id_add_smulRight (u : ℝ × ℂ →L[ℝ] ℝ) (w : ℝ × ℂ) :
    (ContinuousLinearMap.id ℝ (ℝ × ℂ) + u.smulRight w).det = 1 + u w := by
  have hw : u w = w.1 * u (1, 0) + w.2.re * u (0, 1) + w.2.im * u (0, Complex.I) := by
    have e : w = w.1 • ((1 : ℝ), (0 : ℂ)) + w.2.re • ((0 : ℝ), (1 : ℂ)) +
        w.2.im • ((0 : ℝ), Complex.I) := by
      refine Prod.ext (by simp) ?_
      apply Complex.ext <;> simp
    conv_lhs => rw [e]
    simp only [map_add, map_smul, smul_eq_mul]
  rw [ContinuousLinearMap.det, Manifold3.det_eq_det_matrix, Matrix.det_fin_three, hw]
  simp [Manifold3.realComplexBasis_repr_zero, Manifold3.realComplexBasis_repr_one,
    Manifold3.realComplexBasis_repr_two, Manifold3.realComplexBasis_zero,
    Manifold3.realComplexBasis_one, Manifold3.realComplexBasis_two]
  ring

/-- The derivative of a shear: the identity plus the map `v ↦ u v • Φ' (u p)`. -/
theorem hasFDerivAt_shearAlong (hΦ : ContDiff ℝ ∞ Φ) (p : ℝ × ℂ) :
    HasFDerivAt (shearAlong u Φ)
      (ContinuousLinearMap.id ℝ (ℝ × ℂ) + u.smulRight (deriv Φ (u p))) p := by
  have h1 : HasDerivAt Φ (deriv Φ (u p)) (u p) :=
    (hΦ.differentiable (by simp) (u p)).hasDerivAt
  have h2 : HasFDerivAt (Φ ∘ u) (u.smulRight (deriv Φ (u p))) p := by
    have h3 := h1.hasFDerivAt.comp p u.hasFDerivAt
    have e : (ContinuousLinearMap.toSpanSingleton ℝ (deriv Φ (u p))).comp u =
        u.smulRight (deriv Φ (u p)) := by
      ext v <;> simp
    rw [e] at h3
    exact h3
  exact (hasFDerivAt_id p).add h2

/-- A shear by a smooth curve in the kernel of the functional preserves the standard orientation
of `ℝ × ℂ`: its Jacobian determinant is `1`. -/
theorem preserves_shearAlong (hΦ : ContDiff ℝ ∞ Φ) (hu : ∀ s, u (Φ s) = 0) :
    stdOr.Preserves stdOr (shearAlong u Φ) := fun z => by
  refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
  have h0 : u (deriv Φ (u z)) = 0 := by
    have h1 : HasDerivAt (fun s => u (Φ s)) (u (deriv Φ (u z))) (u z) :=
      u.hasFDerivAt.comp_hasDerivAt (u z) (hΦ.differentiable (by simp) (u z)).hasDerivAt
    have h2 : (fun s => u (Φ s)) = fun _ => (0 : ℝ) := funext hu
    rw [h2] at h1
    exact h1.unique (hasDerivAt_const _ _)
  rw [(hasFDerivAt_shearAlong hΦ z).fderiv, det_id_add_smulRight, h0, add_zero]
  exact one_pos

/-- The shears by the multiples `t • Φ` of a smooth curve depend smoothly on `t` and the point
together. -/
theorem contMDiff_shearAlong_smul (u : ℝ × ℂ →L[ℝ] ℝ) (hΦ : ContDiff ℝ ∞ Φ) {c : ℝ → ℝ}
    (hc : ContDiff ℝ ∞ c) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℂ)) 𝓘(ℝ, ℝ × ℂ) ∞
      (fun q : ℝ × (ℝ × ℂ) => shearAlong u (fun s => c q.1 • Φ s) q.2) := by
  have h : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℂ) => q.2 + c q.1 • Φ (u q.2) :=
    contDiff_snd.add ((hc.comp contDiff_fst).smul (hΦ.comp (u.contDiff.comp contDiff_snd)))
  have h2 : ContMDiff 𝓘(ℝ, ℝ × (ℝ × ℂ)) 𝓘(ℝ, ℝ × ℂ) ∞
      (fun q : ℝ × (ℝ × ℂ) => q.2 + c q.1 • Φ (u q.2)) := h.contMDiff
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h2
  exact h2

end Clasper
