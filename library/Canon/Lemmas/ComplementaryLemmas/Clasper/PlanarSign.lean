/-
The side from which vertical lines cross a moving surface.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The side from which vertical lines cross a moving surface

A surface in `ℝ × ℂ` that is parametrised by a map `Φ` of a region of the plane is crossed by a
vertical line from one of its two sides.  The side is the sign of the number `planarJacobian Φ z`,
the Jacobian determinant of the projection of `Φ` to the plane.

## Main results

* `ComplementaryLemmas.Clasper.planarJacobian Φ z`: the Jacobian determinant at `z` of the projection of
  `Φ` to the plane.
* `ComplementaryLemmas.Clasper.planarJacobian_pos_iff_of_family`: the side from which a closed set crosses
  a compact piece of a surface does not change while the surface moves, as long as there is only
  one crossing and it is transverse.
* `ComplementaryLemmas.Clasper.det_fderiv_pos_iff`: the Jacobian determinant of a map of a connected open
  set has the same sign at any two points if it vanishes nowhere.
-/

namespace ComplementaryLemmas.Clasper

open Set
open scoped ContDiff Topology

/-- The Jacobian determinant at `z` of the projection to the plane of a map `Φ` from the plane to
`ℝ × ℂ`. -/
noncomputable def planarJacobian (Φ : ℂ → ℝ × ℂ) (z : ℂ) : ℝ :=
  (fderiv ℝ (fun w => (Φ w).2) z).det

/-- A surjective linear map of the plane has a nonzero determinant. -/
theorem det_ne_zero_of_surjective {L : ℂ →L[ℝ] ℂ} (h : Function.Surjective L) : L.det ≠ 0 := by
  have hb : Function.Bijective (L : ℂ →ₗ[ℝ] ℂ) :=
    ⟨LinearMap.injective_iff_surjective.2 h, h⟩
  have e : (L : ℂ →ₗ[ℝ] ℂ) = (LinearEquiv.ofBijective (L : ℂ →ₗ[ℝ] ℂ) hb : ℂ →ₗ[ℝ] ℂ) :=
    LinearMap.ext fun _ => rfl
  have hu := LinearEquiv.isUnit_det' (LinearEquiv.ofBijective (L : ℂ →ₗ[ℝ] ℂ) hb)
  rw [← e] at hu
  exact hu.ne_zero

/-- If a map `Φ` from the plane to `ℝ × ℂ` is differentiable within a set at an interior point of
the set, then `planarJacobian Φ` is the determinant of the differential of its projection. -/
theorem planarJacobian_eq {Φ : ℂ → ℝ × ℂ} {z : ℂ} {L : ℂ →L[ℝ] ℂ}
    (h : HasFDerivAt (fun w => (Φ w).2) L z) : planarJacobian Φ z = L.det := by
  rw [planarJacobian, h.fderiv]

/-- The Jacobian determinant of a smooth map of a connected open set of the plane has the same sign
at any two points if it vanishes nowhere. -/
theorem det_fderiv_pos_iff {O : Set ℂ} (hO : IsOpen O) (hO' : IsPreconnected O) {h : ℂ → ℂ}
    (hh : ContDiffOn ℝ ∞ h O) (hdet : ∀ z ∈ O, (fderiv ℝ h z).det ≠ 0) {z w : ℂ} (hz : z ∈ O)
    (hw : w ∈ O) : 0 < (fderiv ℝ h z).det ↔ 0 < (fderiv ℝ h w).det := by
  have hc : ContinuousOn (fun z => (fderiv ℝ h z).det) O :=
    ContinuousLinearMap.continuous_det.comp_continuousOn
      (hh.continuousOn_fderiv_of_isOpen hO (by simp))
  have key : ∀ z ∈ O, ∀ w ∈ O, 0 < (fderiv ℝ h z).det → 0 < (fderiv ℝ h w).det := by
    intro z hz w hw hpos
    by_contra hneg
    obtain ⟨x, hx, hx0⟩ := hO'.intermediate_value hw hz hc
      (show (0 : ℝ) ∈ Icc _ _ from ⟨not_lt.1 hneg, hpos.le⟩)
    exact hdet x hx hx0
  exact ⟨key z hz w hw, key w hw z hz⟩

/-- The Jacobian determinant of the projection of a family of maps `F t` of the plane depends
continuously on the time and the point. -/
theorem continuousOn_planarJacobian {K : Set ℂ} {F : ℝ → ℂ → ℝ × ℂ}
    (hF : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => F p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ K)) :
    ContinuousOn (fun p : ℝ × ℂ => planarJacobian (F p.1) p.2) (Icc (0 : ℝ) 1 ×ˢ interior K) := by
  set s : Set (ℝ × ℂ) := Icc (0 : ℝ) 1 ×ˢ interior K with hs
  have hu : UniqueDiffOn ℝ s :=
    UniqueDiffOn.prod (uniqueDiffOn_Icc zero_lt_one) isOpen_interior.uniqueDiffOn
  have hG : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => (F p.1 p.2).2) s :=
    contDiff_snd.comp_contDiffOn (hF.mono (prod_mono_right interior_subset))
  have hc : ContinuousOn (fun p : ℝ × ℂ =>
      ((fderivWithin ℝ (fun p : ℝ × ℂ => (F p.1 p.2).2) s p).comp
        (ContinuousLinearMap.inr ℝ ℝ ℂ)).det) s :=
    ContinuousLinearMap.continuous_det.comp_continuousOn
      ((hG.continuousOn_fderivWithin hu (by simp)).clm_comp continuousOn_const)
  refine hc.congr fun p hp => ?_
  refine planarJacobian_eq ?_
  have h1 : HasFDerivWithinAt (fun p : ℝ × ℂ => (F p.1 p.2).2)
      (fderivWithin ℝ (fun p : ℝ × ℂ => (F p.1 p.2).2) s p) s (p.1, p.2) :=
    ((hG p hp).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have h2 : HasFDerivWithinAt (fun w : ℂ => (p.1, w)) (ContinuousLinearMap.inr ℝ ℝ ℂ)
      (interior K) p.2 := by
    have := (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) p.2)
    exact this.hasFDerivWithinAt
  have h3 := h1.comp p.2 h2 (fun w hw => ⟨hp.1, hw⟩)
  exact h3.hasFDerivAt (isOpen_interior.mem_nhds hp.2)

/-- Let a compact piece `K` of the plane be moved in `ℝ × ℂ` by a smooth family of maps `F t`, for
`t` in `[0, 1]`, so that at every time exactly one point of `K` lies on the closed set `γ`, it is an
interior point of `K`, and the projection of `F t` to the plane has a nonzero Jacobian determinant
there.  Then the sign of this determinant is the same at the times `0` and `1`. -/
theorem planarJacobian_pos_iff_of_family {K : Set ℂ} (hK : IsCompact K) {F : ℝ → ℂ → ℝ × ℂ}
    (hF : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => F p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ K)) {γ : Set (ℝ × ℂ)}
    (hγ : IsClosed γ)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∃ z ∈ interior K, (∀ w ∈ K, F t w ∈ γ ↔ w = z) ∧
      planarJacobian (F t) z ≠ 0)
    {z₀ z₁ : ℂ} (hz₀ : z₀ ∈ K) (hz₀' : F 0 z₀ ∈ γ) (hz₁ : z₁ ∈ K) (hz₁' : F 1 z₁ ∈ γ) :
    0 < planarJacobian (F 0) z₀ ↔ 0 < planarJacobian (F 1) z₁ := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_refl _, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_refl _⟩
  -- the crossings at all times
  set A : Set (ℝ × ℂ) := {p | p ∈ Icc (0 : ℝ) 1 ×ˢ K ∧ F p.1 p.2 ∈ γ} with hA
  have hAi : ∀ p ∈ A, p ∈ Icc (0 : ℝ) 1 ×ˢ interior K ∧ planarJacobian (F p.1) p.2 ≠ 0 := by
    rintro ⟨t, w⟩ ⟨⟨ht, hw⟩, hwγ⟩
    obtain ⟨z, hz, hzu, hz0⟩ := h t ht
    have e : w = z := (hzu w hw).1 hwγ
    subst e
    exact ⟨⟨ht, hz⟩, hz0⟩
  have hAc : IsCompact A := by
    obtain ⟨v, hv, hv'⟩ := continuousOn_iff_isClosed.1 hF.continuousOn γ hγ
    have e : A = (Icc (0 : ℝ) 1 ×ˢ K) ∩ v := by
      rw [inter_comm, ← hv']
      ext p
      exact and_comm
    rw [e]
    exact (isCompact_Icc.prod hK).inter_right hv
  have hj : ContinuousOn (fun p : ℝ × ℂ => planarJacobian (F p.1) p.2) A :=
    (continuousOn_planarJacobian hF).mono fun p hp => (hAi p hp).1
  have hcl : ∀ C : Set ℝ, IsClosed C →
      IsClosed {t : ℝ | ∃ z, (t, z) ∈ A ∧ planarJacobian (F t) z ∈ C} := by
    intro C hC
    obtain ⟨v, hv, hv'⟩ := continuousOn_iff_isClosed.1 hj C hC
    have e : {t : ℝ | ∃ z, (t, z) ∈ A ∧ planarJacobian (F t) z ∈ C} = Prod.fst '' (A ∩ v) := by
      rw [inter_comm, ← hv']
      ext t
      constructor
      · rintro ⟨z, hz, hzC⟩
        exact ⟨(t, z), ⟨hzC, hz⟩, rfl⟩
      · rintro ⟨⟨t', z⟩, ⟨hzC, hz⟩, rfl⟩
        exact ⟨z, hz, hzC⟩
    rw [e]
    exact ((hAc.inter_right hv).image continuous_fst).isClosed
  have hcov : Icc (0 : ℝ) 1 ⊆ {t : ℝ | ∃ z, (t, z) ∈ A ∧ planarJacobian (F t) z ∈ Ici 0} ∪
      {t : ℝ | ∃ z, (t, z) ∈ A ∧ planarJacobian (F t) z ∈ Iic 0} := by
    intro t ht
    obtain ⟨z, hz, hzu, -⟩ := h t ht
    have hzA : (t, z) ∈ A := ⟨⟨ht, interior_subset hz⟩, (hzu z (interior_subset hz)).2 rfl⟩
    rcases le_total 0 (planarJacobian (F t) z) with h0 | h0
    · exact Or.inl ⟨z, hzA, h0⟩
    · exact Or.inr ⟨z, hzA, h0⟩
  -- no time has crossings of both signs
  have hno : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z z', (t, z) ∈ A → (t, z') ∈ A →
      0 ≤ planarJacobian (F t) z → planarJacobian (F t) z' ≤ 0 → False := by
    rintro t ht z z' hz hz' h1 h2
    obtain ⟨x, hx, hxu, hx0⟩ := h t ht
    have e : z = x := (hxu z hz.1.2).1 hz.2
    have e' : z' = x := (hxu z' hz'.1.2).1 hz'.2
    rw [e] at h1
    rw [e'] at h2
    exact hx0 (le_antisymm h2 h1)
  have hA0 : ((0 : ℝ), z₀) ∈ A := ⟨⟨h01, hz₀⟩, hz₀'⟩
  have hA1 : ((1 : ℝ), z₁) ∈ A := ⟨⟨h11, hz₁⟩, hz₁'⟩
  constructor
  · intro hpos
    by_contra hneg
    obtain ⟨t, ht, ⟨z, hz, hz1⟩, z', hz', hz'1⟩ := isPreconnected_closed_iff.1 isPreconnected_Icc _ _
      (hcl _ isClosed_Ici) (hcl _ isClosed_Iic) hcov ⟨0, h01, z₀, hA0, hpos.le⟩
      ⟨1, h11, z₁, hA1, not_lt.1 hneg⟩
    exact hno t ht z z' hz hz' hz1 hz'1
  · intro hpos
    by_contra hneg
    obtain ⟨t, ht, ⟨z, hz, hz1⟩, z', hz', hz'1⟩ := isPreconnected_closed_iff.1 isPreconnected_Icc _ _
      (hcl _ isClosed_Ici) (hcl _ isClosed_Iic) hcov ⟨1, h11, z₁, hA1, hpos.le⟩
      ⟨0, h01, z₀, hA0, not_lt.1 hneg⟩
    exact hno t ht z z' hz hz' hz1 hz'1

end ComplementaryLemmas.Clasper
