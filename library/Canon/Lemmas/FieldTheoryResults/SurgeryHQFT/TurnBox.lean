/-
Boxes of space that wind about the axis, in the 3-sphere.
-/
import Canon.Lemmas.Braid.ClosedBraid.Link
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.SpaceSphere
import Canon.FieldTheoryResults.SurgeryHQFT.RibbonGraph

/-!
# Boxes that wind about the axis

* `FieldTheoryResults.SurgeryHQFT.turnBox α β γ δ`: the box with radius `α - β s`, angle `γ - δ t` and
  height `z / 8`, in the 3-sphere.
* `FieldTheoryResults.SurgeryHQFT.isBoxEmbedding_turnBox`: such a box is a box embedding.
-/

open Set Manifold RibbonGraphB DefectTQFT
open scoped Manifold ContDiff Topology

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

/-- The coordinates of the turning box. -/
def turnCoord (α β γ δ : ℝ) (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((α - β * q.1) * Real.cos (γ - δ * q.2.1), (α - β * q.1) * Real.sin (γ - δ * q.2.1), q.2.2 / 8)

theorem contDiff_turnCoord (α β γ δ : ℝ) : ContDiff ℝ ∞ (turnCoord α β γ δ) := by
  unfold turnCoord
  fun_prop

theorem det3_turnCoord {α β γ δ : ℝ} {q : ℝ × ℝ × ℝ} (hβ : 0 < β) (hδ : 0 < δ)
    (hq : 0 < α - β * q.1) :
    0 < det3 (fderiv ℝ (turnCoord α β γ δ) q (1, 0, 0)) (fderiv ℝ (turnCoord α β γ δ) q (0, 1, 0))
      (fderiv ℝ (turnCoord α β γ δ) q (0, 0, 1)) := by
  have hr : HasFDerivAt (fun q : ℝ × ℝ × ℝ => α - β * q.1)
      (-(β • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))) q :=
    (hasFDerivAt_fst.const_mul β).const_sub α
  have hθ : HasFDerivAt (fun q : ℝ × ℝ × ℝ => γ - δ * q.2.1)
      (-(δ • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) q :=
    (hasFDerivAt_snd.fst.const_mul δ).const_sub γ
  have hh : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.2.2 / 8)
      ((8 : ℝ)⁻¹ • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) q := by
    simpa [div_eq_inv_mul] using (hasFDerivAt_snd (𝕜 := ℝ) (p := q)).snd.const_mul (8 : ℝ)⁻¹
  have h := (hr.mul hθ.cos).prodMk ((hr.mul hθ.sin).prodMk hh)
  have hf : fderiv ℝ (turnCoord α β γ δ) q = _ := h.fderiv
  rw [hf]
  simp only [ContinuousLinearMap.prod_apply, add_apply,
    FunLike.coe_smul, Pi.smul_apply, neg_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_comp,
    Function.comp_apply, smul_eq_mul, det3]
  have := Real.cos_sq_add_sin_sq (γ - δ * q.2.1)
  calc (0 : ℝ) < (α - β * q.1) * β * δ / 8 := by positivity
    _ = _ := by linear_combination -((α - β * q.1) * β * δ / 8) * this

/-- The box that winds about the axis. -/
def turnBox (α β γ δ : ℝ) (q : ℝ × ℝ × ℝ) : SphereCobordism.Sphere :=
  spaceSphere (toSpace (turnCoord α β γ δ q))

theorem turnBox_eq (α β γ δ : ℝ) (q : ℝ × ℝ × ℝ) :
    turnBox α β γ δ q =
      spaceSphere (Braid.ClosedBraid.cyl (α - β * q.1, q.2.2 / 8) (γ - δ * q.2.1)) := rfl

theorem turnBox_eq_iff {α β γ δ α' β' γ' δ' : ℝ} {p q : ℝ × ℝ × ℝ} (hp : 0 < α - β * p.1)
    (hq : 0 < α' - β' * q.1) : turnBox α β γ δ p = turnBox α' β' γ' δ' q ↔
      α - β * p.1 = α' - β' * q.1 ∧ p.2.2 = q.2.2 ∧
        ∃ m : ℤ, γ - δ * p.2.1 = γ' - δ' * q.2.1 + m * (2 * Real.pi) := by
  rw [turnBox_eq, turnBox_eq, spaceSphere_injective.eq_iff]
  constructor
  · intro h
    obtain ⟨h1, m, hm⟩ := Braid.ClosedBraid.cyl_eq_cyl hp hq h
    simp only [Prod.mk.injEq] at h1
    exact ⟨h1.1, by linarith [h1.2], m, by linarith⟩
  · rintro ⟨h1, h2, m, h3⟩
    rw [h1, h2, h3, Braid.ClosedBraid.cyl_add_int_mul_two_pi]

theorem isBoxEmbedding_turnBox {X : Type*} [TopologicalSpace X] {x : X} {α β γ δ : ℝ}
    (hβ : 0 < β) (hα : 3 / 2 * β < α) (hδ : 0 < δ) (hδ' : δ * (6 / 5) ≤ 2 * Real.pi) :
    IsBoxEmbedding (SphereCobordism.xCobordism x).toCobordism (turnBox α β γ δ) := by
  refine ⟨Ioo (-1 / 2) (3 / 2) ×ˢ Ioo (-1 / 10) (11 / 10) ×ˢ univ,
    isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_univ), ?_, ?_, ?_, ?_, ?_⟩
  · rintro p ⟨⟨h1, h1'⟩, ⟨h2, h2'⟩, -⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, trivial⟩
  · exact (contMDiff_spaceSphere.comp
      (toSpace.contDiff.comp (contDiff_turnCoord α β γ δ)).contMDiff).contMDiffOn
  · rintro p ⟨⟨h1, h1'⟩, ⟨h2, h2'⟩, -⟩ q ⟨⟨g1, g1'⟩, ⟨g2, g2'⟩, -⟩ h
    obtain ⟨e1, e2, m, e3⟩ := (turnBox_eq_iff (by nlinarith) (by nlinarith)).1 h
    have hpi := Real.pi_pos
    have hm : m = 0 := by
      have hlt : (m : ℝ) < 1 := by nlinarith
      have hgt : (-1 : ℝ) < m := by nlinarith
      have hlt' : m < 1 := by exact_mod_cast hlt
      have hgt' : -1 < m := by exact_mod_cast hgt
      omega
    subst hm
    exact Prod.ext (mul_left_cancel₀ hβ.ne' (by linarith))
      (Prod.ext (mul_left_cancel₀ hδ.ne' (by push_cast at e3; linarith)) e2)
  · intro p _
    exact (BoundarylessManifold.isInteriorPoint : (𝓡∂ 3).IsInteriorPoint (M := SphereCobordism.Sphere) _)
  · rintro p ⟨⟨h1, h1'⟩, -, -⟩
    have hd : ∀ q, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (turnCoord α β γ δ) q :=
      fun q => ((contDiff_turnCoord α β γ δ).differentiable (by simp) q).mdifferentiableAt
    have h := (preserves_spaceSphere _).comp ((preservesAt_toSpace _).comp
      (preservesAt_space_of_det3_pos (det3_turnCoord (γ := γ) hβ hδ (by nlinarith : 0 < α - β * p.1)))
      toSpace.differentiableAt.mdifferentiableAt (hd p))
      (contMDiff_spaceSphere.mdifferentiableAt (by simp))
      (toSpace.differentiableAt.mdifferentiableAt.comp _ (hd p))
    change Manifold.Orientation.PreservesAt _
      (SphereCobordism.ofOrientation SphereCobordism.orientation).toOrientation _ p
    rw [SphereCobordism.toOrientation_ofOrientation]
    exact h

end FieldTheoryResults.SurgeryHQFT

end
