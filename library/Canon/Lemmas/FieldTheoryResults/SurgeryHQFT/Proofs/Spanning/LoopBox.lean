/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.OpenImageInterior
import Canon.Lemmas.RibbonGraph.SpaceFrame
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Proofs.Spanning.LoopCollapse
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Proofs.Spanning.ModelCobordism

/-!
# The boxes of the loops in the standard handlebody

The coupon is a sector across all loops, and every arc runs around the holes from one of its
sides to the other.  Both are boxes in cylindrical coordinates about the first hole, with the
radius read through the scale of the loops and half the height of the handlebody.

## Main definitions

* `FieldTheoryResults.SurgeryHQFT.modelBare`: the handlebody with one base point on its surface.
* `FieldTheoryResults.SurgeryHQFT.loopBox`: the boxes, in space.

## Main results

* `FieldTheoryResults.SurgeryHQFT.isBoxEmbedding_ofSpace_loopBox`: the boxes are box embeddings.
-/

open Set Function Manifold RibbonGraphB DefectTQFT SkeinStructure.GraphBasis
open scoped Manifold ContDiff Topology

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

/-- The model surfaces are connected, so any of their points is one base point per component. -/
theorem existsUnique_model_basepoint (g : ℕ) (p : (Model.surface g).carrier)
    (m : (Model.surface g).carrier) :
    ∃! q, q ∈ ({p} : Set (Model.surface g).carrier) ∧ q ∈ connectedComponent m := by
  refine ⟨p, ⟨rfl, ?_⟩, fun q hq => hq.1⟩
  rw [PreconnectedSpace.connectedComponent_eq_univ]
  trivial

/-- The standard handlebody of genus `g` over a point, with a base point on its surface. -/
def modelBare (g : ℕ) (p : (Model.surface g).carrier) :
    HQFT.XCobordism.{0} PUnit.{1} PUnit.unit 2 :=
  haveI : IsEmpty (BordismB.ClosedOrientedManifold.empty 2).carrier :=
    inferInstanceAs (IsEmpty Empty)
  bareOfBordism (Model.bordism g) {p} (existsUnique_model_basepoint g p)

/-- Over the flat part the points below the sheets are inside. -/
theorem mem_openSolid_of_flat {g : ℕ} {p : ℝ × ℝ × ℝ} (hf : (p.1, p.2.1) ∈ Model.flat g)
    (hz : |p.2.2| < sheetHeight g) : p ∈ Model.openSolid g := by
  show _ < Canon.HandlebodyProfile.rounded g (Skein.ofCoords3 p)
  rw [Canon.HandlebodyProfile.rounded, Skein.ofCoords3_apply,
    Canon.HandlebodyProfile.profile_congr (q' := !₂[p.1, p.2.1, 0]) (by simp) (by simp)]
  simp only [Matrix.cons_val]
  have h := sheetProfile_of_mem_flat g hf
  rw [sheetProfile] at h
  have h' := pow_lt_pow_left₀ hz (abs_nonneg _) two_ne_zero
  rw [sq_abs] at h'
  linarith

/-- The points inside are interior points of the handlebody. -/
theorem isInteriorPoint_ofSpace {g : ℕ} {p : ℝ × ℝ × ℝ} (hp : p ∈ Model.openSolid g) :
    (𝓡∂ (2 + 1)).IsInteriorPoint (Model.ofSpace g p) := by
  have h := Model.isLocalDiffeomorphAt_toSpace g hp
  refine Manifold.isInteriorPoint_of_nhds_le_map
    ((Model.contMDiff_toSpace g _).of_le (by simp)) ?_ ?_
  · rw [← IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe h (by simp)]
    exact (IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv h (by simp)).bijective
  · obtain ⟨Φ, hx, he⟩ := h
    refine le_of_eq ?_
    rw [Filter.map_congr (he.eventuallyEq_of_mem (Φ.open_source.mem_nhds hx)), he hx]
    exact (Φ.toOpenPartialHomeomorph.map_nhds_eq hx).symm

/-- The box with radius the scale at `a + b u`, angle `c + d t` and height proportional to `z`. -/
def loopBox (g : ℕ) (a b c d : ℝ) (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (3 + loopScale g (a + b * q.1) * Real.cos (c + d * q.2.1),
    loopScale g (a + b * q.1) * Real.sin (c + d * q.2.1), sheetHeight g / 2 * q.2.2)

/-- The boxes are smooth. -/
theorem contDiff_loopBox (g : ℕ) (a b c d : ℝ) : ContDiff ℝ ∞ (loopBox g a b c d) := by
  have := contDiff_loopScale g
  unfold loopBox
  fun_prop

/-- The place of a box in the plane. -/
theorem planeCoord_loopBox (g : ℕ) (a b c d : ℝ) (q : ℝ × ℝ × ℝ) :
    planeCoord ((loopBox g a b c d q).1, (loopBox g a b c d q).2.1) =
      (loopScale g (a + b * q.1) : ℂ) * Complex.exp (((c + d * q.2.1 : ℝ) : ℂ) * Complex.I) := by
  apply Complex.ext <;>
    simp [planeCoord, loopBox, Complex.exp_re, Complex.exp_im]

/-- The boxes are positively oriented. -/
theorem det3_loopBox {g : ℕ} {a b c d : ℝ} {q : ℝ × ℝ × ℝ} (hb : 0 < b) (hd : 0 < d)
    (hq : 0 < loopScale g (a + b * q.1)) :
    0 < det3 (fderiv ℝ (loopBox g a b c d) q (1, 0, 0))
      (fderiv ℝ (loopBox g a b c d) q (0, 1, 0))
      (fderiv ℝ (loopBox g a b c d) q (0, 0, 1)) := by
  have hv : HasFDerivAt (fun q : ℝ × ℝ × ℝ => a + b * q.1)
      (b • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) q :=
    (hasFDerivAt_fst.const_mul b).const_add a
  have hr : HasFDerivAt (fun q : ℝ × ℝ × ℝ => loopScale g (a + b * q.1))
      (deriv (loopScale g) (a + b * q.1) • b • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) q :=
    (((contDiff_loopScale g).differentiable (by simp)).differentiableAt.hasDerivAt
      ).comp_hasFDerivAt q hv
  have hθ : HasFDerivAt (fun q : ℝ × ℝ × ℝ => c + d * q.2.1)
      (d • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) q :=
    (hasFDerivAt_snd.fst.const_mul d).const_add c
  have hh : HasFDerivAt (fun q : ℝ × ℝ × ℝ => sheetHeight g / 2 * q.2.2)
      ((sheetHeight g / 2) • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) q :=
    (hasFDerivAt_snd (𝕜 := ℝ) (p := q)).snd.const_mul _
  have hf : fderiv ℝ (loopBox g a b c d) q = _ :=
    (((hr.mul hθ.cos).const_add 3).prodMk ((hr.mul hθ.sin).prodMk hh)).fderiv
  rw [hf]
  simp only [ContinuousLinearMap.prod_apply, add_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_comp,
    Function.comp_apply, smul_eq_mul, det3]
  have hdr := deriv_loopScale_pos g (a + b * q.1)
  have hH := sheetHeight_pos g
  have := Real.cos_sq_add_sin_sq (c + d * q.2.1)
  calc (0 : ℝ) < loopScale g (a + b * q.1) * deriv (loopScale g) (a + b * q.1) * b * d *
        (sheetHeight g / 2) := by positivity
    _ = _ := by
      linear_combination (-(loopScale g (a + b * q.1) * deriv (loopScale g) (a + b * q.1) * b *
        d * (sheetHeight g / 2))) * this

/-- Two boxes meet exactly where the scales, the angles up to turns and the heights agree. -/
theorem loopBox_eq_iff {g : ℕ} {a b c d a' b' c' d' : ℝ} {p q : ℝ × ℝ × ℝ}
    (hp : 0 < loopScale g (a + b * p.1)) (hq : 0 < loopScale g (a' + b' * q.1)) :
    loopBox g a b c d p = loopBox g a' b' c' d' q ↔
      a + b * p.1 = a' + b' * q.1 ∧ p.2.2 = q.2.2 ∧
        ∃ m : ℤ, c + d * p.2.1 = c' + d' * q.2.1 + m * (2 * Real.pi) := by
  constructor
  · intro h
    simp only [loopBox, Prod.mk.injEq, add_right_inj] at h
    obtain ⟨h₁, h₂, h₃⟩ := h
    have hc : Braid.ClosedBraid.cyl (loopScale g (a + b * p.1), (0 : ℝ)) (c + d * p.2.1) =
        Braid.ClosedBraid.cyl (loopScale g (a' + b' * q.1), (0 : ℝ)) (c' + d' * q.2.1) := by
      ext i
      fin_cases i <;> simp [Braid.ClosedBraid.cyl, h₁, h₂]
    obtain ⟨e₁, m, hm⟩ := Braid.ClosedBraid.cyl_eq_cyl hp hq hc
    exact ⟨(strictMono_loopScale g).injective (congrArg Prod.fst e₁),
      mul_left_cancel₀ (half_pos (sheetHeight_pos g)).ne' h₃, m, by linarith⟩
  · rintro ⟨h₁, h₂, m, h₃⟩
    simp only [loopBox, h₁, h₂, h₃, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-- **The boxes are box embeddings** when their squares lie over the flat part and they turn by
less than a full turn. -/
theorem isBoxEmbedding_ofSpace_loopBox {g : ℕ} (p₀ : (Model.surface g).carrier) {a b c d : ℝ}
    (hb : 0 < b) (hd : 0 < d) (hd' : d * (6 / 5) ≤ 2 * Real.pi)
    (hbox : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, 0 < loopScale g (a + b * u) ∧
      planePoint ((loopScale g (a + b * u) : ℂ) *
        Complex.exp (((c + d * t : ℝ) : ℂ) * Complex.I)) ∈ Model.flat g) :
    IsBoxEmbedding (modelBare g p₀).toCobordism (Model.ofSpace g ∘ loopBox g a b c d) := by
  let U : Set (ℝ × ℝ × ℝ) := (univ ×ˢ Ioo (-1 / 10) (11 / 10) ×ˢ univ) ∩
    {q | 0 < loopScale g (a + b * q.1)} ∩ loopBox g a b c d ⁻¹' Model.openSolid g
  refine ⟨U, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((isOpen_univ.prod (isOpen_Ioo.prod isOpen_univ)).inter (isOpen_lt continuous_const
      ((contDiff_loopScale g).continuous.comp (continuous_const.add
        (continuous_const.mul continuous_fst))))).inter
      ((Model.isOpen_openSolid g).preimage (contDiff_loopBox g a b c d).continuous)
  · rintro ⟨u, t, z⟩ ⟨hu, ht, hz⟩
    obtain ⟨hpos, hflat⟩ := hbox u hu t ht
    refine ⟨⟨⟨trivial, ⟨by linarith [ht.1], by linarith [ht.2]⟩, trivial⟩, hpos⟩,
      mem_openSolid_of_flat ?_ ?_⟩
    · rw [← planePoint_planeCoord ((loopBox g a b c d (u, t, z)).1,
        (loopBox g a b c d (u, t, z)).2.1), planeCoord_loopBox]
      exact hflat
    · have hH := sheetHeight_pos g
      show |sheetHeight g / 2 * z| < sheetHeight g
      rw [abs_mul, abs_of_pos (half_pos hH)]
      nlinarith [abs_le.2 ⟨hz.1, hz.2⟩]
  · exact ((Model.contMDiffOn_ofSpace g).comp
      ((contDiff_loopBox g a b c d).contMDiff.contMDiffOn) fun q hq => hq.2)
  · rintro p ⟨⟨⟨-, hpt, -⟩, hp⟩, hps⟩ q ⟨⟨⟨-, hqt, -⟩, hq⟩, hqs⟩ h
    have h' := congrArg (Model.toSpace g) h
    change Model.toSpace g (Model.ofSpace g (loopBox g a b c d p)) =
      Model.toSpace g (Model.ofSpace g (loopBox g a b c d q)) at h'
    rw [Model.toSpace_ofSpace g (Model.openSolid_subset_solid g hps),
      Model.toSpace_ofSpace g (Model.openSolid_subset_solid g hqs)] at h'
    obtain ⟨e₁, e₂, m, e₃⟩ := (loopBox_eq_iff hp hq).1 h'
    have hpi := Real.pi_pos
    obtain ⟨hpt₁, hpt₂⟩ := hpt
    obtain ⟨hqt₁, hqt₂⟩ := hqt
    have hm : m = 0 := by
      have hlt : (m : ℝ) < 1 := by nlinarith
      have hgt : (-1 : ℝ) < m := by nlinarith
      have hlt' : m < 1 := by exact_mod_cast hlt
      have hgt' : -1 < m := by exact_mod_cast hgt
      omega
    subst hm
    exact Prod.ext (mul_left_cancel₀ hb.ne' (by linarith))
      (Prod.ext (mul_left_cancel₀ hd.ne' (by push_cast at e₃; linarith)) e₂)
  · exact fun q hq => isInteriorPoint_ofSpace hq.2
  · intro q hq
    have hdiff : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (loopBox g a b c d) q :=
      ((contDiff_loopBox g a b c d).differentiable (by simp) q).mdifferentiableAt
    have hof : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (Model.ofSpace g)
        (loopBox g a b c d q) :=
      ((Model.contMDiffOn_ofSpace g).contMDiffAt
        ((Model.isOpen_openSolid g).mem_nhds hq.2)).mdifferentiableAt (by simp)
    have h := (Model.preservesAt_ofSpace g hq.2).comp
      (preservesAt_space_of_det3_pos (det3_loopBox (c := c) hb hd hq.1.2)) hof hdiff
    show Manifold.Orientation.PreservesAt _
      (SphereCobordism.ofOrientation (Model.bordism g).orientation).toOrientation _ q
    rw [SphereCobordism.toOrientation_ofOrientation]
    exact h

end FieldTheoryResults.SurgeryHQFT

end
