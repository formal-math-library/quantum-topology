/-
The vertical ribbons in the parameters of the product cylinder.
-/
import Canon.Lemmas.DGGPR.LawsHold.Ribbons
import Canon.DGGPR.Proofs.Spanning.Compression.CylinderModel
import Canon.Lemmas.CGP.CylinderPoint
import Canon.Lemmas.DGGPR.PlainCobordism
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Vertical ribbons in the product cylinder

The change of time between the product with the surface first and the cylinder increases with a
positive derivative, so the vertical ribbons over the marked points are the same in both
parameters.

## Main definitions

* `DGGPR.Spanning.swapPoint`.

## Main results

* `DGGPR.Spanning.verticalFigure_swapPoint`.
-/

open scoped Manifold ContDiff Topology
open Set BordismB CategoryTheory MonoidalCategory

noncomputable section

universe v u

namespace DGGPR.Spanning

variable (F : ClosedOrientedManifold 2)

/-- The point at time `t` over `x`, the time of the product with the surface first. -/
def swapPoint (t : ℝ) (x : F.carrier) : (cylinder F).carrier :=
  cylinderSwap F (x, projIcc 0 1 zero_le_one t)

/-- The time of the cylinder at a time of the product. -/
def swapTime (t : ℝ) : ℝ :=
  (intervalReparam.symm (projIcc 0 1 zero_le_one t) : Icc (0 : ℝ) 1)

theorem swapPoint_eq (t : ℝ) (x : F.carrier) :
    swapPoint F t x = CGP.cylinderPoint F (swapTime t) x := by
  rw [swapPoint, cylinderSwap_apply, CGP.cylinderPoint, swapTime, projIcc_val]

theorem swapTime_zero : swapTime 0 = 0 := by
  have h0 : Manifold.halfLineCoord (0 : EuclideanHalfSpace 1) = 0 := rfl
  have h := exists_intervalReparam.choose_spec.2.1 0 (by rw [h0]; norm_num)
  rw [h0, collarProfile, zero_div, projIcc_left] at h
  have e : intervalReparam ⟨0, left_mem_Icc.2 zero_le_one⟩ = ⟨0, left_mem_Icc.2 zero_le_one⟩ :=
    h.trans (Subtype.ext (Canon.Manifold.collarProfile_of_le (by norm_num)))
  rw [swapTime, projIcc_left]
  exact congrArg Subtype.val (intervalReparam.symm_apply_eq.2 e.symm)

theorem swapTime_one : swapTime 1 = 1 := by
  have h0 : Manifold.halfLineCoord (0 : EuclideanHalfSpace 1) = 0 := rfl
  have h := exists_intervalReparam.choose_spec.2.2 0 (by rw [h0]; norm_num)
  rw [h0, collarProfile, zero_div, sub_zero, projIcc_right] at h
  have e : intervalReparam ⟨1, right_mem_Icc.2 zero_le_one⟩ = ⟨1, right_mem_Icc.2 zero_le_one⟩ :=
    h.trans (Subtype.ext (by
      show (1 : ℝ) - Canon.Manifold.collarProfile (0 : ℝ) = 1
      rw [Canon.Manifold.collarProfile_of_le (by norm_num), sub_zero]))
  rw [swapTime, projIcc_right]
  exact congrArg Subtype.val (intervalReparam.symm_apply_eq.2 e.symm)

theorem continuous_swapTime : Continuous swapTime :=
  continuous_subtype_val.comp (intervalReparam.symm.continuous.comp continuous_projIcc)

theorem strictMonoOn_swapTime : StrictMonoOn swapTime (Icc 0 1) := by
  refine continuous_swapTime.continuousOn.strictMonoOn_of_injOn_Icc zero_le_one
    (by rw [swapTime_zero, swapTime_one]; exact zero_le_one) fun a ha b hb h => ?_
  have h' := intervalReparam.symm.injective (Subtype.ext h)
  rw [projIcc_of_mem _ ha, projIcc_of_mem _ hb] at h'
  exact congrArg Subtype.val h'

theorem mem_Ioo_swapTime {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : swapTime t ∈ Ioo (0 : ℝ) 1 :=
  ⟨swapTime_zero.symm.le.trans_lt (strictMonoOn_swapTime (left_mem_Icc.2 zero_le_one)
      (Ioo_subset_Icc_self ht) ht.1),
    (strictMonoOn_swapTime (Ioo_subset_Icc_self ht) (right_mem_Icc.2 zero_le_one) ht.2).trans_le
      swapTime_one.le⟩

theorem image_swapTime : swapTime '' Ioo 0 1 = Ioo 0 1 := by
  refine Subset.antisymm (image_subset_iff.2 fun t ht => mem_Ioo_swapTime ht) fun s hs => ?_
  obtain ⟨t, ht, rfl⟩ := intermediate_value_Ioo zero_le_one continuous_swapTime.continuousOn
    (by rwa [swapTime_zero, swapTime_one] : s ∈ Ioo (swapTime 0) (swapTime 1))
  exact mem_image_of_mem _ ht

theorem hasDerivAt_swapTime {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∃ d > (0 : ℝ), HasDerivAt swapTime d t := by
  have hm : ∀ k : Icc (0 : ℝ) 1 ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ Icc (0 : ℝ) 1, ∀ s ∈ Ioo (0 : ℝ) 1,
      DifferentiableAt ℝ (fun r => (k (projIcc 0 1 zero_le_one r) : ℝ)) s := fun k s hs =>
    mdifferentiableAt_iff_differentiableAt.1
      (((contMDiff_subtypeVal_Icc.comp k.contMDiff).comp_contMDiffOn
        contMDiffOn_projIcc).contMDiffAt (Icc_mem_nhds hs.1 hs.2)
          |>.mdifferentiableAt (n := ∞) (by simp))
  have hf : DifferentiableAt ℝ swapTime t := hm intervalReparam.symm t ht
  have hg := hm intervalReparam _ (mem_Ioo_swapTime ht)
  have hid : (fun r => (intervalReparam (projIcc 0 1 zero_le_one r) : ℝ)) ∘ swapTime =ᶠ[𝓝 t]
      id := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    simp only [Function.comp_apply, swapTime, projIcc_val, Diffeomorph.apply_symm_apply,
      projIcc_of_mem _ hs, id]
  have h1 := (hg.hasDerivAt.comp t hf.hasDerivAt).deriv
  rw [hid.deriv_eq, deriv_id] at h1
  refine ⟨_, lt_of_le_of_ne ?_ fun h0 => ?_, hf.hasDerivAt⟩
  · rw [← derivWithin_of_isOpen isOpen_Ioo ht]
    exact (strictMonoOn_swapTime.monotoneOn.mono Ioo_subset_Icc_self).derivWithin_nonneg
  · rw [← h0, mul_zero] at h1
    exact one_ne_zero h1

theorem mdifferentiableAt_swapPoint {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (x : F.carrier) :
    MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) (fun q => swapPoint F q.1 q.2) (t, x) :=
  ((cylinderSwap F).mdifferentiable (by simp) _).comp (t, x)
    (mdifferentiableAt_snd.prodMk
      (((contMDiffOn_projIcc (n := ∞)).contMDiffAt (Icc_mem_nhds ht.1 ht.2)).mdifferentiableAt
        (by simp) |>.comp (t, x) mdifferentiableAt_fst))

variable {F} {C : Type u} [Category.{v} C]

/-- The vertical ribbons in the time of the product are those of the cylinder. -/
theorem verticalFigure_swapPoint (S : DecoratedSurface C) :
    verticalFigure S (swapPoint S.surface) = verticalFigure S (CGP.cylinderPoint S.surface) := by
  refine Prod.ext ?_ rfl
  rw [verticalFigure_fst, verticalFigure_fst]
  have h := image_ribbonsOver (P := S.marks) (Ψ := fun q => swapPoint S.surface q.1 q.2)
    (Ψ' := fun q => CGP.cylinderPoint S.surface q.1 q.2) (j := id) (f := swapTime)
    (fun _ _ _ _ => mdifferentiableAt_id) (fun v hv => mdifferentiableAt_swapPoint S.surface hv)
    (fun v hv x => ((CGP.contMDiffOn_cylinderPoint S.surface).contMDiffAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨mem_Ioo_swapTime hv, mem_univ x⟩)).mdifferentiableAt
        (by simp))
    (fun v hv => hasDerivAt_swapTime hv) isOpen_Ioo fun v _ x => swapPoint_eq S.surface v x
  rw [image_swapTime] at h
  refine Eq.trans ?_ h
  exact (congrArg Prod.fst (BordismFigure.map_id_eq
    ((ribbonsOver (fun q => swapPoint S.surface q.1 q.2) S.marks (Ioo 0 1), ∅) :
      BordismFigure C (cylinder S.surface).carrier))).symm

end DGGPR.Spanning

end
