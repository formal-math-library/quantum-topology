/-
Lifted graphs moved by compactly supported diffeomorphisms of space.
-/
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Proofs.Present.Drawing
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Tube
import Canon.Lemmas.Knot.SmoothIsotopyExtension
import Canon.Lemmas.Knot.StereographicOrientation
import Canon.Lemmas.Knot.StereoIsotopy
import Canon.Lemmas.Knot.TubeTransfer
import Canon.Lemmas.Manifold.DiscTheoremBalls
import Canon.Lemmas.Manifold.SmoothDomain

/-!
# Lifted graphs moved by diffeomorphisms of space

An orientation preserving embedding of space into itself agrees on any bounded set with a
diffeomorphism of compact support, and such a diffeomorphism, extended to the sphere, carries the
lift of a thickened graph along a surgery map to another one.

## Main results

* `FieldTheoryResults.SurgeryHQFT.exists_compactlySupported_eqOn`: the diffeomorphism of compact support.
* `FieldTheoryResults.SurgeryHQFT.GraphLift.moved`: the moved lift.
-/

open Set Filter Topology Function Metric CategoryTheory TensorCat DefectTQFT HQFT
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- An embedding of space with positive Jacobian agrees on a ball about the origin with a
compactly supported diffeomorphism, which preserves the orientation. -/
theorem exists_compactlySupported_eqOn {J : E3 → E3} (hJ : ContDiff ℝ ∞ J) (hinj : Injective J)
    (hdet : ∀ x, 0 < (fderiv ℝ J x).det) (R : ℝ) :
    ∃ (D : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3) (K : Set E3), IsCompact K ∧ (∀ x, x ∉ K → D x = x) ∧
      (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3) D ∧
      EqOn D J (closedBall 0 R) := by
  set r := max R 1
  have hr : 0 < r := one_pos.trans_le (le_max_right _ _)
  have key : ∀ f : E3 → E3, ContDiff ℝ ∞ f → Injective f → (∀ x, 0 < (fderiv ℝ f x).det) →
      ∃ (g : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3) (K : Set E3), IsCompact K ∧ (∀ x, x ∉ K → g x = x) ∧
        (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3) g ∧
        ∀ v ∈ closedBall (0 : E3) 1, g v = f v := by
    intro f hf hfi hfd
    obtain ⟨g, C, hC, hCg, hg⟩ := Manifold.exists_compactlySupported_diffeomorph_eqOn_ball
      isOpen_univ (subset_univ _) hf.contDiffOn hfi.injOn
      (fun x _ =>
        (LinearMap.equivOfDetNeZero (fderiv ℝ f x).toLinearMap (hfd x).ne').bijective) (hfd 0)
    obtain ⟨g', hg'o, hg'e, hg'C⟩ := Manifold.exists_diffeomorph_extend_ball (i := id)
      (Diffeomorph.refl (𝓡 3) E3 ∞).isLocalDiffeomorph injective_id g hC hCg
    exact ⟨g', C, hC, fun x hx => hg'C x (by simpa using hx), hg'o _,
      fun v hv => (hg'e v).trans (hg v hv)⟩
  have hscale : ∀ x : E3, fderiv ℝ (fun v : E3 => r • v) x = r • ContinuousLinearMap.id ℝ E3 :=
    fun x => ((hasFDerivAt_id x).const_smul r).fderiv
  obtain ⟨g, Kg, hKg, hgK, hgo, hg⟩ := key (fun v => J (r • v))
    (hJ.comp (contDiff_id.const_smul r)) (hinj.comp (smul_right_injective E3 hr.ne'))
    fun x => by
      rw [fderiv_comp_smul]
      simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul,
        LinearMap.det_smul]
      exact mul_pos (pow_pos hr _) (hdet _)
  obtain ⟨h, Kh, hKh, hhK, hho, hh⟩ := key (fun v => r • v) (contDiff_id.const_smul r)
    (smul_right_injective E3 hr.ne') fun x => by
      rw [hscale]
      simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul,
        ContinuousLinearMap.coe_id, LinearMap.det_smul, LinearMap.det_id, mul_one]
      exact pow_pos hr _
  have hhs : ∀ x, x ∉ Kh → h.symm x = x := fun x hx => by
    nth_rewrite 1 [← hhK x hx]
    exact h.symm_apply_apply x
  refine ⟨h.symm.trans g, Kg ∪ Kh, hKg.union hKh, fun x hx => ?_,
    hgo.comp (hho.of_inverse h.apply_symm_apply (h.contMDiff.mdifferentiable (by simp))
      (h.symm.contMDiff.mdifferentiable (by simp)))
      (g.contMDiff.mdifferentiable (by simp)) (h.symm.contMDiff.mdifferentiable (by simp)),
    fun x hx => ?_⟩
  · simp only [mem_union, not_or] at hx
    rw [Diffeomorph.coe_trans, comp_apply, hhs x hx.2, hgK x hx.1]
  · have hv : r⁻¹ • x ∈ closedBall (0 : E3) 1 := by
      rw [mem_closedBall_zero_iff] at hx ⊢
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_le_iff₀ hr, mul_one]
      exact hx.trans (le_max_left _ _)
    show g (h.symm x) = J x
    have hx' : h.symm x = r⁻¹ • x := by
      apply h.injective
      show h (h.symm x) = h (r⁻¹ • x)
      rw [h.apply_symm_apply, hh _ hv, smul_inv_smul₀ hr.ne']
    rw [hx', hg _ hv, smul_inv_smul₀ hr.ne']

/-- The extension to the sphere of a compactly supported orientation preserving diffeomorphism
preserves the orientation. -/
theorem preserves_stereoExtendDiffeo {ψ : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3} {K : Set E3} (hK : IsCompact K)
    (hψK : ∀ x, x ∉ K → ψ x = x)
    (hψ : (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3) ψ) :
    (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3)
      (Knot.stereoExtendDiffeo ψ hK hψK) := by
  refine Manifold.Orientation.preserves_iff_forall_preservesAt.2 fun y => ?_
  set Φ := Knot.stereoExtendDiffeo ψ hK hψK
  rcases Knot.eq_spherePole_or_exists_stereoInv y with rfl | ⟨x, rfl⟩
  · refine ((Manifold.sphereOrientation 3).preservesAt_id _).congr_of_eventuallyEq ?_
    filter_upwards [(hK.image Knot.contMDiff_stereoInv.continuous).isClosed.isOpen_compl.mem_nhds
      (by rintro ⟨x, -, e⟩; exact Knot.stereoInv_ne_spherePole x e :
        Knot.spherePole ∈ (Knot.stereoInv '' K)ᶜ)] with z hz
    exact (Knot.stereoExtend_of_notMem hψK hz).symm
  · refine Manifold.Orientation.PreservesAt.of_comp_right (ψ := Φ) (j := Knot.stereoInv)
      (Knot.preserves_stereoInv x) ?_ (Φ.mdifferentiable (by simp) _)
      (Knot.contMDiff_stereoInv.mdifferentiable (by simp) _)
    have e : (Φ : _ → _) ∘ Knot.stereoInv = Knot.stereoInv ∘ ψ :=
      funext fun z => Knot.stereoExtend_stereoInv _ z
    rw [e]
    exact (Knot.preserves_stereoInv (ψ x)).comp (hψ x)
      (Knot.contMDiff_stereoInv.mdifferentiable (by simp) _) (ψ.mdifferentiable (by simp) _)

/-- A map carried to a space box by an orientation preserving diffeomorphism is one. -/
theorem IsSpaceBox.comp {e : ℝ × ℝ × ℝ → E3} (he : IsSpaceBox e) {ψ : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3}
    (hψ : (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3) ψ) :
    IsSpaceBox (ψ ∘ e) := by
  obtain ⟨U, hU, hbox, hs, hi, ho⟩ := he
  refine ⟨U, hU, hbox, (contMDiff_iff_contDiff.1 ψ.contMDiff).comp_contDiffOn hs,
    fun p hp q hq h => hi hp hq (ψ.injective h), fun p hp => ?_⟩
  exact (hψ (e p)).comp (ho p hp) (ψ.mdifferentiable (by simp) _)
    ((hs.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)).mdifferentiableAt

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {P : Filling S φ}

/-- The lift moved by a compactly supported orientation preserving diffeomorphism of space: link,
tube and boxes are carried along, the surgery map is preceded by the inverse. -/
def GraphLift.moved (Q : GraphLift P) (ψ : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3) {K : Set E3} (hK : IsCompact K)
    (hψK : ∀ x, x ∉ K → ψ x = x)
    (hψ : (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3) ψ) :
    GraphLift P where
  components := Q.components
  link := Q.link.mapDiffeo ψ
  tube := (Q.tube.mapDiffeo (Knot.stereoExtendDiffeo ψ hK hψK)).copy _ fun i t =>
    (Knot.stereoExtend_stereoInv ψ (Q.link i t)).symm
  surgery := Q.surgery ∘ (Knot.stereoExtendDiffeo ψ hK hψK).symm
  isSurgeryMap :=
    DefectTQFT.SurgeryHQFT.OpenBook.isSurgeryMap_comp_symm Q.isSurgeryMap _
      (preserves_stereoExtendDiffeo hK hψK hψ).diffeomorph_symm
      (preserves_stereoExtendDiffeo hK hψK hψ) _ fun _ _ => rfl
  coupon c := ψ ∘ Q.coupon c
  arc a := ψ ∘ Q.arc a
  isSpaceBox_coupon c := (Q.isSpaceBox_coupon c).comp hψ
  isSpaceBox_arc a := (Q.isSpaceBox_arc a).comp hψ
  coupon_eq c := (Q.coupon_eq c).mono fun q hq =>
    ⟨fun i t e => hq.1 i t (ψ.injective e), hq.2.trans (congrArg Q.surgery (by
      rw [comp_apply, ← Knot.stereoExtend_stereoInv ψ, ← Knot.stereoExtendDiffeo_apply ψ hK hψK,
        Diffeomorph.symm_apply_apply]))⟩
  arc_eq a := (Q.arc_eq a).mono fun q hq =>
    ⟨fun i t e => hq.1 i t (ψ.injective e), hq.2.trans (congrArg Q.surgery (by
      rw [comp_apply, ← Knot.stereoExtend_stereoInv ψ, ← Knot.stereoExtendDiffeo_apply ψ hK hψK,
        Diffeomorph.symm_apply_apply]))⟩

end FieldTheoryResults.SurgeryHQFT

end
