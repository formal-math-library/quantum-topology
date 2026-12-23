/-
Evaluations of surfaces with a spin structure and a p₁-structure.
-/
import Canon.Lemmas.Bordism.P1.Reverse
import Canon.Lemmas.Bordism.SpinP1.Forget
import Canon.Lemmas.SpinTQFT.Rigid.BentFrames
import Canon.Lemmas.SpinTQFT.Rigid.BordismGluing
import Canon.Lemmas.SpinTQFT.Rigid.CanonicalMaps

/-!
# Evaluations of spin surfaces with p₁-structure

The cylinder over a surface with both ends incoming is a bordism from the disjoint union of the
reversed surface and the surface.  On the reversed surface its p₁-structure is that of the surface
with the line turned around, and its spin structure may be taken to be the reversed one.

## Main results

* `BordismB.SpinP1Surface.exists_isEvaluation`: evaluations exist.
* `BordismB.SpinP1Surface.IsEvaluation.isPullback`,
  `BordismB.SpinP1Surface.IsEvaluation.isPullback_spin`: the structures at their ends.
-/

open Manifold Manifold.OrientedFrameBundle
open scoped Manifold ContDiff

noncomputable section

namespace BordismB.SpinP1Surface

variable {S : SpinP1Surface} {α : P1Lift (S.manifold.reverse.sum S.manifold).orientation 1}
  {σ : RigidSpinStructure (S.manifold.reverse.sum S.manifold).orientation}

/-- The p₁-structure at the end of an evaluation is that of the surface, and on its reversal that
with the line turned around. -/
theorem IsEvaluation.isPullback
    {W : SpinP1Bordism ⟨S.manifold.reverse.sum S.manifold, α, σ⟩ SpinP1Surface.empty}
    (h : S.IsEvaluation W) :
    (P1Lift.reverse S.p1Structure).IsPullback
      (M' := (S.manifold.reverse.sum S.manifold).carrier) Sum.inl α ∧
    S.p1Structure.IsPullback (M' := (S.manifold.reverse.sum S.manifold).carrier) Sum.inr α := by
  obtain ⟨β, q, h₀, h₁, h₂, h₃, hβ, hq, rfl⟩ := h
  obtain rfl : β = (P1Cobordism.cylinder S.toP1Surface).p1Structure :=
    P1Lift.ext_toFun (funext fun w => LinearMap.ext (hβ w))
  exact ⟨fun y u => (toFun_bendOut_inl S.toP1Surface y u).symm.trans ((h₀ (Sum.inl y) u).trans
      (congrArg (fun v => α.toFun (Sum.inl y) (u.1, v))
        (mfderiv_inl_apply (E := EuclideanSpace ℝ (Fin 2)) y u.2).symm)),
    fun y u => (toFun_bendOut_inr S.toP1Surface y u).symm.trans ((h₀ (Sum.inr y) u).trans
      (congrArg (fun v => α.toFun (Sum.inr y) (u.1, v))
        (mfderiv_inr_apply (E := EuclideanSpace ℝ (Fin 2)) y u.2).symm))⟩

/-- The spin structure at the second end of an evaluation is that of the surface. -/
theorem IsEvaluation.isPullback_spin
    {W : SpinP1Bordism ⟨S.manifold.reverse.sum S.manifold, α, σ⟩ SpinP1Surface.empty}
    (h : S.IsEvaluation W) : S.spin.IsPullback
      (M' := (S.manifold.reverse.sum S.manifold).carrier) Sum.inr σ Set.univ := by
  obtain ⟨β, q, h₀, h₁, h₂, h₃, hβ, hq, rfl⟩ := h
  have hd : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) 1 (cylinder S.manifold).bendOut.inCollar :=
    (cylinder S.manifold).bendOut.isLocalDiffeomorph_inCollar.contMDiff.of_le (by simp)
  let hr := Orientation.preserves_inr S.manifold.reverse.orientation S.manifold.orientation
  have e : RigidSpinStructure.comap hr ContMDiff.inr σ = S.spin := by
    refine RigidSpinStructure.transport_injective (PathTransport.ext' fun γ => ?_)
    obtain ⟨_, _, γ₁, hγ₁, e₁⟩ := h₂ _ _ (γ.map (push hr ContMDiff.inr).continuous)
    obtain ⟨_, _, γ₂, hγ₂, e₂⟩ := hq.isSpinRestriction_inCollar _ _ γ
    exact e₁.symm.trans ((q.transport.toFun_congr γ₁ γ₂ fun t =>
      (hγ₁ t).eq ((hγ₂ t).elimCollar_inr hd)).trans e₂)
  exact e ▸ RigidSpinStructure.isPullback_comap _ _ _

/-- Over the disjoint union of the reversed surface and the surface there is an evaluation. -/
theorem exists_isEvaluation
    (h : SpinP1Surface.IsSum ⟨S.manifold.reverse, S.p1Structure.reverse, reverseSpin S.spin⟩ S
      σ α) : ∃ W, S.IsEvaluation (α := α) (σ := σ) W := by
  have : IsEmpty SpinP1Surface.empty.manifold.carrier := ExtendedSurface.isEmpty_surface_empty
  obtain ⟨q, hq⟩ := exists_isBentProduct S.spin
  have hd := (cylinder S.manifold).bendOut.isLocalDiffeomorph_inCollar
  refine ⟨_, (P1Cobordism.cylinder S.toP1Surface).p1Structure, q, ?_, fun y => isEmptyElim y,
    IsSpinRestriction.elimCollar (hd.contMDiff.of_le (by simp))
      (congrArg RigidSpinStructure.transport (RigidSpinStructure.IsPullback.comap_eq _ _ h.1.1))
      (congrArg RigidSpinStructure.transport (RigidSpinStructure.IsPullback.comap_eq _ _ h.1.2))
      hq.isSpinRestriction_outCollar hq.1.isSpinRestriction_inCollar,
    fun p _ _ => isEmptyElim p.1.1, fun _ _ => rfl, hq.1, rfl⟩
  rintro (y | y) u
  · exact (toFun_bendOut_inl S.toP1Surface y u).trans ((h.2.1 y u).trans
      (congrArg (fun v => α.toFun (Sum.inl y) (u.1, v))
        (mfderiv_inl_apply (E := EuclideanSpace ℝ (Fin 2)) y u.2)))
  · exact (toFun_bendOut_inr S.toP1Surface y u).trans ((h.2.2 y u).trans
      (congrArg (fun v => α.toFun (Sum.inr y) (u.1, v))
        (mfderiv_inr_apply (E := EuclideanSpace ℝ (Fin 2)) y u.2)))

end BordismB.SpinP1Surface
