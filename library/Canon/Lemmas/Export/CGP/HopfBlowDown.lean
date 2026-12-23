import Canon.Export.CGP.SurgeryData
import Canon.Lemmas.Export.CGP.SphereGluing.Moves
import Canon.Lemmas.CGP.EmptyLink
import Canon.Lemmas.Kirby.FennRourkeWitness
import Canon.Lemmas.Kirby.HopfLinking

/-!
# Surgery maps of a Hopf link with linking number `-1`

The Hopf link with the second circle reversed and framings `1, 0` blows down to the second circle
framed `-1`, and this to the empty link; the surgery maps follow from the identity.

## Main results

* `Export.exists_isSurgeryAlong_reversedCircle`, `Export.exists_isSurgeryAlong_reversedHopf`.
-/

open Metric Set
open scoped Manifold ContDiff

noncomputable section

namespace Export

/-- The Hopf link with linking number `-1`, framed `1` and `0`. -/
def reversedHopf : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2 :=
  ⟨Kirby.complexHopf.reorient ![false, true], ![1, 0]⟩

/-- The second circle of the reversed Hopf link, framed `-1`. -/
def reversedCircle : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 :=
  ⟨(Kirby.complexHopf.reorient ![false, true]).component 1, fun _ => -1⟩

/-- The isometry `(x₀, x₁, x₂, x₃) ↦ (x₀, -x₁, x₂, -x₃)`. -/
def conjBothIsometry : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (Kirby.conjSecond.trans Manifold.swapPairs).trans (Kirby.conjSecond.trans Manifold.swapPairs)

/-- The exchange of the pairs followed by the conjugation of both coordinates. -/
def toFirstCircle : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  Kirby.swapDiffeomorph.trans
    { toEquiv := Manifold.sphereEquiv conjBothIsometry
      contMDiff_toFun :=
        haveI := Manifold.fact_finrank_euclideanSpace_succ 3
        (Manifold.contMDiff_sphereEquiv (n := 3) conjBothIsometry).of_le le_top
      contMDiff_invFun :=
        haveI := Manifold.fact_finrank_euclideanSpace_succ 3
        (Manifold.contMDiff_sphereEquiv (n := 3) conjBothIsometry.symm).of_le le_top }

/-- The conjugation of both coordinates preserves the orientation. -/
theorem preserves_conjBoth : (Manifold.sphereOrientation 3).Preserves
    (Manifold.sphereOrientation 3) (Manifold.sphereEquiv conjBothIsometry) := by
  refine (Manifold.preserves_sphereEquiv_iff 3 conjBothIsometry).2 ?_
  have h : (conjBothIsometry.toLinearEquiv :
      EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) =
      ((Kirby.conjSecond.trans Manifold.swapPairs).toLinearEquiv :
        EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)).comp
      ((Kirby.conjSecond.trans Manifold.swapPairs).toLinearEquiv :
        EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) := rfl
  rw [h, LinearMap.det_comp]
  exact mul_self_pos.2 (LinearEquiv.isUnit_det' _).ne_zero

/-- The composite preserves the orientation. -/
theorem preserves_toFirstCircle : (Manifold.sphereOrientation 3).Preserves
    (Manifold.sphereOrientation 3) toFirstCircle := fun x =>
  have hd := toFirstCircle.contMDiff.mdifferentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  haveI := Manifold.fact_finrank_euclideanSpace_succ 3
  (preserves_conjBoth _).comp (Kirby.preserves_swapDiffeomorph x)
    ((Manifold.contMDiff_sphereEquiv (n := 3) conjBothIsometry).mdifferentiable (by simp) _)
    (Kirby.swapDiffeomorph.contMDiff.mdifferentiable (by simp) _)

/-- The components of the reversed Hopf link. -/
theorem coe_reversedHopf (t : ℝ) :
    (reversedHopf.toLink 0 t : EuclideanSpace ℝ (Fin 4)) = !₂[Real.cos t, Real.sin t, 0, 0] ∧
      (reversedHopf.toLink 1 t : EuclideanSpace ℝ (Fin 4)) =
        !₂[0, 0, Real.cos t, -Real.sin t] := by
  refine ⟨?_, ?_⟩
  · show (Kirby.complexHopf 0 (Knot.Link.flip false t) : EuclideanSpace ℝ (Fin 4)) = _
    rw [Kirby.coe_complexHopf_zero]
    simp [Knot.Link.flip]
  · show (Kirby.complexHopf 1 (Knot.Link.flip true t) : EuclideanSpace ℝ (Fin 4)) = _
    rw [Kirby.coe_complexHopf_one]
    simp [Knot.Link.flip]

/-- The linking number of the reversed Hopf link is `-1`. -/
theorem sphereLinkingNumber_reversedHopf : reversedHopf.toLink.sphereLinkingNumber 1 0 = -1 := by
  show (Kirby.complexHopf.reorient ![false, true]).sphereLinkingNumber 1 0 = -1
  rw [Knot.Link.sphereLinkingNumber_reorient, Kirby.sphereLinkingNumber_complexHopf']
  simp

/-- The 3-sphere is surgery on the second circle framed `-1`, through one full twist after the
move onto the first circle. -/
theorem exists_isSurgeryAlong_reversedCircle :
    ∃ Tb, IsSurgeryAlong reversedCircle Tb (Manifold.sphereOrientation 3)
      (fun y => Kirby.fullTwistSphere 1 (toFirstCircle y)) := by
  obtain ⟨T, hf, hg⟩ := SphereGluing.exists_isSurgeryMap_blowUp
    (a := reversedCircle) (b := ⟨CGP.emptyLink, finZeroElim⟩) (k := 0)
    (ι := ⟨finZeroElim, fun i => i.elim0⟩) (ψ := toFirstCircle)
    (by ext i; exact ⟨fun ⟨j, _⟩ => j.elim0, fun h => absurd (Subsingleton.elim (α := Fin 1) i 0) h⟩)
    (Or.inr rfl) preserves_toFirstCircle
    (fun t => by
      have e : (reversedCircle.toLink 0 t : EuclideanSpace ℝ (Fin 4)) =
          !₂[0, 0, Real.cos t, -Real.sin t] := (coe_reversedHopf t).2
      show conjBothIsometry (Manifold.swapPairs (reversedCircle.toLink 0 t :
        EuclideanSpace ℝ (Fin 4))) = _
      simp [e, conjBothIsometry, Kirby.conjSecond_apply, Manifold.swapPairs_apply])
    (fun i => i.elim0) (T := CGP.emptyTube) (fun i => i.elim0) CGP.isSurgeryMap_id_emptyTube
  exact ⟨T, hf, hg⟩

/-- The 3-sphere is surgery on the reversed Hopf link, through the twist about the first circle
followed by that of the second. -/
theorem exists_isSurgeryAlong_reversedHopf :
    ∃ Tb, IsSurgeryAlong reversedHopf Tb (Manifold.sphereOrientation 3)
      (fun y => Kirby.fullTwistSphere 1 (toFirstCircle (Kirby.fullTwistSphere (-1) y))) := by
  obtain ⟨Tb, hfb, hgb⟩ := exists_isSurgeryAlong_reversedCircle
  obtain ⟨T, hf, hg⟩ := SphereGluing.exists_isSurgeryMap_blowUp
    (a := reversedHopf) (b := reversedCircle) (k := 0) (ι := Kirby.finOneEmbedding 1)
    (ψ := Diffeomorph.refl _ _ _) (Kirby.range_finOneEmbedding (by decide)) (Or.inl rfl)
    (Manifold.Orientation.Preserves.id _) (fun t => (coe_reversedHopf t).1)
    (fun i => ⟨fun t => by
      show (reversedHopf.toLink 1 t : EuclideanSpace ℝ (Fin 4)) =
        Kirby.fullTwist (-1) (reversedHopf.toLink 1 t : EuclideanSpace ℝ (Fin 4))
      rw [(coe_reversedHopf t).2]
      exact (Kirby.fullTwist_of_eq_zero _ (by simp) (by simp)).symm, by
      show (-1 : ℤ) = 0 - 1 * reversedHopf.toLink.sphereLinkingNumber 1 0 ^ 2
      rw [sphereLinkingNumber_reversedHopf]
      norm_num⟩) (T := Tb) hfb hgb
  exact ⟨T, hf, hg⟩

end Export

end
