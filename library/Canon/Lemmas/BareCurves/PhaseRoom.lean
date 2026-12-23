/-
The orientation of the cotangent bundle of three-space.
-/
import Canon.KnotContact.CylindricalStructure
import Canon.Lemmas.BareCurves.PhaseBrane
import Canon.Lemmas.BareCurves.RoomOrientation

/-!
# The cotangent bundle of three-space as six-space

## Main results

* `BareCurves.exists_equiv_phaseRoom`: the map `phaseRoom` to six-space is a linear isomorphism.
* `BareCurves.preservesAt_phaseRoom`, `BareCurves.preserves_phaseRoom`: it preserves the orientation
  by tamed almost complex structures.
-/

open KnotContact Manifold SkeinCount
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace BareCurves

/-- The cotangent bundle of three-space is isomorphic to six-space. -/
theorem exists_equiv_phaseRoom : ∃ T : Phase ≃L[ℝ] Room, ⇑T = phaseRoom :=
  ⟨LinearEquiv.toContinuousLinearEquiv
    { toFun := phaseRoom
      invFun := fun r => (!₂[r.1 0, r.2 0, r.2 2], !₂[-r.1 1, -r.2 1, -r.2 3])
      map_add' := fun q q' => by
        ext i <;> fin_cases i <;> simp [phaseRoom, add_comm]
      map_smul' := fun c q => by
        ext i <;> fin_cases i <;> simp [phaseRoom]
      left_inv := fun q => by
        ext i <;> fin_cases i <;> simp [phaseRoom]
      right_inv := fun r => by
        ext i <;> fin_cases i <;> simp [phaseRoom] }, rfl⟩

/-- The symplectic form as a bilinear map. -/
private def pairing : Phase →ₗ[ℝ] Phase →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ liouvillePairing
    (fun v v' w => by simp [liouvillePairing, inner_add_left, inner_add_right]; ring)
    (fun c v w => by
      simp [liouvillePairing, real_inner_smul_left, real_inner_smul_right]; ring)
    (fun v w w' => by simp [liouvillePairing, inner_add_left, inner_add_right]; ring)
    fun c v w => by simp [liouvillePairing, real_inner_smul_left, real_inner_smul_right]; ring

/-- **Coordinates in the cotangent bundle** of three-space give the orientation of six-space if the
symplectic form tames the almost complex structure. -/
theorem preservesAt_phaseRoom {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℝ, E) ∞ X] {J : EndoField E X} (hJ : IsAlmostComplexStructure J) {ψ : X → Phase}
    {x : X} (hψ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Phase) ψ x)
    (hb : Function.Bijective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Phase) ψ x))
    (ht : ∀ v : E, v ≠ 0 → 0 < phaseForm ![(mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Phase) ψ x v : Phase),
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Phase) ψ x (J x v)]) :
    (almostComplexOrientation hJ).PreservesAt roomOrientation (phaseRoom ∘ ψ) x := by
  obtain ⟨T, hT⟩ := exists_equiv_phaseRoom
  obtain ⟨D, hD⟩ : ∃ D : E ≃ₗ[ℝ] Phase, ∀ v, D v = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Phase) ψ x v :=
    ⟨.ofBijective (show E →L[ℝ] Phase from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Phase) ψ x).toLinearMap hb,
      fun _ => rfl⟩
  refine preservesAt_roomOrientation hJ (K := J x) rfl (L := D.trans T.toLinearEquiv)
    (β := pairing.compl₁₂ D.toLinearMap D.toLinearMap) (fun v => ?_) (fun v hv => ?_) fun v hv => ?_
  · rw [mfderiv_comp x (g := phaseRoom) (I' := 𝓘(ℝ, Phase))
      (hT ▸ T.differentiableAt.mdifferentiableAt) hψ, mfderiv_eq_fderiv, ← hT, T.fderiv]
    exact congrArg T (hD v)
  · refine (ht v hv).trans_eq ((phaseForm_apply _ _).trans ?_)
    exact congrArg₂ liouvillePairing (hD v).symm (hD _).symm
  · obtain ⟨w, hw⟩ : ∃ w, w = D v := ⟨_, rfl⟩
    have hw0 : w ≠ 0 := hw ▸ D.map_ne_zero_iff.2 hv
    have h1 : D ((D.trans T.toLinearEquiv).symm (roomTurn ((D.trans T.toLinearEquiv) v))) =
        (w.2, -w.1) := by
      rw [LinearEquiv.trans_symm, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
        LinearEquiv.symm_apply_eq, LinearEquiv.trans_apply, ← hw]
      ext i <;> fin_cases i <;> simp [roomTurn, phaseRoom, hT]
    change 0 < liouvillePairing (D v) (D _)
    rw [h1, ← hw]
    change 0 < ⟪w.2, w.2⟫ - ⟪-w.1, w.1⟫
    rw [inner_neg_left, sub_neg_eq_add, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    by_cases h2 : w.1 = 0
    · have := norm_pos_iff.2 fun h3 : w.2 = 0 => hw0 (Prod.ext h2 h3)
      positivity
    · have := norm_pos_iff.2 h2
      positivity

/-- The cotangent bundle of three-space has the orientation of six-space. -/
theorem preserves_phaseRoom {X : Type} [TopologicalSpace X] [ChartedSpace Phase X]
    [IsManifold 𝓘(ℝ, Phase) ∞ X] {J : EndoField Phase X} (hJ : IsAlmostComplexStructure J)
    (ht : ∀ x (v : Phase), v ≠ 0 → 0 < phaseForm ![v, J x v]) {e : X → Phase}
    (he : MDifferentiable 𝓘(ℝ, Phase) 𝓘(ℝ, Phase) e)
    (he' : ∀ x (v : Phase), mfderiv 𝓘(ℝ, Phase) 𝓘(ℝ, Phase) e x v = v) :
    (almostComplexOrientation hJ).Preserves roomOrientation (phaseRoom ∘ e) := fun x => by
  refine preservesAt_phaseRoom hJ (he x) ⟨fun v w h => ?_, fun v => ⟨v, he' x v⟩⟩ fun v hv => ?_
  · exact (he' x v).symm.trans (h.trans (he' x w))
  · exact (ht x v hv).trans_eq (congrArg₂ (fun a b : Phase => phaseForm ![a, b]) (he' x v).symm
      (he' x _).symm)

end BareCurves
