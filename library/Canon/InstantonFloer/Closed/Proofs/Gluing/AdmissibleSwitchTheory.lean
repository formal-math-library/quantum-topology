/-
The switch theory of admissible data.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.HomotopySwitchTheory
import Canon.InstantonFloer.Closed.Proofs.Gluing.SplicedSegmentModels

/-!
# The switch theory of admissible data

The Hessians along paths are the operators of constant interpolating data, so those of admissible
data are switchable, uniformly along segments.  Along spliced paths the Hessians are near those
along either path on its side, so they have spliced models and are glued.  So admissible data
have a switch theory.

## Main results

* `FarTopology.InstantonClosed.hasSwitchTheory_of_isAdmissible`: the switch theory.
-/

open Set Filter Topology InstantonFloer.Closed FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border)
open scoped Manifold ContDiff

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element}

/-- **The switch theory of admissible data**: the squares of the Hessians along paths between
irreducible critical points are switchable, uniformly along segments, and glue along spliced
paths. -/
theorem hasSwitchTheory_of_isAdmissible (hπ : IsAdmissible P π) : HasSwitchTheory P π := by
  obtain ⟨H, hf, hc⟩ := exists_constantData P π
  have hop : H.operatorAt = fun _ => hessian P π :=
    funext fun t => funext fun A => operatorAt_constantData hf hc t A
  have hmv := hasMovingSwitchTheory_homotopy H hπ hπ
  rw [hop] at hmv
  have hinj : ∀ {δ : Form M} {f : Border (PairPath M) (PairPath M)} (hδ : IsEndFraming P π δ f),
      Function.Injective (hessianEnd P π hδ.1.1) := fun hδ =>
    injective_hessianEnd_of_isNondegenerate hδ.1.1 hδ.2.1 (hπ.2.1 _ hδ.1)
  refine ⟨hmv.switchable (), fun α β A B fα fβ hα hβ hA hB =>
    hmv.family (fun _ => ()) α β _ fα fβ continuousOn_const hα hβ
      (isEndCurve_segment hA hB hα.1.1 hβ.1.1), ?_⟩
  have hspl : HasSplicedSwitchTheory P π P π P π (fun _ => hessian P π) (fun _ => hessian P π)
      (fun _ _ => hessian P π) 0 := by
    refine hasSplicedSwitchTheory_of_glued
      (fun α γ fα fγ hα hγ => .of_forall fun _ A hA => hmv.switchable () α γ A fα fγ hα hγ hA)
      fun α β γ A B fα fβ fγ hα hβ hγ hA hB x₁ x₂ c₁ c₂ hx₁ hx₂ hc₁ hc₂ => ?_
    have hend : ∀ T, IsEndPath e α γ fun t => preglue β A B T (t + 0 * T) := fun T =>
      (isEndPath_preglue hα.1.1 hγ.1.1 hβ.1.1 hA.1 hA.2.1 hB.1 hB.2.1 hA.2.2.1 hB.2.2.2
        T).comp_add_time hα.1.1 hγ.1.1 (0 * T)
    obtain ⟨g₁, hg₁, h₁⟩ := exists_isSwitchModel_hessian P π hα.1.1 hβ.1.1 (hinj hα) (hinj hβ)
    obtain ⟨g₂, hg₂, h₂⟩ := exists_isSwitchModel_hessian P π hβ.1.1 hγ.1.1 (hinj hβ) (hinj hγ)
    obtain ⟨g₃, hg₃, h₃⟩ := exists_isSwitchModel_hessian P π hα.1.1 hγ.1.1 (hinj hα) (hinj hγ)
    have hm := exists_splicedModels_preglue hA hB hα.1.1 hβ.1.1 hγ.1.1 0
      (Φ₁ := fun _ => hessian P π) (Φ₂ := fun _ => hessian P π)
      (Φ := fun _ _ => hessian P π) (F₁ := fun _ => e) (F₂ := fun _ => e) (F := fun _ _ => e)
      (r := fun _ => 1) (fun n hn => hasTermLift_hessian P π hn)
      (fun n hn => hasTermLift_hessian P π hn)
      (fun _ => .of_forall fun _ _ _ => ⟨.rfl, fun _ _ _ _ => rfl⟩)
      (fun _ => .of_forall fun _ _ _ => ⟨.rfl, fun _ _ _ _ => rfl⟩)
      (fun n hn => eventually_small_weight hg₁ fun d hd => h₁ d hd n hn A hA)
      (fun n hn => eventually_small_weight hg₂ fun d hd => h₂ d hd n hn B hB)
      fun n hn => eventually_small_weight hg₃ fun d hd =>
        .of_forall fun _ A hA => h₃ d hd n hn A hA
    have hmx : ∀ᶠ T in atTop, HasSwitchModels e
        (fun t => hessian P π (preglue β A B T (t + 0 * T))) (endOperator P π α)
        (endOperator P π γ) := .of_forall fun T n hn =>
      eventually_small_weight hg₃ fun d hd => ⟨fun _ => e, 1, h₃ d hd n hn _ (hend T)⟩
    have hL : ∀ᶠ T in atTop,
        IsLocallyFramed e (fun t => hessian P π (preglue β A B T (t + 0 * T))) :=
      .of_forall fun T => (hmv.switchable () α γ _ fα fγ hα hγ (hend T)).framed
    exact ⟨isGluedPiece_of_models_left hmx hm hx₂, isGluedPiece_of_models_right hmx hm hc₁,
      exists_spliced_of_models hL hmx hm hα.2.2 hβ.2.2 hγ.2.2 hx₁ hx₂ hc₁ hc₂⟩
  intro α β γ A B fα fβ fγ hα hβ hγ hA hB
  have h := hspl α β γ A B fα fβ fγ hα hβ hγ hA hB
  simp only [zero_mul, add_zero, sub_zero] at h
  exact h

end FarTopology.InstantonClosed

end
