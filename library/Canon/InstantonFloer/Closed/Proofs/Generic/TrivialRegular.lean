/-
Slowly switched data with a regular trivial solution in the class of each path of frames.
-/
import Canon.InstantonFloer.Closed.Proofs.Generic.TrivialForms
import Canon.InstantonFloer.Closed.Proofs.Generic.TrivialFunctionRow
import Canon.InstantonFloer.Closed.Proofs.Generic.TrivialIndex

/-!
# Regular trivial solutions of scheduled data

A decaying section killed by the damped linearised equation at the trivial solution of scheduled
data is pure gauge, so by the function row it vanishes.  So the trivial solution is regular, also
with all small extra coefficient paths added.

## Main results

* `FarTopology.InstantonClosed.exists_slowlySwitched_regularTrivial`: such data in each class.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o} {P : PerturbationFamily e}
  {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}

/-- **Slowly switched data with a regular trivial solution exist in the class of every path of
frames**, with all small extra coefficient paths added. -/
theorem exists_slowlySwitched_regularTrivial (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (hπ : IsSmall P π) (hπ' : IsSmall P' π') (H : Homotopy P π P' π') :
    ∃ K : Homotopy P π P' π', AreFramesJoined e e' K.frame H.frame ∧
      ∃ δ > 0, ∀ a : lp (fun _ : ℕ => P.Element) 1, ‖a‖ < δ →
        IsSlowlySwitched (withPath K a) ∧ IsRegularSolution (withPath K a) fun _ => 0 := by
  obtain ⟨η₁, hη₁, δ₁, hδ₁, hslow⟩ := exists_isSlowlySwitched_of_scheduled hM hπ hπ' H
  obtain ⟨η₂, hη₂, δ₂, hδ₂, hgauge⟩ := exists_pureGauge_of_scheduled hπ hπ' H
  obtain ⟨K, χ, μ, hK, hjoin⟩ := exists_scheduled H (lt_min hη₁ hη₂)
  have hnd' : IsNondegenerate P' π' 0 := by
    obtain ⟨r, hr, hball⟩ := hπ'
    exact (hball π' hr).2.1
  obtain ⟨δ, hδ, hzero⟩ := exists_pureGauge_eq_zero (e := e) (e' := e') (F := K.frame)
    K.smooth_frame K.frame_left K.frame_right hnd'
  refine ⟨K, hjoin, min δ₁ δ₂, lt_min hδ₁ hδ₂, fun a ha =>
    ⟨hslow K χ μ (hK.mono (min_le_left _ _)) a (ha.trans_le (min_le_left _ _)),
      isRegularSolution_trivial_of_kernel_eq_zero (withPath K a) hM hπ hπ' hδ
        fun d dm dp hd hdm hdp hm hp _ u hu hrow => ?_⟩⟩
  have hrow₂ : ∀ t, ((withPath K a).linearizedOperator (fun _ => 0) u t).2 = 0 := fun t => by
    simpa using congrArg Prod.snd (hrow t)
  obtain ⟨Ψ, hΨ, hΨre, hdΨ, hb⟩ := hgauge K χ μ (hK.mono (min_le_right _ _)) a
    (ha.trans_le (min_le_right _ _)) u hu hrow₂
  refine hzero d dm dp (hd 0).continuous hdm hdp hm.2.le hp.1 hp.2.le Ψ u hΨ hΨre hu hdΨ hb
    fun t x => ?_
  have h := congrFun (congrArg Prod.fst (hrow t)) x
  simp only [Homotopy.linearizedOperator, Homotopy.operatorAt, extendedHessian, timeDeriv,
    Prod.fst_sub, Prod.fst_add, Prod.fst_zero, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
    Pi.zero_apply, sub_eq_zero] at h
  rw [sub_eq_iff_eq_add'.1 h, add_smul, add_assoc]
  rfl

end FarTopology.InstantonClosed

end
