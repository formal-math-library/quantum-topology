/-
The pieces of the switch square of a path with ends have framings.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.AuxiliaryPair
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.EndPath
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.PathSign
import Canon.Lemmas.InstantonFloer.Framing

/-!
# The pieces of a switch square

Along a path of connections with exponentially approached ends whose Hessians are injective the
linearised operator is Fredholm on the sections of the orientations, so it has a framing, and
adding one unknown and one equation makes its number of vectors even; the complex linear operator
has a complex framing at any ends.  These are the pieces that switchable paths need.

## Main results

* `FarTopology.InstantonClosed.exists_isPathFraming`: the framing of the linearised operator.
* `FarTopology.InstantonClosed.exists_isPathComplexFraming`: the complex framing.
-/

open Set Module UniformSpace InstantonFloer.Closed FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border)
open scoped Manifold ContDiff RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

/-- A framing stays one with an unknown and an equation added, where zero is admitted. -/
theorem exists_even_isFraming {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T]
    [Module ℝ T] {D : U → T} {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)}
    (h0 : (fun _ => 0) ∈ Q0) (h : ∃ b : Border U T, b.IsFraming D U0 T0 Q0) :
    ∃ b : Border U T, Even b.m ∧ b.IsFraming D U0 T0 Q0 := by
  obtain ⟨b, hb⟩ := h
  rcases Nat.even_or_odd b.m with he | ho
  · exact ⟨b, he, hb⟩
  refine ⟨⟨b.m + 1, b.n + 1, b.padψ (b.m + 1), b.padQ (b.n + 1), b.padM (b.m + 1) (b.n + 1)⟩,
    ho.add_one, fun j => ?_, fun i => ?_, fun u hu v hv => funext fun i => ?_,
    fun c u hu => funext fun i => ?_, fun f hf y => hb.existsUnique_pad 1 hf y⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · show b.padψ (b.m + 1) _ ∈ T0
      rw [b.padψ_castAdd 1 j]
      exact hb.1 j
    · show b.padψ (b.m + 1) _ ∈ T0
      rw [b.padψ_natAdd 1 j]
      exact T0.zero_mem
  all_goals refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · exact (funext fun u => b.padQ_castAdd 1 u i : (fun u => b.padQ (b.n + 1) u _) = _) ▸ hb.2.1 i
  · exact (funext fun u => b.padQ_natAdd 1 u i : (fun u => b.padQ (b.n + 1) u _) = _) ▸ h0
  · show b.padQ (b.n + 1) (u + v) _ = b.padQ (b.n + 1) u _ + b.padQ (b.n + 1) v _
    simpa [Border.padQ_castAdd] using congrFun (hb.2.2.1 u hu v hv) i
  · show b.padQ (b.n + 1) (u + v) _ = b.padQ (b.n + 1) u _ + b.padQ (b.n + 1) v _
    simp [Border.padQ_natAdd]
  · show b.padQ (b.n + 1) (c • u) _ = c • b.padQ (b.n + 1) u _
    simpa [Border.padQ_castAdd] using congrFun (hb.2.2.2.1 c u hu) i
  · show b.padQ (b.n + 1) (c • u) _ = c • b.padQ (b.n + 1) u _
    simp [Border.padQ_natAdd]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {α β : Form M} {A : ℝ → Form M}

/-- **Paths with ends have framings of even level** of their linearised operators, where the
Hessians at the ends are injective. -/
theorem exists_isPathFraming (h : IsEndPath e α β A) {hα : IsConnection α}
    {hβ : IsConnection β} (hinjα : Function.Injective (hessianEnd P π hα))
    (hinjβ : Function.Injective (hessianEnd P π hβ)) :
    ∃ b, IsPathFraming e (fun t => hessian P π (A t)) b := by
  obtain ⟨hdiff, κ, hκ, C, hC, hp, hm⟩ :=
    exists_hessianEnd_sub_le_of_ends (P := P) (π := π) hα h.1 h.2.1 h.2.2.1 h.2.2.2 hα hβ
  obtain ⟨B, hB, hD⟩ := exists_isZeroOrderPath_linearized P π h.1 hdiff
  have hop : linearizedOperator P π A = pathOperator (fun t => hessian P π (A t)) fun _ => 0 :=
    funext fun u => funext fun t => by
      simp [linearizedOperator, pathOperator, deformedOperator, sub_eq_add_neg]
  obtain ⟨Bp, hBp, -⟩ := exists_endBasis_hessian P π hα hβ hinjβ
  obtain ⟨Bm, hBm, -⟩ := exists_endBasis_hessian P π hα hα hinjα
  obtain ⟨μp, hμp, hgp⟩ := exists_isEndGap_hessian hα hβ hinjβ hBp
  obtain ⟨μm, hμm, hgm⟩ := exists_isEndGap_hessian hα hα hinjα hBm
  have hconv : ∀ t {c : Form M} (hc : IsConnection c) (B₀ : Completion (PairFields e) →L[ℝ] _),
      (∀ u : PairFields e, B₀ u = ((extendedHessianEnd hα u - hessianEnd P π hc u :
        PairFields e) : Completion (PairFields e))) →
      ∀ R, 0 ≤ R → (∀ u : PairFields e,
        ‖hessianEnd P π (h.1 t) u - hessianEnd P π hc u‖ ≤ R * ‖u‖) → ‖B t - B₀‖ ≤ R :=
    fun t c hc B₀ hB₀ R hR hle => norm_le_of_forall_coe hR fun u => by
      rw [sub_apply, hB.apply_coe, hB₀, ← Completion.coe_sub, Completion.norm_coe,
        LinearMap.sub_apply, sub_sub_sub_cancel_left, norm_sub_rev]
      exact hle u
  obtain ⟨hmaps, hker, hcok⟩ := hB.exists_finite_orientation (C := C) hD hκ
    (fun t ht => hconv t hβ Bp hBp _ (by positivity) (hp t ht))
    (fun t ht => hconv t hα Bm hBm _ (by positivity) (hm t ht))
    (hgp.beside (half_pos hμp) (by linarith)) (hgm.beside (half_pos hμm) (by linarith))
  rw [hop] at hmaps hker hcok
  obtain ⟨b, he, hb⟩ := exists_even_isFraming (U0 := orientationSubmodule e)
    (T0 := orientationSubmodule e) (Q0 := evalForms M)
    (⟨(0, Classical.arbitrary M), 0, funext fun u => by simp⟩)
    (Cylinder.exists_isFraming
      (isLinearMap_pathOperator h.1 _ orientationSubmodule_le_smoothPaths) hmaps hker hcok
      (fun q hq => isLinearMap_evalForms _ hq) fun u _ hq => eq_zero_of_evalForms hq)
  exact ⟨b, he, hb⟩

/-- **Paths with ends have complex framings** of their complex linear operators. -/
theorem exists_isPathComplexFraming (h : IsEndPath e α β A) (hα : IsConnection α)
    (hβ : IsConnection β) : ∃ c, IsPathComplexFraming e (fun t => hessian P π (A t)) c := by
  obtain ⟨hdiff, κ, hκ, C, -, hp, hm⟩ :=
    exists_hessianEnd_sub_le_of_ends (P := P) (π := π) hα h.1 h.2.1 h.2.2.1 h.2.2.2 hα hβ
  obtain ⟨c, hc⟩ := exists_isComplexFraming_pathOperator P π hα h.1 hα hβ hdiff hκ hp hm
  exact ⟨c, by rw [IsPathComplexFraming, coe_orientationSubmodule]; exact hc⟩

end FarTopology.InstantonClosed

end
