/-
The borders of a switch square frame those of nearby paths, uniformly.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.AuxiliaryPair
import Canon.InstantonFloer.Closed.Proofs.Gluing.GluedFramings
import Canon.InstantonFloer.Closed.Proofs.Gluing.ModelFramings
import Canon.InstantonFloer.Closed.Proofs.Gluing.MovingSwitchUniform

/-!
# Uniformity of switch theories along curves of paths

Where models of switch squares tend to one model in the sup norm, the borders which frame the two
operators of the limit frame those nearby and glue to the framings of the ends beyond one common
distance.  The models of interpolating data along a curve of paths with ends tend so, which gives
the uniformity asked by their switch theory.

## Main results

* `FarTopology.InstantonClosed.exists_uniform_of_models`: uniformity from models.
* `FarTopology.InstantonClosed.exists_uniform_operatorAt`: interpolating data.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open SingularInstanton (Border)
open FarTopology.InstantonClosed.Cylinder
open scoped Manifold ContDiff RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {Dm Dp : PairPath M → PairPath M} {L : ℝ → Pair M → Pair M}
  {b c fα fβ : Border (PairPath M) (PairPath M)}

/-- **Nearby paths are framed uniformly.**  Where the models of the squares `Lx` tend to one of `L`
the borders which frame the two operators of `L` frame those of `Lx` for all near `x`, and glue to
the framings of the ends beyond one distance. -/
theorem exists_uniform_of_models {X : Type*} {l : Filter X} {Lx : X → ℝ → Pair M → Pair M}
    (hL : ∀ᶠ x in l, IsLocallyFramed e (Lx x)) (hmx : ∀ᶠ x in l, HasSwitchModels e (Lx x) Dm Dp)
    (hm : ∀ n, 2 ≤ n → ∀ᶠ d in 𝓝[>] (0 : ℝ), ∃ (F : ℝ → OrientedFrame o) (a : ℝ)
      (B₀ : Fin 2 → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)))
      (B : X → Fin 2 → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)))
      (Xm Xp : Fin 2 → Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      IsSwitchModel e n d L Dm Dp F a B₀ Xm Xp ∧
      (∀ᶠ x in l, IsSwitchModel e n d (Lx x) Dm Dp F a (B x) Xm Xp) ∧
      ∀ j, Tendsto (fun x => B x j) l (𝓝 (B₀ j)))
    (hα : fα.IsFraming Dm (orientationSubmodule e) (orientationSubmodule e) (evalForms M))
    (hβ : fβ.IsFraming Dp (orientationSubmodule e) (orientationSubmodule e) (evalForms M))
    (hb : IsPathFraming e L b) (hc : IsPathComplexFraming e L c) :
    ∃ R, ∀ᶠ x in l, IsPathFraming e (Lx x) b ∧ IsPathComplexFraming e (Lx x) c ∧
      IsGluedFraming e (Lx x) b fα (switchEarly R) ∧
      IsGluedFraming e (Lx x) c fβ (switchLate R) := by
  obtain ⟨d, hd, hmd⟩ := ((eventually_exists_isGluedFraming_near (n := 2) le_rfl hα hβ hb hc).and
    (hm 2 le_rfl)).exists
  obtain ⟨F, a, B₀, B, Xm, Xp, h₀, hx, hlim⟩ := hmd
  obtain ⟨R, ε, hε, hfr⟩ := hd F a B₀ Xm Xp h₀
  have hnear : ∀ᶠ x in l, ∀ j, ‖B x j - B₀ j‖ ≤ ε := eventually_all.2 fun j =>
    (tendsto_iff_norm_sub_tendsto_zero.1 (hlim j)).eventually (ge_mem_nhds hε)
  refine ⟨R, ?_⟩
  filter_upwards [hL, hmx, hx, hnear] with x hLx hMx hmodel hn
  obtain ⟨h1, h2, h3, h4⟩ := hfr _ _ hmodel hn
  exact ⟨h1, h2, isGluedFraming_of_framings hLx hMx h3, isGluedFraming_of_framings hLx hMx h4⟩

variable {e' : OrientedFrame o} {P : PerturbationFamily e} {π : P.Element}
  {P' : PerturbationFamily e'} {π' : P'.Element} (H : Homotopy P π P' π')

/-- **Uniformity along curves of paths**, as the switch theory of interpolating data asks. -/
theorem exists_uniform_operatorAt
    (hnd : ∀ A ∈ criticalSet P π, IsIrreducible e A → IsNondegenerate P π A)
    (hnd' : ∀ A ∈ criticalSet P' π', IsIrreducible e' A → IsNondegenerate P' π' A)
    (α β : Form M) (B : ℝ → ℝ → Form M) (fα fβ : Border (PairPath M) (PairPath M))
    (hα : IsEndFraming P π α fα) (hβ : IsEndFraming P' π' β fβ) (hB : IsEndCurve e α β B) :
    ∀ σ ∈ Icc (0 : ℝ) 1, ∀ b c, IsPathFraming e (fun t => H.operatorAt t (B σ t)) b →
      IsPathComplexFraming e (fun t => H.operatorAt t (B σ t)) c →
      ∃ R, ∀ᶠ τ in 𝓝[Icc (0 : ℝ) 1] σ,
        IsPathFraming e (fun t => H.operatorAt t (B τ t)) b ∧
          IsPathComplexFraming e (fun t => H.operatorAt t (B τ t)) c ∧
          IsGluedFraming e (fun t => H.operatorAt t (B τ t)) b fα (switchEarly R) ∧
          IsGluedFraming e (fun t => H.operatorAt t (B τ t)) c fβ (switchLate R) := by
  intro σ hσ b c hb hc
  have hiα := injective_hessianEnd_of_isNondegenerate hα.1.1 hα.2.1 (hnd α hα.1 hα.2.1)
  have hiβ := injective_hessianEnd_of_isNondegenerate hβ.1.1 hβ.2.1 (hnd' β hβ.1 hβ.2.1)
  have hfβ := hβ.2.2
  rw [orientationSubmodule_frame_eq e' e] at hfβ
  refine exists_uniform_of_models ?_ ?_
    (fun n hn => exists_switchModels_curve H hB hα.1.1 hβ.1.1
      ((eventually_hasMovedGap_of_injective P π hα.1.1 hiα).and
        (eventually_hasMovedGap_of_injective P' π' hβ.1.1 hiβ)) hσ n hn) hα.2.2 hfβ hb hc
  · exact eventually_nhdsWithin_of_forall fun τ hτ =>
      isLocallyFramed_operatorAt H (hB.1 τ hτ) hα.1.1 hβ.1.1 hiβ
  · refine eventually_nhdsWithin_of_forall fun τ hτ n hn => ?_
    obtain ⟨g, hg, hmod⟩ := exists_isSwitchModel_homotopy H hα.1.1 hβ.1.1 hiα hiβ
    filter_upwards [Ioc_mem_nhdsGT hg] with d hd
    obtain ⟨Bs, Xm, Xp, h⟩ := hmod d hd n hn _ (hB.1 τ hτ)
    exact ⟨_, _, Bs, Xm, Xp, h⟩

end FarTopology.InstantonClosed

end
