/-
Regular pairs of a parameter and a solution as everything with the column of the parameter.
-/
import Canon.InstantonFloer.Closed.Proofs.Generic.MovingDirections
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ExceptionalSolutions
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.GoodPathGauge
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.NearParameterLine
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ParametrisedSign

/-!
# Regular pairs and the column of the parameter

Along a solution of a contraction with a damped moving equation, the pair of the parameter and the
solution is transversely cut out exactly if the right hand sides and the fields of the column of
the parameter are all bounded paths.

## Main results

* `FarTopology.InstantonClosed.sup_fieldDirections_column_eq_top_iff`: the equivalence.
* `FarTopology.InstantonClosed.IsRegularPair.gaugeTransform`: regular pairs stay regular in gauges.
-/

open Set Module Filter Topology MeasureTheory UniformSpace InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  {F : ℝ → OrientedFrame o}

/-- **Regular pairs are onto with the column**: the right hand sides and the fields of the column
of the parameter are all bounded paths exactly if the pair is transversely cut out. -/
theorem sup_fieldDirections_column_eq_top_iff
    (hF : ∀ i j, IsSmoothFamily fun t x => e.transition (F t) x i j)
    {a : ℝ} (ha : 0 ≤ a) (hFl : ∀ t, t ≤ -a → F t = F (-a)) (hFr : ∀ t, a ≤ t → F t = F a)
    {Bp Bm : Completion (PairFields e) →L[ℝ] Completion (PairFields e)} {κ C μp μm : ℝ}
    (hκ : 0 < κ) (hp : IsEndGap toCompletion (movingHessian e F a) Bp μp)
    (hm : IsEndGap toCompletion (movingHessian e F (-a)) Bm μm)
    {K : ℝ → End ℝ (PairFields e)}
    {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hK : IsZeroOrderPath isConnection_trivial K B)
    (hKp : ∀ t, 0 ≤ t → ‖B t - Bp‖ ≤ C * Real.exp (-κ * t))
    (hKm : ∀ t, t ≤ 0 → ‖B t - Bm‖ ≤ C * Real.exp (κ * t))
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) {H : Homotopy P π P' π'}
    {J : Homotopy P' π' P π} {T r : ℝ} {c : ℝ → ℝ → ℕ → ℝ} {α β : Form M} {A : ℝ → Form M}
    (hGd : HasChainRule e F (contractionGradient H J T c r))
    (hGc : ∀ g ∈ gaugeGroup M, ∀ t B, IsConnection B →
      contractionGradient H J T c r t (gaugeTransform e g B) =
        fun i x => star (g x) * contractionGradient H J T c r t B i x * g x)
    (hA : IsPathSolution e F (contractionGradient H J T c r) α β A) {d d' : ℝ → ℝ}
    (hd : ∀ t, HasDerivAt d (d' t) t) (hd'c : Continuous d')
    (hrate : ∀ t x, d' t ≤ d t * (pathVelocity e F t x).trace) (hdb : ∃ Q, ∀ t, |d t| ≤ Q)
    (hD : IsMovingOperator e F K fun u t =>
      pathLinearization e F (contractionGradient H J T c r) A u t - (d t • (u t).1, 0))
    {K' : ℝ → End ℝ (PairFields e)}
    {B' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hK' : IsZeroOrderPath isConnection_trivial K' B')
    (hadj : ∀ t p q, ⟪B' t p, q⟫ = ⟪p, B (-t) q⟫) (hBp : ∀ p q, ⟪Bp p, q⟫ = ⟪p, Bp q⟫)
    (hBm : ∀ p q, ⟪Bm p, q⟫ = ⟪p, Bm q⟫) {col : smoothPaths M}
    (hcol : (col : PairPath M) ∈ sections e)
    (hcol2 : ∀ t, ((col : PairPath M) t).2 =
      (parameterColumn e (fun _ => F) (contractionGradient H J T c) r A t).2) :
    pathRightHandSides toCompletion (movingHessian e F) B ⊔ fieldDirections e F (ℝ ∙ col) = ⊤ ↔
      IsRegularPair H J T c (fun _ => F) (r, A) := by
  rw [sup_fieldDirections_eq_top_iff hF ha hFl hFr hκ hp hm hK hKp hKm hM hGd hGc hA hd hd'c
    hrate hdb hD hK' hadj hBp hBm fun s hs => ?_]
  · have key : ∀ (τ : ℝ) (u : PairPath M) (t : ℝ),
        (pathLinearization e F (contractionGradient H J T c r) A u t).2 +
          (((τ • col : smoothPaths M) : PairPath M) t).2 =
        (parametrisedLinearization e (fun _ => F) (contractionGradient H J T c) r A τ u t).2 :=
      fun τ u t => by
      simp [hcol2, parametrisedLinearization, parameterColumn, sub_eq_add_neg]
    refine forall₂_congr fun w _ => ⟨?_, ?_⟩
    · rintro ⟨s, hs, u, hu, h⟩
      obtain ⟨τ, rfl⟩ := Submodule.mem_span_singleton.1 hs
      exact ⟨τ, u, hu, fun t => (key τ u t).symm.trans (h t)⟩
    · rintro ⟨τ, u, hu, h⟩
      exact ⟨τ • col, Submodule.mem_span_singleton.2 ⟨τ, rfl⟩, u, hu,
        fun t => (key τ u t).trans (h t)⟩
  · obtain ⟨τ, rfl⟩ := Submodule.mem_span_singleton.1 hs
    exact (Set.ext_iff.1 coe_sectionsSubmodule _).1 ((sectionsSubmodule e).smul_mem τ
      ((Set.ext_iff.1 coe_sectionsSubmodule _).2 hcol))

omit [T2Space M] [ConnectedSpace M] in
/-- **Regular pairs stay regular in gauges** constant in time. -/
theorem IsRegularPair.gaugeTransform {H : Homotopy P π P' π'} {J : Homotopy P' π' P π} {T r : ℝ}
    {c : ℝ → ℝ → ℕ → ℝ} {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) {A : ℝ → Form M}
    (hA : ∀ t, IsConnection (A t)) (h : IsRegularPair H J T c (fun _ => F) (r, A)) :
    IsRegularPair H J T c (fun _ => F)
      (r, fun t => InstantonFloer.Closed.gaugeTransform (F t) g (A t)) := by
  have hsg := star_mem_gaugeGroup hg
  have h2 := star_mul_of_mem_gaugeGroup hg
  intro w hw
  obtain ⟨τ, u, hu, heq⟩ := h _ (gaugeConj_mem_sections hsg hw)
  refine ⟨τ, gaugeConj g u, gaugeConj_mem_sections hg hu, fun t => ?_⟩
  show (parametrisedLinearization e (fun _ => F) (contractionGradient H J T c) r
    (fun t => InstantonFloer.Closed.gaugeTransform (F t) g (A t)) τ (gaugeConj g u) t).2 = _
  rw [parametrisedLinearization_eq_add_column,
    pathLinearization_gaugeTransform hg
      (fun t B hB => contractionGradient_gaugeTransform H J T c hg r t hB) hA
      (isSmoothPair_of_mem_sections hu),
    parameterColumn_gaugeTransform
      (fun g' hg' s t B hB => contractionGradient_gaugeTransform H J T c hg' s t hB) hA
      (u := fun _ => g) (fun _ => hg) r]
  funext i x
  have he := congrFun (congrFun (heq t) i) x
  simp only [parametrisedLinearization_eq_add_column, Pi.add_apply, Pi.smul_apply, Prod.snd_add,
    Prod.smul_snd, gaugeConj, inv_eq_star_of_mem_gaugeGroup hsg, star_star] at he
  simp only [Pi.add_apply, Pi.smul_apply, Prod.snd_add, Prod.smul_snd, gaugeConj, timeConj,
    inv_eq_star_of_mem_gaugeGroup hg]
  rw [← smul_mul_assoc, ← mul_smul_comm, ← add_mul, ← mul_add, he, ← mul_assoc, ← mul_assoc,
    h2, one_mul, mul_assoc, h2, mul_one]

end FarTopology.InstantonClosed

end
