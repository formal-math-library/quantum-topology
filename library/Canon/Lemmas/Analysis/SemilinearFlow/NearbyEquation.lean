/-
The equation of the flow lines near a given one as a smooth map of bounded paths.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.NearbyFlowLines
import Canon.Lemmas.Analysis.SemilinearFlow.NearbyTerm

/-!
# The equation near a flow line

The flow lines near a flow line `y`, rotated by certain angles which depend on the time, are the
zeros of a smooth map of bounded paths and parameters.  Its derivative is the linearised equation.

## Main results

* `SemilinearFlow.IsFlowLine.exists_termPath`: the term of the linearised equation.
* `SemilinearFlow.IsFlowLine.exists_nearbyEquation`: the map.
-/

open Filter Set Topology
open FarTopology.InstantonClosed.Cylinder (IsSolution)
open scoped BoundedContinuousFunction ContDiff RealInnerProductSpace

noncomputable section

namespace SemilinearFlow

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {b : HilbertBasis ι ℝ H}
  {lam : ι → ℝ} {J : H →L[ℝ] H} {U : Set H} (hU : IsOpen U) {x x' : H}
include hU

/-- The term of the linearised equation along a flow line is a bounded path with limits. -/
theorem IsFlowLine.exists_termPath {N : H → H} (hN : ContDiffOn ℝ ∞ N U) {y : ℝ → H}
    (hy : IsFlowLine b lam N x x' y) (hyU : ∀ t, y t ∈ U) (hx : x ∈ U) (hx' : x' ∈ U) :
    ∃ B : ℝ →ᵇ (H →L[ℝ] H), (∀ t, B t = linearTerm J N (y t)) ∧
      Tendsto B atBot (𝓝 (linearTerm J N x)) ∧ Tendsto B atTop (𝓝 (linearTerm J N x')) := by
  have h1 : ContinuousOn (linearTerm J N) U := by
    refine (hN.continuousOn_fderiv_of_isOpen hU (by simp)).add (Continuous.continuousOn ?_)
    exact ((ContinuousLinearMap.smulRightL ℝ H H).continuous₂).comp
      (((innerSL ℝ).continuous.comp J.continuous).prodMk J.continuous)
  have h2 (z : H) (hz : z ∈ U) : ContinuousAt (linearTerm J N) z := h1.continuousAt (hU.mem_nhds hz)
  obtain ⟨K, hKU, hK, hyK⟩ := hy.exists_isCompact hyU hx hx'
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (h1.mono hKU)
  exact ⟨.ofNormedAddCommGroup (fun t => linearTerm J N (y t)) (continuous_iff_continuousAt.2
    fun t => (h2 _ (hyU t)).comp (f := y) hy.continuous.continuousAt) C fun t => hC _ (hyK t),
    fun _ => rfl, (h2 x hx).tendsto.comp hy.tendsto_atBot,
    (h2 x' hx').tendsto.comp hy.tendsto_atTop⟩

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {N : P → H → H}
  (hN : ContDiffOn ℝ ∞ (fun p : P × H => N p.1 p.2) (univ ×ˢ U)) {m : ℝ}
  {G : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)}
  (hG : ∀ f v : ℝ →ᵇ H, IsSolution b lam (fun t => f t - m • v t) v ↔ G f = v)
include hN hG

/-- **The equation near a flow line** `y`, with the directions of the circles made stable, is a
smooth equation for bounded paths, whose solution `g` gives the path `y + G g`. -/
theorem IsFlowLine.exists_nearbyEquation {ε₀ : P} {y : ℝ →ᵇ H}
    (hy : IsFlowLine b lam (N ε₀) x x' y) (hyU : ∀ t, y t ∈ U) (hx : x ∈ U) (hx' : x' ∈ U) :
    ∃ F : (ℝ →ᵇ H) × P → (ℝ →ᵇ H), ContDiffAt ℝ ∞ F (0, ε₀) ∧ F (0, ε₀) = 0 ∧
      (∀ᶠ q in 𝓝 ((0 : ℝ →ᵇ H), ε₀), (∀ t, y t + G q.1 t ∈ U) ∧ (F q = 0 →
          IsSolution b lam (fun t => -(N q.2 (y t + G q.1 t) +
            ⟪J (y t), G q.1 t⟫ • J (y t + G q.1 t))) fun t => y t + G q.1 t) ∧
        ∀ g p t, fderiv ℝ F q (g, p) t = g t - m • G g t +
          (fderiv ℝ (fun ε => N ε (y t + G q.1 t)) q.2 p +
            fderiv ℝ (N q.2) (y t + G q.1 t) (G g t) + ⟪J (y t), G g t⟫ • J (y t + G q.1 t) +
              ⟪J (y t), G q.1 t⟫ • J (G g t))) ∧
      ∀ W ∈ 𝓝 (0 : ℝ →ᵇ H), ∀ᶠ q in 𝓝 ((0 : ℝ →ᵇ H), ε₀),
        IsSolution b lam (fun t => -(N q.2 (y t + q.1 t) + ⟪J (y t), q.1 t⟫ • J (y t + q.1 t)))
          (fun t => y t + q.1 t) → ∃ g ∈ W, G g = q.1 ∧ F (g, q.2) = 0 := by
  obtain ⟨K, hKU, hK, hyK⟩ := hy.exists_isCompact hyU hx hx'
  obtain ⟨R, hR, hR0, hRq⟩ := exists_nearbyTerm J hU hN hK hKU hyK ε₀
  set L : (ℝ →ᵇ H) × P →L[ℝ] (ℝ →ᵇ H) × P := G.prodMap (.id ℝ P)
  have hL0 : L (0, ε₀) = (0, ε₀) := by simp [L]
  set A : (ℝ →ᵇ H) × P →L[ℝ] (ℝ →ᵇ H) :=
    (ContinuousLinearMap.id ℝ (ℝ →ᵇ H) - m • G) ∘L .fst ℝ _ P
  refine ⟨fun q => A q + R (L q), A.contDiff.contDiffAt.add ?_, by simp [A, hL0, hR0], ?_, ?_⟩
  · exact ContDiffAt.comp (g := R) _ (by rwa [hL0]) L.contDiff.contDiffAt
  · have h1 := L.continuous.continuousAt.eventually (hL0.symm ▸ hRq)
    filter_upwards [h1] with q hq
    refine ⟨fun t => (hq.1 t).1, fun h => ?_, fun g p t => ?_⟩
    · have h2 (t : ℝ) : q.1 t - m • G q.1 t + R (L q) t = 0 :=
        congrArg (fun f : ℝ →ᵇ H => f t) h
      have h3 : (fun t => y t + G q.1 t) = ⇑y + ⇑(G q.1) := rfl
      rw [h3]
      convert hy.isSolution.add ((hG q.1 _).2 rfl) using 1
      funext t
      rw [Pi.add_apply, eq_neg_of_add_eq_zero_left (h2 t), (hq.1 t).2]
      show _ = -N ε₀ (y t) + -(N q.2 (y t + G q.1 t) + ⟪J (y t), G q.1 t⟫ • J (y t + G q.1 t) -
        N ε₀ (y t))
      abel
    have h2 : HasFDerivAt (fun q => A q + R (L q)) (A + (fderiv ℝ R (L q)) ∘L L) q :=
      A.hasFDerivAt.add (hq.2.1.hasFDerivAt.comp q L.hasFDerivAt)
    rw [h2.fderiv]
    exact congrArg (g t - m • G g t + ·) (hq.2.2 (G g) p t)
  · intro W hW
    have h1 : ContinuousAt (fun q : (ℝ →ᵇ H) × P => m • q.1 - R q) (0, ε₀) :=
      (continuous_fst.const_smul m).continuousAt.sub hR.continuousAt
    filter_upwards [hRq, h1.preimage_mem_nhds (by simpa [hR0] using hW)] with q hq hqW h
    have h2 : G (m • q.1 - R q) = q.1 := by
      refine (hG _ _).1 ?_
      convert h.sub hy.isSolution using 1
      · funext t
        simp only [BoundedContinuousFunction.coe_sub, BoundedContinuousFunction.coe_smul,
          Pi.sub_apply, (hq.1 t).2]
        abel
      · funext t
        simp
    refine ⟨_, hqW, h2, ?_⟩
    have h3 : L (m • q.1 - R q, q.2) = q := Prod.ext h2 rfl
    rw [h3]
    simp [A, h2]

end SemilinearFlow
