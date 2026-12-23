/-
The rate of the solutions near a broken solution.
-/
import Canon.InstantonFloer.Closed.Proofs.Compact.CriticalClassFinite
import Canon.InstantonFloer.Closed.Proofs.Gluing.NearGluedVelocity
import Canon.InstantonFloer.Closed.Proofs.Gluing.SplicedFamily
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ModuliSpace

/-!
# The rate of solutions near a broken solution

Between admissible ends the points of the moduli space near the spliced paths of a broken solution
with all derivatives have curvature and gradient terms below continuous rates whose primitives take
values in one interval, as the uniqueness near the glued points asks.

* `FarTopology.InstantonClosed.exists_rate_near_before`,
  `FarTopology.InstantonClosed.exists_rate_near_after`: the rates.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  {H : Homotopy P π P' π'} {d : OrientationData P π} {d' : OrientationData P' π'}
  {a : IrreducibleCriticalClass P π} {c : IrreducibleCriticalClass P' π'}

/-- Points of the moduli space near spliced paths move at a rate of bounded integral. -/
theorem exists_rate_near_preglue (hπ : IsAdmissible P π) (hπ' : IsAdmissible P' π')
    {β η γ : Form M} {L L' : ℝ → Form M} {σ : ℝ} (hβ : IsConnection β) (hη : IsConnection η)
    (hγ : IsConnection γ) (hL : IsEndPath e β η L) (hL' : IsEndPath e η γ L')
    (hσ : σ = 1 ∨ σ = -1) {F : ℕ → moduliSpace H d d' a c} {B : ℕ → ℝ → Form M} {S : ℕ → ℝ}
    (hS : Tendsto S atTop atTop) (hFB : ∀ n t x i, (F n).1 (t, x) i = B n t i x)
    (hclose : ∀ j w, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t i x,
      ‖e.iteratedDeriv w (formVelocity^[j] (B n) t i) x - e.iteratedDeriv w
        (formVelocity^[j] (fun s => preglue η L L' (S n) (s + σ * S n)) t i) x‖ ≤ ε) :
    ∃ K : ℝ, ∀ᶠ n in atTop, ∃ ν N : ℝ → ℝ, Continuous ν ∧ (∀ t, 0 ≤ ν t) ∧
      (∀ t, HasDerivAt N (ν t) t) ∧ (∀ t, N t ∈ Icc 0 K) ∧
      ∀ t i x, ‖moverForm e H.frame H.baseGradient t (pathForm (F n).1 t) i x‖ ≤ ν t := by
  have := finite_criticalClass P π hπ
  have := finite_criticalClass P' π' hπ'
  choose B₀ g hg hB₀ hFB₀ using fun n => (F n).2
  have hBB : ∀ n, B n = B₀ n := fun n => funext fun t => funext fun i => funext fun x =>
    (hFB n t x i).symm.trans (hFB₀ n t x i)
  obtain ⟨K, hK⟩ := exists_velocity_primitive_near_preglue
    (exists_gap_of_isGeneric P π hπ.2) (exists_gap_of_isGeneric P' π' hπ'.2) H
    (γB := fun n => gaugeTransform e' (g n) (d'.rep c)) (isConnection_rep d a) hβ hη hγ hL hL'
    (fun n => isConnection_gaugeTransform e' (hg n) (isConnection_rep d' c))
    (fun n => hBB n ▸ (hB₀ n).1) hS hσ hclose
  refine ⟨K, hK.mono fun n ⟨ν, N, h1, h2, h3, h4, _, h5⟩ =>
    ⟨ν, N, h1, h2, h3, h4, fun t i x => ?_⟩⟩
  rw [show pathForm (F n).1 t = B n t from funext fun j => funext fun y => hFB n t y j]
  exact (h5 t i x).1

/-- **The rate near a solution broken before.** -/
theorem exists_rate_near_before (hπ : IsAdmissible P π) (hπ' : IsAdmissible P' π')
    (p : brokenBefore H d d' a c) {A : ℝ → Form M} {h : M → ℍ[ℝ]}
    (hA : (A, h) ∈ indexOneTrajectories d a p.1.1) {F : ℕ → moduliSpace H d d' a c}
    {B : ℕ → ℝ → Form M} {S : ℕ → ℝ} (r : ℝ) (hS : Tendsto S atTop atTop)
    (hFB : ∀ n t x i, (F n).1 (t, x) i = B n t i x)
    (hclose : ∀ j w, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t i x,
      ‖e.iteratedDeriv w (formVelocity^[j] (B n) t i) x -
        e.iteratedDeriv w (formVelocity^[j] (fun s => preglue (gaugeTransform e h (d.rep p.1.1))
          (fun t => A (t + r)) (fun t => gaugeTransform (H.frame t) h (p.1.2.2 t))
          (S n) (s + S n)) t i) x‖ ≤ ε) :
    ∃ K : ℝ, ∀ᶠ n in atTop, ∃ ν N : ℝ → ℝ, Continuous ν ∧ (∀ t, 0 ≤ ν t) ∧
      (∀ t, HasDerivAt N (ν t) t) ∧ (∀ t, N t ∈ Icc 0 K) ∧
      ∀ t i x, ‖moverForm e H.frame H.baseGradient t (pathForm (F n).1 t) i x‖ ≤ ν t := by
  obtain ⟨-, ⟨⟨A', k₀⟩, hk, hA'⟩⟩ := p.2
  have hb := isConnection_rep d p.1.1
  have hc := isConnection_rep d' c
  have hη := isConnection_gaugeTransform e hA.1 hb
  have hq : H.IsFlowLine (d.rep p.1.1) (gaugeTransform e' k₀ (d'.rep c)) p.1.2.2 :=
    hA' ▸ hk.2.1
  have hL' := homotopy_isFlowLine_gaugeTransform H hA.1 hb
    (isConnection_gaugeTransform e' hk.1 hc) hq
  exact exists_rate_near_preglue hπ hπ' (isConnection_rep d a) hη
    (isConnection_gaugeTransform e' hA.1 (isConnection_gaugeTransform e' hk.1 hc))
    (isEndPath_of_isFlowLine (isFlowLine_translate hA.2.1 (isConnection_rep d a) hη r))
    ⟨hL'.1, hL'.2.1, hL'.2.2.2.1, hL'.2.2.2.2⟩ (σ := 1) (Or.inl rfl) hS hFB
    (by simpa only [one_mul] using hclose)

/-- **The rate near a solution broken after.** -/
theorem exists_rate_near_after (hπ : IsAdmissible P π) (hπ' : IsAdmissible P' π')
    (p : brokenAfter H d d' a c) {A : ℝ → Form M} {h k₀ : M → ℍ[ℝ]}
    (hA : (A, h) ∈ indexOneTrajectories d' p.1.1 c)
    (hk₀ : (p.1.2.1, k₀) ∈ H.indexZeroSolutions d d' a p.1.1) {F : ℕ → moduliSpace H d d' a c}
    {B : ℕ → ℝ → Form M} {S : ℕ → ℝ} (r : ℝ) (hS : Tendsto S atTop atTop)
    (hFB : ∀ n t x i, (F n).1 (t, x) i = B n t i x)
    (hclose : ∀ j w, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t i x,
      ‖e.iteratedDeriv w (formVelocity^[j] (B n) t i) x -
        e.iteratedDeriv w (formVelocity^[j] (fun s =>
          preglue (gaugeTransform e' k₀ (d'.rep p.1.1)) p.1.2.1
            (fun t => gaugeTransform e' k₀ (A (t + r))) (S n) (s - S n)) t i) x‖ ≤ ε) :
    ∃ K : ℝ, ∀ᶠ n in atTop, ∃ ν N : ℝ → ℝ, Continuous ν ∧ (∀ t, 0 ≤ ν t) ∧
      (∀ t, HasDerivAt N (ν t) t) ∧ (∀ t, N t ∈ Icc 0 K) ∧
      ∀ t i x, ‖moverForm e H.frame H.baseGradient t (pathForm (F n).1 t) i x‖ ≤ ν t := by
  have hb := isConnection_rep d' p.1.1
  have hη := isConnection_gaugeTransform e' hk₀.1 hb
  have hend := isConnection_gaugeTransform e' hA.1 (isConnection_rep d' c)
  have hA' := isFlowLine_gaugeTransform hk₀.1 hb hend (isFlowLine_translate hA.2.1 hb hend r)
  have hγ := isConnection_gaugeTransform e' hk₀.1 hend
  exact exists_rate_near_preglue hπ hπ' (isConnection_rep d a) hη hγ
    ⟨hk₀.2.1.1, hk₀.2.1.2.1, hk₀.2.1.2.2.2.1, hk₀.2.1.2.2.2.2⟩
    ⟨hA'.1, hA'.2.1, isExpSmall_frame e hA'.2.1 hη hA'.2.2.2.1,
      isExpSmall_frame e hA'.2.1 hγ hA'.2.2.2.2⟩ (σ := -1) (Or.inr rfl) hS hFB
    (by simpa only [neg_one_mul, ← sub_eq_add_neg] using hclose)

end FarTopology.InstantonClosed

end
