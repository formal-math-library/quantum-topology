/-
Potentials of the flows with the index facts the finiteness and gluing arguments use.
-/
import Canon.InstantonFloer.Closed.Proofs.Compact.CriticalClassFinite
import Canon.InstantonFloer.Closed.Proofs.Grading.FlowPositivity
import Canon.InstantonFloer.Closed.Proofs.Grading.HomotopyValue
import Canon.InstantonFloer.Closed.Proofs.Grading.IndexOne
import Canon.InstantonFloer.Closed.Proofs.Grading.Inputs
import Canon.InstantonFloer.Closed.Proofs.Grading.ReducibleArrival
import Canon.InstantonFloer.Closed.Proofs.Spectral.FlowGauge
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Generic.FreeLine
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ModuliSpace
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.OrbitSign
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.HomotopyNoBreaking

/-!
# The potentials of the two flows

For admissible perturbations at both ends and regular interpolating data there are gauge invariant
potentials of the two flows, which agree at the trivial connection after eight times the
functional is added.  In them every trajectory that loses drop has value at least one, a solution
of the data at least zero, index one is value one and no kernel is value zero.

## Main definitions

* `FarTopology.InstantonClosed.IsFlowPotentialPair`: the properties of such a pair.

## Main results

* `FarTopology.InstantonClosed.isFlowPotentialPair_of_normalised`: normalised potentials are one.
* `FarTopology.InstantonClosed.exists_isFlowPotentialPair`: the pair exists.
-/

open Set InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}

/-- The value of a piece between `p` and `q` is `f p - f' q` plus eight times the drop.  The pair
is gauge invariant, gives moving trajectories at least one and solutions at least zero, more at
reducible arrivals, and reads index one and no kernel as the values one and zero. -/
structure IsFlowPotentialPair (H : Homotopy P π P' π') (f f' : Form M → ℝ) : Prop where
  /-- The first potential is gauge invariant. -/
  invariant : ∀ g ∈ gaugeGroup M, ∀ X, IsConnection X → f (gaugeTransform e g X) = f X
  /-- The second potential is gauge invariant. -/
  invariant' : ∀ g ∈ gaugeGroup M, ∀ X, IsConnection X → f' (gaugeTransform e' g X) = f' X
  /-- Trajectories of the first data that lose drop have value at least one. -/
  one_le : ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ w,
    InstantonFloer.Closed.IsFlowLine P π p q w →
      perturbedChernSimons P π q < perturbedChernSimons P π p →
        1 ≤ f p - f q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P π q)
  /-- Trajectories of the second data that lose drop have value at least one. -/
  one_le' : ∀ p ∈ criticalSet P' π', ∀ q ∈ criticalSet P' π', ∀ w,
    InstantonFloer.Closed.IsFlowLine P' π' p q w →
      perturbedChernSimons P' π' q < perturbedChernSimons P' π' p →
        1 ≤ f' p - f' q + 8 * (perturbedChernSimons P' π' p - perturbedChernSimons P' π' q)
  /-- A trajectory from an irreducible to a reducible critical point has value at least two. -/
  two_le_of_reducible : ∀ p ∈ criticalSet P π, IsIrreducible e p → ∀ q ∈ criticalSet P π,
    ¬ IsIrreducible e q → ∀ w, InstantonFloer.Closed.IsFlowLine P π p q w →
      2 ≤ f p - f q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P π q)
  /-- Solutions have value at least zero. -/
  nonneg : ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P' π', ∀ w, H.IsFlowLine p q w →
    0 ≤ f p - f' q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P' π' q)
  /-- A solution from an irreducible to a reducible critical point has value at least one. -/
  one_le_of_reducible : ∀ p ∈ criticalSet P π, IsIrreducible e p → ∀ q ∈ criticalSet P' π',
    ¬ IsIrreducible e' q → ∀ w, H.IsFlowLine p q w →
      1 ≤ f p - f' q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P' π' q)
  /-- Index one of a trajectory of the first data is value one. -/
  hasIndexOne_iff : ∀ p ∈ criticalSet P π, IsIrreducible e p → ∀ q ∈ criticalSet P π,
    IsIrreducible e q → ∀ w, InstantonFloer.Closed.IsFlowLine P π p q w →
      (HasIndexOne P π w ↔
        f p - f q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P π q) = 1)
  /-- Index one of a trajectory of the second data is value one. -/
  hasIndexOne_iff' : ∀ p ∈ criticalSet P' π', IsIrreducible e' p → ∀ q ∈ criticalSet P' π',
    IsIrreducible e' q → ∀ w, InstantonFloer.Closed.IsFlowLine P' π' p q w →
      (HasIndexOne P' π' w ↔
        f' p - f' q + 8 * (perturbedChernSimons P' π' p - perturbedChernSimons P' π' q) = 1)
  /-- Index one of a solution is value one. -/
  isIndexOneSolution_iff : ∀ p ∈ criticalSet P π, IsIrreducible e p → ∀ q ∈ criticalSet P' π',
    IsIrreducible e' q → ∀ w, H.IsFlowLine p q w →
      (IsIndexOneSolution H p q w ↔
        f p - f' q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P' π' q) = 1)
  /-- No kernel of a solution is value zero. -/
  kernel_eq_zero_iff : ∀ p ∈ criticalSet P π, IsIrreducible e p → ∀ q ∈ criticalSet P' π',
    IsIrreducible e' q → ∀ w, H.IsFlowLine p q w →
      ((∀ v ∈ sections e, H.linearizedOperator w v = 0 → v = 0) ↔
        f p - f' q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P' π' q) = 0)

variable [CompactSpace M] [T2Space M] {H : Homotopy P π P' π'} {f f' : Form M → ℝ}

namespace IsFlowPotentialPair

variable (h : IsFlowPotentialPair H f f') (d : OrientationData P π) (d' : OrientationData P' π')
include h

omit [T2Space M] in
/-- The trajectories counted by the differential of the first data have value one. -/
theorem indexOneTrajectories_value {a b : IrreducibleCriticalClass P π}
    {p : (ℝ → Form M) × (M → ℍ[ℝ])} (hp : p ∈ indexOneTrajectories d a b) :
    f (d.rep a) - f (gaugeTransform e p.2 (d.rep b)) + 8 * (perturbedChernSimons P π (d.rep a) -
      perturbedChernSimons P π (gaugeTransform e p.2 (d.rep b))) = 1 :=
  (h.hasIndexOne_iff _ (rep_mem_criticalSet d a) (isIrreducible_rep d a) _
    (gaugeTransform_mem_criticalSet P π hp.1 (rep_mem_criticalSet d b))
    (isIrreducible_gaugeTransform (isIrreducible_rep d b) hp.1) _ hp.2.1).1 hp.2.2

omit [T2Space M] in
/-- The trajectories counted by the differential of the second data have value one. -/
theorem indexOneTrajectories_value' {a b : IrreducibleCriticalClass P' π'}
    {p : (ℝ → Form M) × (M → ℍ[ℝ])} (hp : p ∈ indexOneTrajectories d' a b) :
    f' (d'.rep a) - f' (gaugeTransform e' p.2 (d'.rep b)) +
      8 * (perturbedChernSimons P' π' (d'.rep a) -
        perturbedChernSimons P' π' (gaugeTransform e' p.2 (d'.rep b))) = 1 :=
  (h.hasIndexOne_iff' _ (rep_mem_criticalSet d' a) (isIrreducible_rep d' a) _
    (gaugeTransform_mem_criticalSet P' π' hp.1 (rep_mem_criticalSet d' b))
    (isIrreducible_gaugeTransform (isIrreducible_rep d' b) hp.1) _ hp.2.1).1 hp.2.2

omit [T2Space M] in
/-- The solutions counted by the continuation map have value zero. -/
theorem indexZeroSolutions_value {a : IrreducibleCriticalClass P π}
    {b : IrreducibleCriticalClass P' π'} {p : (ℝ → Form M) × (M → ℍ[ℝ])}
    (hp : p ∈ H.indexZeroSolutions d d' a b) :
    f (d.rep a) - f' (gaugeTransform e' p.2 (d'.rep b)) + 8 * (perturbedChernSimons P π (d.rep a) -
      perturbedChernSimons P' π' (gaugeTransform e' p.2 (d'.rep b))) = 0 :=
  (h.kernel_eq_zero_iff _ (rep_mem_criticalSet d a) (isIrreducible_rep d a) _
    (gaugeTransform_mem_criticalSet P' π' hp.1 (rep_mem_criticalSet d' b))
    (isIrreducible_gaugeTransform (isIrreducible_rep d' b) hp.1) _ hp.2.1).1 hp.2.2

omit [T2Space M] in
/-- Index one of a solution to a class is value one at the representative. -/
theorem isIndexOneSolution_rep_iff (a : IrreducibleCriticalClass P π)
    (c : IrreducibleCriticalClass P' π') : ∀ g ∈ gaugeGroup M, ∀ w,
      H.IsFlowLine (d.rep a) (gaugeTransform e' g (d'.rep c)) w →
        (IsIndexOneSolution H (d.rep a) (gaugeTransform e' g (d'.rep c)) w ↔
          f (d.rep a) - f' (d'.rep c) + 8 * (perturbedChernSimons P π (d.rep a) -
            perturbedChernSimons P' π' (gaugeTransform e' g (d'.rep c))) = 1) := fun g hg w hw => by
  rw [h.isIndexOneSolution_iff _ (rep_mem_criticalSet d a) (isIrreducible_rep d a) _
    (gaugeTransform_mem_criticalSet P' π' hg (rep_mem_criticalSet d' c))
    (isIrreducible_gaugeTransform (isIrreducible_rep d' c) hg) w hw,
    h.invariant' g hg _ (rep_mem_criticalSet d' c).1]

omit [CompactSpace M] [T2Space M] in
/-- A solution of value zero between irreducible critical points has no decaying kernel. -/
theorem kernel_eq_zero : ∀ p ∈ criticalSet P π, IsIrreducible e p → ∀ q ∈ criticalSet P' π',
    IsIrreducible e' q → ∀ w, H.IsFlowLine p q w →
      f p - f' q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P' π' q) = 0 →
        ∀ v ∈ sections e, H.linearizedOperator w v = 0 → v = 0 :=
  fun p hp hpi q hq hqi w hw => (h.kernel_eq_zero_iff p hp hpi q hq hqi w hw).2

end IsFlowPotentialPair

variable [ConnectedSpace M]

/-- **Index one of a trajectory is value one** in a potential of the flow. -/
theorem hasIndexOne_iff_value {δ : ℝ} (hδ : IsShift P π δ)
    (hadd : ∀ A A' C (n : ℤ), IsPath A A' C →
      SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (C t)) 0 1 n →
        (n : ℝ) + 8 * (perturbedChernSimons P π A - perturbedChernSimons P π A') = f A' - f A)
    {p : Form M} (hp : p ∈ criticalSet P π) (hpi : IsIrreducible e p) {q : Form M}
    (hq : q ∈ criticalSet P π) (hqi : IsIrreducible e q) {w : ℝ → Form M}
    (hw : InstantonFloer.Closed.IsFlowLine P π p q w) :
    HasIndexOne P π w ↔
      f p - f q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P π q) = 1 := by
  have hγ := isPath_segment hp.1 hq.1
  obtain ⟨n, hn⟩ := exists_isSpectralFlow_shiftedHessian P π δ hγ
  have h := hadd _ _ _ n hγ hn
  rw [hasIndexOne_iff_isSpectralFlow P π ⟨hp, hpi⟩ ⟨hq, hqi⟩ hw hδ hγ,
    show (f p - f q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P π q) = 1) ↔ n = -1
      by rw [← Int.cast_inj (α := ℝ)]; push_cast; constructor <;> intro <;> linarith]
  exact ⟨fun h' => hn.unique h', fun h' => h' ▸ hn⟩

omit [CompactSpace M] [T2Space M] [ConnectedSpace M] in
/-- An admissible perturbation keeps the trivial connection the only reducible critical point. -/
theorem hasOnlyTrivialReducible_of_isAdmissible (hπ : IsAdmissible P π) :
    HasOnlyTrivialReducible P π :=
  hπ.1.elim fun _ hr => hr.2 π hr.1

/-- **Trajectories that lose drop have value at least one** for admissible data. -/
theorem one_le_value_of_isAdmissible (hπ : IsAdmissible P π) {δ : ℝ} (hδ : IsShift P π δ)
    (hadd : ∀ A A' C (n : ℤ), IsPath A A' C →
      SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (C t)) 0 1 n →
        (n : ℝ) + 8 * (perturbedChernSimons P π A - perturbedChernSimons P π A') = f A' - f A) :
    ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ w,
      InstantonFloer.Closed.IsFlowLine P π p q w →
        perturbedChernSimons P π q < perturbedChernSimons P π p →
          1 ≤ f p - f q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P π q) := by
  intro p hp q hq w hw hlt
  refine one_le_potential_drop_of_isRegular P π (hasOnlyTrivialReducible_of_isAdmissible hπ) hδ hp
    hq (hπ.2.1 p hp) (hπ.2.1 q hq) hw (hπ.2.2 p hp q hq w hw) (fun h0 => ?_) hadd
  exact formVelocity_ne_zero_of_isFlowLine hw (fun h => hlt.ne (h ▸ rfl)) 0
    (congrArg Prod.snd (congrFun h0 0))

omit [ConnectedSpace M] in
/-- **Gauge invariant potentials of the two flows** that agree at the trivial connection after
eight times the functional is added. -/
theorem exists_normalised_potentials (δ δ' : ℝ) : ∃ f f' : Form M → ℝ,
    (∀ g ∈ gaugeGroup M, ∀ X, IsConnection X → f (gaugeTransform e g X) = f X) ∧
    (∀ g ∈ gaugeGroup M, ∀ X, IsConnection X → f' (gaugeTransform e' g X) = f' X) ∧
    (∀ A A' C (n : ℤ), IsPath A A' C →
      SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (C t)) 0 1 n →
        (n : ℝ) + 8 * (perturbedChernSimons P π A - perturbedChernSimons P π A') = f A' - f A) ∧
    (∀ A A' C (n : ℤ), IsPath A A' C →
      SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P' π' δ' (C t)) 0 1 n →
        (n : ℝ) + 8 * (perturbedChernSimons P' π' A - perturbedChernSimons P' π' A') =
          f' A' - f' A) ∧
    f 0 + 8 * perturbedChernSimons P π 0 = f' 0 + 8 * perturbedChernSimons P' π' 0 := by
  obtain ⟨ψ, hψ, hadd⟩ := exists_flow_potential P π (δ := δ)
    fun g hg L hL => exists_isSpectralFlow_eq_gaugeDegree e P π δ hg hL
  obtain ⟨ψ', hψ', hadd'⟩ := exists_flow_potential P' π' (δ := δ')
    fun g hg L hL => exists_isSpectralFlow_eq_gaugeDegree e' P' π' δ' hg hL
  refine ⟨ψ, fun X => ψ' X +
      (ψ 0 + 8 * perturbedChernSimons P π 0 - ψ' 0 - 8 * perturbedChernSimons P' π' 0),
    fun g hg X hX => hψ X hX g hg, fun g hg X hX => ?_, hadd, fun A A' C n hC hn => ?_, by ring⟩
  · simp only [hψ' X hX g hg]
  · linarith [hadd' A A' C n hC hn]

/-- **Normalised additive potentials are a pair of potentials** for admissible ends and regular
data, given the values of solutions with a reducible end.  The same two serve, exchanged, for data
in the reverse direction. -/
theorem isFlowPotentialPair_of_normalised (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (hπ : IsAdmissible P π) (hπ' : IsAdmissible P' π') (hreg : H.IsRegular) {δ δ' : ℝ}
    (hδ : IsShift P π δ) (hδ' : IsShift P' π' δ')
    (hinv : ∀ g ∈ gaugeGroup M, ∀ X, IsConnection X → f (gaugeTransform e g X) = f X)
    (hinv' : ∀ g ∈ gaugeGroup M, ∀ X, IsConnection X → f' (gaugeTransform e' g X) = f' X)
    (hadd : ∀ A A' C (n : ℤ), IsPath A A' C →
      SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (C t)) 0 1 n →
        (n : ℝ) + 8 * (perturbedChernSimons P π A - perturbedChernSimons P π A') = f A' - f A)
    (hadd' : ∀ A A' C (n : ℤ), IsPath A A' C →
      SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P' π' δ' (C t)) 0 1 n →
        (n : ℝ) + 8 * (perturbedChernSimons P' π' A - perturbedChernSimons P' π' A') =
          f' A' - f' A)
    (hnorm : f 0 + 8 * perturbedChernSimons P π 0 = f' 0 + 8 * perturbedChernSimons P' π' 0)
    (hend : ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P' π', ∀ w, H.IsFlowLine p q w →
      (¬ IsIrreducible e p → 0 ≤
        f p - f' q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P' π' q)) ∧
      (IsIrreducible e p → ¬ IsIrreducible e' q → 1 ≤
        f p - f' q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P' π' q))) :
    IsFlowPotentialPair H f f' := by
  have := finite_irreducibleCriticalClass_of_isGeneric P π hπ.2
  have := finite_irreducibleCriticalClass_of_isGeneric P' π' hπ'.2
  exact
    { invariant := hinv
      invariant' := hinv'
      one_le := one_le_value_of_isAdmissible hπ hδ hadd
      one_le' := one_le_value_of_isAdmissible hπ' hδ' hadd'
      two_le_of_reducible := fun p hp hpi q hq hqi w hw => (show (2 : ℝ) ≤ 4 by norm_num).trans
        (four_le_potential_drop_of_reducible P π (hasOnlyTrivialReducible_of_isAdmissible hπ) hδ hp
          hpi hq hqi (hπ.2.1 q hq) hw (hπ.2.2 p hp q hq w hw) hadd)
      nonneg := fun p hp q hq w hw => by
        by_cases hpi : IsIrreducible e p
        · by_cases hqi : IsIrreducible e' q
          · exact value_nonneg_of_isRegular H ⟨hp, hpi⟩ ⟨hq, hqi⟩ hw hδ hδ' hadd hadd' hnorm hM
              hπ.1 hπ'.1 hreg
          · exact zero_le_one.trans ((hend p hp q hq w hw).2 hpi hqi)
        · exact (hend p hp q hq w hw).1 hpi
      one_le_of_reducible := fun p hp hpi q hq hqi w hw => (hend p hp q hq w hw).2 hpi hqi
      hasIndexOne_iff := fun p hp hpi q hq hqi w => hasIndexOne_iff_value hδ hadd hp hpi hq hqi
      hasIndexOne_iff' := fun p hp hpi q hq hqi w =>
        hasIndexOne_iff_value hδ' hadd' hp hpi hq hqi
      isIndexOneSolution_iff := fun p hp hpi q hq hqi w hw =>
        isIndexOneSolution_iff_value_of_isRegular H ⟨hp, hpi⟩ ⟨hq, hqi⟩ hw hδ hδ' hadd hadd' hnorm
          hM hπ.1 hπ'.1 hreg
      kernel_eq_zero_iff := fun p hp hpi q hq hqi w hw =>
        kernel_eq_zero_iff_value_of_isRegular H ⟨hp, hpi⟩ ⟨hq, hqi⟩ hw hδ hδ' hadd hadd' hnorm hM
          hπ.1 hπ'.1 hreg }

/-- **The pair of potentials** of admissible ends and regular data, from the values of solutions
with a reducible end: at least zero from one and at least one into one from an irreducible point. -/
theorem exists_isFlowPotentialPair (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (hπ : IsAdmissible P π) (hπ' : IsAdmissible P' π') (hreg : H.IsRegular)
    (hends : ∀ δ δ', IsShift P π δ → IsShift P' π' δ' → ∀ f f' : Form M → ℝ,
      (∀ A A' C (n : ℤ), IsPath A A' C →
        SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (C t)) 0 1 n →
          (n : ℝ) + 8 * (perturbedChernSimons P π A - perturbedChernSimons P π A') =
            f A' - f A) →
      (∀ A A' C (n : ℤ), IsPath A A' C →
        SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P' π' δ' (C t)) 0 1 n →
          (n : ℝ) + 8 * (perturbedChernSimons P' π' A - perturbedChernSimons P' π' A') =
            f' A' - f' A) →
      f 0 + 8 * perturbedChernSimons P π 0 = f' 0 + 8 * perturbedChernSimons P' π' 0 →
      ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P' π', ∀ w, H.IsFlowLine p q w →
        (¬ IsIrreducible e p → 0 ≤
          f p - f' q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P' π' q)) ∧
        (IsIrreducible e p → ¬ IsIrreducible e' q → 1 ≤
          f p - f' q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P' π' q))) :
    ∃ f f' : Form M → ℝ, IsFlowPotentialPair H f f' := by
  have := finite_irreducibleCriticalClass_of_isGeneric P π hπ.2
  have := finite_irreducibleCriticalClass_of_isGeneric P' π' hπ'.2
  obtain ⟨δ, hδ⟩ := exists_isShift P π fun A hA _ => hπ.2.1 A hA
  obtain ⟨δ', hδ'⟩ := exists_isShift P' π' fun A hA _ => hπ'.2.1 A hA
  obtain ⟨f, f', hinv, hinv', hadd, hadd', hnorm⟩ :=
    exists_normalised_potentials (P := P) (π := π) (P' := P') (π' := π') δ δ'
  exact ⟨f, f', isFlowPotentialPair_of_normalised hM hπ hπ' hreg hδ hδ' hinv hinv' hadd hadd'
    hnorm (hends δ δ' hδ hδ' f f' hadd hadd' hnorm)⟩

end FarTopology.InstantonClosed

end
