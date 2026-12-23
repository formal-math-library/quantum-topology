/-
A potential of the flow that reads the index of trajectories up to two.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.ConstantData
import Canon.InstantonFloer.Closed.Proofs.Grading.FlowPotentials
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.TrajectoryModuli

/-!
# The value of a trajectory

A trajectory of an admissible perturbation between irreducible critical points is a solution of
the constant data, whose equation is regular, so the value of the trajectory in a potential of the
flow is the dimension of its decaying kernel.  In particular index two is value two.

## Main results

* `FarTopology.InstantonClosed.isIndexTwoTrajectory_iff_value`: index two is value two.
* `FarTopology.InstantonClosed.exists_trajectoryPotential`: a potential of one flow with the facts
  of the compactness and gluing of trajectories of index two.
-/

open Set Module InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

/-- A space that two injective maps identify with a set of vectors is a plane if and only if the
set is one. -/
theorem finrank_eq_two_iff_of_images {X Y W : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y]
    [Module ℝ Y] [AddCommGroup W] [Module ℝ W] {T : Set X} {f : X →ₗ[ℝ] W} {g : Y →ₗ[ℝ] W}
    (hf : Function.Injective f) (hg : Function.Injective g) (hto : ∀ u ∈ T, ∃ y, g y = f u)
    (hfrom : ∀ y, ∃ u ∈ T, f u = g y) :
    finrank ℝ Y = 2 ↔ ∃ v ∈ T, ∃ w ∈ T, LinearIndependent ℝ ![v, w] ∧
      ∀ u ∈ T, ∃ r s : ℝ, u = r • v + s • w := by
  constructor
  · intro h
    have := Module.finite_of_finrank_eq_succ h
    let b := Module.finBasisOfFinrankEq ℝ Y h
    obtain ⟨v, hv, hvy⟩ := hfrom (b 0)
    obtain ⟨w, hw, hwy⟩ := hfrom (b 1)
    refine ⟨v, hv, w, hw, LinearIndependent.pair_iff.2 fun s t hst => ?_, fun u hu => ?_⟩
    · have h0 : s • b 0 + t • b 1 = 0 := hg (by
        rw [map_add, map_smul, map_smul, ← hvy, ← hwy, ← map_smul, ← map_smul, ← map_add, hst,
          map_zero, map_zero])
      have hli : LinearIndependent ℝ ![b 0, b 1] := by
        convert b.linearIndependent
        funext i
        fin_cases i <;> rfl
      exact LinearIndependent.pair_iff.1 hli s t h0
    · obtain ⟨z, hz⟩ := hto u hu
      refine ⟨b.repr z 0, b.repr z 1, hf ?_⟩
      have h2 := b.sum_repr z
      rw [Fin.sum_univ_two] at h2
      rw [map_add, map_smul, map_smul, hvy, hwy, ← hz]
      simpa only [map_add, map_smul] using (congrArg g h2).symm
  · rintro ⟨v, hv, w, hw, hli, hspan⟩
    obtain ⟨y, hy⟩ := hto v hv
    obtain ⟨y', hy'⟩ := hto w hw
    have hli' : LinearIndependent ℝ ![y, y'] := LinearIndependent.pair_iff.2 fun s t hst =>
      LinearIndependent.pair_iff.1 hli s t (hf (by
        rw [map_add, map_smul, map_smul, ← hy, ← hy', ← map_smul, ← map_smul, ← map_add, hst,
          map_zero, map_zero]))
    have htop : Submodule.span ℝ (Set.range ![y, y']) = ⊤ := by
      rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
        Set.singleton_union, eq_top_iff]
      intro z _
      obtain ⟨u, hu, huz⟩ := hfrom z
      obtain ⟨r, s, hrs⟩ := hspan u hu
      exact Submodule.mem_span_pair.2 ⟨r, s, hg (by
        rw [← huz, hrs, map_add, map_smul, map_smul, map_add, map_smul, map_smul, hy, hy'])⟩
    have hcard := finrank_span_eq_card hli'
    rwa [htop, finrank_top, Fintype.card_fin] at hcard

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M] [MeasurableSpace M]
  [BorelSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element}

/-- **Index two is value two** in a potential of the flow, for an admissible perturbation. -/
theorem isIndexTwoTrajectory_iff_value (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (hπ : IsAdmissible P π) {δ : ℝ} (hδ : IsShift P π δ) {f : Form M → ℝ}
    (hadd : ∀ A A' C (n : ℤ), IsPath A A' C →
      SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (C t)) 0 1 n →
        (n : ℝ) + 8 * (perturbedChernSimons P π A - perturbedChernSimons P π A') = f A' - f A)
    {p : Form M} (hp : p ∈ criticalSet P π) (hpi : IsIrreducible e p) {q : Form M}
    (hq : q ∈ criticalSet P π) (hqi : IsIrreducible e q) {w : ℝ → Form M}
    (hw : InstantonFloer.Closed.IsFlowLine P π p q w) :
    IsIndexTwoTrajectory P π p q w ↔
      f p - f q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P π q) = 2 := by
  obtain ⟨H, hf, hc⟩ := exists_constantData P π
  have hflow := (isFlowLine_constantData_iff hf hc p q w).2 hw
  obtain ⟨B, hB, hm, hp', hsec, hsec'⟩ :=
    exists_homotopyPath_sections H ⟨hp, hpi⟩ ⟨hq, hqi⟩ hflow hδ hδ
  rw [← cast_finrank_pathSolutions_eq_value hadd hadd rfl hM hπ.1 hπ.1 hδ hδ H
    (isRegular_constantData hπ hf hc) ⟨hp, hpi⟩ ⟨hq, hqi⟩ hflow
    (fun _ hu => linearizedOperator_mem_smoothPaths H hflow.1 hB hu) hB.apply_coe
    (endTerm_coe hp.1) (endTerm_coe hq.1) hm hp' hsec hsec']
  norm_cast
  obtain ⟨F, G, hF, hG, hto, hfrom⟩ := exists_images_pathSolutions H hflow.1 hB.apply_coe hsec
  rw [finrank_eq_two_iff_of_images (T := {u : smoothPaths M | (u : PairPath M) ∈ sections e ∧
    H.linearizedOperator w (u : PairPath M) = 0}) hF hG (fun u hu => hto u hu.1 hu.2) hfrom]
  simp only [linearizedOperator_constantData hf hc, mem_ofPred_eq]
  constructor
  · rintro ⟨-, v, v', hv, hv', hli, hDv, hDv', hspan⟩
    refine ⟨⟨v, ⟨⟨hv.1, hv.2.1⟩, hv.2.2.1⟩⟩, ⟨hv, hDv⟩, ⟨v', ⟨⟨hv'.1, hv'.2.1⟩, hv'.2.2.1⟩⟩,
      ⟨hv', hDv'⟩, LinearIndependent.pair_iff.2 fun s t hst =>
        LinearIndependent.pair_iff.1 hli s t (congrArg Subtype.val hst), fun u hu => ?_⟩
    obtain ⟨r, s, h⟩ := hspan u hu.1 hu.2
    exact ⟨r, s, Subtype.ext h⟩
  · rintro ⟨v, ⟨hv, hDv⟩, v', ⟨hv', hDv'⟩, hli, hspan⟩
    refine ⟨hw, v, v', hv, hv', LinearIndependent.pair_iff.2 fun s t hst =>
      LinearIndependent.pair_iff.1 hli s t (Subtype.ext hst), hDv, hDv', fun u hu hDu => ?_⟩
    obtain ⟨r, s, h⟩ := hspan ⟨u, ⟨⟨hu.1, hu.2.1⟩, hu.2.2.1⟩⟩ ⟨hu, hDu⟩
    exact ⟨r, s, congrArg Subtype.val h⟩

/-- **A potential of the flow for trajectories of index two**: gauge invariant, at least one on
trajectories that lose drop, at least two into a reducible point, one exactly at index one and
two exactly at index two. -/
theorem exists_trajectoryPotential (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (hπ : IsAdmissible P π) : ∃ f : Form M → ℝ,
    (∀ g ∈ gaugeGroup M, ∀ X, IsConnection X → f (gaugeTransform e g X) = f X) ∧
    (∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ w,
      InstantonFloer.Closed.IsFlowLine P π p q w →
        perturbedChernSimons P π q < perturbedChernSimons P π p →
          1 ≤ f p - f q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P π q)) ∧
    (∀ p ∈ criticalSet P π, IsIrreducible e p → ∀ q ∈ criticalSet P π, ¬ IsIrreducible e q →
      ∀ w, InstantonFloer.Closed.IsFlowLine P π p q w →
        2 ≤ f p - f q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P π q)) ∧
    (∀ p ∈ criticalSet P π, IsIrreducible e p → ∀ q ∈ criticalSet P π, IsIrreducible e q → ∀ w,
      InstantonFloer.Closed.IsFlowLine P π p q w → (HasIndexOne P π w ↔
        f p - f q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P π q) = 1)) ∧
    ∀ p ∈ criticalSet P π, IsIrreducible e p → ∀ q ∈ criticalSet P π, IsIrreducible e q → ∀ w,
      InstantonFloer.Closed.IsFlowLine P π p q w → (IsIndexTwoTrajectory P π p q w ↔
        f p - f q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P π q) = 2) := by
  have := finite_irreducibleCriticalClass_of_isGeneric P π hπ.2
  obtain ⟨δ, hδ⟩ := exists_isShift P π fun A hA _ => hπ.2.1 A hA
  obtain ⟨f, hinv, hadd⟩ := exists_flow_potential P π (δ := δ)
    fun g hg L hL => exists_isSpectralFlow_eq_gaugeDegree e P π δ hg hL
  exact ⟨f, fun g hg X hX => hinv X hX g hg, one_le_value_of_isAdmissible hπ hδ hadd,
    fun p hp hpi q hq hqi w hw => (show (2 : ℝ) ≤ 4 by norm_num).trans
      (four_le_potential_drop_of_reducible P π (hasOnlyTrivialReducible_of_isAdmissible hπ) hδ hp
        hpi hq hqi (hπ.2.1 q hq) hw (hπ.2.2 p hp q hq w hw) hadd),
    fun p hp hpi q hq hqi w => hasIndexOne_iff_value hδ hadd hp hpi hq hqi,
    fun p hp hpi q hq hqi w => isIndexTwoTrajectory_iff_value hM hπ hδ hadd hp hpi hq hqi⟩

end FarTopology.InstantonClosed

end
