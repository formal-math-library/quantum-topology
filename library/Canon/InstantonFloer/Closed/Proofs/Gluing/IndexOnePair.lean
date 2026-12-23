/-
Auxiliary borders of regular solutions of index one exist.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.GluedPointFraming
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.IndexOneSign

/-!
# Auxiliary borders of solutions of index one

At a solution of index one of regular data one evaluation that is positive on a kernel section
frames the linearised operator, and with the complex framing along the solution this is a pair for
the sign of index one along the section.

* `FarTopology.InstantonClosed.exists_isIndexOnePair`: the pair.
-/

open Set InstantonFloer.Closed FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border)
open scoped Manifold ContDiff

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  {H : Homotopy P π P' π'}

/-- **Auxiliary borders along each kernel section** of a solution of index one of regular data. -/
theorem exists_isIndexOnePair (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (hπ : IsAdmissible P π) (hπ' : IsAdmissible P' π') (hreg : H.IsRegular) {α β : Form M}
    {A : ℝ → Form M} (hα : α ∈ criticalSet P π ∧ IsIrreducible e α)
    (hβ : β ∈ criticalSet P' π' ∧ IsIrreducible e' β) (hone : IsIndexOneSolution H α β A)
    {v : PairPath M} (hv : v ∈ sections e) (hne : v ≠ 0)
    (hv0 : H.linearizedOperator A v = 0) : ∃ bA c, IsIndexOnePair H bA c A v := by
  obtain ⟨hflow, v₀, hv₀, hv₀0, -, hline⟩ := id hone
  obtain ⟨q, hq, hqv⟩ := exists_evalForms_pos hne
  have hv₀o : v₀ ∈ orientationSubmodule e := sectionsSubmodule_le_orientationSubmodule (by
    rw [← SetLike.mem_coe, coe_sectionsSubmodule]
    exact hv₀)
  have hql : ∀ r : ℝ, q (r • v₀) = r * q v₀ := fun r =>
    (isLinearMap_evalForms (orientationSubmodule e) hq).map_smul r ⟨v₀, hv₀o⟩
  obtain ⟨r, rfl⟩ := hline v hv hv0
  rw [hql] at hqv
  have hbA : IsPathFraming e (fun t => H.operatorAt t (A t))
      ⟨0, 1, Fin.elim0, fun u _ => q u, 0⟩ :=
    isPathFraming_of_isIndexOneSolution hM hπ hπ' hreg hα hβ hone rfl rfl (fun _ => hq)
      fun k hk hk0 hDk _ => by
        obtain ⟨s, rfl⟩ := hline k hk hDk
        show q (s • v₀) ≠ 0
        rw [hql]
        exact mul_ne_zero (fun hs => hk0 (by rw [hs, zero_smul]))
          (right_ne_zero_of_mul hqv.ne')
  obtain ⟨B, C, κ, hκ, hB, hm, hp, -, -⟩ := exists_homotopyPath H α β hflow hα.1.1 hβ.1.1
  obtain ⟨c, hc⟩ := exists_isComplexFraming_homotopy H hflow.1 hα.1.1 hβ.1.1 hB
    (endTerm_coe hα.1.1) (endTerm_coe hβ.1.1) hκ hm hp
  have hb := hbA.2
  rw [pathOperator_operatorAt_zero, coe_orientationSubmodule] at hb
  exact ⟨_, c, rfl, rfl, hb, fun _ => hqv.trans_le (hql r).ge, hc⟩

end FarTopology.InstantonClosed

end
