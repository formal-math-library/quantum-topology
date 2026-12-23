/-
The values of a class on loops as values of cup products on a fundamental cycle.
-/
import Canon.Bridge.Proofs.CGP.Torsion.PhaseDual.Thom
import Canon.Bridge.Proofs.Manifold.LinkingForm
import Canon.Lemmas.AlgebraicTopology.CapCycle
import Canon.Lemmas.AlgebraicTopology.CochainCupComm

/-!
# Loops as cup products

Every loop of a closed oriented 3-manifold is homologous to the core of a tube.  The cup product
of the dual cocycle of the tube and a one-cocycle has on a fundamental cycle the value of the
one-cocycle on the longitude, which is its value on the loop.

## Main results

* `Canon.IsOrientedTube.linearCombination_cup_dual`: the value for one tube.
* `Canon.exists_cocycle_cup_eq_apply_ofPath`: every loop has such an integral two-cocycle.
-/

noncomputable section

open Set Module AlgebraicTopology CategoryTheory Simplicial Opposite
open scoped Manifold ContDiff Topology

namespace Canon

open AbelianizedFundamentalGroup

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {A : Type} [AddCommGroup A]

/-- The cup product of the dual cocycle of a tube and a one-cocycle has on a fundamental cycle
the value of the one-cocycle on the longitude. -/
theorem IsOrientedTube.linearCombination_cup_dual {K : Set M} {τ : Circle × ℂ → M}
    (hτ : IsOrientedTube o.toOther K τ) {α : singularCochain M ℤ 2}
    (hα : singularCoboundary ℤ M ℤ 2 α = 0)
    (hK : ∀ σ, (∀ t, SingularSimplex.toMap σ t ∈ Kᶜ) → α σ = 0) (hd : α hτ.disc = 1)
    (a : singularCocyclesB ℤ M A 1) {μ : singularChain M 3}
    (hμ : Manifold.IsFundamentalCycle o μ) :
    Finsupp.linearCombination ℤ
        (cochainCupAux (LinearMap.lsmul ℤ A) 2 1 3 α (a : singularCochain M A 1)) μ =
      (a : singularCochain M A 1) hτ.longitudeSimplex := by
  have hcomm := linearCombination_eq_zero_of_mem_singularCoboundaries
    (cochainCupAux_sub_mem_singularCoboundaries (LinearMap.lsmul ℤ A) (p := 2) (q := 1)
      (mem_singularCocycles_iff.2 hα) a.2) μ hμ.boundary_eq_zero
  rw [show ((-1 : ℤ)) ^ (2 * 1) = 1 by norm_num, one_smul] at hcomm
  obtain ⟨b, hb⟩ := hτ.exists_capChain_sub_eq_boundary hμ α hα hK
  have h1 := congrArg (Finsupp.linearCombination ℤ (a : singularCochain M A 1)) hb
  rw [← linearCombination_singularCoboundary_eq (R := ℤ), mem_singularCocycles_iff.1 a.2,
    Finsupp.linearCombination_zero, LinearMap.zero_apply, map_sub, hd, one_smul,
    Finsupp.linearCombination_single, one_smul, linearCombination_capChain] at h1
  have h2 : Finsupp.linearCombination ℤ
      (cochainCupAux (LinearMap.lsmul ℤ A).flip 1 2 3 (a : singularCochain M A 1) α) μ =
      (a : singularCochain M A 1) hτ.longitudeSimplex := by
    refine Eq.trans ?_ (sub_eq_zero.1 h1.symm)
    congr 2
  rw [← h2, ← sub_eq_zero, ← hcomm]
  rw [← LinearMap.sub_apply]
  congr 1
  exact LinearMap.ext fun c => by
    simp [Finsupp.linearCombination_apply, Finsupp.sum, smul_sub, Finset.sum_sub_distrib]

variable [ConnectedSpace M]

variable (o) in
/-- **Loops as cup products.**  For every loop some integral two-cocycle has with every
one-cocycle the cup product whose value on a fundamental cycle is the value on the loop. -/
theorem exists_cocycle_cup_eq_apply_ofPath {x : M} (γ : Path x x) :
    ∃ φ : singularCochain M ℤ 2, singularCoboundary ℤ M ℤ 2 φ = 0 ∧
      ∀ {A : Type} [AddCommGroup A] (a : singularCocyclesB ℤ M A 1) (μ : singularChain M 3),
        Manifold.IsFundamentalCycle o μ →
          Finsupp.linearCombination ℤ
              (cochainCupAux (LinearMap.lsmul ℤ A) 2 1 3 φ (a : singularCochain M A 1)) μ =
            (a : singularCochain M A 1) (SingularSimplex.ofPath γ) := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  obtain ⟨K, τ, hτ, q, hq⟩ := exists_isOrientedTube_class o.toOther x
    (abelianizedClass (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))
  have hclass := congrArg (abelianizedHomologyEquiv x) hq
  rw [abelianizedHomologyEquiv_abelianizedClass] at hclass
  replace hclass := (abelianizedHomologyEquiv_conj_curveClass hτ.core q).symm.trans hclass
  obtain ⟨α, hα, hK, hd⟩ := hτ.exists_dual_cocycle
  refine ⟨α, hα, fun {A} _ a μ hμ => ?_⟩
  rw [hτ.linearCombination_cup_dual hα hK hd a hμ]
  obtain ⟨z, hz, hzc⟩ := hτ.exists_cycles_longitudeSimplex
  have h1 := congrArg (singularCohomologyB.kronecker ℤ M A 1 (Submodule.Quotient.mk a))
    (hzc.trans hclass)
  rw [singularCohomologyB.kronecker_mk_homologyπ, hz, singularChainEval_singularSimplexChain,
    kronecker_mk_loopClass] at h1
  exact h1

end Canon
