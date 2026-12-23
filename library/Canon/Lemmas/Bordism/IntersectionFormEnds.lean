/-
The intersection forms of the two ends of a bordism agree on the classes which extend over it.
-/
import Canon.Bordism.Ends
import Canon.Lemmas.Bordism.Lagrangian
import Canon.Lemmas.Bordism.FundamentalCycle

/-!
# The intersection forms of the two ends of a bordism

The intersection form of a closed oriented manifold is given by every one of its fundamental
cycles, so the manifold has only one intersection form.  For a bordism `W` from `M` to `N` the
fundamental cycles of the two ends differ in `W`
by the boundary of a fundamental cycle of `W`, and a cup product of cocycles vanishes on
boundaries.  So for two classes of `W` the intersection form of `N` on their restrictions to `N`
is the intersection form of `M` on their restrictions to `M`.
-/

open scoped Manifold ContDiff
open AlgebraicTopology

namespace BordismB

variable {k : ℕ} {R : Type*} [CommRing R]

/-- The intersection form is given by every fundamental cycle of the manifold: its value on the
classes of two cocycles `φ` and `ψ` is the value of the cup product of `φ` and `ψ` on the
cycle. -/
theorem ClosedOrientedManifold.IsCupPairing.apply_mk_mk
    {M : ClosedOrientedManifold (k + k)}
    {β : LinearMap.BilinForm R (singularCohomologyB R M.carrier R k)}
    (h : M.IsCupPairing R β) {z : singularChain M.carrier (k + k)}
    (hz : Manifold.IsFundamentalCycle M.orientation z) (φ ψ : singularCocyclesB R M.carrier R k) :
    β (Submodule.Quotient.mk φ) (Submodule.Quotient.mk ψ) =
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul R R) k k φ.1 ψ.1) z := by
  obtain ⟨z₀, hz₀, hβ⟩ := h
  obtain ⟨a, ha⟩ := M.exists_boundary_eq_sub hz₀ hz
  have h0 : Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul R R) k k φ.1 ψ.1)
      (singularChainBoundary M.carrier (k + k + 1) a) = 0 := by
    rw [← linearCombination_singularCoboundary_eq (R := R),
      mem_singularCocycles.1 (cochainCup_mem_singularCocycles (LinearMap.mul R R) φ.2 ψ.2),
      Finsupp.linearCombination_zero, LinearMap.zero_apply]
  rw [ha, map_sub, sub_eq_zero] at h0
  rw [hβ, h0]

/-- **A closed oriented manifold has only one intersection form**: two intersection forms are
given by the same fundamental cycle. -/
theorem ClosedOrientedManifold.IsCupPairing.eq {M : ClosedOrientedManifold (k + k)}
    {β β' : LinearMap.BilinForm R (singularCohomologyB R M.carrier R k)}
    (h : M.IsCupPairing R β) (h' : M.IsCupPairing R β') : β = β' := by
  obtain ⟨z, hz⟩ := M.exists_isFundamentalCycle
  refine LinearMap.ext fun a => LinearMap.ext fun b => ?_
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq a
  obtain ⟨ψ, rfl⟩ := singularCohomologyB.exists_mk_eq b
  rw [h.apply_mk_mk hz, h'.apply_mk_mk hz]

/-- **The intersection forms of the two ends of a bordism agree on the classes of the bordism**:
for two cohomology classes `c` and `c'` of a bordism `W` from `M` to `N`, the intersection form
of `N` on the restrictions of `c` and `c'` to `N` is the intersection form of `M` on their
restrictions to `M`.  In terms of the Poincaré dual homology classes, the classes of the two ends
which are homologous in `W` have the same intersection numbers. -/
theorem intersectionForm_map_outEnd {M N : ClosedOrientedManifold (k + k)} (W : BordismB M N)
    {βM : LinearMap.BilinForm R (singularCohomologyB R M.carrier R k)}
    {βN : LinearMap.BilinForm R (singularCohomologyB R N.carrier R k)}
    (hM : M.IsCupPairing R βM) (hN : N.IsCupPairing R βN)
    (c c' : singularCohomologyB R W.carrier R k) :
    βN (singularCohomologyB.map R R k W.outEnd c) (singularCohomologyB.map R R k W.outEnd c') =
      βM (singularCohomologyB.map R R k W.inEnd c) (singularCohomologyB.map R R k W.inEnd c') := by
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq c
  obtain ⟨ψ, rfl⟩ := singularCohomologyB.exists_mk_eq c'
  obtain ⟨y, hy⟩ := M.exists_isFundamentalCycle
  obtain ⟨y', hy'⟩ := N.exists_isFundamentalCycle
  obtain ⟨w, -, hw⟩ := W.exists_isFundamentalCycle_boundary_eq hy hy'
  have h0 : Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul R R) k k φ.1 ψ.1)
      (singularChainBoundary W.carrier (k + k + 1) w) = 0 := by
    rw [← linearCombination_singularCoboundary_eq (R := R),
      mem_singularCocycles.1 (cochainCup_mem_singularCocycles (LinearMap.mul R R) φ.2 ψ.2),
      Finsupp.linearCombination_zero, LinearMap.zero_apply]
  rw [hw, map_sub, sub_eq_zero, linearCombination_singularChainPush,
    linearCombination_singularChainPush] at h0
  rw [singularCohomologyB.map_mk, singularCohomologyB.map_mk, singularCohomologyB.map_mk,
    singularCohomologyB.map_mk, hM.apply_mk_mk hy, hN.apply_mk_mk hy']
  exact h0

end BordismB
