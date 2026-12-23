/-
Elliptic nondegenerate solutions exist only for the special linear algebras.
-/
import Canon.Algebra.Lie.YangBaxter.Trichotomy.Statements
import Canon.Lemmas.Analysis.LatticeSimplePole
import Canon.Lemmas.Lie.FixedPointFreePair.Basis
import Canon.Lemmas.Lie.SpectralYangBaxter.OfTensor
import Canon.Lemmas.Lie.SpectralYangBaxter.Periods

/-!
# Elliptic solutions force the special linear algebras

For a nondegenerate solution whose poles form a lattice, the two periods give automorphisms of
the Lie algebra that commute and have no common nonzero fixed vector: such a vector would pair
with the solution to a doubly periodic function with one simple pole and nonzero residue.  A
simple algebra with such a pair of automorphisms is special linear.

## Main results

* `LieAlgebra.exists_equiv_sl_of_elliptic_proved`: the theorem.
-/

noncomputable section

open TensorProduct Module Filter Topology Set

namespace LieAlgebra

section

attribute [local instance] basisNormedAddCommGroup basisNormedSpace

/-- The two periods of a solution with a lattice of poles give commuting automorphisms without a
common nonzero fixed vector. -/
theorem exists_pair_of_elliptic {g : Type*} [LieRing g] [LieAlgebra ℂ g]
    [FiniteDimensional ℂ g] [IsSimple ℂ g] (r : ℂ → g ⊗[ℂ] g)
    (hr : IsDifferenceYangBaxterSolution r univ) (hnd : IsNondegenerateOn r univ)
    (ω₁ ω₂ : ℂ) (hω : LinearIndependent ℝ ![ω₁, ω₂])
    (hpoles : poleSet r = AddSubgroup.closure {ω₁, ω₂}) :
    ∃ A B : g ≃ₗ⁅ℂ⁆ g, (∀ x, A (B x) = B (A x)) ∧ ∀ x, A x = x → B x = x → x = 0 := by
  obtain ⟨G, hG, hN, hRG⟩ := (isSolutionOn_contractCLM isOpen_univ isPreconnected_univ
    (mem_univ 0) hr hnd).exists_extension isConnected_univ
  have hev : ∀ u, (fun z => contractCLM g (r z)) =ᶠ[𝓝[≠] u] G := fun u => by
    have h := mem_codiscreteWithin.1 hRG u (mem_univ u)
    rw [disjoint_principal_right] at h
    filter_upwards [h] with w hw
    simpa using hw
  have hlattice : ∀ u, u ∈ AddSubgroup.closure ({ω₁, ω₂} : Set ℂ) ↔ ¬AnalyticAt ℂ G u :=
    fun u => by
      rw [← SetLike.mem_coe, ← hpoles]
      exact mem_poleSet_iff_not_analyticAt (hN (mem_univ u)) (hev u)
  have hper : ∀ w ∈ ({ω₁, ω₂} : Set ℂ), ∃ A : g ≃ₗ⁅ℂ⁆ g, ∀ z η, G (z + w) η = A (G z η) :=
    fun w hw => mem_quasiPeriods.1
      ((hG.mem_quasiPeriods_iff hN).2 ((hlattice w).1 (AddSubgroup.subset_closure hw)))
  obtain ⟨A, hA⟩ := hper ω₁ (by simp)
  obtain ⟨B, hB⟩ := hper ω₂ (by simp)
  obtain ⟨z₀, hz₀⟩ := hG.nondegenerate.exists
  refine ⟨A, B, fun x => ?_, fun x hAx hBx => ?_⟩
  · obtain ⟨η, rfl⟩ := hz₀.2 x
    rw [← hB, ← hA, ← hA, ← hB, add_right_comm]
  · obtain ⟨c, F, hc, hF, hF0, hpole⟩ := hG.exists_residue
    refine killingForm_ext fun η => ?_
    rw [map_zero, LinearMap.zero_apply]
    let L : (g →L[ℂ] g) →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
      (killingForm ℂ g x ∘ₗ LinearMap.applyₗ η ∘ₗ
        (LinearMap.toContinuousLinearMap : (g →ₗ[ℂ] g) ≃ₗ[ℂ] (g →L[ℂ] g)).symm.toLinearMap)
    have hL : ∀ T : g →L[ℂ] g, L T = killingForm ℂ g x (T η) := fun T => rfl
    have hinv : ∀ (C : g ≃ₗ⁅ℂ⁆ g), C x = x → ∀ v, killingForm ℂ g x (C v) = killingForm ℂ g x v :=
      fun C hC v => by rw [← killingForm_of_equiv_apply C x v, hC]
    have hperiod : ∀ (C : g ≃ₗ⁅ℂ⁆ g) (w : ℂ), C x = x → (∀ z η, G (z + w) η = C (G z η)) →
        Function.Periodic (fun z => L (G z)) w := fun C w hC hCw z => by
      simp only [hL, hCw, hinv C hC]
    have h0 := Complex.residue_eq_zero_of_periodic hω (f := fun z => L (G z))
      (F := fun z => L (F z)) (hperiod A ω₁ hAx hA) (hperiod B ω₂ hBx hB)
      (fun z hz => (L.analyticAt _).comp (not_not.1 (mt (hlattice z).2 hz)))
      ((L.analyticAt _).comp hF)
      (hpole.mono fun z hz => by rw [hz, map_smul, smul_eq_mul])
    simpa [hL, hF0, hc] using h0

end

attribute [local instance 2000] NormedSpace.complexToReal NormedField.toNormedSpace in
/-- A nondegenerate solution on the whole plane whose poles form a lattice of rank two exists only
for the special linear algebras.

Route: the published proof takes from the structure theorem on the poles that they are simple with
scalar residue and are the quasi-periods with automorphisms
(`LieAlgebra.IsSolutionOn.exists_residue`, `LieAlgebra.IsSolutionOn.mem_quasiPeriods_iff`); it shows
that the two automorphisms have no common fixed vector by the residue theorem on a period
parallelogram (`Complex.residue_eq_zero_of_periodic`). One of them may be taken of finite order
(`LieEquiv.exists_pow_eq_one_of_forall_eq_zero`), and its fixed vectors form a solvable algebra,
since the other automorphism has no fixed vector there
(`LieAlgebra.isSolvable_of_forall_apply_eq_self`).
Departure: that a simple algebra with such a pair is special linear is derived not from Kac's
classification of automorphisms of finite order and the symmetries of the affine diagrams but
directly, from the simple weights of the grading, which form one cycle
(`LieAlgebra.FixedPointFreePair.exists_cycle`, `LieAlgebra.exists_equiv_sl_of_forall_eq_zero`). -/
theorem exists_equiv_sl_of_elliptic_proved {g : Type*} [LieRing g] [LieAlgebra ℂ g]
    [FiniteDimensional ℂ g] [IsSimple ℂ g] (r : ℂ → g ⊗[ℂ] g)
    (hr : IsDifferenceYangBaxterSolution r univ) (hnd : IsNondegenerateOn r univ)
    (ω₁ ω₂ : ℂ) (hω : LinearIndependent ℝ ![ω₁, ω₂])
    (hpoles : poleSet r = AddSubgroup.closure {ω₁, ω₂}) :
    ∃ n : ℕ, 2 ≤ n ∧ Nonempty (g ≃ₗ⁅ℂ⁆ SpecialLinear.sl (Fin n) ℂ) := by
  obtain ⟨A, B, hcomm, hfree⟩ := exists_pair_of_elliptic r hr hnd ω₁ ω₂ hω hpoles
  exact exists_equiv_sl_of_forall_eq_zero A B hcomm hfree

end LieAlgebra
