/-
The observables with smooth first derivative form P₀ algebras.
-/
import Canon.Lemmas.FieldTheory.BV.HamiltonianDifferential.Basic

/-!
# The P₀ algebra of the observables with smooth first derivative

On each open the observables with smooth first derivative form a P₀ algebra with the bracket of
their first derivatives, and those on disjoint opens commute for it.

## Main results

* `BVTheory.IsHamiltonianDifferential.isP0AlgebraOn`
* `BVTheory.LInfinityTheory.smoothObservables_isP0AlgebraOn`
* `BVTheory.LInfinityTheory.poissonBracket_eq_zero_of_disjoint_opens`
-/

open scoped Manifold ContDiff
open MeasureTheory TopologicalSpace

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M]

open LInfinityTheory in
/-- **The observables with smooth first derivative form a P₀ algebra** on each open, with every
Hamiltonian differential. -/
theorem IsHamiltonianDifferential.isP0AlgebraOn {T : LInfinityTheory n M}
    {d : Jet T.bundle → Jet T.bundle} (hd : IsHamiltonianDifferential T d) (U : Opens M) :
    IsP0AlgebraOn ℝ (T.smoothObservables U) (observableOne T.bundle) observableMul d
      T.poissonBracket where
  toIsCommDGAlgebraOn := T.smoothObservables_isCommDGAlgebraOn hd.isCommDGAlgebraOn
    (fun _ _ _ h => hd.mem_smoothObservables h) U
  br_mem p q a ha b hb :=
    ⟨show IsClassicalObservable (U : Set M) _ _ by
        simpa only [Set.union_self] using poissonBracket_mem ha.1 ha.2 hb.1,
      hasSmoothFirstDerivative_poissonBracket ha.1 ha.2 hb.1 hb.2⟩
  add_br _ _ _ ha _ ha' _ hb := poissonBracket_add_left ha.1 ha.2 ha'.1 ha'.2 hb.1
  smul_br _ _ c _ ha _ hb := poissonBracket_smul_left c ha.1 ha.2 hb.1
  br_comm _ _ _ ha _ hb := poissonBracket_comm ha.1 ha.2 hb.1 hb.2
  br_mul _ _ _ _ ha _ hb _ hc := poissonBracket_observableMul ha.1 ha.2 hb.1 hc.1
  jacobi _ _ _ _ ha _ hb _ hc := poissonBracket_jacobi ha.1 ha.2 hb.1 hb.2 hc.1
  d_br _ _ _ ha _ hb := hd.map_poissonBracket ha hb.1

namespace LInfinityTheory

variable (T : LInfinityTheory n M)

/-- The observables of a theory with smooth first derivative form a P₀ algebra on each open. -/
theorem smoothObservables_isP0AlgebraOn (U : Opens M) :
    IsP0AlgebraOn ℝ (T.smoothObservables U) (observableOne T.bundle) observableMul
      T.ceDifferential T.poissonBracket :=
  T.isHamiltonianDifferential.isP0AlgebraOn U

/-- **Observables on disjoint opens commute for the bracket.** -/
theorem poissonBracket_eq_zero_of_disjoint_opens (U₁ U₂ : Opens M) (h : Disjoint U₁ U₂) (p q : ℤ)
    (A : Jet T.bundle) (hA : A ∈ T.smoothObservables U₁ p)
    (B : Jet T.bundle) (hB : B ∈ T.smoothObservables U₂ q) : T.poissonBracket A B = 0 :=
  poissonBracket_eq_zero_of_disjoint (Set.disjoint_iff_inter_eq_empty.2
    (by rw [← Opens.coe_inf, disjoint_iff.1 h, Opens.coe_bot])) hA.1 hA.2 hB.1 hB.2

end LInfinityTheory

end BVTheory
