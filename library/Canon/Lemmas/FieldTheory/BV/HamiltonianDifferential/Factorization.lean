/-
The factorization algebras of observables for a Hamiltonian differential.
-/
import Canon.Lemmas.FieldTheory.BV.Convenient.Mul
import Canon.Lemmas.FieldTheory.BV.EllipticRetraction.QuasiIso
import Canon.Lemmas.FieldTheory.BV.EllipticRetraction.Transfer.Assembly
import Canon.Lemmas.FieldTheory.BV.PoissonBracket.Algebra
import Canon.Lemmas.FurtherNotions.CompletedDescent.ClassicalDescent
import Canon.Lemmas.FurtherNotions.CompletedDescent.LInfinityDescent

/-!
# The factorization algebras of observables for a Hamiltonian differential

For every Hamiltonian differential the observables are a commutative factorization algebra of
convenient vector spaces, and those with smooth first derivative a quasi-isomorphic P₀ factorization
algebra in it.  The theorem on the classical observables of a local L∞ algebra therefore holds
without a bound on the order of the brackets over the whole manifold.

## Main results

In the namespace `BVTheory.IsHamiltonianDifferential`:

* `isScalarlyBoundedMap`: the differential is bounded.
* `observables_isP0FactorizationAlgebra`: the theorem.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set FurtherNotions.PrefactorizationAlgebra
open TopologicalSpace (Opens)

noncomputable section

universe u

namespace BVTheory.IsHamiltonianDifferential

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [MeasurableSpace M] [BorelSpace M] {T : LInfinityTheory n M}
  {d : Jet T.bundle → Jet T.bundle} (hd : IsHamiltonianDifferential T d)
include hd

/-- **A Hamiltonian differential is bounded.** -/
theorem isScalarlyBoundedMap [SecondCountableTopology M] {U : Set M} (hU : IsOpen U) (p : ℤ) :
    IsScalarlyBoundedMap (observableValue U) (observableValue U)
      {O : Jet T.bundle | IsClassicalObservable U p O} d := by
  intro B hBS hbd a
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  obtain ⟨C, hCU, hC, htr⟩ := exists_truncation hU (fun O hO => hBS hO) hbd (a.degree + 1)
  obtain ⟨W, hW, hCW, hWU, hWc⟩ := exists_open_between_and_isCompact_closure hC hU hCU
  obtain ⟨J, hJ, hJ2, he⟩ := hd.exists_eq_poissonBracket hC hW hCW
  obtain ⟨w, hw, hrep⟩ := exists_representative hU a (K := univ.pi fun _ => closure W)
    (isCompact_univ_pi fun _ => hWc) (pi_mono fun _ _ => hWU)
  choose c hc using fun (p : Finset.antidiagonal a.degree)
      (π : Equiv.Perm (Fin (p.1.1 + p.1.2))) =>
    exists_bound_of_isScalarlyBounded hU (fun O hO => hBS hO) hbd
      (s := coderivationArray (0 + 1) (T.hamiltonianField 0 J p.1.1)
        (Finset.mem_antidiagonal.mp p.2) π w)
      ((LInfinityTheory.isInsertion_hamiltonianField hJ hJ2 _).isSmoothKernel_applyFirst
        (((hw.degreeTwist _).castKernel _).reindex π))
  refine ⟨∑ p, ∑ π ∈ shuffles p.1.1 p.1.2, c p π, ?_⟩
  rintro _ ⟨O, hO, rfl⟩
  obtain ⟨O', hO', hobs⟩ := htr O hO
  have e : d O a.degree = T.poissonBracket J O a.degree := he (hBS hO) _ fun j hj =>
    hO' j hj ▸ (hobs.hasCompactSupportIn j).distSupport_subset
  have hmem := (LInfinityTheory.poissonBracket_mem hJ hJ2 hobs).coeff a.degree
  rw [← LInfinityTheory.poissonBracket_congr (A := J) (fun _ _ => rfl) fun j hj => (hO' j hj).symm,
    ← e] at hmem
  rw [hrep _ hmem.1 (hmem.2.1.distSupport_subset.trans (pi_mono fun _ _ =>
    union_subset subset_closure (hCW.trans subset_closure))), e,
    LInfinityTheory.poissonBracket_eq_coderivation hJ hJ2 (hBS hO), coderivation_apply _ _ hw]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun π _ => hc p π O hO))

/-- **Classical observables form a P₀ factorization algebra** for every Hamiltonian differential:
the statement of `BVTheory.LInfinityTheory.observables_isP0FactorizationAlgebra` with such a
differential in place of that of the brackets. -/
theorem observables_isP0FactorizationAlgebra [SecondCountableTopology M] :
    ((∀ U : Opens M,
        IsCommDGAlgebraOn ℝ
            (fun p => {O : Jet T.bundle | IsClassicalObservable (U : Set M) p O})
            (observableOne T.bundle) observableMul d ∧
          (∀ p, IsConvenientOn (observableValue (U : Set M))
              {O : Jet T.bundle | IsClassicalObservable (U : Set M) p O} ∧
            IsScalarlyBoundedMap (observableValue (U : Set M)) (observableValue (U : Set M))
              {O : Jet T.bundle | IsClassicalObservable (U : Set M) p O} d ∧
            ∀ V : Opens M, U ≤ V → IsScalarlyBoundedMap (observableValue (U : Set M))
              (observableValue (V : Set M))
              {O : Jet T.bundle | IsClassicalObservable (U : Set M) p O} id) ∧
          ∀ p q, ∀ B ⊆ {O : Jet T.bundle | IsClassicalObservable (U : Set M) p O},
            ∀ B' ⊆ {O : Jet T.bundle | IsClassicalObservable (U : Set M) q O},
            IsScalarlyBounded (observableValue (U : Set M)) B →
              IsScalarlyBounded (observableValue (U : Set M)) B' →
                IsScalarlyBounded (observableValue (U : Set M)) (Set.image2 observableMul B B')) ∧
      (∃ (F : PrefactorizationAlgebra.{u} ℝ M)
          (e : ∀ U p, (F.obj U).X p →ₗ[ℝ] Jet T.bundle),
        F.IsAlgebraOfElements e T.observables (observableOne T.bundle) observableMul d ∧
          (SatisfiesCompletedWeissDescent F fun k U p => {a | ∀ j < k, e U p a j = 0}) ∧
          ∀ (k : ℕ) (U : Fin k → Opens M) (W : Opens M) (hU : ∀ i, U i ≤ W)
            (h : Pairwise fun i j => Disjoint (U i) (U j)) (p : Fin k → ℤ) (r : ℤ)
            (hr : ∑ i, p i = r) (a : ∀ i, (F.obj (U i)).X (p i)),
            e W r (F.prod U hU h hr a) =
              (List.ofFn fun i => e (U i) (p i) (a i)).foldr observableMul
                (observableOne T.bundle))) ∧
    ((∀ U : Opens M,
        IsP0AlgebraOn ℝ (T.smoothObservables U) (observableOne T.bundle) observableMul d
            T.poissonBracket ∧
          IsQuasiIsoOn (T.smoothObservables U) (fun _ => d)
            (fun p => {O : Jet T.bundle | IsClassicalObservable (U : Set M) p O})
            (fun _ => d) id) ∧
      (∃ (F : PrefactorizationAlgebra.{u} ℝ M)
          (e : ∀ U p, (F.obj U).X p →ₗ[ℝ] Jet T.bundle),
        F.IsAlgebraOfElements e T.smoothObservables (observableOne T.bundle) observableMul d ∧
          (SatisfiesCompletedWeissDescent F fun k U p => {a | ∀ j < k, e U p a j = 0}) ∧
          ∀ {U V : Opens M} (h : U ≤ V) (p q : ℤ) (a : (F.obj U).X p) (b : (F.obj U).X q)
            (c : (F.obj U).X (p + q + 1)),
            e U (p + q + 1) c = T.poissonBracket (e U p a) (e U q b) →
              e V (p + q + 1) ((F.extend h).f _ c) =
                T.poissonBracket (e V p ((F.extend h).f p a)) (e V q ((F.extend h).f q b))) ∧
      ∀ U₁ U₂ : Opens M, Disjoint U₁ U₂ → ∀ p q, ∀ A ∈ T.smoothObservables U₁ p,
        ∀ B ∈ T.smoothObservables U₂ q, T.poissonBracket A B = 0) := by
  obtain ⟨F, e, hF, hprod⟩ := IsCommDGAlgebraOn.exists_isAlgebraOfElements hd.isCommDGAlgebraOn
    fun h q => T.observables_mono h q
  obtain ⟨F', e', hF', hbr⟩ := T.exists_isAlgebraOfElements_smoothObservables hd.isCommDGAlgebraOn
    fun _ _ _ hO => hd.mem_smoothObservables hO
  refine ⟨⟨fun U => ⟨hd.isCommDGAlgebraOn U, fun p => ⟨isConvenientOn_observableValue U.isOpen p,
      hd.isScalarlyBoundedMap U.isOpen p,
      fun V hUV => isScalarlyBoundedMap_id U.isOpen V.isOpen hUV⟩,
      fun _ _ _ hB _ hB' hb hb' => isScalarlyBounded_image2_observableMul U.isOpen hB hB' hb hb'⟩,
      F, e, hF, satisfiesCompletedWeissDescent_classicalObservables hF
        fun _ _ _ _ hO hO' _ h => hd.congr_le hO hO' h, hprod⟩,
    fun U => ⟨hd.isP0AlgebraOn U, hd.isQuasiIsoOn_of_isLocalParametrix (fun V _ hx =>
      T.isEllipticComplex.exists_isLocalParametrix T.isSmoothPositiveDensity V.isOpen hx) U⟩,
    ⟨F', e', hF', satisfiesCompletedWeissDescent_smoothObservables hd hF', hbr⟩,
    T.poissonBracket_eq_zero_of_disjoint_opens⟩

end BVTheory.IsHamiltonianDifferential
