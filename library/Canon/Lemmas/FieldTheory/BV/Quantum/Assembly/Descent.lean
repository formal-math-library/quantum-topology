/-
Weiss descent for quantum observables from descent for the classical ones.
-/
import Canon.Lemmas.FieldTheory.BV.LocalOrder.Quantisation
import Canon.Lemmas.FieldTheory.BV.Quantum.Assembly.Operations
import Canon.Lemmas.FieldTheory.BV.Quantum.Closure
import Canon.Lemmas.FieldTheory.BV.Quantum.FlatComplete
import Canon.Lemmas.FieldTheory.BV.Quantum.Stabilisation
import Canon.Lemmas.FieldTheory.WeissDescentReduction

/-!
# Descent for quantum observables

Multiplication by `ħ` is an injective shift of the quantum observables for which they are complete.
Given a differential and a classical limit onto the classical observables with kernel `ħ` times the
observables, descent for the quantum observables follows from descent for the classical ones.

## Main results

* `BVTheory.QuantisationOf.isObservable_finsum`: sums that are finite index by index.
* `BVTheory.QuantisationOf.observables_satisfiesSeriesDescent`: the descent.
-/

open scoped Manifold ContDiff
open MeasureTheory TopologicalSpace PowerSeries

noncomputable section

universe u

namespace BVTheory.QuantisationOf

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] {T : ClassicalTheory n M}
  {G : GaugeFixing T} {S₀ : Jet T.bundle} (I : QuantisationOf G S₀)

variable (hP : ∀ (Φ Ψ : Parametrix G) (P : Kernel T.bundle 2),
  IsPropagatorDifference Φ Ψ P → IsContractionKernel P)
include hP

/-- **Sums of observables that are finite index by index** are observables. -/
theorem isObservable_finsum {U : Set M} (hU : IsOpen U) {p : ℤ} {J : Type*}
    {x : J → QuantumSeries G} (hx : ∀ j, I.IsObservable U p (x j).family)
    (hfin : ∀ a, {j | x j a ≠ 0}.Finite) :
    I.IsObservable U p (QuantumSeries.family fun a => ∑ᶠ j, x j a) := by
  classical
  have hF : ∀ N, (⋃ a ∈ {a : ℕ × ℕ | seriesRank a < N}, {j | x j a ≠ 0}).Finite := fun N => by
    refine (((Finset.range N) ×ˢ (Finset.range N)).finite_toSet.subset fun a ha => ?_).biUnion
      fun a _ => hfin a
    simp only [Set.mem_ofPred_eq, seriesRank] at ha
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
    constructor <;> nlinarith
  refine I.isObservable_of_stabilises (Os := fun N => ∑ j ∈ (hF N).toFinset, x j)
    (fun N => Finset.sum_induction _ (fun O : QuantumSeries G => I.IsObservable U p O.family)
      (fun _ _ => I.isObservable_add hP) (I.isObservable_zero hP hU) fun j _ => hx j)
    fun a N ha => ?_
  refine (finsum_eq_sum_of_support_subset (fun j => x j a) fun j hj => ?_).trans
    (Finset.sum_apply a _ _).symm
  exact (hF N).mem_toFinset.2 (Set.mem_biUnion (x := a) ha hj)

/-- **Quantum observables satisfy descent for Weiss covers** when the classical ones do: for a
differential that is linear over formal series in `ħ` and a map onto the classical observables
whose kernel is `ħ` times the observables, both finite index by index. -/
theorem observables_satisfiesSeriesDescent {d : QuantumSeries G → QuantumSeries G}
    {dcl : Jet T.bundle → Jet T.bundle} {π : QuantumSeries G → Jet T.bundle}
    {dep : ℕ × ℕ → Finset (ℕ × ℕ)} {dep₀ : ℕ → Finset (ℕ × ℕ)} {depLift : ℕ × ℕ → Finset ℕ}
    (hmem : ∀ (U : Opens M) (p : ℤ) (O : QuantumSeries G), I.IsObservable U p O.family →
      I.IsObservable U (p + 1) (d O).family)
    (hadd : ∀ (U : Opens M) (p : ℤ) (O : QuantumSeries G), I.IsObservable U p O.family →
      ∀ O' : QuantumSeries G, I.IsObservable U p O'.family → d (O + O') = d O + d O')
    (hsmul : ∀ (U : Opens M) (p : ℤ) (O : QuantumSeries G), I.IsObservable U p O.family →
      ∀ c : PowerSeries ℝ, d (c • O) = c • d O)
    (hsq : ∀ (U : Opens M) (p : ℤ) (O : QuantumSeries G), I.IsObservable U p O.family → d (d O) = 0)
    (hdep : ∀ (U : Opens M) (p : ℤ) (O : QuantumSeries G), I.IsObservable U p O.family → ∀ a,
      (∀ b ∈ dep a, O b = 0) → d O a = 0)
    (hπ : ∀ (U : Opens M) (p : ℤ) (O : QuantumSeries G), I.IsObservable U p O.family →
      IsClassicalObservable (U : Set M) p (π O) ∧ π (d O) = dcl (π O) ∧
        ∀ O' : QuantumSeries G, I.IsObservable U p O'.family → π (O + O') = π O + π O')
    (hπdep : ∀ (U : Opens M) (p : ℤ) (O : QuantumSeries G), I.IsObservable U p O.family → ∀ k,
      (∀ b ∈ dep₀ k, O b = 0) → π O k = 0)
    (hker : ∀ (U : Opens M) (p : ℤ) (O : QuantumSeries G), I.IsObservable U p O.family →
      (π O = 0 ↔
        ∃ O' : QuantumSeries G, I.IsObservable U p O'.family ∧ O = (X : PowerSeries ℝ) • O'))
    (hlift : ∀ (U : Opens M) (p : ℤ) (o : Jet T.bundle), IsClassicalObservable (U : Set M) p o →
      ∃ O : QuantumSeries G, I.IsObservable U p O.family ∧ π O = o ∧
        ∀ a, (∀ k ∈ depLift a, o k = 0) → O a = 0)
    (h₀ : SatisfiesSeriesDescent (P := fun k => Functional T.bundle k)
      (fun (U : Opens M) p => {O | IsClassicalObservable (U : Set M) p O}) dcl) :
    SatisfiesSeriesDescent (P := fun a : ℕ × ℕ => Parametrix G → Functional T.bundle a.2)
      (fun (U : Opens M) p => {O : QuantumSeries G | I.IsObservable U p O.family}) d := by
  classical
  let shift : QuantumSeries G →+ QuantumSeries G :=
    DistribSMul.toAddMonoidHom _ (X : PowerSeries ℝ)
  have hiter : ∀ (i : ℕ) (O : QuantumSeries G),
      shift^[i] O = (X : PowerSeries ℝ) ^ i • O := fun i O => by
    induction i with
    | zero => exact (one_smul (PowerSeries ℝ) O).symm.trans (by rw [pow_zero])
    | succ i ih =>
      rw [Function.iterate_succ_apply', pow_succ', mul_smul, ← ih]
      rfl
  have hneg : ∀ (U : Opens M) (p : ℤ) (O : QuantumSeries G), I.IsObservable U p O.family →
      I.IsObservable U p (-O).family :=
    fun U p O hO => by
      rw [← neg_one_smul (PowerSeries ℝ) O]
      exact I.isObservable_powerSeries_smul hP _ hO
  have hcomplex : ∀ U : Opens M,
      IsComplexOn (fun p => {O | I.IsObservable U p O.family}) fun _ => d :=
    fun U =>
    { zero_mem := fun p => I.isObservable_zero hP U.isOpen
      sub_mem := fun p a ha b hb => sub_eq_add_neg a b ▸
        I.isObservable_add hP ha (hneg U p b hb)
      d_mem := hmem U
      d_sub := fun p a ha b hb => by
        rw [sub_eq_add_neg, hadd U p a ha _ (hneg U p b hb), ← neg_one_smul (PowerSeries ℝ) b,
          hsmul U p b hb, neg_one_smul, ← sub_eq_add_neg]
      d_d := fun p a ha => hsq U p a ha }
  refine satisfiesSeriesDescent_of_reduction (shift := shift) (π := π) (dep := dep) (dep₀ := dep₀)
    (depShift := fun a => if a.1 = 0 then ∅ else {(a.1 - 1, a.2)})
    (depUnshift := fun a => {(1 + a.1, a.2)}) (depLift := depLift) (level := Prod.fst)
    hcomplex (fun {_ V} h q _ hO => hO.mono V.isOpen (SetLike.coe_subset_coe.2 h)) hdep
    (fun U q J x hx hfin => I.isObservable_finsum hP U.isOpen hx hfin)
    (fun U q J x hx hfin => SeriesDescent.map_finsum_apply
      (T := {O : QuantumSeries G | I.IsObservable U q O.family})
      (I.isObservable_zero hP U.isOpen) (fun _ ha _ hb => I.isObservable_add hP ha hb)
      (fun x hx hfin => I.isObservable_finsum hP U.isOpen hx hfin) (hadd U q) (hdep U q) hx hfin)
    hπ hπdep (fun U q O hO => ⟨I.isObservable_powerSeries_smul hP _ hO, hsmul U q O hO _⟩)
    (fun O a h => ?_) hker (fun O a h => ?_) (fun O a i hi => ?_) hlift h₀
  · exact (QuantumSeries.X_pow_smul_add 1 a.1 a.2 O).symm.trans
      ((congrFun (hiter 1 O) _).symm.trans (h _ (Finset.mem_singleton_self _)))
  · refine (congrFun (hiter 1 O) a).trans ?_
    obtain ⟨_ | i, k⟩ := a
    · exact QuantumSeries.X_pow_smul_of_lt _ (a := (0, k)) one_pos
    · rw [show (i + 1, k) = (1 + i, k) by rw [add_comm]]
      exact (QuantumSeries.X_pow_smul_add 1 i k O).trans (h (i, k) (by simp))
  · exact (congrFun (hiter i O) a).trans (QuantumSeries.X_pow_smul_of_lt _ hi)

end BVTheory.QuantisationOf
