/-
Derivations of the algebra of quantum observables from operators at a sequence of scales.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.Convenient.Algebra
import Canon.Lemmas.FieldTheory.BV.Quantum.Derivation.Leibniz
import Canon.Lemmas.FurtherNotions.CompletedDescent.Elements

/-!
# Derivations of the algebra of quantum observables

Operators at a sequence of parametrices that tends to zero, each a derivation of the product of
functionals and intertwined by the flow, form a bounded derivation of the prefactorization algebra
of quantum observables.

## Main definitions

* `BVTheory.Quantisation.IsScaleDerivation.derivation`: the derivation.

## Main results

* `BVTheory.Quantisation.IsScaleDerivation.family_derivation`: its values at the scales.
* `BVTheory.Quantisation.IsScaleDerivation.isScalarlyBoundedMap_derivation`: it is bounded.
-/

open scoped Manifold ContDiff
open TopologicalSpace Set

noncomputable section

universe u

namespace BVTheory.Quantisation.IsScaleDerivation

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SecondCountableTopology M] [MeasurableSpace M]
  [BorelSpace M] {T : ClassicalTheory n M} {G : GaugeFixing T} {I : Quantisation G}
  {Φ : ℕ → Parametrix G} {k : ℤ} {D : ℕ → Jet T.bundle →ₗ[ℝ] Jet T.bundle}
  {F : PrefactorizationAlgebra.{u} (PowerSeries ℝ) M}
  {e : ∀ U p, (F.obj U).X p →ₗ[PowerSeries ℝ] QuantumSeries G}
  {mul : QuantumSeries G → QuantumSeries G → QuantumSeries G}
  {d : QuantumSeries G → QuantumSeries G} (hF : I.IsObservablesAlgebra F e mul d)
  (h : I.IsScaleDerivation Φ k D) (hΦ : TendsToZero Φ)

/-- **The derivation of the algebra of quantum observables** given at a sequence of scales. -/
def derivation : F.Derivation k :=
  have hmem : ∀ {U : Opens M} {p : ℤ} {O : QuantumSeries G}, I.IsObservable U p O.family →
      I.IsObservable U (p + k) (I.scaleMap (Φ 0) (D 0) O).family := h.isObservable_scaleMap hΦ
  have huniv : ∀ {U : Opens M} {p : ℤ} {O : QuantumSeries G}, I.IsObservable U p O.family →
      I.IsObservable univ p O.family := fun hO => hO.mono isOpen_univ (subset_univ _)
  hF.derivationOn (I.scaleMap (Φ 0) (D 0)) (fun _ _ _ hO => hmem hO)
    (fun U p O hO O' hO' => by
      refine (hmem (hF.add_mem hO hO')).ext_of_family_eq (hF.add_mem (hmem hO) (hmem hO'))
        (Ψ := Φ 0) (funext fun i => (h.family_scaleMap (huniv (hF.add_mem hO hO')) 0 i).trans ?_)
      exact (map_add (D 0) (O.family (Φ 0) i) (O'.family (Φ 0) i)).trans (congrArg₂ (· + ·)
        (h.family_scaleMap (huniv hO) 0 i).symm (h.family_scaleMap (huniv hO') 0 i).symm))
    (fun U p c O hO => by
      refine (hmem (hF.smul_mem c hO)).ext_of_family_eq (hF.smul_mem c (hmem hO))
        (Ψ := Φ 0) (funext fun i => (h.family_scaleMap (huniv (hF.smul_mem c hO)) 0 i).trans ?_)
      refine (map_sum (D 0) (fun q : ℕ × ℕ => PowerSeries.coeff q.1 c • O.family (Φ 0) q.2)
        (Finset.HasAntidiagonal.antidiagonal i)).trans (Finset.sum_congr rfl fun q _ => ?_)
      rw [map_smul, ← h.family_scaleMap (huniv hO)])
    fun U W hd p q O hO O' hO' => by
      have hUW : Disjoint (U : Set M) W := by rwa [← Opens.coe_disjoint] at hd
      exact h.scaleMap_product hΦ U.isOpen W.isOpen hUW hO hO' (huniv (hF.mul_mem hd hO hO'))
        (huniv (hF.mul_mem hd (hmem hO) hO')) (huniv (hF.mul_mem hd hO (hmem hO')))
        (hF.isObservableOperations.2 U W hd _ _ _ hO _ hO')
        (hF.isObservableOperations.2 U W hd _ _ _ (hmem hO) _ hO')
        (hF.isObservableOperations.2 U W hd _ _ _ hO _ (hmem hO'))

/-- The derivation on observables. -/
theorem apply_derivation (U : Opens M) {p q : ℤ} (hpq : p + k = q) (a : (F.obj U).X p) :
    e U q ((derivation hF h hΦ).app U hpq a) = I.scaleMap (Φ 0) (D 0) (e U p a) := by
  rw [derivation, hF.derivationOn_app]

/-- **The values of the derivation at the scales.** -/
theorem family_derivation (U : Opens M) {p q : ℤ} (hpq : p + k = q) (a : (F.obj U).X p) (j i : ℕ) :
    (e U q ((derivation hF h hΦ).app U hpq a)).family (Φ j) i = D j ((e U p a).family (Φ j) i) := by
  rw [apply_derivation]
  exact h.family_scaleMap ((hF.apply_mem U p a).mono isOpen_univ (subset_univ _)) j i

/-- **The derivation is bounded.** -/
theorem isScalarlyBoundedMap_derivation (U : Opens M) {p q : ℤ} (hpq : p + k = q) :
    IsScalarlyBoundedMap
      (fun φ : {φ : (F.obj U).X p → ℝ | ∃ ψ ∈ I.observablesDual (U : Set M) p,
        φ = fun a => ψ (e U p a)} => φ.1)
      (fun φ : {φ : (F.obj U).X q → ℝ | ∃ ψ ∈ I.observablesDual (U : Set M) q,
        φ = fun a => ψ (e U q a)} => φ.1) univ ((derivation hF h hΦ).app U hpq) := by
  intro B _ hB
  rw [hF.isScalarlyBounded_iff] at hB ⊢
  have h1 := h.isBoundedObservables_scaleMap hΦ U.isOpen (p := p) (by
    rintro _ ⟨a, -, rfl⟩
    exact hF.apply_mem U p a) hB
  rw [image_image] at h1 ⊢
  rwa [image_congr fun a _ => apply_derivation hF h hΦ U hpq a]

end BVTheory.Quantisation.IsScaleDerivation
