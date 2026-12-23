/-
The algebra of quantum observables is unique.
-/
import Canon.FieldTheory.BV.QuantumObservables.Statements.ScalarExtension
import Canon.Lemmas.FieldTheory.BV.Quantum.Assembly.Operations
import Canon.Lemmas.FieldTheory.BV.Quantum.Parametrix.KernelProperties
import Canon.Lemmas.FurtherTheory.BV.ObservableProduct
import Canon.Lemmas.FurtherNotions.CompletedDescent.Elements

/-!
# Uniqueness of the algebra of quantum observables

Two prefactorization algebras that are made of the same elements, with operations that agree on
them, are isomorphic.  The quantum observables of a quantisation determine their differential and
their products, so they form only one prefactorization algebra.

## Main results

* `PrefactorizationAlgebra.IsAlgebraOfElements.exists_iso`: algebras of the same elements.
* `BVTheory.Quantisation.IsObservablesAlgebra.exists_iso`: quantum observables.
-/

open scoped Manifold ContDiff
open CategoryTheory TopologicalSpace FurtherNotions.PrefactorizationAlgebra

noncomputable section

universe u v w

section Elements

variable {R : Type*} [CommRing R] {X : Type w} [TopologicalSpace X] {V : Type*} [AddCommGroup V]
  [Module R V] {F F' : PrefactorizationAlgebra.{v} R X} {e : ∀ U p, (F.obj U).X p →ₗ[R] V}
  {e' : ∀ U p, (F'.obj U).X p →ₗ[R] V} {S : Opens X → ℤ → Set V} {one : V}
  {mul mul' : V → V → V} {d d' : V → V}

/-- Prefactorization algebras of the same elements, with the same operations on them, are
isomorphic, compatibly with the maps to the elements. -/
theorem PrefactorizationAlgebra.IsAlgebraOfElements.exists_iso
    (h : F.IsAlgebraOfElements e S one mul d) (h' : F'.IsAlgebraOfElements e' S one mul' d')
    (hd : ∀ U p, ∀ x ∈ S U p, d x = d' x)
    (hmul : ∀ U V, Disjoint U V → ∀ p q, ∀ x ∈ S U p, ∀ y ∈ S V q, mul x y = mul' x y) :
    ∃ φ : Iso F F', ∀ U p a, e' U p ((φ.app U).hom.f p a) = e U p a := by
  have hmem : ∀ U p a, e U p a ∈ S U p := fun U p a => h.range_eq U p ▸ ⟨a, rfl⟩
  let φ : ∀ U p, (F.obj U).X p ≃ₗ[R] (F'.obj U).X p := fun U p =>
    (LinearEquiv.ofInjective (e U p) (h.injective U p)).trans
      ((LinearEquiv.ofEq _ _ (SetLike.coe_injective (by
        rw [LinearMap.coe_range, LinearMap.coe_range, h.range_eq, h'.range_eq]))).trans
        (LinearEquiv.ofInjective (e' U p) (h'.injective U p)).symm)
  have hφ : ∀ U p a, e' U p (φ U p a) = e U p a := fun U p a => by
    simp only [φ, LinearEquiv.trans_apply, LinearEquiv.ofInjective_symm_apply]
    rfl
  refine ⟨Iso.ofMul (fun U => HomologicalComplex.Hom.isoOfComponents
    (fun p => (φ U p).toModuleIso) fun p q hpq => ?_) (fun {U W Z} hU hW hUW p q r hr a b => ?_) ?_,
    hφ⟩
  · obtain rfl : p + 1 = q := hpq
    ext a
    refine h'.injective U (p + 1) (((h'.map_d U p (φ U p a)).trans ?_).trans
      ((hφ U (p + 1) ((F.obj U).d p (p + 1) a)).trans (h.map_d U p a)).symm)
    rw [hφ, hd U p _ (hmem U p a)]
  · refine h'.injective Z r (((hφ Z r _).trans (h.map_mul hU hW hUW hr a b)).trans
      ((hmul U W hUW p q _ (hmem U p a) _ (hmem W q b)).trans ?_))
    rw [← hφ U p a, ← hφ W q b]
    exact (h'.map_mul hU hW hUW hr (φ U p a) (φ W q b)).symm
  · exact h'.injective ⊥ 0 ((hφ ⊥ 0 F.one).trans (h.map_one.trans h'.map_one.symm))

end Elements

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SecondCountableTopology M] [MeasurableSpace M]
  [BorelSpace M] {T : ClassicalTheory n M} {G : GaugeFixing T} {I : Quantisation G}
  {F F' : PrefactorizationAlgebra.{u} (PowerSeries ℝ) M}
  {e : ∀ U p, (F.obj U).X p →ₗ[PowerSeries ℝ] QuantumSeries G}
  {e' : ∀ U p, (F'.obj U).X p →ₗ[PowerSeries ℝ] QuantumSeries G}
  {mul mul' : QuantumSeries G → QuantumSeries G → QuantumSeries G}
  {d d' : QuantumSeries G → QuantumSeries G}

/-- **The algebra of quantum observables is unique**: two prefactorization algebras of the
observables of a quantisation are isomorphic, by the map that is the identity of observables. -/
theorem Quantisation.IsObservablesAlgebra.exists_iso (h : I.IsObservablesAlgebra F e mul d)
    (h' : I.IsObservablesAlgebra F' e' mul' d') :
    ∃ φ : Iso F F', ∀ U p a, e' U p ((φ.app U).hom.f p a) = e U p a := by
  refine h.toIsAlgebraOfElements.exists_iso h'.toIsAlgebraOfElements
    (fun U p O hO => I.differential_unique exists_isRegularisedKernel (h.d_mem hO) (h'.d_mem hO)
      (h.isObservableOperations.1 U p O hO) (h'.isObservableOperations.1 U p O hO))
    fun U V hUV p q O hO O' hO' => I.eq_of_forall_testKernel (h.mul_mem hUV hO hO')
      (h'.mul_mem hUV hO hO') fun Φ i m w hw =>
        FurtherTheory.BV.isObservableProduct_apply_eq I
          (h.isObservableOperations.2 U V hUV p q O hO O' hO')
          (h'.isObservableOperations.2 U V hUV p q O hO O' hO') Φ i m hw

end BVTheory
