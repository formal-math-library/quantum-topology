/-
Trivialising the translations of quantum observables by derivations at a sequence of scales.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.Derivation.Algebra
import Canon.Lemmas.FieldTheory.BV.Quantum.Laplacian.Flow
import Canon.Lemmas.FieldTheory.BV.Quantum.Translation.Derivative

/-!
# Trivialising the translations of quantum observables

Let derivations of degree `-1` at a sequence of scales, one for each axis, anticommute at the first
scale, and let their commutators with the differential there be the derivatives along the axes.
Then they trivialise the action of the translations on the quantum observables up to homotopy.

## Main results

* `BVTheory.Quantisation.exists_trivialisingHomotopy`
-/

open scoped Manifold ContDiff
open TopologicalSpace Set PrefactorizationAlgebra

noncomputable section

namespace BVTheory.Quantisation

variable {n : ℕ} {T : ClassicalTheory n (EuclideanSpace ℝ (Fin n))} {G : GaugeFixing T}
  {I : Quantisation G} {Φ : ℕ → Parametrix G}
  {F : PrefactorizationAlgebra.{0} (PowerSeries ℝ) (EuclideanSpace ℝ (Fin n))}
  {e : ∀ U p, (F.obj U).X p →ₗ[PowerSeries ℝ] QuantumSeries G}
  {mul : QuantumSeries G → QuantumSeries G → QuantumSeries G}
  {d : QuantumSeries G → QuantumSeries G}

/-- The differential of a quantum observable at a scale. -/
theorem IsObservablesAlgebra.family_d (hF : I.IsObservablesAlgebra F e mul d)
    {U : Opens (EuclideanSpace ℝ (Fin n))} {p : ℤ} (a : (F.obj U).X p) {Ψ : Parametrix G}
    {K : Kernel T.bundle 2} (hK : IsRegularisedKernel Ψ K) (i : ℕ) :
    (e U (p + 1) ((F.obj U).d p (p + 1) a)).family Ψ i =
      scaleDifferential T.differential K (I.interaction Ψ) ((e U p a).family Ψ) i := by
  have hO := hF.apply_mem U p a
  have h1 := hF.isObservableOperations.1 U p _ hO Ψ K hK i
  funext m
  obtain ⟨hd, hc, -, -⟩ := ((hF.apply_mem U (p + 1) ((F.obj U).d p (p + 1) a)).isClassicalObservable
    Ψ i).coeff m
  obtain ⟨hd', hc', -, -⟩ := scaleDifferential_mem T.isEllipticComplex.isFieldOperator hK.1
    hK.isProper (fun x _ => hK.apply_of_wordDegree_ne x) (I.isInteraction Ψ)
    (fun j => ((hO.mono isOpen_univ (subset_univ _)).isClassicalObservable Ψ j).coeff) i m
  refine hd.ext_testKernel hd' hc.isCompact_distSupport hc'.isCompact_distSupport fun w hw => ?_
  rw [hF.map_d, scaleDifferential_apply _ _ _ _ _ _ hw.1]
  exact h1 m w hw

/-- **The translations of quantum observables are trivialised up to homotopy** by derivations at a
sequence of scales that anticommute and whose commutators with the differential are the derivatives
along the axes. -/
theorem exists_trivialisingHomotopy (hF : I.IsObservablesAlgebra F e mul d) (hΦ : TendsToZero Φ)
    (τ : F.TranslationAction fun U p =>
      {φ | ∃ ψ ∈ I.observablesDual (U : Set (EuclideanSpace ℝ (Fin n))) p,
        φ = fun a => ψ (e U p a)})
    (hτ : ∀ i U p q (h : p + 0 = q) (a : (F.obj U).X p),
      QuantumSeries.IsAxisDeriv (Φ 0) i (e U p a) (e U q ((τ.deriv i).app U h a)))
    {D : Fin n → ℕ → Jet T.bundle →ₗ[ℝ] Jet T.bundle} (hD : ∀ i, I.IsScaleDerivation Φ (-1) (D i))
    (hcomm : ∀ i j p X, IsClassicalObservable univ p X → D i 0 (D j 0 X) = -D j 0 (D i 0 X))
    {K : Kernel T.bundle 2} (hK : IsRegularisedKernel (Φ 0) K)
    (hd : ∀ i p (X : Series T.bundle), (∀ l, IsClassicalObservable univ p (X l)) → ∀ l,
      scaleDifferential T.differential K (I.interaction (Φ 0)) (fun l => D i 0 (X l)) l +
        D i 0 (scaleDifferential T.differential K (I.interaction (Φ 0)) X l) = derivJet i (X l)) :
    ∃ H : τ.TrivialisingHomotopy, ∀ i, H.η i = (hD i).derivation hF hΦ := by
  have huniv : ∀ {U : Opens (EuclideanSpace ℝ (Fin n))} {p} (a : (F.obj U).X p) l,
      IsClassicalObservable univ p ((e U p a).family (Φ 0) l) := fun a l =>
    ((hF.apply_mem _ _ a).mono isOpen_univ (subset_univ _)).isClassicalObservable (Φ 0) l
  refine ⟨⟨fun i => (hD i).derivation hF hΦ, fun i U p q h =>
    (hD i).isScalarlyBoundedMap_derivation hF hΦ U h, fun i j U p q r h h' a => ?_,
    fun i U p q r h h' a => ?_⟩, fun _ => rfl⟩
  · refine hF.ext_of_family_eq (Φ 0) (funext fun l => ?_)
    have h1 : (-(e U r) (((hD j).derivation hF hΦ).app U h'
        (((hD i).derivation hF hΦ).app U h a))).family (Φ 0) l =
      -((e U r) (((hD j).derivation hF hΦ).app U h'
        (((hD i).derivation hF hΦ).app U h a))).family (Φ 0) l := rfl
    rw [map_neg, h1]
    simp only [IsScaleDerivation.family_derivation]
    exact hcomm i j p _ (huniv a l)
  · obtain rfl : q + 1 = p := by omega
    obtain rfl : q + 1 + 1 = r := by omega
    refine hF.ext_of_family_eq (Φ 0) (funext fun l => ?_)
    have h1 : ∀ O O' : QuantumSeries G, (O + O').family (Φ 0) l = O.family (Φ 0) l +
      O'.family (Φ 0) l := fun _ _ => rfl
    have h2 : (e U q (((hD i).derivation hF hΦ).app U h a)).family (Φ 0) =
        fun j => D i 0 ((e U (q + 1) a).family (Φ 0) j) := funext fun j =>
      (hD i).family_derivation hF hΦ U h a 0 j
    rw [hτ i U _ _ (add_zero _) a l, map_add, h1, hF.family_d _ hK, h2,
      (hD i).family_derivation hF hΦ, hF.family_d _ hK]
    exact hd i _ _ (huniv a) l

end BVTheory.Quantisation
