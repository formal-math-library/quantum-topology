/-
Dilations commute with the operations on the quantum observables of a free theory of forms.
-/
import Canon.Lemmas.FieldTheory.FormTheory.QuantumDilation
import Canon.Lemmas.FieldTheory.FormTheory.QuantumTranslation

/-!
# Dilations and operations on quantum observables

The dilations of the quantum observables of a free theory of forms are chain maps.  They commute
with the contraction with the radial vector field, which is a derivation of the algebra.

## Main definitions

* `BVTheory.PairedForms.dilateHom`: the chain maps.
* `BVTheory.PairedForms.radialDerivation`: the derivation.

## Main results

* `BVTheory.PairedForms.scaleDifferential_dilateJet`: the differential of the dilates.
* `BVTheory.PairedForms.family_radialDerivation`: the derivation at the scales.
-/

open scoped Manifold ContDiff
open FurtherTheory.BVExamples TopologicalSpace Real Set

noncomputable section

namespace BVTheory

/-- The derivation of an operator that commutes with the pull-back of fields along dilations. -/
theorem IsFieldOperator.observableDerivation_dilateJet {n : ℕ}
    {E : FieldBundle n (EuclideanSpace ℝ (Fin n))} {w : Fin E.size → ℕ} {a p : ℤ} {Q : FieldOp E}
    (hQ : IsFieldOperator a Q) (ha : Odd a) (hE : ∀ x, E.proj x = 1)
    (hw : ∀ k, IsDilationInvariant w (linearInsertion Q k)) {A : Jet E}
    (hA : IsClassicalObservable univ p A) (t : ℝ) :
    observableDerivation Q (dilateJet w t A) = dilateJet w t (observableDerivation Q A) := by
  have h := hQ.isOddFieldMap ha
  rw [← h.coderivation_linearInsertion hA,
    ← h.coderivation_linearInsertion (dilateJet_mem hE (V := univ) (fun _ _ => trivial) hA),
    coderivation_dilateJet hQ.isLocalVectorField.isInsertion hw]

namespace PairedForms

variable {n N : ℕ} (X : PairedForms n (Fin N)) {p : ℤ}

/-- The contraction with the radial vector field commutes with dilations. -/
theorem derivation_dilateJet {A : Jet X.fields} (hA : IsClassicalObservable univ p A) (t : ℝ) :
    X.derivation (fun x => -x) (dilateJet X.weight t A) =
      dilateJet X.weight t (X.derivation (fun x => -x) A) := by
  rw [derivation, affineDerivation_zero_left _ hA, affineDerivation_zero_left _
    (dilateJet_mem (fun _ => rfl) (V := univ) (fun _ _ => trivial) hA)]
  exact (X.isFieldOperator_contraction contDiff_neg).observableDerivation_dilateJet odd_neg_one
    (fun _ => rfl) X.isDilationInvariant_contraction hA t

/-- **Dilations shift the differentials at the scales.** -/
theorem scaleDifferential_dilateJet {Y : Series X.fields}
    (hY : ∀ i, IsClassicalObservable univ p (Y i)) (σ l : ℝ) (i : ℕ) :
    scaleDifferential X.deRham (X.regularised (σ + l)) 0
        (fun i => dilateJet X.weight (exp l) (Y i)) i =
      dilateJet X.weight (exp l) (scaleDifferential X.deRham (X.regularised σ) 0 Y i) := by
  have hK (σ : ℝ) := X.isRegularisedKernel_regularised σ
  have h0 (σ : ℝ) {Y : Series X.fields} (hY : ∀ i, IsClassicalObservable univ p (Y i)) :=
    scaleDifferential_zero (Q := X.deRham) (hK σ).1 (hK σ).isProper
      (fun x _ => (hK σ).apply_of_wordDegree_ne x) hY i
  rw [h0 σ hY, h0 (σ + l) fun i => dilateJet_mem (fun _ => rfl) (V := univ) (fun _ _ => trivial)
    (hY i), X.isEllipticComplex_deRham.isFieldOperator.observableDerivation_dilateJet odd_one
      (fun _ => rfl) X.isDilationInvariant_deRham (hY i), map_add, map_smul]
  rcases i with _ | i
  · simp [shiftSeq]
  · simp only [shiftSeq]
    rw [observableContract_dilateJet _ (hK _).1, X.dilateKernel_regularised]

section Algebra

variable {X} {F : PrefactorizationAlgebra.{0} (PowerSeries ℝ) (Rn n)}
  {e : ∀ U p, (F.obj U).X p →ₗ[PowerSeries ℝ] QuantumSeries X.gaugeFixing}
  {mul : QuantumSeries X.gaugeFixing → QuantumSeries X.gaugeFixing → QuantumSeries X.gaugeFixing}
  {d : QuantumSeries X.gaugeFixing → QuantumSeries X.gaugeFixing}
  (hF : X.quantisation.IsObservablesAlgebra F e mul d) {U V : Opens (Rn n)}

include hF

theorem isObservable_univ (a : (F.obj U).X p) :
    X.quantisation.IsObservable univ p (e U p a).family :=
  (hF.apply_mem U p a).mono isOpen_univ (subset_univ _)

/-- The differential of an observable at a scale. -/
theorem family_differential {O : QuantumSeries X.gaugeFixing}
    (hO : X.quantisation.IsObservable (U : Set (Rn n)) p O.family) (σ : ℝ) (i : ℕ) :
    (d O).family (X.scale σ) i =
      scaleDifferential X.deRham (X.regularised σ) 0 (O.family (X.scale σ)) i := by
  obtain ⟨a, rfl⟩ : O ∈ range (e U p) := hF.range_eq U p ▸ hO
  rw [← hF.map_d]
  exact hF.family_d a (X.isRegularisedKernel_regularised σ) i

/-- **Dilations give chain maps** between the values of the algebra of quantum observables. -/
def dilateHom {t : ℝ} (h : t ∈ PrefactorizationAlgebra.dilationDomain U V) : F.obj U ⟶ F.obj V :=
  have huniv : ∀ {p} {O : QuantumSeries X.gaugeFixing}, X.quantisation.IsObservable
      (U : Set (Rn n)) p O.family → X.quantisation.IsObservable univ p O.family := fun hO =>
    hO.mono isOpen_univ (subset_univ _)
  have hmem : ∀ {p} {O : QuantumSeries X.gaugeFixing}, X.quantisation.IsObservable
      (U : Set (Rn n)) p O.family → X.quantisation.IsObservable (V : Set (Rn n)) p
        (X.dilate (log t) O).family := fun hO =>
    isObservable_dilate hO V.isOpen (by rw [exp_log h.1]; exact h.2)
  hF.homOn (X.dilate (log t)) (fun _ _ => hmem)
    (fun p O hO O' hO' => by
      refine (hmem (hF.add_mem hO hO')).ext_of_family_eq (hF.add_mem (hmem hO) (hmem hO'))
        (Ψ := X.scale 0) (funext fun i =>
          (family_dilate (huniv (hF.add_mem hO hO')) _ 0 i).trans ?_)
      exact (map_add _ (O.family _ i) (O'.family _ i)).trans (congrArg₂ (· + ·)
        (family_dilate (huniv hO) _ 0 i).symm (family_dilate (huniv hO') _ 0 i).symm))
    (fun p c O hO => by
      refine (hmem (hF.smul_mem c hO)).ext_of_family_eq (hF.smul_mem c (hmem hO))
        (Ψ := X.scale 0) (funext fun i =>
          (family_dilate (huniv (hF.smul_mem c hO)) _ 0 i).trans ?_)
      refine (map_sum _ (fun q : ℕ × ℕ => PowerSeries.coeff q.1 c • O.family _ q.2)
        (Finset.HasAntidiagonal.antidiagonal i)).trans (Finset.sum_congr rfl fun q _ => ?_)
      rw [map_smul, ← family_dilate (huniv hO)])
    (fun p O hO => by
      have hd := hF.d_mem hO
      refine (hmem hd).ext_of_family_eq (hF.d_mem (hmem hO)) (Ψ := X.scale 0) (funext fun i => ?_)
      rw [family_dilate (huniv hd), family_differential hF hO, family_differential hF (hmem hO),
        funext fun i => family_dilate (huniv hO) (log t) 0 i, ← X.scaleDifferential_dilateJet
          ((huniv hO).isClassicalObservable _), sub_add_cancel])

theorem dilateHom_apply {t : ℝ} (h : t ∈ PrefactorizationAlgebra.dilationDomain U V)
    (a : (F.obj U).X p) : e V p ((dilateHom hF h).f p a) = X.dilate (log t) (e U p a) := by
  rw [dilateHom, hF.homOn_apply]

/-- The derivation of the algebra of quantum observables that is given by the contraction with the
radial vector field that points inwards. -/
def radialDerivation : F.Derivation (-1) :=
  (X.isScaleDerivation_derivation contDiff_neg X.sum_radial_propagator).derivation hF
    X.tendsToZero_scale_neg

/-- **The values of the derivation at the scales.** -/
theorem family_radialDerivation {q : ℤ} (h : p + -1 = q) (a : (F.obj U).X p) (σ : ℝ) :
    (e U q ((radialDerivation hF).app U h a)).family (X.scale σ) =
      fun i => X.derivation (fun x => -x) ((e U p a).family (X.scale σ) i) := by
  have h1 := isObservable_univ hF a
  have h2 := X.isPropagatorDifference_propagator (-(0 : ℕ)) σ
  have h3 := (X.isOddFieldMap_contraction contDiff_neg).isOddAffineField.isInvariantContraction
    h2.isContractionKernel.isSmoothKernel h2.isContractionKernel.apply_eq_zero
      (X.sum_radial_propagator _ _)
  rw [family_scale (isObservable_univ hF _) (-(0 : ℕ)), family_scale h1 (-(0 : ℕ))]
  refine Eq.trans (congrArg _ (funext fun i => ?_))
    (h3.expContract_map h2.isContractionKernel (h1.isClassicalObservable _))
  exact (X.isScaleDerivation_derivation contDiff_neg X.sum_radial_propagator).family_derivation hF
    X.tendsToZero_scale_neg U h a 0 i

end Algebra

end PairedForms

end BVTheory
