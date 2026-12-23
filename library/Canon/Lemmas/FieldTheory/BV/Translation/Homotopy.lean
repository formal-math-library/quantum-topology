/-
Derivations of degree minus one that trivialise the translations of observables.
-/
import Canon.FieldTheory.BV.ObservablesAlgebra
import Canon.Lemmas.FieldTheory.AlgebraOfElementsDerivation
import Canon.Lemmas.FieldTheory.BV.Translation.Generator

/-!
# Trivialising the translations of observables

Local vector fields of degree `-1` that commute with one another, and whose commutators with the
brackets of a local L∞ algebra are the derivatives along the axes, trivialise the action of the
translations on its observables up to homotopy.

## Main results

* `BVTheory.LInfinityTheory.exists_trivialisingHomotopy`
-/

open scoped Manifold ContDiff
open FurtherTheory.BVExamples Set TopologicalSpace

noncomputable section

namespace BVTheory

variable {n : ℕ} {f : ℤ}

/-- The coderivation of a family of operators as a linear map. -/
def coderivationMap {E : FieldBundle n (EuclideanSpace ℝ (Fin n))} (f : ℤ)
    (P : (k : ℕ) → MultiOp E k) : Jet E →ₗ[ℝ] Jet E where
  toFun := coderivation f P
  map_add' := coderivation_add P
  map_smul' := coderivation_smul P

namespace LInfinityTheory

variable {T : LInfinityTheory n (EuclideanSpace ℝ (Fin n))}
  {F : PrefactorizationAlgebra.{0} ℝ (EuclideanSpace ℝ (Fin n))}
  {e : ∀ U p, (F.obj U).X p →ₗ[ℝ] Jet T.bundle}

/-- Maps of the values that are bounded maps of observables are bounded for the linear forms on
the values. -/
theorem isScalarlyBoundedMap_of_observables (hF : T.IsObservablesAlgebra F e)
    {U W : Opens (EuclideanSpace ℝ (Fin n))} {p q : ℤ} {D : Jet T.bundle → Jet T.bundle}
    (hD : IsScalarlyBoundedMap (observableValue (U : Set (EuclideanSpace ℝ (Fin n))))
      (observableValue (W : Set (EuclideanSpace ℝ (Fin n))))
      {O | IsClassicalObservable (U : Set (EuclideanSpace ℝ (Fin n))) p O} D)
    {φ : (F.obj U).X p → (F.obj W).X q} (hφ : ∀ a, e W q (φ a) = D (e U p a)) :
    IsScalarlyBoundedMap
      (fun ψ : {ψ | ∃ s, ψ = fun a => observableValue (U : Set (EuclideanSpace ℝ (Fin n))) s
        (e U p a)} => ψ.1)
      (fun ψ : {ψ | ∃ s, ψ = fun a => observableValue (W : Set (EuclideanSpace ℝ (Fin n))) s
        (e W q a)} => ψ.1) univ φ := by
  rintro B - hB ⟨_, s, rfl⟩
  obtain ⟨c, hc⟩ := hD (e U p '' B) (image_subset_iff.2 fun a _ => hF.apply_mem U p a)
    (fun t => by
      obtain ⟨c, hc⟩ := hB ⟨_, t, rfl⟩
      exact ⟨c, forall_mem_image.2 hc⟩) s
  exact ⟨c, forall_mem_image.2 fun a ha => by
    simpa only [hφ] using hc _ (mem_image_of_mem D (mem_image_of_mem _ ha))⟩

/-- The coderivation of a local vector field as a derivation of the algebra of observables. -/
def derivationOfField (hF : T.IsObservablesAlgebra F e) {P : (k : ℕ) → MultiOp T.bundle k}
    (hP : IsLocalVectorField f P) : F.Derivation f :=
  hF.derivation (coderivationMap f P) (fun _ _ _ ha => hP.mem ha) fun U _ _ _ ha _ hb =>
    coderivation_observableMul hP.isInsertion (hP.exists_compact U) ha hb

/-- The derivation on observables. -/
theorem derivationOfField_app (hF : T.IsObservablesAlgebra F e)
    {P : (k : ℕ) → MultiOp T.bundle k} (hP : IsLocalVectorField f P)
    (U : Opens (EuclideanSpace ℝ (Fin n))) {p q : ℤ} (h : p + f = q) (a : (F.obj U).X p) :
    e U q ((derivationOfField hF hP).app U h a) = coderivation f P (e U p a) :=
  hF.derivation_app _ _ _ U h a

/-- **A degree preserving operator on fields acts null homotopically** on observables when it is,
up to sign, the commutator of the brackets with a local vector field of degree `-1`. -/
theorem ceDifferential_coderivation_add (T : LInfinityTheory n (EuclideanSpace ℝ (Fin n)))
    {A : FieldOp T.bundle} (hA : IsFieldOperator 0 A) {P : (k : ℕ) → MultiOp T.bundle k}
    (hP : IsLocalVectorField (-1) P)
    (hd : ∀ k s, IsSmoothKernel s →
      compositeFamily P T.bracket k s + compositeFamily T.bracket P k s = -linearInsertion A k s)
    {U : Set (EuclideanSpace ℝ (Fin n))} {d : ℤ} {O : Jet T.bundle}
    (hO : IsClassicalObservable U d O) :
    T.ceDifferential (coderivation (-1) P O) + coderivation (-1) P (T.ceDifferential O) =
      coderivation 0 (linearInsertion A) O := by
  have hs : (-1 : ℝ) ^ ((-1 : ℤ) * 1) = -1 := by norm_num
  have h := coderivation_commutator hP.isInsertion T.isInsertion_bracket (hP.exists_compact U)
    T.exists_compact_bracket (R := linearInsertion A) hA.isInsertion_linearInsertion
    (fun k s hs' => by rw [hs, neg_one_smul, sub_eq_add_neg, ← neg_add, hd k s hs', neg_neg]) hO
  rw [hs, neg_one_smul, sub_neg_eq_add] at h
  rw [T.ceDifferential_eq_coderivation, T.ceDifferential_eq_coderivation]
  exact h

/-- **The translations of observables are trivialised up to homotopy** by local vector fields of
degree `-1` that commute with one another and whose commutators with the brackets are, up to sign,
the derivatives along the axes. -/
theorem exists_trivialisingHomotopy (hF : T.IsObservablesAlgebra F e)
    (hE : ∀ x, T.bundle.proj x = 1)
    (τ : F.TranslationAction fun U p =>
      {φ | ∃ s, φ = fun a => observableValue (U : Set (EuclideanSpace ℝ (Fin n))) s (e U p a)})
    (hτ : ∀ i U p a, e U p ((τ.deriv i).app U (add_zero p) a) = derivJet i (e U p a))
    {P : Fin n → (k : ℕ) → MultiOp T.bundle k} (hP : ∀ i, IsLocalVectorField (-1) (P i))
    (hcomm : ∀ i j k s, IsSmoothKernel s →
      compositeFamily (P i) (P j) k s + compositeFamily (P j) (P i) k s = 0)
    (hd : ∀ i k s, IsSmoothKernel s →
      compositeFamily (P i) T.bracket k s + compositeFamily T.bracket (P i) k s =
        -linearInsertion (partialDeriv i) k s) :
    ∃ H : τ.TrivialisingHomotopy, ∀ i U p q (h : p + -1 = q) (a : (F.obj U).X p),
      e U q ((H.η i).app U h a) = coderivation (-1) (P i) (e U p a) := by
  have hs1 : (-1 : ℝ) ^ ((-1 : ℤ) * -1) = -1 := by norm_num
  refine ⟨⟨fun i => derivationOfField hF (hP i), fun i U p q h => ?_, fun i j U p q r h h' a => ?_,
    fun i U p q r h h' a => ?_⟩, fun i U p q h a => derivationOfField_app hF (hP i) U h a⟩
  · exact isScalarlyBoundedMap_of_observables hF ((hP i).isScalarlyBoundedMap_coderivation U.isOpen)
      (derivationOfField_app hF (hP i) U h)
  · refine hF.injective U r ?_
    rw [map_neg]
    simp only [derivationOfField_app]
    have h1 := coderivation_commutator (hP i).isInsertion (hP j).isInsertion
      ((hP i).exists_compact U) ((hP j).exists_compact U) (R := 0) (fun k => isInsertion_zero _ k)
      (fun k s hs => by
        rw [hs1, neg_one_smul, sub_eq_add_neg, ← neg_add, hcomm i j k s hs, neg_zero]
        rfl) (hF.apply_mem U p a)
    rw [hs1, neg_one_smul, sub_neg_eq_add, coderivation_zero (hF.apply_mem U p a)] at h1
    exact eq_neg_of_add_eq_zero_right h1
  · obtain rfl : q + 1 = p := by omega
    obtain rfl : q + 1 + 1 = r := by omega
    refine hF.injective U (q + 1) ?_
    rw [map_add, hF.map_d, derivationOfField_app, derivationOfField_app, hF.map_d, hτ]
    rw [← coderivation_partialDeriv i (hF.apply_mem U (q + 1) a)]
    exact T.ceDifferential_coderivation_add (isFieldOperator_partialDeriv hE i) (hP i) (hd i)
      (hF.apply_mem U (q + 1) a)

end LInfinityTheory

end BVTheory
