/-
Derivations of degree minus one that trivialise the dilations of observables.
-/
import Canon.Lemmas.FieldTheory.BV.Dilation.Action

/-!
# Trivialising the dilations of observables

A local vector field of degree `-1` and square zero that commutes with dilations, and whose
commutator with the brackets of a local L∞ algebra is the Lie derivative along the Euler field,
trivialises the action of the dilations on its observables up to homotopy.

## Main results

* `BVTheory.LInfinityTheory.exists_dilationHomotopy`
-/

open scoped Manifold ContDiff
open Set TopologicalSpace PrefactorizationAlgebra

noncomputable section

namespace BVTheory.LInfinityTheory

variable {n : ℕ} {T : LInfinityTheory n (EuclideanSpace ℝ (Fin n))}
  {F : PrefactorizationAlgebra.{0} ℝ (EuclideanSpace ℝ (Fin n))}
  {e : ∀ U p, (F.obj U).X p →ₗ[ℝ] Jet T.bundle} {w : Fin T.bundle.size → ℕ}

/-- **The dilations of observables are trivialised up to homotopy** by a local vector field of
degree `-1` and square zero that commutes with dilations and whose commutator with the brackets is,
up to sign, the Lie derivative along the Euler field. -/
theorem exists_dilationHomotopy (hF : T.IsObservablesAlgebra F e) (hE : ∀ x, T.bundle.proj x = 1)
    (δ : F.DilationAction fun U p =>
      {φ | ∃ s, φ = fun a => observableValue (U : Set (EuclideanSpace ℝ (Fin n))) s (e U p a)})
    (hδ : ∀ t U V (h : t ∈ dilationDomain U V) p (a : (F.obj U).X p),
      e V p ((δ.dilate h).f p a) = dilateJet w t (e U p a))
    (hδ' : ∀ U p q (h : p + 0 = q) (a : (F.obj U).X p),
      e U q (δ.deriv.app U h a) = coderivation 0 (linearInsertion (eulerOp w)) (e U p a))
    {P : (k : ℕ) → MultiOp T.bundle k} (hP : IsLocalVectorField (-1) P)
    (hw : ∀ k, IsDilationInvariant w (P k))
    (hsq : ∀ k s, IsSmoothKernel s → compositeFamily P P k s = 0)
    (hd : ∀ k s, IsSmoothKernel s → compositeFamily P T.bracket k s +
      compositeFamily T.bracket P k s = -linearInsertion (eulerOp w) k s) :
    ∃ H : δ.TrivialisingHomotopy, ∀ U p q (h : p + -1 = q) (a : (F.obj U).X p),
      e U q (H.η.app U h a) = coderivation (-1) P (e U p a) := by
  have he := derivationOfField_app hF hP
  refine ⟨⟨derivationOfField hF hP, fun U p q h => ?_, fun {t U V} ht p q h a => ?_,
    fun U p q r h h' a => ?_, fun U p q r h h' a => ?_⟩, fun U p q h a => he U h a⟩
  · exact isScalarlyBoundedMap_of_observables hF (hP.isScalarlyBoundedMap_coderivation U.isOpen)
      (he U h)
  · refine hF.injective V q ?_
    rw [he, hδ, hδ, he, coderivation_dilateJet hP.isInsertion hw]
  · refine hF.injective U r ?_
    have hs1 : (-1 : ℝ) ^ ((-1 : ℤ) * -1) = -1 := by norm_num
    have h1 := coderivation_commutator hP.isInsertion hP.isInsertion (hP.exists_compact U)
      (hP.exists_compact U) (R := 0) (fun k => isInsertion_zero _ k)
      (fun k s hs => by rw [hsq k s hs, smul_zero, sub_zero]; rfl) (hF.apply_mem U p a)
    rw [hs1, neg_one_smul, sub_neg_eq_add, coderivation_zero (hF.apply_mem U p a),
      ← two_smul ℝ] at h1
    rw [he, he, map_zero]
    exact (smul_eq_zero.1 h1).resolve_left two_ne_zero
  · obtain rfl : q + 1 = p := by omega
    obtain rfl : q + 1 + 1 = r := by omega
    refine hF.injective U (q + 1) ?_
    rw [map_add, hF.map_d, he, he, hF.map_d, hδ']
    exact T.ceDifferential_coderivation_add (isFieldOperator_eulerOp hE w) hP hd
      (hF.apply_mem U (q + 1) a)

end BVTheory.LInfinityTheory
