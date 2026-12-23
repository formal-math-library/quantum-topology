import Mathlib.Algebra.Homology.CochainComplexOpposite
import Mathlib.Algebra.Homology.Factorizations.CM5a
import Mathlib.CategoryTheory.Preadditive.Injective.Basic

/-!
# Projective resolutions of bounded above complexes

In an abelian category with enough projectives, a cochain complex that vanishes above degree `n`
receives a quasi-isomorphism from a complex of projective objects that vanishes above degree `n`.
This is the dual of the existence of injective resolutions of bounded below complexes.
-/

open CategoryTheory Limits Opposite

namespace CochainComplex

variable {C : Type*} [Category C] [Abelian C]

/-- A cochain complex in degrees `≤ n` receives a quasi-isomorphism from a complex of projective
objects in degrees `≤ n`. -/
theorem exists_quasiIso_projective_of_isStrictlyLE [EnoughProjectives C]
    (K : CochainComplex C ℤ) (n : ℤ) [K.IsStrictlyLE n] :
    ∃ (P : CochainComplex C ℤ) (p : P ⟶ K),
      P.IsStrictlyLE n ∧ (∀ i, Projective (P.X i)) ∧ QuasiIso p := by
  have : ((opEquivalence C).functor.obj (op K)).IsStrictlyGE (-n) :=
    (isStrictlyGE_iff _ _).2 fun i hi ↦ (K.isZero_of_isStrictlyLE n (-i) (by lia)).op
  obtain ⟨L, ι, _, hL, _⟩ := Plus.modelCategoryQuillen.exists_quasiIso_injective
    ((opEquivalence C).functor.obj (op K)) (-n)
  refine ⟨((opEquivalence C).inverse.obj L).unop,
    ((opEquivalence C).unitIso.hom.app (op K) ≫ (opEquivalence C).inverse.map ι).unop,
    (isStrictlyLE_iff _ _).2 fun i hi ↦ (L.isZero_of_isStrictlyGE (-n) (-i) (by lia)).unop,
    fun i ↦ inferInstanceAs (Projective (L.X (-i)).unop), ?_⟩
  have : QuasiIso ((opEquivalence C).inverse.map ι).unop := by
    refine ⟨fun i ↦ ?_⟩
    rw [quasiIsoAt_iff' _ (i - 1) i (i + 1) (by simp) (by simp)]
    have h : QuasiIsoAt ι (-i) := inferInstance
    rw [quasiIsoAt_iff' _ (-(i + 1)) (-i) (-(i - 1)) (by simp; lia) (by simp; lia)] at h
    exact ShortComplex.quasiIso_unopMap
      ((HomologicalComplex.shortComplexFunctor' Cᵒᵖ (.up ℤ) (-(i + 1)) (-i) (-(i - 1))).map ι)
  rw [unop_comp]
  infer_instance

end CochainComplex
