/-
Chevalley restriction and the nilpotent cone for a torus with a root decomposition.
-/
import Canon.Lemmas.ClassicalLanglands.NilpotentCone.TorusRestriction
import Canon.Lemmas.ClassicalLanglands.NilpotentCone.WeylReflections

/-!
# Chevalley restriction from a root decomposition

Let a torus `T` in a connected group `G` have a root decomposition.  Restriction identifies the
invariant functions on `Lie G` with those of the Weyl group on `Lie T`, degree by degree; so they
are polynomial in as many homogeneous generators as the rank, and the common zeros of those of
positive degree form the nilpotent cone.

## Main results

* `HopfAlgebra.RootDecomposition.exists_restrictionEquiv`: the isomorphism.
* `HopfAlgebra.RootDecomposition.exists_invariant_generators`: the generators.
* `HopfAlgebra.RootDecomposition.nilpotentCone_eq_commonZeros`: the cone.
-/

noncomputable section

open Module WithConv

universe u

attribute [local instance 100] LieRing.ofAssociativeRing

namespace HopfAlgebra.RootDecomposition

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] {ι Y : Type*} [AddCommGroup Y] [Finite ι]
  {φ : H →ₐc[k] AddMonoidAlgebra k X} {R : RootDatum ι X Y} (F : RootDecomposition φ R)

include F in
/-- **Restriction is an isomorphism of graded algebras.** -/
theorem exists_restrictionEquiv :
    ∃ e : (lieAdjointRepresentation k H).polynomialInvariantFunctions ≃ₐ[k]
        Representation.polynomialInvariantFunctions
          ((LinearEquiv.automorphismGroup.toLinearMapMonoidHom).comp (torusWeylGroup φ).subtype),
      (∀ (f : (lieAdjointRepresentation k H).polynomialInvariantFunctions) x,
        (e f : PointDerivation k (AddMonoidAlgebra k X) → k) x =
        (f : PointDerivation k H → k) (PointDerivation.map φ x)) ∧
      ∀ n (f : (lieAdjointRepresentation k H).polynomialInvariantFunctions),
        (f : PointDerivation k H → k) ∈
          homogeneousPolynomialFunctions k (PointDerivation k H) n ↔
        (e f : PointDerivation k (AddMonoidAlgebra k X) → k) ∈
          homogeneousPolynomialFunctions k (PointDerivation k (AddMonoidAlgebra k X)) n := by
  let res : (lieAdjointRepresentation k H).polynomialInvariantFunctions →ₐ[k]
      Representation.polynomialInvariantFunctions
        ((LinearEquiv.automorphismGroup.toLinearMapMonoidHom).comp (torusWeylGroup φ).subtype) :=
    { toFun := fun f => ⟨(f : PointDerivation k H → k) ∘ PointDerivation.map φ,
        comp_mem_polynomialFunctions f.2.1 (PointDerivation.map φ).toLinearMap,
        fun σ x => polynomialInvariantFunctions_map_apply_torusWeylGroup f.2 σ.2 x⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  have hres : Function.Bijective res := by
    refine ⟨fun f g h => Subtype.ext (sub_eq_zero.1 ?_), fun f => ?_⟩
    · exact eq_zero_of_forall_map_eq_zero F.isRootSpanned (sub_mem f.2 g.2) fun x =>
        sub_eq_zero.2 (congrFun (congrArg Subtype.val h) x)
    · obtain ⟨G, ⟨hG, hGf⟩, -⟩ := existsUnique_polynomialInvariantFunctions_comp_map_eq
        F.surjective F.isRootSpanned f.2.1 fun σ hσ x => f.2.2 ⟨σ, hσ⟩ x
      exact ⟨⟨G, hG⟩, Subtype.ext (funext hGf)⟩
  refine ⟨AlgEquiv.ofBijective res hres, fun f x => rfl, fun n f =>
    ⟨fun hf => comp_mem_homogeneousPolynomialFunctions hf (PointDerivation.map φ).toLinearMap,
      fun hf => mem_homogeneousPolynomialFunctions_of_comp_map F.isRootSpanned f.2 hf.2⟩⟩

variable [ConnectedSpace (PrimeSpectrum H)]

include F in
/-- **The invariants are a polynomial algebra on homogeneous generators.** -/
theorem exists_invariant_generators :
    ∃ (d : Fin (finrank ℤ X) → ℕ)
        (f : Fin (finrank ℤ X) → (lieAdjointRepresentation k H).polynomialInvariantFunctions),
      (∀ i, 0 < d i ∧ (f i : PointDerivation k H → k) ∈
        homogeneousPolynomialFunctions k (PointDerivation k H) (d i)) ∧
      Function.Bijective (MvPolynomial.aeval (R := k) f) := by
  obtain ⟨e, -, hed⟩ := F.exists_restrictionEquiv
  obtain ⟨d, f, hdf, hbij⟩ := F.exists_torusWeylGroup_invariants_generators
  refine ⟨d, fun i => e.symm (f i), fun i => ⟨(hdf i).1, (hed _ _).2 ?_⟩, ?_⟩
  · rw [e.apply_symm_apply]
    exact (hdf i).2
  · have h : MvPolynomial.aeval (R := k) (fun i => e.symm (f i)) =
        e.symm.toAlgHom.comp (MvPolynomial.aeval f) :=
      MvPolynomial.algHom_ext fun i => by simp
    rw [h]
    exact e.symm.bijective.comp hbij

omit [Module.Free ℤ X] [Module.Finite ℤ X] [ConnectedSpace (PrimeSpectrum H)] in
include F in
/-- The nilpotent cone is the set of common zeros of the homogeneous invariants of positive
degree. -/
theorem nilpotentCone_eq_commonZeros :
    {x : PointDerivation k H | ∀ n, 0 < n →
        ∀ f ∈ (lieAdjointRepresentation k H).polynomialInvariantFunctions,
          f ∈ homogeneousPolynomialFunctions k (PointDerivation k H) n → f x = 0} =
      nilpotentCone k H :=
  Set.ext fun x => (forall₂_congr fun _ _ => ⟨fun h f hf hf' => h f hf' hf,
    fun h f hf hf' => h f hf' hf⟩).trans
      (forall_invariant_eq_zero_iff_mem_nilpotentCone F.surjective F.isRootSpanned x)

end HopfAlgebra.RootDecomposition
