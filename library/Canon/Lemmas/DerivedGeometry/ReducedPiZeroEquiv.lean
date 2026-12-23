import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.FunctorFibre

/-!
# Algebras as components

Every algebra is the algebra of components of an animated algebra, the discrete one. For a reduced
algebra these are also the reduced components.

## Main results

* `DerivedGeometry.exists_piZero_equiv`, `DerivedGeometry.exists_reducedPiZero_equiv`.
-/

universe u

open CategoryTheory Simplicial Opposite

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- An algebra is `π₀` of an animated algebra. -/
theorem exists_piZero_equiv (R : Type u) [CommRing R] [Algebra k R] :
    ∃ A : (animatedAlgebras k) _⦋0⦌,
      Nonempty (R ≃ₐ[k] ((animatedAlgebras.piZero k).app _ A).obj 0) := by
  obtain ⟨Φ, ⟨e⟩, h⟩ := exists_functor_ofAlgebraFunctor_piZero k
  let S := CommAlgCat.of k R
  have h' := congrArg (fun g => (g.app (op ⦋0⦌) (ComposableArrows.mk₀ S)).obj 0) h
  exact ⟨_, ⟨CommAlgCat.algEquivOfIso ((eqToIso h' ≪≫ e.app S).symm)⟩⟩

/-- A reduced algebra is the reduced quotient of `π₀` of an animated algebra. -/
theorem exists_reducedPiZero_equiv (R : Type u) [CommRing R] [Algebra k R] [IsReduced R] :
    ∃ A : (animatedAlgebras k) _⦋0⦌,
      Nonempty (R ≃ₐ[k] ((animatedAlgebras.reducedPiZero k).app _ A).obj 0) := by
  obtain ⟨e⟩ := nonempty_reducedPiZero_ofAlgebraFunctor_iso k (CommAlgCat.of k R)
  have hq : Function.Bijective (Ideal.Quotient.mkₐ k (nilradical R)) :=
    ⟨(RingHom.injective_iff_ker_eq_bot (Ideal.Quotient.mk (nilradical R))).2
      (Ideal.mk_ker.trans (nilradical_eq_zero R)), Ideal.Quotient.mk_surjective⟩
  exact ⟨_, ⟨(AlgEquiv.ofBijective _ hq).trans (CommAlgCat.algEquivOfIso e.symm)⟩⟩

end DerivedGeometry

end
