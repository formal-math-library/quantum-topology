import Canon.Lemmas.ClassicalLanglands.Picard.EllipticWitness.Jacobian

/-!
# A constant family is not the Poincaré bundle

A family of line bundles on an abelian variety that does not depend on the parameter is not
universal, unless the parameter scheme is a point: it is the same along all morphisms.  So the dual
of an abelian variety of positive dimension is not the dual for every family in `Pic⁰` over it.

## Main statements

* `Checks.ConstantPoincare.subsingleton_hom`.
* `Checks.ConstantPoincare.exists_not_isDualAbelianVariety`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry

namespace Checks.ConstantPoincare

variable {k : Type u} [Field k]

/-- If a constant family makes `D` the dual of `A`, there is at most one morphism to `D`. -/
theorem subsingleton_hom {A D : Over (Spec (CommRingCat.of k))} [GrpObj A] [IsAbelianVariety A]
    [GrpObj D] {Q : RigidifiedLineBundle η[A] D}
    (h : IsDualAbelianVariety A D (Q.pullback (1 : D ⟶ D))) (T : Over (Spec (CommRingCat.of k))) :
    Subsingleton (T ⟶ D) := by
  have key (f : T ⟶ D) : ((Q.pullback (1 : D ⟶ D)).pullback f).Isomorphic (Q.pullback 1) := by
    have := RigidifiedLineBundle.pullback_comp Q (1 : D ⟶ D) f
    rwa [MonObj.comp_one] at this
  exact ⟨fun f g => (h.universal T _ (h.hasPicZeroFibres.pullback f)).unique
    (.refl _) ((key g).trans (key f).symm)⟩

/-- Over an algebraically closed field of characteristic zero there is an abelian variety `A` of
positive dimension with its dual `D` and a family in `Pic⁰` over `D` that is not the Poincaré
bundle. -/
theorem exists_not_isDualAbelianVariety (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] :
    ∃ (A : Over (Spec (CommRingCat.of k))) (_ : GrpObj A) (_ : IsAbelianVariety A)
      (D : Over (Spec (CommRingCat.of k))) (Q P : RigidifiedLineBundle η[A] D),
      0 < topologicalKrullDim A.left ∧ IsDualAbelianVariety A D Q ∧ HasPicZeroFibres P.bundle.1 ∧
        ¬ IsDualAbelianVariety A D P := by
  obtain ⟨A, _, hA, D, _, Q, hQ, -, -, hdim, b, hb⟩ := exists_isDualAbelianVariety_positive k
  exact ⟨A, _, hA, D, Q, Q.pullback (1 : D ⟶ D), hdim, hQ, hQ.hasPicZeroFibres.pullback _,
    fun h => hb ((subsingleton_hom h _).elim _ _)⟩

end Checks.ConstantPoincare
