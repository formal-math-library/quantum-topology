import Canon.AlgebraicTopology.Quasicategory.Presentable.Basic
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
import Mathlib.CategoryTheory.Monoidal.Transport

namespace CategoryTheory.MonoidalCategory.DualizableObjectsWidening

/-- The instance: every object `σ` of the discrete monoidal category of `Perm (Fin 3)` is
dualizable; its dual is `σ⁻¹`, and the zigzag identities hold because the category is
discrete. -/
theorem mem_dualizableObjects_perm (X : Discrete (Equiv.Perm (Fin 3))) :
    dualizableObjects (Discrete (Equiv.Perm (Fin 3))) X :=
  ⟨{ rightDual := ⟨X.as⁻¹⟩
     exact :=
      { coevaluation' := Discrete.eqToHom (mul_inv_cancel X.as).symm
        evaluation' := Discrete.eqToHom (inv_mul_cancel X.as)
        coevaluation_evaluation' := Subsingleton.elim _ _
        evaluation_coevaluation' := Subsingleton.elim _ _ } }⟩

/-- The dropped hypothesis fails at that instance: the discrete monoidal category of
`Perm (Fin 3)` admits no braiding, since a braiding `(0 1) ⊗ (1 2) ≅ (1 2) ⊗ (0 1)` would make
the two transpositions commute. -/
theorem not_nonempty_braidedCategory_perm :
    ¬ Nonempty (BraidedCategory (Discrete (Equiv.Perm (Fin 3)))) := by
  rintro ⟨β⟩
  have h : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 = Equiv.swap 1 2 * Equiv.swap 0 1 :=
    Discrete.eq_of_hom (β.braiding ⟨Equiv.swap 0 1⟩ ⟨Equiv.swap 1 2⟩).hom
  exact absurd h (by decide)

/-- The source's assumption itself fails at that instance: the discrete monoidal category of
`Perm (Fin 3)` carries no symmetric monoidal structure. -/
theorem not_nonempty_symmetricCategory_perm :
    ¬ Nonempty (SymmetricCategory (Discrete (Equiv.Perm (Fin 3)))) :=
  fun ⟨s⟩ => not_nonempty_braidedCategory_perm ⟨s.toBraidedCategory⟩

end CategoryTheory.MonoidalCategory.DualizableObjectsWidening

namespace SSet.DualizableObjectsWidening

open CategoryTheory MonoidalCategory

/-- The homotopy category of the nerve of the discrete category of `Perm (Fin 3)` is equivalent
to that discrete category (the counit of the adjunction between `hoFunctor` and the nerve). -/
noncomputable def hoNerveEquiv :
    Discrete (Equiv.Perm (Fin 3)) ≌ hoFunctor.obj (nerve (Discrete (Equiv.Perm (Fin 3)))) :=
  (Cat.equivOfIso (nerveFunctorCompHoFunctorIso.app (Cat.of (Discrete (Equiv.Perm (Fin 3)))))).symm

/-- The monoidal structure of the discrete monoidal category of `Perm (Fin 3)`, transported along
`hoNerveEquiv` to the homotopy category of its nerve. -/
@[instance_reducible]
noncomputable def hoNerveMonoidal :
    MonoidalCategory (hoFunctor.obj (nerve (Discrete (Equiv.Perm (Fin 3))))) :=
  Monoidal.transport hoNerveEquiv

attribute [local instance] hoNerveMonoidal

/-- The instance: with the transported monoidal structure on its homotopy category, every vertex
of the nerve of the discrete category of `Perm (Fin 3)` lies in `SSet.dualizableObjects`, i.e.
`X^fd` is all of `X`. -/
theorem dualizableObjects_nerve_perm :
    SSet.dualizableObjects (nerve (Discrete (Equiv.Perm (Fin 3)))) = ⊤ := by
  have hsub : ∀ {A B : hoFunctor.obj (nerve (Discrete (Equiv.Perm (Fin 3))))} (f g : A ⟶ B),
      f = g := fun f g => hoNerveEquiv.inverse.map_injective (Subsingleton.elim _ _)
  have has : ∀ m : Discrete (Equiv.Perm (Fin 3)),
      (hoNerveEquiv.inverse.obj (hoNerveEquiv.functor.obj m)).as = m.as :=
    fun m => Discrete.eq_of_hom (hoNerveEquiv.unitIso.inv.app m)
  have hdual : ∀ Z : hoFunctor.obj (nerve (Discrete (Equiv.Perm (Fin 3)))),
      Nonempty (HasRightDual Z) := fun Z =>
    ⟨{ rightDual := hoNerveEquiv.functor.obj ⟨(hoNerveEquiv.inverse.obj Z).as⁻¹⟩
       exact :=
        { coevaluation' := hoNerveEquiv.functor.map (Discrete.eqToHom (by
            simp only [Discrete.monoidal_tensorObj_as, Discrete.monoidal_tensorUnit_as, has,
              mul_inv_cancel]))
          evaluation' := hoNerveEquiv.functor.map (Discrete.eqToHom (by
            simp only [Discrete.monoidal_tensorObj_as, Discrete.monoidal_tensorUnit_as, has,
              inv_mul_cancel]))
          coevaluation_evaluation' := hsub _ _
          evaluation_coevaluation' := hsub _ _ } }⟩
  exact le_antisymm le_top fun _ _ _ _ => hdual _

/-- The dropped hypothesis fails at that instance: the monoidal structure on the homotopy
category admits no braiding, so it is not the symmetric monoidal structure that a symmetric
monoidal ∞-category induces on its homotopy category. -/
theorem not_nonempty_braidedCategory_hoNerve :
    ¬ Nonempty (BraidedCategory (hoFunctor.obj (nerve (Discrete (Equiv.Perm (Fin 3)))))) := by
  rintro ⟨β⟩
  have has : ∀ m : Discrete (Equiv.Perm (Fin 3)),
      (hoNerveEquiv.inverse.obj (hoNerveEquiv.functor.obj m)).as = m.as :=
    fun m => Discrete.eq_of_hom (hoNerveEquiv.unitIso.inv.app m)
  have h : (hoNerveEquiv.inverse.obj (hoNerveEquiv.functor.obj
      (hoNerveEquiv.inverse.obj (hoNerveEquiv.functor.obj ⟨Equiv.swap 0 1⟩) ⊗
        hoNerveEquiv.inverse.obj (hoNerveEquiv.functor.obj ⟨Equiv.swap 1 2⟩)))).as =
      (hoNerveEquiv.inverse.obj (hoNerveEquiv.functor.obj
      (hoNerveEquiv.inverse.obj (hoNerveEquiv.functor.obj ⟨Equiv.swap 1 2⟩) ⊗
        hoNerveEquiv.inverse.obj (hoNerveEquiv.functor.obj ⟨Equiv.swap 0 1⟩)))).as :=
    Discrete.eq_of_hom (hoNerveEquiv.inverse.map (β.braiding
      (hoNerveEquiv.functor.obj ⟨Equiv.swap 0 1⟩) (hoNerveEquiv.functor.obj ⟨Equiv.swap 1 2⟩)).hom)
  simp only [has, Discrete.monoidal_tensorObj_as] at h
  exact absurd h (by decide)

end SSet.DualizableObjectsWidening
