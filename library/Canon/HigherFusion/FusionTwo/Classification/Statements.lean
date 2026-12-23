import Canon.HigherFusion.FusionTwo.Classification.Spec
import Canon.HigherFusion.FusionTwo.Classification.WittClass
import Canon.HigherFusion.FusionTwo.Classification.Multifusion
import Canon.HigherCat.EquivariantWeakEquivalence
import Canon.HigherCat.HomotopyFiberProduct
import Canon.TensorCat.Dominant
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.CharP.Defs

/-!
# Statement: the classification of multifusion 2-categories by Delphic squares
-/

universe u

open CategoryTheory MonoidalCategory TensorCat Simplicial

namespace HigherFusion

/-- **Classification of multifusion 2-categories.** Let `k` be algebraically closed of
characteristic zero.  Multifusion 2-categories are given in semistrict form, as multifusion
linear Gray monoids, which is no restriction by the coherence and strictification theorems.

For every multifusion 2-category `C` the forgetful functor `Ω Z(C) ⟶ Ω C` lands in the Müger
centre `Z₂(Ω C)` and is faithful and dominant as a functor to it; `Ω Z(C)` and `Z₂(Ω C)` are
symmetric multifusion categories, so that this symmetric monoidal functor is identified with a
faithful dominant `π : E ⥤ F` between such; and for any identification of it with `π : E ⥤ F`,
the map `Spec F ⟶ Spec E` is surjective on path components and injective on fundamental groups.

For every faithful dominant braided linear functor `π : E ⥤ F` of symmetric multifusion
categories, the 3-groupoid of multifusion 2-categories identified with `π` is equivalent to the
homotopy pullback of `Map(Spec F, BMF1C^ndeg(sVect))` and `Map(Spec E, Witt(sVect))` over
`Map(Spec F, Witt(sVect))`, spaces of equivariant maps, along `[-]` and restriction.  The
2-groupoid `BMF1C^ndeg(sVect)` and the 4-groupoid `Witt(sVect)` enter through Kan complexes `B`
and `W` equivalent to them as superspaces, and `[-]` through an equivariant map between these that
is unique up to homotopy; no space in the statement depends on their choice.

Catalogue: qt-thm-w-classification-of-multifusion-2-categories-by-co
First proved or stated (we believe): Décoppet, Huston, Johnson-Freyd, Nikshych, Penneys, Plavnik, Reutter, Yu (2024), The Classification of Fusion 2-Categories.
See more: dhjnppry-classification-fusion-2 p.9 -/
theorem multifusionTwoCategory_classification (k : Type u) [Field k] [IsAlgClosed k]
    [CharZero k] :
    (∀ C : LinearGrayCat.{u, u} k (Fin 1), C.IsMultifusion →
      (∃ h : ∀ z : C.CentralEnd,
          mugerCenter (C.EndUnit 0) ((LinearGrayCat.CentralEnd.eval (D := C) 0).obj z),
        ((mugerCenter (C.EndUnit 0)).lift (LinearGrayCat.CentralEnd.eval 0) h).Faithful ∧
          IsDominant ((mugerCenter (C.EndUnit 0)).lift (LinearGrayCat.CentralEnd.eval 0) h)) ∧
      ∃ (E : Type (u + 1)) (_ : Category.{u} E) (_ : Preadditive E) (_ : Linear k E)
        (_ : MonoidalCategory E) (_ : SymmetricCategory E) (F : Type (u + 1))
        (_ : Category.{u} F) (_ : Preadditive F) (_ : Linear k F) (_ : MonoidalCategory F)
        (_ : SymmetricCategory F) (π : E ⥤ F) (_ : π.Braided) (_ : π.Additive)
        (_ : π.Linear k) (J : C.CentralFunctor E),
        IsMultifusion k E ∧ IsMultifusion k F ∧ π.Faithful ∧ IsDominant π ∧
          Nonempty (Identification.{u, u} (k := k) π ⟨C, J⟩)) ∧
    (∀ (E F : Type (u + 1)) [Category.{u} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
        [SymmetricCategory E] [IsMultifusion k E] [Category.{u} F] [Preadditive F] [Linear k F]
        [MonoidalCategory F] [SymmetricCategory F] [IsMultifusion k F] (π : E ⥤ F) [π.Braided]
        [π.Additive] [π.Linear k],
      (∃ C : CentralCat.{u, u} k (Fin 1) E, Nonempty (Identification π C)) →
        (SuperFiberFunctor.restrict (k := k) π).EssSurj ∧
          (SuperFiberFunctor.restrict (k := k) π).Faithful) ∧
    ∃ (B W : Superspace.{u + 1}) (_ : SSet.KanComplex B.X) (_ : SSet.KanComplex W.X)
      (v : nondegenerateSpace k ⟶ B) (w : witt k ⟶ W) (Br : B ⟶ W),
      HigherCat.IsEquivariantWeakEquivalence v ∧ HigherCat.IsEquivariantWeakEquivalence w ∧
      IsWittClass v w Br ∧
      (∀ Br' : B ⟶ W, IsWittClass v w Br' → Superspace.Homotopic Br Br') ∧
      ∀ (E F : Type (u + 1)) [Category.{u} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
        [SymmetricCategory E] [IsMultifusion k E] [Category.{u} F] [Preadditive F] [Linear k F]
        [MonoidalCategory F] [SymmetricCategory F] [IsMultifusion k F] (π : E ⥤ F) [π.Braided]
        [π.Additive] [π.Linear k],
        π.Faithful → IsDominant π →
        ∃ f : (identificationSpace.{u, u} (k := k) π : SSet.{u + 1}) ⟶
            HigherCat.hoPullback (Superspace.mapSpacePost (spec k F) Br)
              (Superspace.mapSpacePre (specMap π) W),
          HigherCat.IsWeakEquivalence f := sorry

end HigherFusion
