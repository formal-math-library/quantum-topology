/-
Tensor products of free cocompletions under equivalences of the factors.
-/
import Canon.Bridge.Proofs.SkeinHomology.FreeProducts

/-!
# Free cocompletions and equivalences of the factors

A functor of several variables on small linear categories which is universal for linear functors
out of them gives, after linear equivalences of the factors, a universal functor of several
variables on their free cocompletions.

## Main results

* `FactorizationHomology.Bridge.exists_isUniversal_leftModule_pi`: a tensor product stays one
  after linear equivalences of the factors.
-/

universe w v v₁ u u₁

open CategoryTheory CategoryTheory.Limits PrTensor MonoidalCategory
open FactorizationHomology.Bridge

noncomputable section

namespace FactorizationHomology.Bridge

variable {k : Type w} [CommRing k] {J : Type} [DecidableEq J]

/-- A functor linear in each variable, after linear functors in each, is linear in each. -/
theorem isMultilinear_pi_comp {C C' : J → Type u} [∀ j, Category.{v} (C j)]
    [∀ j, Category.{v} (C' j)] [∀ j, Preadditive (C j)] [∀ j, Linear k (C j)]
    [∀ j, Preadditive (C' j)] [∀ j, Linear k (C' j)] {E : Type u₁} [Category.{v₁} E]
    [Preadditive E] [Linear k E] {G : (∀ j, C' j) ⥤ E} (hG : G.IsSlotwiseLinear k)
    (e : ∀ j, C j ⥤ C' j) [∀ j, (e j).Additive] [∀ j, (e j).Linear k] :
    (Functor.pi e ⋙ G).IsSlotwiseLinear k :=
  isMultilinear_iff_single.2 fun j x => by
    obtain ⟨_, _⟩ := isMultilinear_iff_single.1 hG j fun i => (e i).obj (x i)
    rw [← Functor.assoc, single_comp_pi, Functor.assoc]
    exact ⟨inferInstance, inferInstance⟩

variable [Finite J] {C C' : J → Type w} [∀ j, SmallCategory (C j)] [∀ j, SmallCategory (C' j)]
  [∀ j, Preadditive (C j)] [∀ j, Linear k (C j)] [∀ j, Preadditive (C' j)]
  [∀ j, Linear k (C' j)] {A : Type w} [SmallCategory A] [Preadditive A] [Linear k A]

/-- **A tensor product stays one after linear equivalences of the factors**: its free cocompletion
is universal among functors of several variables on the free cocompletions of the new factors. -/
theorem exists_isUniversal_leftModule_pi {P : (∀ j, C' j) ⥤ A} (hP : P.IsSlotwiseLinear k)
    (hbij : ∀ {D : Pr.{w, w, w+1} k} (G G' : A ⥤ D.carrier) [G.Additive] [G.Linear k]
      [G'.Additive] [G'.Linear k],
      Function.Bijective fun η : G ⟶ G' => Functor.whiskerLeft P η)
    (hfac : ∀ {D : Pr.{w, w, w+1} k} (F : (∀ j, C' j) ⥤ D.carrier), F.IsSlotwiseLinear k →
      ∃ G : A ⥤ D.carrier, G.Additive ∧ G.Linear k ∧ Nonempty (P ⋙ G ≅ F))
    (e : ∀ j, C j ⥤ C' j) [∀ j, (e j).Additive] [∀ j, (e j).Linear k]
    [∀ j, (e j).IsEquivalence] :
    ∃ T : (∀ j, (leftModulePr k (C j)).carrier) ⥤ (leftModulePr k A).carrier,
      IsUniversal (freeTests k C) (idTests (leftModulePr k A)) T ∧
        Nonempty (piYoneda k C ⋙ T ≅
          (Functor.pi e ⋙ P) ⋙ (Linear.yonedaModule k A : A ⥤ (leftModulePr k A).carrier)) := by
  let E : (∀ j, C j) ≌ ∀ j, C' j := CategoryTheory.Equivalence.pi fun j => (e j).asEquivalence
  have : ∀ j, (e j).asEquivalence.functor.Additive := fun j => inferInstanceAs (e j).Additive
  have : ∀ j, (e j).asEquivalence.functor.Linear k := fun j => inferInstanceAs ((e j).Linear k)
  have hinv : ∀ j, (e j).inv.Additive := fun j =>
    (e j).asEquivalence.inverse_additive
  have hinv' : ∀ j, (e j).inv.Linear k := fun j => (e j).asEquivalence.inverseLinear k
  refine exists_isUniversal_leftModule (Functor.pi e ⋙ P) (fun {D} G G' _ _ _ _ => ?_)
    (fun {D} F hF => ?_) (isMultilinear_pi_comp hP e)
  · exact (bijective_whiskerLeft_functor E (P ⋙ G) (P ⋙ G')).comp (hbij G G')
  · obtain ⟨G, ha, hl, ⟨i⟩⟩ := hfac (E.inverse ⋙ F)
      (isMultilinear_pi_comp hF fun j => (e j).inv)
    exact ⟨G, ha, hl, ⟨Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ i ≪≫
      E.funInvIdAssoc F⟩⟩

end FactorizationHomology.Bridge

end
