/-
Natural isomorphisms of functors give natural equivalences of maps of operadic nerves.
-/
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Proofs.Biproduct.FamilyNerve
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Biproduct.SplitUnionIso
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Proofs.Biproduct.Tensor

/-!
# Natural equivalence of maps of operadic nerves of isomorphic functors

## Main results

* `FieldTheoryResults.DefectTriple.familyFunctorIso`
* `FieldTheoryResults.DefectTriple.areNaturallyEquivalentOver_operadicNerveMap`
-/

universe u

open CategoryTheory SSet Simplicial InfinityCat InfinityCat.OperadicNerve ChainFactorization

noncomputable section

namespace FieldTheoryResults.DefectTriple

attribute [local instance] indexQuasicategory

variable {C : Type (u + 1)} [Category.{u} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type u} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  {C' : Type (u + 1)} [Category.{u} C'] [∀ X Y : C', TopologicalSpace (X ⟶ Y)]
  {U' : C' ⥤ Type u} {hC' : ∀ X Y Z : C', Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  {G G' : C ⥤ C'}

/-- Isomorphic functors give isomorphic functors of families. -/
def familyFunctorIso (hinj : ∀ {a b : C'} (f : a ⟶ b), Function.Injective (U'.map f))
    (hG : KeepsDisjoint U U' G) (hG' : KeepsDisjoint U U' G') (η : G ≅ G') :
    familyFunctor (hC := hC) (hC' := hC') hG ≅ familyFunctor hG' :=
  NatIso.ofComponents (fun X => familyIsoOfMembers hinj fun i => η.app (X.2 i))
    fun {X Y} F => Subtype.ext <| funext fun i => by
      change Fam.compComponent (componentMap G (F.1 i))
          (fun j => (Sum.inr ⟨j, η.hom.app (Y.2 j)⟩ :
            Fam.Component (familyObj G Y) (familyObj G' Y) j)) =
        Fam.compComponent (Sum.inr ⟨i, η.hom.app (X.2 i)⟩ :
            Fam.Component (familyObj G X) (familyObj G' X) i) fun j => componentMap G' (F.1 j)
      rcases hF : F.1 i with c | ⟨j, f⟩
      · exact (Fam.compComponent_inr_of_eq_inl _ (congrArg (componentMap G') hF)).symm
      · refine Eq.trans ?_
          (Fam.compComponent_inr_of_eq_inr _ (congrArg (componentMap G') hF)).symm
        exact congrArg (fun g => (Sum.inr ⟨j, g⟩ :
          Fam.Component (familyObj (U' := U') (hC' := hC') G X) (familyObj G' Y) i))
          (η.hom.naturality f)

/-- **Isomorphic functors give naturally equivalent maps over pointed finite sets.** -/
theorem areNaturallyEquivalentOver_operadicNerveMap
    (hinj : ∀ {a b : C'} (f : a ⟶ b), Function.Injective (U'.map f))
    (hG : KeepsDisjoint U U' G) (hG' : KeepsDisjoint U U' G')
    (cG : ∀ X Y : C, Continuous fun f : X ⟶ Y => G.map f)
    (cG' : ∀ X Y : C, Continuous fun f : X ⟶ Y => G'.map f) (η : G ≅ G') :
    AreNaturallyEquivalentOver (proj U' hC') (operadicNerveMap (hC := hC) hG cG)
      (operadicNerveMap hG' cG') := by
  refine areNaturallyEquivalentOver_famNerveMap (continuous_familyFunctor_map hG cG)
    (continuous_familyFunctor_map hG' cG') (familyFunctorIso hinj hG hG' η)
    (Φ := 𝟭 FinPtd.{u + 1}) ?_ ?_ fun X => (proj_app_edge _).trans rfl
  · rw [indexMap_id, Category.comp_id]
    exact operadicNerveMap_comp_proj hG cG
  · rw [indexMap_id, Category.comp_id]
    exact operadicNerveMap_comp_proj hG' cG'

end FieldTheoryResults.DefectTriple

end
