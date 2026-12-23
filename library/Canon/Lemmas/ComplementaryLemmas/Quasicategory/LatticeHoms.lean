import Canon.AlgebraicTopology.Quasicategory.CommMon
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.AlgebraicTopology.DoldKan.FunctorGamma
import Mathlib.AlgebraicTopology.DoldKan.SplitSimplicialObject
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Preadditive.FunctorCategory
import Mathlib.CategoryTheory.Preadditive.Opposite
import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits

/-!
# Homomorphisms from lattices to a simplicial abelian group

A simplicial abelian group `G` gives a functor from the opposite of the category of lattices to
simplicial sets, `Λ ↦ Hom(Λ, G)`.

## Main results

* `ComplementaryLemmas.preservesFiniteProducts_latticeHoms`: it preserves finite products.
* `ComplementaryLemmas.exists_hom_ne_zero`: the simplicial abelian group `K(A, n)` is not zero.
-/

universe u

open CategoryTheory Limits Opposite Simplicial AlgebraicTopology

namespace ComplementaryLemmas

/-- **Homomorphisms from lattices take sums of lattices to products.** -/
theorem preservesFiniteProducts_latticeHoms (G : SimplicialObject AddCommGrpCat.{u}) :
    PreservesFiniteProducts ((ObjectProperty.ι _).op ⋙ preadditiveCoyoneda ⋙
      (Functor.whiskeringLeft _ _ _).obj G ⋙
        (Functor.whiskeringRight _ _ _).obj (forget AddCommGrpCat) :
          AbLattice.{u}ᵒᵖ ⥤ SSet.{u}) := by
  let F : AbLattice.{u}ᵒᵖ ⥤ SimplicialObject AddCommGrpCat.{u} :=
    (ObjectProperty.ι _).op ⋙ preadditiveCoyoneda ⋙ (Functor.whiskeringLeft _ _ _).obj G
  have : F.Additive := ⟨by
    intro X Y f g
    ext n x
    exact Preadditive.add_comp _ _ _ f.unop.hom g.unop.hom x⟩
  exact ⟨fun n => comp_preservesLimitsOfShape F
    ((Functor.whiskeringRight _ _ _).obj (forget AddCommGrpCat))⟩

/-- The group `A` has nonzero maps to the group of `n`-simplices of `K(A, n)`. -/
theorem exists_hom_ne_zero (A : AddCommGrpCat.{u}) [Nontrivial A] (n : ℕ) :
    ∃ f : A ⟶ (DoldKan.Γ₀.obj ((HomologicalComplex.single _ (ComplexShape.down ℕ) n).obj A)) _⦋n⦌,
      f ≠ 0 := by
  let K := (HomologicalComplex.single _ (ComplexShape.down ℕ) n).obj A
  let e : K.X n ≅ A := HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) n A
  let s := DoldKan.Γ₀.splitting K
  let i := SimplicialObject.Splitting.IndexSet.id (op ⦋n⦌)
  let ι : K.X n ⟶ (DoldKan.Γ₀.obj K) _⦋n⦌ := (s.cofan (op ⦋n⦌)).inj i
  let π : (DoldKan.Γ₀.obj K) _⦋n⦌ ⟶ K.X n := s.πSummand i
  have hπ : ι ≫ π = 𝟙 _ := s.cofan_inj_πSummand_eq_id i
  refine ⟨e.inv ≫ ι, fun h => ?_⟩
  have h₁ : 𝟙 A = 0 := by
    rw [← e.inv_hom_id, ← Category.id_comp e.hom, ← hπ, Category.assoc, ← Category.assoc, h,
      zero_comp]
  obtain ⟨a, ha⟩ := exists_ne (0 : A)
  exact ha (congrArg (fun f : A ⟶ A => f.hom a) h₁)

end ComplementaryLemmas
