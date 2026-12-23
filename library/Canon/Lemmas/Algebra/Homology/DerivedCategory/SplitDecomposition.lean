import Canon.Lemmas.Algebra.Homology.DerivedCategory.SplitClassification
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Complexes with zero differentials as sums of shifted objects

A graded object with finite support, seen as a complex with zero differentials, is the finite sum
of its components placed in their degrees. In the derived category of a split abelian category an
object with finitely many non-zero cohomology objects is therefore the finite sum of its shifted
cohomology objects.
-/

universe w v u

open CategoryTheory Limits

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

open HomologicalComplex

attribute [local instance] Abelian.hasFiniteBiproducts in
/-- A graded object with support in a finite set is, as a complex with zero differentials, the
sum of its components placed in their degrees. -/
theorem nonempty_biproduct_single_iso (X : GradedObject ℤ C) (s : Finset ℤ)
    (hs : ∀ i ∉ s, IsZero (X i)) :
    Nonempty ((⨁ fun i : s => (single C (ComplexShape.up ℤ) i.1).obj (X i.1)) ≅
      (ofGradedObject C (ComplexShape.up ℤ)).obj X) := by
  classical
  let M := (ofGradedObject C (ComplexShape.up ℤ)).obj X
  let inj (i : s) : (single C (ComplexShape.up ℤ) i.1).obj (X i.1) ⟶ M :=
    mkHomFromSingle (𝟙 (X i.1)) fun j _ => (Category.id_comp _)
  let proj (i : s) : M ⟶ (single C (ComplexShape.up ℤ) i.1).obj (X i.1) :=
    mkHomToSingle (𝟙 (X i.1)) fun j _ => (Category.comp_id _)
  have hself (i : s) : inj i ≫ proj i = 𝟙 _ := by
    apply from_single_hom_ext
    rw [comp_f, id_f]
    erw [mkHomFromSingle_f, mkHomToSingle_f, Category.id_comp, Category.comp_id]
    exact Iso.hom_inv_id _
  have hne (i j : s) (h : i ≠ j) : inj i ≫ proj j = 0 := by
    apply from_single_hom_ext
    exact (isZero_single_obj_X _ _ _ _ fun e => h (Subtype.ext e)).eq_of_tgt _ _
  refine ⟨⟨biproduct.desc inj, biproduct.lift proj, ?_, ?_⟩⟩
  · refine biproduct.hom_ext' _ _ fun i => biproduct.hom_ext _ _ fun j => ?_
    by_cases h : i = j
    · subst h
      simp [hself]
    · simp [biproduct.ι_π_ne _ h, hne i j h]
  · ext n
    by_cases hn : n ∈ s
    · rw [biproduct.lift_desc, ← eval_map, Functor.map_sum,
        Finset.sum_eq_single ⟨n, hn⟩ (fun b _ hb => ?_) (by simp)]
      · rw [eval_map, comp_f, id_f]
        erw [mkHomFromSingle_f, mkHomToSingle_f, Category.id_comp, Category.comp_id]
        exact Iso.inv_hom_id _
      · rw [eval_map, comp_f, (isZero_single_obj_X _ _ _ _
          fun e => hb (Subtype.ext e.symm)).eq_of_tgt ((proj b).f n) 0, zero_comp]
        rfl
    · exact (hs n hn).eq_of_src _ _

end CochainComplex

namespace DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C] [SplitMonoCategory C]

open HomologicalComplex

attribute [local instance] Abelian.hasFiniteBiproducts in
/-- In the derived category of a split abelian category an object with cohomology supported in a
finite set of degrees is the sum of its cohomology objects placed in their degrees. -/
theorem nonempty_biproduct_single_homology_iso (X : DerivedCategory C) (s : Finset ℤ)
    (hs : ∀ i ∉ s, IsZero ((homologyFunctor C i).obj X)) :
    Nonempty ((⨁ fun i : s => (singleFunctor C i.1).obj ((homologyFunctor C i.1).obj X)) ≅ X) := by
  obtain ⟨e⟩ := CochainComplex.nonempty_biproduct_single_iso
    ((gradedHomologyFunctor C).obj X) s hs
  obtain ⟨e'⟩ := nonempty_iso_ofGradedObject_homology X
  exact ⟨(biproduct.mapIso fun i : s => (singleFunctorIsoCompQ C i.1).app _) ≪≫
    (Q.mapBiproduct _).symm ≪≫ Q.mapIso e ≪≫ e'⟩

end DerivedCategory
