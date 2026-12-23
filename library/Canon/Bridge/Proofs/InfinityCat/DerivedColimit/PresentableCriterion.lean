import Canon.Bridge.Proofs.InfinityCat.DerivedColimit.GEClosure
import Canon.InfinityCat.AccessibleTStructure
import Canon.Lemmas.InfinityCat.DerivedCategory.GeneratorCompact.Detection
import Canon.Lemmas.InfinityCat.DerivedCategory.LocallySmall
import Canon.Lemmas.InfinityCat.Generation.FullColimitClosed
import Canon.Lemmas.InfinityCat.PresentableGenerators.Filtered
import Canon.Lemmas.SSet.CommaNerve

/-!
# Presentability of the derived infinity-category from compact generators

For a Grothendieck abelian category `A` there is, in each degree, a fibrant replacement of a
separator.  These detect invertible edges, and those without homology below a degree detect them
among such objects.  So the derived infinity-category is presentable, and its part without
homology below the degree too, as soon as these objects are compact for one regular cardinal
(Lurie, *Higher algebra*, Proposition 1.3.5.21).

## Main results

* `InfinityCat.exists_generatorReplacements`: the objects.
* `InfinityCat.isPresentable_derived_of_isCardinalCompact`,
  `InfinityCat.isPresentableClass_derivedGE_of_isCardinalCompact`: the criteria.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits SSet Simplicial Opposite

noncomputable section

namespace InfinityCat

open DerivedHo

variable (A : Type u) [Category.{v} A] [Abelian A] [IsGrothendieckAbelian.{w} A]

/-- A separator placed in each degree has a replacement in the derived infinity-category. -/
theorem exists_generatorReplacements :
    ∃ (s : ℤ → (derivedInfinityCategory A) _⦋0⦌)
      (i : ∀ n, (CochainComplex.singleFunctor A n).obj (separator A) ⟶ complexOf (s n)),
      ∀ n, QuasiIso (i n) := by
  choose s i hi using fun n =>
    exists_vertex_replacement.{w} ((CochainComplex.singleFunctor A n).obj (separator A))
  exact ⟨s, i, hi⟩

variable {A}

omit [IsGrothendieckAbelian.{w} A] in
/-- A replacement of an object placed in a degree has no homology below the opposite degree. -/
theorem mem_derivedGE_of_single {X : A} {n m : ℤ} (h : n ≤ -m)
    {x : (derivedInfinityCategory A) _⦋0⦌}
    (i : (CochainComplex.singleFunctor A n).obj X ⟶ complexOf x) [QuasiIso i] :
    x ∈ derivedGE A m := fun j hj =>
  ((HomologicalComplex.isZero_single_obj_homology (ComplexShape.up ℤ) n X (-j) (by omega)).of_iso
    (asIso (HomologicalComplex.homologyMap i (-j))).symm).of_iso
      (homologyReindexIso _ (-j) j (neg_neg j)).symm

/-- The mapping spaces of the derived infinity-category have small models. -/
theorem exists_small_homSpace_derived (a b : (derivedInfinityCategory A) _⦋0⦌) :
    ∃ (Y : SSet.{max u v}) (_ : ∀ n, Small.{w} (Y.obj n))
      (f : Y ⟶ homSpace (derivedInfinityCategory A) a b), SSet.IsWeakEquivalence f :=
  ⟨_, small_homSpace_derived a b, 𝟙 _, isWeakEquivalence_of_isIso _⟩

/-- **The derived infinity-category is presentable if replacements of the separator in all
degrees are compact** for one regular cardinal. -/
theorem isPresentable_derived_of_isCardinalCompact [Quasicategory (derivedInfinityCategory A)]
    (s : ℤ → (derivedInfinityCategory A) _⦋0⦌)
    (i : ∀ n, (CochainComplex.singleFunctor A n).obj (separator A) ⟶ complexOf (s n))
    [∀ n, QuasiIso (i n)] {κ : Cardinal.{w}} (hκ : κ.IsRegular)
    (hs : ∀ n, SSet.IsCardinalCompact.{w} κ (s n)) :
    IsPresentable.{w} (derivedInfinityCategory A) :=
  isPresentable_of_detectsInvertible (isCocomplete_derivedInfinityCategory A)
    exists_small_homSpace_derived hκ (Set.range s) (Set.forall_mem_range.2 hs)
    (detectsInvertible_derived (isSeparator_separator A) s i)

/-- **The part without homology below a degree is presentable if the replacements of the separator
in it are compact there** for one regular cardinal. -/
theorem isPresentableClass_derivedGE_of_isCardinalCompact
    [Quasicategory (derivedInfinityCategory A)] (m : ℤ)
    (s : {n : ℤ // n ≤ -m} → (fullSubcomplex (derivedInfinityCategory A) (derivedGE A m) :
      SSet.{max u v}) _⦋0⦌)
    (i : ∀ n : {n : ℤ // n ≤ -m},
      (CochainComplex.singleFunctor A n.1).obj (separator A) ⟶ complexOf (s n).1)
    [∀ n, QuasiIso (i n)] {κ : Cardinal.{w}} (hκ : κ.IsRegular)
    (hs : ∀ n, SSet.IsCardinalCompact.{w} κ (s n)) :
    IsPresentableClass.{w} (derivedInfinityCategory A) (derivedGE A m) :=
  ⟨inferInstance, isPresentable_of_detectsInvertible (isCocomplete_derivedGE A m)
    (exists_small_homSpace_fullSubcomplex exists_small_homSpace_derived) hκ (Set.range s)
    (Set.forall_mem_range.2 hs) (detectsInvertible_derivedGE (isSeparator_separator A) m s i)⟩

end InfinityCat

end
