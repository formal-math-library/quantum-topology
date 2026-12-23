/-
Extension of solvable algebras along a faithful grading by a finite cyclic group.
-/
import Canon.Lemmas.Bimod.FreeNonzero
import Canon.Lemmas.Bimod.FullSubcategory
import Canon.Lemmas.Bimod.Fusion
import Canon.Lemmas.Bimod.Grading
import Canon.Lemmas.CategoryTheory.FullSubcategoryCoequalizers
import Canon.Lemmas.TensorCat.NilpotentExtension
import Canon.Lemmas.TensorCat.SubcategoryLift
import Canon.Lemmas.TensorCat.UnitEndFullyFaithful

/-!
# Solvable algebras of a graded fusion category

Let `γ` be a faithful grading of a fusion category `C` by a finite cyclic group and `B₁` a
solvable algebra of its component of degree `1`: a special Frobenius algebra whose bimodules
form a cyclically nilpotent fusion category. Then `B₁`, seen as an algebra `B` of `C`, is a
solvable algebra of `C`.

* `B` is special Frobenius with the same form and copairing
  (`TensorCat.isSpecialFrobenius_ofFullSubcategory`).
* The `B₁`-bimodules of the component are the `B`-bimodules of `C` whose underlying object has
  degree `1` (`BimodCatB.ofFullSubcategoryFunctor` is a fully faithful tensor functor),
  so the endomorphisms of the unit bimodule of `B` are scalars and the `B`-bimodules form a
  fusion category (`TensorCat.BimodCatB.isFusion`).
* The `B`-bimodules are graded by the degree of the underlying object
  (`TensorCat.BimodCatB.exists_grading`); the grading is faithful because the free bimodule on
  a non-zero object of degree `g` is non-zero of degree `g`, and its component of degree `1` is
  tensor equivalent to the `B₁`-bimodules.
* A fusion category with a faithful grading by a finite cyclic group whose component of degree
  `1` is cyclically nilpotent is cyclically nilpotent
  (`TensorCat.IsCyclicallyNilpotent.of_grading`).

## Main result

* `TensorCat.HasSolvableAlgebra.of_grading`.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

attribute [local instance] Bimod.homZero Bimod.homAdd Bimod.homNeg Bimod.homSub Bimod.homNSMul
  Bimod.homZSMul Bimod.bimodAddCommGroup Bimod.bimodPreadditive Bimod.homSMul Bimod.bimodLinear

namespace TensorCat

/-- A special Frobenius algebra of a full monoidal subcategory is a special Frobenius algebra of
the ambient category: the same form and the same copairing. -/
theorem isSpecialFrobenius_ofFullSubcategory {C : Type u} [Category.{v} C] [MonoidalCategory C]
    (P : ObjectProperty C) [P.IsMonoidal] {A : Mon P.FullSubcategory}
    (h : IsSpecialFrobenius A.X) : IsSpecialFrobenius (Mon.ofFullSubcategory P A).X := by
  obtain ⟨ε, b, h1, h2, h3, h4⟩ := h
  exact ⟨ε.hom, b.hom, congrArg InducedCategory.Hom.hom h1, congrArg InducedCategory.Hom.hom h2,
    congrArg InducedCategory.Hom.hom h3, congrArg InducedCategory.Hom.hom h4⟩

variable (k : Type w) [Field k] [CharZero k]
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [IsFusion k C]

/-- Extension: if the component of degree `1` of a faithful grading of a fusion category by a
finite cyclic group has a solvable algebra, so has the category. The algebra is the same one,
seen in the whole category: its bimodules are graded by the degree of the underlying object,
and the bimodules of degree `1` are those of the component. -/
theorem HasSolvableAlgebra.of_grading {G : Type} [Group G] [Finite G] [IsCyclic G]
    (γ : Grading G C) (hγ : γ.IsFaithful)
    (h : HasSolvableAlgebra k (γ.component 1).FullSubcategory) : HasSolvableAlgebra k C := by
  obtain ⟨hadd₁, hlin₁, hco₁, hL₁, hR₁, B₁, hfrob, hfus, hcyc⟩ := h
  have hadd := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have hlin := IsMultitensor.monoidalLinear (k := k) (C := C)
  have hco := IsMultitensor.hasCoequalizers k C
  have hL := IsMultitensor.preservesColimits_tensorLeft k (C := C)
  have hR := IsMultitensor.preservesColimits_tensorRight k (C := C)
  -- the inclusion of the component preserves coequalizers: quotients keep their degree
  have hpres : PreservesColimitsOfShape WalkingParallelPair (γ.component 1).ι :=
    ObjectProperty.preservesColimitsOfShape_walkingParallelPair_ι _ (fun f _ hX => γ.of_epi f hX)
  -- the algebra of `C` and its category of bimodules, a fusion category
  have hfrobB := isSpecialFrobenius_ofFullSubcategory (γ.component 1) hfrob
  have hunit : Function.Bijective (algebraMap k
      (End (𝟙_ (BimodCatB (Mon.ofFullSubcategory (γ.component 1) B₁))))) :=
    bijective_algebraMap_end_unit_of_fullyFaithful k
      (BimodCatB.ofFullSubcategoryFunctor (γ.component 1) B₁) hfus.unit_end
  have hfusB := BimodCatB.isFusion k _ hfrobB hunit
  refine ⟨hadd, hlin, hco, hL, hR, Mon.ofFullSubcategory (γ.component 1) B₁, hfrobB, hfusB, ?_⟩
  -- the grading of the bimodules by the degree of the underlying object
  have hic : IsIdempotentComplete C := by
    let := IsLocallyFinite.toAbelian k C
    infer_instance
  have : IsIdempotentComplete (BimodCatB (Mon.ofFullSubcategory (γ.component 1) B₁)) :=
    Bimod.isIdempotentComplete
  obtain ⟨γ', hγ'⟩ := BimodCatB.exists_grading γ (Mon.ofFullSubcategory (γ.component 1) B₁)
    B₁.X.property
  -- the algebra is not zero: the identity of the unit bimodule is not zero
  have hB0 : ¬ IsZero (Mon.ofFullSubcategory (γ.component 1) B₁).X := by
    intro h0
    have h1 : 𝟙 (𝟙_ (BimodCatB (Mon.ofFullSubcategory (γ.component 1) B₁))) = 0 :=
      Bimod.hom_ext _ _ (h0.eq_of_src _ _)
    have h2 : algebraMap k (End (𝟙_ (BimodCatB (Mon.ofFullSubcategory (γ.component 1) B₁)))) 1 =
        algebraMap k _ 0 := by
      rw [map_one, map_zero]
      exact h1
    exact one_ne_zero (hunit.1 h2)
  -- faithful: the free bimodule on a non-zero object of degree `g`
  have hfaith : γ'.IsFaithful := by
    intro g
    obtain ⟨X, hX, hX0⟩ := hγ g
    refine ⟨Bimod.free _ _ X, (hγ' g _).2 ?_, fun h0 => ?_⟩
    · have h1 := γ.tensor_mem B₁.X.property (γ.tensor_mem hX B₁.X.property)
      rwa [_root_.one_mul, _root_.mul_one] at h1
    · exact Bimod.not_isZero_free k _ hB0 hX0
        ((Bimod.forget (A := _) (B := _)).map_isZero h0)
  -- the component of degree `1` is the category of bimodules of the component
  have hD : IsTensorEquivalent k (BimodCatB B₁) (γ'.component 1).FullSubcategory :=
    SubcategoryLift.isTensorEquivalent (γ'.component 1)
      (BimodCatB.ofFullSubcategoryFunctor (γ.component 1) B₁)
      (fun M => (hγ' 1 _).2 M.X.property)
      (fun N hN => ⟨Bimod.toFullSubcategory _ N ((hγ' 1 N).1 hN), ⟨Iso.refl _⟩⟩)
  exact IsCyclicallyNilpotent.of_grading γ' hfaith hD hcyc

end TensorCat
