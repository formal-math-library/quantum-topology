import Canon.DerivedGeometry.ExteriorProduct
import Canon.InfinityCat.CompactlyGenerated
import Canon.InfinityCat.Dualisable
import Canon.InfinityCat.UnitAndTensor

/-!
# DG categories are modules over complexes

The step of geometric Langlands that fixes `Vect`, DG categories and the tensor product of
categories of modules over `Vect`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace DerivedGeometry

/-- DG categories are modules over complexes.  Let `k` be a field of characteristic zero.  Then
`Vect` is rigid: its unit is compact, it is compactly generated and its compact objects are
dualisable.  For every dg algebra `R` the modules over `R` are a DG category by base change from
`k`.  The dg algebras model the animated algebras, the sheaves on the spectrum of the algebra of
`R` being the modules over `R` and those on the point being `Vect`, and the tensor product over
`k` of dg algebras gives the product of the spectra.  For animated algebras `A`, `B` and
`C = A ⊗_k B`, that is `Spec C = Spec A × Spec B`, there is an exterior product
`Mod_A × Mod_B → Mod_C`, and it exhibits `Mod_C` as the tensor product over `Vect`: for every
presentable module `E` over `Vect`, so for every DG category, precomposition with it is an
equivalence from the colimit-preserving linear functors `Mod_C → E` to the bilinear functors
`Mod_A × Mod_B → E` that preserve colimits in each variable.

Catalogue: qt-thm-w-gl-dg-categories-are-modules-over-vect
First proved or stated (we believe): Toën (2007), The homotopy theory of dg-categories and derived Morita theory; Lurie (2017), Higher Algebra. -/
theorem dgCategories_modules_over_vect (k : Type u) [Field k] [CharZero k] :
    (∃ h : IsSymmetricMonoidal (vectProj k),
      SymmetricMonoidalInfinityCategory.IsUnitObject ⟨Vect k, vectProj k, h⟩ (vectUnit k) ∧
        SSet.IsCardinalCompact.{u} Cardinal.aleph0.{u} (vectUnit k) ∧
        IsCompactlyGenerated.{u} (underlying (vectProj k)) ∧
        ∀ x, SSet.IsCardinalCompact.{u} Cardinal.aleph0.{u} x →
            InfinityCat.IsDualisable (vectProj k) x) ∧
    (∀ R : (DGAlgebra k) _⦋0⦌, ∃ F, IsDGCategoryByBaseChange R F) ∧
    IsEquivalence (toAnimated k) ∧
    (∀ R : (DGAlgebra k) _⦋0⦌, Prestack.IsModulesAtIdentity R) ∧
    Prestack.IsVectAtGround k ∧
    (∀ R S : (DGAlgebra k) _⦋0⦌,
      ∃ (T : (DGAlgebra k) _⦋0⦌)
        (p : Prestack.SpecHom ((toAnimated k).app _ T) ((toAnimated k).app _ R))
        (q : Prestack.SpecHom ((toAnimated k).app _ T) ((toAnimated k).app _ S)),
        IsTensorModel R S T ∧ Prestack.IsProduct p q) ∧
    ∀ (A B C : (animatedAlgebras k) _⦋0⦌) (p : Prestack.SpecHom C A)
      (q : Prestack.SpecHom C B), Prestack.IsProduct p q →
        (∃ P, Prestack.IsExteriorProduct p q P) ∧
        ∀ P, Prestack.IsExteriorProduct p q P → Prestack.IsTensorProductOverVect P := sorry

end DerivedGeometry
