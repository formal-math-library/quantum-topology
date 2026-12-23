import Canon.CategoryTheory.Monoidal.Comon
import Canon.Models.RibbonTargets

namespace MonoidalComonWidening

open CategoryTheory MonoidalCategory

open scoped ComonObj

universe v u

/-- In a symmetric monoidal category `C` the objects of `CommComon C` over `X` are the comonoid
structures on `X` with Kock's `δ ; τ = δ` (`τ` the symmetry), and the morphisms between two of
them are exactly the comonoid homomorphisms: the functor to `Comon C` is bijective on each set of
morphisms.
Regime: the source's symmetric category; the library needs only a braiding.
Catalogue: qt-con-category-of-cocommutative-comonoid-objects. -/
theorem commComon_printed {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] :
    (∀ X : C, (∃ A : CommComon C, A.X = X) ↔
      ∃ h : ComonObj X, h.comul ≫ (β_ X X).hom = h.comul) ∧
    ∀ A B : CommComon C,
      Function.Bijective (fun f : A ⟶ B => (CommComon.forget₂Comon C).map f) := by
  refine ⟨fun X => ⟨?_, ?_⟩, fun A B => ?_⟩
  · rintro ⟨A, rfl⟩
    exact ⟨A.comon, A.comm.comul_comm⟩
  · rintro ⟨h, hc⟩
    exact ⟨@CommComon.mk C _ _ _ X h ⟨hc⟩, rfl⟩
  · exact (fullyFaithfulInducedFunctor _).map_bijective A B

/-- The widening is inhabited: `GrVec3` is braided and not symmetric, and `CommComon GrVec3`
has the object `CommComon.trivial GrVec3` (the unit object, `Δ = λ⁻¹`, `ε = 𝟙`), whose identity
morphism is the identity of the unit object.
Catalogue: qt-con-category-of-cocommutative-comonoid-objects. -/
theorem grVec3_commComon_trivial :
    (¬ ∀ X Y : RibbonTargets.GrVec3, (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y)) ∧
      (CommComon.trivial RibbonTargets.GrVec3).X = 𝟙_ RibbonTargets.GrVec3 ∧
      Comon.Hom.hom (InducedCategory.Hom.hom (𝟙 (CommComon.trivial RibbonTargets.GrVec3))) =
        𝟙 (𝟙_ RibbonTargets.GrVec3) :=
  ⟨RibbonTargets.not_symmetric, rfl, rfl⟩

end MonoidalComonWidening
