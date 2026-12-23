import Canon.CategoryTheory.Monoidal.Comon
import Canon.Models.RibbonTargets

namespace MonoidalComonWidening

open CategoryTheory MonoidalCategory

open scoped ComonObj

universe v u

/-- In a symmetric monoidal category a comonoid `(X, Δ, ε)` is cocommutative in the library's
sense exactly when Kock's `δ ; τ = δ` holds, and there the twist `τ` may be read as the braiding
`(β_ X X).hom` or as its inverse.
Regime: the source's symmetric category; the library needs only a braiding.
Catalogue: qt-def-cocommutative-comonoid-object. -/
theorem isCommComonObj_iff_printed {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] (X : C) [ComonObj X] :
    (Nonempty (IsCommComonObj X) ↔ Δ[X] ≫ (β_ X X).hom = Δ[X]) ∧
      (Δ[X] ≫ (β_ X X).hom = Δ[X] ↔ Δ[X] ≫ (β_ X X).inv = Δ[X]) := by
  refine ⟨⟨fun ⟨h⟩ => h.comul_comm, fun h => ⟨⟨h⟩⟩⟩, ?_⟩
  rw [SymmetricCategory.braiding_swap_eq_inv_braiding X X]

/-- The widening is inhabited: `GrVec3` is braided and not symmetric, and its trivial commutative
comonoid (the unit object, `Δ = λ⁻¹`, `ε = 𝟙`) is cocommutative, `Δ ≫ β = Δ`.
Catalogue: qt-def-cocommutative-comonoid-object. -/
theorem grVec3_trivial_cocommutative :
    (¬ ∀ X Y : RibbonTargets.GrVec3, (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y)) ∧
      Δ[(CommComon.trivial RibbonTargets.GrVec3).X] ≫
          (β_ (CommComon.trivial RibbonTargets.GrVec3).X
            (CommComon.trivial RibbonTargets.GrVec3).X).hom =
        Δ[(CommComon.trivial RibbonTargets.GrVec3).X] :=
  ⟨RibbonTargets.not_symmetric, IsCommComonObj.comul_comm _⟩

end MonoidalComonWidening
