import Canon.CategoryTheory.Monoidal.Comon
import Canon.Models.RibbonTargets

namespace MonoidalComonWidening

open CategoryTheory MonoidalCategory

open scoped MonObj ComonObj

universe v u

/-- In a symmetric monoidal category a monoid structure `(μ, η)` and a comonoid structure
`(Δ, ε)` on `M` form a bimonoid object exactly when Kock's four laws hold:
`μ ; Δ = (Δ ⊗ Δ) ; (id ⊗ τ ⊗ id) ; (μ ⊗ μ)` (with the associators written out and `τ` the
symmetry on the middle factors), `η ; Δ = η ⊗ η`, `μ ; ε = ε ⊗ ε` and `η ; ε = id_I`.
Regime: the source's symmetric category; the library needs only a braiding.
Catalogue: qt-def-bimonoid-object. -/
theorem bimonObj_iff_printed {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] (M : C) (hM : MonObj M) (hC : ComonObj M) :
    (∃ B : BimonObj M, B.toMonObj = hM ∧ B.toComonObj = hC) ↔
      (μ[M] ≫ Δ[M] = (Δ[M] ⊗ₘ Δ[M]) ≫ (α_ M M (M ⊗ M)).hom ≫ M ◁ (α_ M M M).inv ≫
          M ◁ (β_ M M).hom ▷ M ≫ M ◁ (α_ M M M).hom ≫ (α_ M M (M ⊗ M)).inv ≫ (μ[M] ⊗ₘ μ[M]) ∧
        η[M] ≫ Δ[M] = (λ_ (𝟙_ C)).inv ≫ (η[M] ⊗ₘ η[M]) ∧
        μ[M] ≫ ε[M] = (ε[M] ⊗ₘ ε[M]) ≫ (λ_ (𝟙_ C)).hom ∧
        η[M] ≫ ε[M] = 𝟙 (𝟙_ C)) := by
  constructor
  · rintro ⟨B, rfl, rfl⟩
    refine ⟨?_, B.one_comul, B.mul_counit, B.one_counit⟩
    rw [@BimonObj.mul_comul _ _ _ _ M B]
    simp only [tensorμ, Category.assoc]
  · rintro ⟨h1, h2, h3, h4⟩
    have hmc : μ[M] ≫ Δ[M] = (Δ[M] ⊗ₘ Δ[M]) ≫ tensorμ M M M M ≫ (μ[M] ⊗ₘ μ[M]) := by
      rw [h1]
      simp only [tensorμ, Category.assoc]
    let B : BimonObj M :=
      { toMonObj := hM
        toComonObj := hC
        mul_comul := hmc
        one_comul := h2
        mul_counit := h3
        one_counit := h4 }
    exact ⟨B, rfl, rfl⟩

/-- The widening is inhabited: `GrVec3` is braided and not symmetric, and its trivial bimonoid
(the unit object, `μ = λ`, `η = 𝟙`, `Δ = λ⁻¹`, `ε = 𝟙`) satisfies `η ; ε = id_I`.
Catalogue: qt-def-bimonoid-object. -/
theorem grVec3_bimon_trivial :
    (¬ ∀ X Y : RibbonTargets.GrVec3, (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y)) ∧
      η[(Bimon.trivial RibbonTargets.GrVec3).X.X] ≫ ε[(Bimon.trivial RibbonTargets.GrVec3).X.X] =
        𝟙 (𝟙_ RibbonTargets.GrVec3) :=
  ⟨RibbonTargets.not_symmetric, BimonObj.one_counit _⟩

end MonoidalComonWidening
