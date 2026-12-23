import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.Bounded
import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.ChartLocal

/-!
# Charts of an arbitrary point, locally on the base

If every point of `X^I` lies in the image of an open immersion of a spectrum with a chart, then
every point of `X^I` over `Spec R` has charts on the members of a finite cover of `Spec R` by
basic opens.

## Main result

* `AlgebraicGeometry.BeilinsonDrinfeld.exists_chart_away`
-/

noncomputable section

universe u

open CategoryTheory
open scoped TensorProduct

namespace AlgebraicGeometry.BeilinsonDrinfeld

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {I : Type u} [Finite I]
  {R : Type u} [CommRing R] [Algebra k R] {𝒲 : ChartFamily X}

/-- A chart passes to a point that factors through its own point. -/
theorem nonempty_chart_comp {R₀ : Type u} [CommRing R₀] [Algebra k R₀]
    {x₀ : (Spec (.of R₀)).asOver (Spec (.of k)) ⟶ power X I} (C : Chart 𝒲 x₀)
    (φ : R₀ →ₐ[k] R) : Nonempty (Chart 𝒲 (algHomEquivSpec φ ≫ x₀)) := by
  let _ : Algebra R₀ R := φ.toRingHom.toAlgebra
  have : IsScalarTower k R₀ R := IsScalarTower.of_algebraMap_eq fun a => (φ.commutes a).symm
  let _ : Algebra C.S (R ⊗[R₀] C.S) := Algebra.TensorProduct.rightAlgebra
  have : IsScalarTower k C.S (R ⊗[R₀] C.S) := IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply k R₀ (R ⊗[R₀] C.S),
      IsScalarTower.algebraMap_apply k R₀ C.S,
      ← IsScalarTower.algebraMap_apply R₀ C.S (R ⊗[R₀] C.S)]
  exact ⟨C.ofIsPushout R (R ⊗[R₀] C.S)⟩

/-- **Charts exist locally on the base.** -/
theorem exists_chart_away
    (h𝒲 : ∀ z : (power X I).left, ∃ (R₀ : CommAlgCat.{u} k)
      (x₀ : (Spec (.of R₀)).asOver (Spec (.of k)) ⟶ power X I),
      IsOpenImmersion x₀.left ∧ z ∈ Set.range x₀.left ∧ Nonempty (Chart 𝒲 x₀))
    (x : (Spec (.of R)).asOver (Spec (.of k)) ⟶ power X I) :
    ∃ (N : ℕ) (g : Fin N → R), Ideal.span (Set.range g) = ⊤ ∧
      ∀ j, Nonempty (Chart 𝒲 (basePoint (Localization.Away (g j)) x)) := by
  choose R₀ x₀ hx₀ hmem hC using h𝒲
  obtain ⟨N, g, hg, hfac⟩ := exists_away_factor_of_iUnion x₀
    (Set.eq_univ_of_forall fun z => Set.mem_iUnion.2 ⟨z, hmem z⟩) x
  refine ⟨N, g, hg, fun j => ?_⟩
  obtain ⟨z, φ, h⟩ := hfac j
  rw [basePoint, h]
  obtain ⟨C⟩ := hC z
  exact nonempty_chart_comp C φ

end AlgebraicGeometry.BeilinsonDrinfeld
