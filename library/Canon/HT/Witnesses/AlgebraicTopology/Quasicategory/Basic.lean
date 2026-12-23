import Canon.AlgebraicTopology.Quasicategory.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.SingleObj

universe u v

open CategoryTheory Simplicial

namespace HT.Witnesses.AlgebraicTopology.Quasicategory.Basic

open SSet

variable {C : Type u} [Category.{v} C] {X₀ X₁ X₂ : C}

lemma nerve_δ_zero_mk₁ (f : X₀ ⟶ X₁) :
    (nerve C).δ (0 : Fin 2) (ComposableArrows.mk₁ f) = ComposableArrows.mk₀ X₁ :=
  ComposableArrows.ext₀ rfl

lemma nerve_δ_one_mk₁ (g : X₁ ⟶ X₂) :
    (nerve C).δ (1 : Fin 2) (ComposableArrows.mk₁ g) = ComposableArrows.mk₀ X₁ :=
  ComposableArrows.ext₀ rfl

/-- The inner horn `Λ[2, 1] ⟶ nerve C` given by a composable pair `f`, `g`. -/
noncomputable def nerveHorn (f : X₀ ⟶ X₁) (g : X₁ ⟶ X₂) :
    (Λ[2, 1] : SSet.{max u v}) ⟶ nerve C :=
  horn₂₁.isPushout.desc (yonedaEquiv.symm (ComposableArrows.mk₁ f))
    (yonedaEquiv.symm (ComposableArrows.mk₁ g)) 
    ((stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans (by
      rw [nerve_δ_zero_mk₁, ← nerve_δ_one_mk₁ g]
      exact (stdSimplex.δ_comp_yonedaEquiv_symm _ _).symm))

/-- The 2-simplex `(f, g)` of the nerve fills the horn of `f` and `g`. -/
noncomputable def nerveHornFiller (f : X₀ ⟶ X₁) (g : X₁ ⟶ X₂) :
    HornFiller (nerveHorn f g) where
  simplex := yonedaEquiv.symm (ComposableArrows.mk₂ f g)
  fac := by
    apply horn₂₁.isPushout.hom_ext
    · rw [nerveHorn, IsPushout.inl_desc, horn.ι_ι_assoc]
      exact (stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans
        (congrArg _ (nerve.δ₂_mk₂_eq f g))
    · rw [nerveHorn, IsPushout.inr_desc, horn.ι_ι_assoc]
      exact (stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans
        (congrArg _ (nerve.δ₀_mk₂_eq f g))

/-- The composable pair `2, 3` in the one-object category of the multiplicative monoid `ℕ`. -/
noncomputable def natHorn : (Λ[2, 1] : SSet.{0}) ⟶ nerve (SingleObj ℕ) :=
  nerveHorn (X₀ := SingleObj.star ℕ) (X₁ := SingleObj.star ℕ) (X₂ := SingleObj.star ℕ)
    (2 : ℕ) (3 : ℕ)

/-- A filler of an inner horn `Λ[2, 1]` in the nerve of the one-object category of the monoid
`(ℕ, ·)`: the 2-simplex with spine `2, 3`, whose long edge is their composite.
Original citation: Riehl, Categorical Homotopy Theory, §15.1.
See more: Riehl, Homotopical categories: from model categories to (∞,1)-categories, arXiv:1904.00886,
Definition 7.1.2 and following prose; Loregian, Coend calculus, arXiv:1501.02503; Joyal, Tierney,
Quasi-categories vs Segal spaces, arXiv:math/0607820. -/
noncomputable def natFill : HornFiller natHorn :=
  nerveHornFiller _ _

end HT.Witnesses.AlgebraicTopology.Quasicategory.Basic
