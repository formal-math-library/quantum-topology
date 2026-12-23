import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex

/-!
# Contractions of products of simplices

The standard simplices contract to their first vertex, so their products are contractible.

## Main definitions

* `ComplementaryLemmas.EilenbergZilber.simplexContraction`: the contraction of a simplex.
* `ComplementaryLemmas.EilenbergZilber.prodContraction`: the contraction of a product.
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

universe u

noncomputable section

namespace ComplementaryLemmas.EilenbergZilber

/-- The map `Δⁿ × Δ¹ → Δⁿ` that keeps the vertices over the end `1` and takes those over the end
`0` to the first vertex. -/
def contractionMap (n : ℕ) : (Δ[n] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[n] where
  app m := TypeCat.ofHom fun z => SSet.stdSimplex.objEquiv.symm (SimplexCategory.mkHom
    ⟨fun i => if (SSet.stdSimplex.objEquiv z.2).toOrderHom i = 0 then 0 else
      (SSet.stdSimplex.objEquiv z.1).toOrderHom i, fun i j hij => by
      dsimp only
      have h₂ := (SSet.stdSimplex.objEquiv z.2).toOrderHom.monotone hij
      split_ifs with hi hj
      · exact le_rfl
      · exact Fin.zero_le _
      · rename_i hj
        exact absurd (le_antisymm (h₂.trans hj.le) (Fin.zero_le _)) hi
      · exact (SSet.stdSimplex.objEquiv z.1).toOrderHom.monotone hij⟩)
  naturality m m' θ := rfl

/-- The standard simplex contracts to its first vertex. -/
def simplexContraction (n : ℕ) :
    SSet.Homotopy (SSet.const (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0)) :
      (Δ[n] : SSet.{u}) ⟶ Δ[n]) (𝟙 Δ[n]) where
  h := contractionMap n
  h₀ := by
    ext m x
    refine SSet.stdSimplex.objEquiv.injective ?_
    ext i
    rfl
  h₁ := by
    ext m x
    refine SSet.stdSimplex.objEquiv.injective ?_
    ext i
    rfl
  rel := by
    ext m ⟨⟨_, hx⟩, _⟩
    exact hx.elim

variable {K L : SSet.{u}}

/-- The product of two contractions. -/
def prodContraction {v : K _⦋0⦌} {w : L _⦋0⦌} (H : SSet.Homotopy (SSet.const v) (𝟙 K))
    (H' : SSet.Homotopy (SSet.const w) (𝟙 L)) :
    SSet.Homotopy (SSet.const (X := K ⊗ L) (Y := K ⊗ L) (v, w)) (𝟙 (K ⊗ L)) where
  h := lift ((fst K L ▷ Δ[1]) ≫ H.h) ((snd K L ▷ Δ[1]) ≫ H'.h)
  h₀ := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_fst _ _)).trans ?_)
      exact (congrArg (fst K L ≫ ·) H.h₀)
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_snd _ _)).trans ?_)
      exact (congrArg (snd K L ≫ ·) H'.h₀)
  h₁ := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_fst _ _)).trans ?_)
      exact (congrArg (fst K L ≫ ·) H.h₁)
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_snd _ _)).trans ?_)
      exact (congrArg (snd K L ≫ ·) H'.h₁)
  rel := by
    ext m ⟨⟨_, hx⟩, _⟩
    · exact hx.elim
    · exact hx.elim

end ComplementaryLemmas.EilenbergZilber
