import Canon.AlgebraicTopology.KTheory.Waldhausen.SConstruction

universe v u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial

noncomputable section

namespace SSet

/-- The iterates `(S•∞)ⁿC` (diagonals): `(S•∞)⁰C = C` and `(S•∞)ⁿ⁺¹C_k ≅ Gap([k], (S•∞)ⁿC_k)` by
an inclusion into `Fun(N Ar[k], (S•∞)ⁿC_k)` natural in `k` (restriction and `Gap` of faces).
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, p. 45, unnumbered.
Catalogue: ht-con-algebraic-k-theory-spectrum. -/
structure IteratedSConstruction (C : SSet.{u}) where
  /-- the diagonal of the `n`-fold simplicial ∞-category `(S•∞)ⁿC` -/
  iterate : ℕ → SimplicialObject SSet.{u}
  /-- `(S•∞)⁰C = C`, the constant simplicial object -/
  iterate_zero : iterate 0 = (Functor.const _).obj C
  /-- `(S•∞)ⁿ⁺¹C_k ⟶ Fun(N Ar[k], (S•∞)ⁿC_k)` -/
  incl (n : ℕ) (k : SimplexCategoryᵒᵖ) : (iterate (n + 1)).obj k ⟶
    (ihom (nerve (ULift.{u} (SimplexCategory.Ar k.unop.len)))).obj ((iterate n).obj k)
  /-- the inclusion `(S•∞)ⁿ⁺¹C_k ⟶ Fun(N Ar[k], (S•∞)ⁿC_k)` is a monomorphism -/
  mono_incl (n : ℕ) (k : SimplexCategoryᵒᵖ) : Mono (incl n k)
  /-- the inclusion has range `Gap([k], (S•∞)ⁿC_k)` -/
  range_incl (n : ℕ) (k : SimplexCategoryᵒᵖ) :
    Subcomplex.range (incl n k) = gap ((iterate n).obj k) k.unop.len
  /-- the inclusions are natural in `k`: restriction along `Ar[θ]` and `(S•∞)ⁿC` applied to `θ` -/
  incl_naturality (n : ℕ) {k l : SimplexCategoryᵒᵖ} (θ : k ⟶ l) :
    (iterate (n + 1)).map θ ≫ incl n l = incl n k ≫
      (pre (nerveMap (SimplexCategory.Ar.map.{u} θ.unop.toOrderHom).monotone.functor)).app _ ≫
        (ihom _).map ((iterate n).map θ)

end SSet
