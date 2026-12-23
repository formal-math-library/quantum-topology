/-
Lurie's theorem on locally constant factorization algebras on Euclidean space: statement.
-/
import Canon.FactorizationHomology.BoxComparison
import Canon.FactorizationHomology.LocallyConstant
import Canon.InfinityCat.Equivalence
import Canon.InfinityCat.TensorColimits

/-!
# Locally constant factorization algebras on `ℝⁿ` are `E_n`-algebras: statement

* `FactorizationHomology.exists_equivalence_locallyConstant_littleCubes`: Lurie's theorem.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory
open InfinityCat

namespace FactorizationHomology

/-- **Lurie's theorem**: locally constant factorization algebras on `ℝⁿ` are `E_n`-algebras.
Let `n ≥ 1` and let `C` be a symmetric monoidal ∞-category that has all small colimits, which the
tensor product preserves separately in each variable.  There is an equivalence `Φ` from the
∞-category of locally constant factorization algebras on `ℝⁿ` with values in `C` to that of
`E_n`-algebras in `C` such that:

* the operations of `Φ F` are the structure maps of `F`: on the families of disjoint boxes in
  larger boxes in `ℝⁿ`, each box identified with the cube by its rectilinear parametrisation,
  `Φ F` and `F` are naturally equivalent, naturally in `F`;
* `Φ` sends `F` to `F(ℝⁿ)`: the value of `Φ F` at the one cube and `F(ℝⁿ)` are naturally
  equivalent in `F`.

Catalogue: qt-thm-w-lurie-s-theorem-locally-constant-factorization-a
First proved or stated (we believe): Lurie (2009), Derived Algebraic Geometry VI: E_k-Algebras; Ayala, Francis (2020), A factorization homology primer; Karlsson, Scheimbauer, Walde (2024), Assembly of constructible factorization algebras.
See more: brochier-jordan-snyder-dualizability p.30
Convention: `E_n` is the operad of little cubes, which is equivalent to that of little disks, so boxes stand for balls; `ℝⁿ` is `Fin n → ℝ`; ∞-categories are quasicategories in the universe `u + 1` and small diagrams are those with `u`-small sets of simplices. -/
theorem exists_equivalence_locallyConstant_littleCubes (n : ℕ) (hn : 1 ≤ n)
    (C : SymmetricMonoidalInfinityCategory.{u + 1})
    (hC : ∀ K : SSet.{u + 1}, (∀ m, Small.{u} (K.obj m)) →
      IsCompatibleWithColimitsOfShape K (𝟙 _) C.proj) :
    ∃ Φ : (locallyConstantFactorizationAlgebras (ULift.{u + 1} (Fin n → ℝ)) n C :
          SSet.{u + 1}) ⟶
        (littleCubesAlgebras n C : SSet.{u + 1}),
      IsEquivalence Φ ∧
      IsComparedOnBoxes n (locallyConstantFactorizationAlgebras (ULift.{u + 1} (Fin n → ℝ)) n C)
        (littleCubesAlgebras n C) Φ :=
  sorry

end FactorizationHomology
