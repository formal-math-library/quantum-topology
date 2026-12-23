import Canon.CategoryTheory.Linear.Semisimple
import Canon.LanglandsSatake.Convolution
import Canon.LanglandsStatement.Satake.ConvolutionStructure
import Canon.RingTheory.HopfAlgebra.Radical
import Mathlib.CategoryTheory.Monoidal.Category

/-!
# The Satake category is semisimple and closed under convolution

The Satake category of a connected reductive group is semisimple, its simple objects are the
intersection cohomology modules of the Schubert varieties, the convolution of two of its objects
has cohomology in degree zero only and lies in it again, and convolution makes it monoidal.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry DerivedGeometry

namespace LanglandsStatement

/-- **The Satake category.** Let `G = Spec H` be a connected reductive group over an
algebraically closed field `k` of characteristic zero with a Borel subgroup and maximal torus `P`.
The affine Grassmannian has a realisation `ρ` in lattice ambient varieties, and in the Satake
category of every such realisation:

* the category is semisimple;
* for each dominant `μ` there is an object `IC_μ`, the simple objects are exactly these, and two
  of them are isomorphic exactly when their cocharacters are equal;
* for any two objects `A` and `B` the convolution `A ⋆ B`, the direct image of `A ⊠~ B` along
  multiplication, taken at every large level `N` into level `2 N`, is an object of the Satake
  category in degree zero;
* there is a monoidal structure whose tensor product is convolution, with associativity from the
  triple twisted product, and whose unit is `IC_0`, the delta module at the base point.

Convention: Gr is read in the lattice model of any faithful matrix realisation, one of which exists, and an object of Sat is the system of its members at the levels.
Catalogue: qt-thm-w-gl-satake-category-semisimple-and-convolution-exact
First proved or stated (we believe): Lusztig (1983), Singularities, character formulas, and a q-analog of weight multiplicities; Ginzburg (1995), Perverse sheaves on a loop group and Langlands' duality. -/
theorem satakeCategory_semisimple_convolution {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {H : Type u} [CommRing H] [HopfAlgebra k H] (hG : HopfAlgebra.IsReductive k H)
    [ConnectedSpace (PrimeSpectrum H)]
    {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
    (P : HopfAlgebra.BorelTorus k H X) :
    Nonempty (MatrixRealisation k H) ∧ ∀ ρ : MatrixRealisation k H,
      IsSemisimpleCategory (ρ.SatakeCategory P) ∧
      (∀ l, P.IsDominant l → ∃ A, ρ.IsIntersectionCohomologySystem P l A) ∧
      (∀ A : ρ.SatakeCategory P,
        Simple A ↔ ∃ l, P.IsDominant l ∧ ρ.IsIntersectionCohomologySystem P l A) ∧
      (∀ l m A B, P.IsDominant l → P.IsDominant m → ρ.IsIntersectionCohomologySystem P l A →
        ρ.IsIntersectionCohomologySystem P m B → (Nonempty (A ≅ B) ↔ l = m)) ∧
      (∀ A B : ρ.SatakeCategory P, ∃ n₀, ∀ N, n₀ ≤ N →
        letI := HasDerivedCategory.standard
          (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (N + N) k)))
        ∃ C : ρ.SatakeModule P (N + N), Nonempty
          (((LanglandsSatake.convolution ρ N (N + N)).obj (StableSystem.obj A.obj (N + N))).obj
              (StableSystem.obj B.obj N) ≅ (DerivedCategory.singleFunctor _ 0).obj C.obj)) ∧
      ∃ M : MonoidalCategory (ρ.SatakeCategory P),
        ρ.IsConvolutionProduct P (fun A B => A ⊗ B) ∧
        ρ.IsIntersectionCohomologySystem P 0 (𝟙_ (ρ.SatakeCategory P)) :=
  sorry

end LanglandsStatement

end
