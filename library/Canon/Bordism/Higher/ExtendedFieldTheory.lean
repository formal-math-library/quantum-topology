import Canon.Bordism.Higher.CobordismCategory
import Canon.HigherCat.SymmMonoidalFunctor

/-!
# Extended topological field theories

An n-dimensional extended topological field theory with values in a symmetric monoidal
n-category `C` is a symmetric monoidal functor `Cob_n(n) → C`.

## Main definitions

* `HigherBord.ExtendedFieldTheory T hC`: the extended field theories on `T` with values in `C`.
* `HigherBord.ExtendedFieldTheory.value Z K p`: its value at an oriented bordism.
-/

universe u

open CategoryTheory HigherCat Bundle Opposite Simplicial

namespace HigherBord

/-- A symmetric monoidal n-category: a `Γ`-object whose Segal maps are equivalences and whose
values are n-categories. -/
def IsSymmMonoidalNCategory {n : ℕ} (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) : Prop :=
  IsSymmetricMonoidal C ∧ ∀ m, IsNCategory (C.obj m)

/-- A `Γ`-object of small spaces, read in the universe `u`. -/
def gammaULift {n : ℕ} (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) :
    SegalGamma ⥤ NUpleSimplicialSpace.{u} n :=
  A ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{u, 0}

variable {n : ℕ} {X : Type} [TopologicalSpace X] {E : X → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E] {hE : IsOrientationBundle n E}

/-- An n-dimensional extended topological field theory with values in the symmetric monoidal
n-category `C`: a symmetric monoidal functor to `C` from `Cob_n(n)`, the symmetric monoidal
n-category of oriented points, oriented bordisms between them and so on up to the diffeomorphism
classes of oriented n-manifolds with corners. The functor is a homotopy coherent map of
`Γ`-objects; the target may lie in any universe, to which `Cob_n(n)` is lifted.

This notion is unfinished. The term `T` of `Cob hE n` stands for `Cob_n(n)`; that there is such a
term, and only one up to equivalence, is proved for `n = 0` alone, so for `n ≥ 1` there is no
example yet. Theories on the oriented bordisms themselves, which need no such term, are
`HigherBord.StructuredFieldTheory`.

See more: lurie-classification-tft-cobordism-hypothesis p.13
See more: lurie-classification-tft-cobordism-hypothesis p.12
See more: lurie-classification-tft-cobordism-hypothesis p.13
Convention: weak n-categories are n-fold complete Segal spaces with discrete spaces of n-morphisms, symmetric monoidal ones Γ-objects of them; Cob_n(n) is any term of `Cob hE n`, unique up to equivalence in the source, which is not proved here for n ≥ 1. -/
def ExtendedFieldTheory (T : Cob hE n) {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (_hC : IsSymmMonoidalNCategory C) : Type u :=
  SymmMonoidalFunctor (gammaULift.{u} T.obj) C

variable {T : Cob hE n} {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
  {hC : IsSymmMonoidalNCategory C}

/-- The value of an extended field theory at an oriented bordism `p` of the multi-index `K`. -/
noncomputable def ExtendedFieldTheory.value (Z : ExtendedFieldTheory T hC)
    (K : (Fin n → SimplexCategory)ᵒᵖ)
    (p : (((PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n).obj (1 : ℕ)).obj K) _⦋0⦌) :
    (((C.obj (1 : ℕ)).obj K) _⦋0⦌) :=
  (symmMonoidalFun.evalAt (A := gammaULift.{u} T.obj) C K
    (ULift.up (((T.incl.app (1 : ℕ)).app K).app (op ⦋0⦌) p))).app (op ⦋0⦌) Z

end HigherBord
