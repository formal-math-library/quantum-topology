import Canon.CategoryTheory.Bicategory.Linear.Presemisimple
import Canon.CategoryTheory.Bicategory.Pivotal

universe w v u

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

/-- A *separable splitting* of a monad (algebra 1-morphism) `p : a ⟶ a`: an object `obj`, an
adjunction `l ⊣ r` with `l : a ⟶ obj`, `r : obj ⟶ a` (the source's `ι ⊣ ρ`) whose counit
`r ≫ l ⟶ 𝟙 obj` is right-invertible, and an isomorphism of monads `l ≫ r ≅ p`.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Introduction, footnote 1.
Catalogue: qt-def-separable-splitting-of-a-separable-algebra-1-morphism. -/
structure SeparableSplitting {a : B} (p : a ⟶ a) [MonObj p] where
  /-- The object through which `p` splits. -/
  obj : B
  /-- The left adjoint `l : a ⟶ obj` (the source's `ρ`). -/
  l : a ⟶ obj
  /-- The right adjoint `r : obj ⟶ a` (the source's `ι`). -/
  r : obj ⟶ a
  /-- The adjunction `l ⊣ r` and the isomorphism of monads `l ≫ r ≅ p`. -/
  splitting : MonadSplitting p l r
  /-- The counit `r ≫ l ⟶ 𝟙 obj` of the adjunction has a right inverse. -/
  isSeparable : splitting.adj.IsSeparable

variable [∀ a b : B, Preadditive (a ⟶ b)]

variable (B) in
/-- A *semisimple 2-category*: a locally semisimple 2-category that has adjoints for
1-morphisms (every 1-morphism has a left and a right adjoint), is additive (has a zero object and
direct sums of objects) and is idempotent complete (every separable monad has a separable
splitting).
Wider than the print: the hom categories are only `Preadditive` and no field `k` is fixed;
Douglas–Reutter work `k`-linearly over an algebraically closed field `k` of characteristic 0
(§I.1, p. 4).
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Definition 1 (identified in the text as Definition 1.4.1 of the main text).
Catalogue: qt-def-semisimple-2-category. -/
class IsSemisimple : Prop
    extends IsLocallySemisimple B, HasFiniteDirectSums B, IsIdempotentComplete B where
  /-- Every 1-morphism has a right adjoint. -/
  isLeftAdjoint {a b : B} (f : a ⟶ b) : IsLeftAdjoint f
  /-- Every 1-morphism has a left adjoint. -/
  isRightAdjoint {a b : B} (f : a ⟶ b) : IsRightAdjoint f

/-- A *fusion 2-category* structure on the monoidal 2-category `(B, M)`: `B` is a finite
semisimple 2-category (semisimple, locally finite semisimple, with finitely many equivalence
classes of simple objects), every object has a right and a left dual, and the monoidal unit is
simple.
Wider than the print: the hom categories are only `Preadditive` and no field `k` is fixed;
Douglas–Reutter work `k`-linearly over an algebraically closed field `k` of characteristic 0
(§I.1, p. 4).
The tensor product is not asked to be linear, or additive, on 2-morphisms, as it is in the source.
`IsFusionTwoCategory` asks this, and is the notion to use; for a linear tensor product over an
algebraically closed field the two agree.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Definition 5 (identified in the text as Definition 2.1.6 of the main text).
Catalogue: qt-def-fusion-2-category. -/
structure IsFusion (M : MonoidalBicategory B) : Prop
    extends IsSemisimple B, IsLocallyFiniteSemisimple B where
  /-- Finitely many equivalence classes of simple objects. -/
  finite_equivalenceClasses :
    Finite (Quot fun X Y : {X : B // IsSimple X} => Nonempty (Bicategory.Equivalence X.1 Y.1))
  /-- Every object `A` has a right dual: it is the left member of a dual pair `⟨A, A#⟩`. -/
  exists_dualPair_left (A : B) : ∃ P : M.DualPair, P.left = A
  /-- Every object `A` has a left dual: it is the right member of a dual pair `⟨#A, A⟩`. -/
  exists_dualPair_right (A : B) : ∃ P : M.DualPair, P.right = A
  /-- The monoidal unit `I` is a simple object. -/
  isSimple_unit : IsSimple M.tensorUnit.unit

end CategoryTheory.Bicategory
