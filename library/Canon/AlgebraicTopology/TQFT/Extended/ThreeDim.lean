import Canon.CategoryTheory.Bicategory.Linear.Basic
import Canon.AlgebraicTopology.TQFT.CobordismHypothesis
import Canon.Geometry.Manifold.Bordism.DisjointUnion
import Canon.RingTheory.Frobenius.Comultiplication
import Canon.AlgebraicTopology.TQFT.HilbertSpaceCat
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.CategoryTheory.Bicategory.Strict.Basic
import Mathlib.CategoryTheory.Functor.Currying
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Orientation
import Mathlib.Topology.Algebra.LinearMapCompletion
import Canon.CategoryTheory.Monoidal.Basic
import Canon.CategoryTheory.Monoidal.Center.Unitary
import Canon.CategoryTheory.Monoidal.Fusion.ModularData
import Canon.CategoryTheory.Preadditive.Graded
import Mathlib.Algebra.Category.FGModuleCat.Basic

noncomputable section

universe w v u v' u'

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

namespace ClosedOrientedManifold

variable {n : ℕ}

/-- `M` and `N` are orientation-preservingly diffeomorphic: some smooth diffeomorphism `M ≅ N`
carries the orientation of `M` to that of `N`.
See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory, §3.4,
unnumbered, prose, subsection 'Targets for extended TQFTs'.
Catalogue: qt-not-reuse-of-the-symbol-bord-n-for-the-set-of-diffeomorphism-cla. -/
def IsOrientedDiffeomorphic (M N : ClosedOrientedManifold.{u} n) : Prop :=
  ∃ f : Diffeomorph (𝓡 n) (𝓡 n) M N ∞, M.orientation.IsPreservedBy N.orientation f

variable (n) in
/-- `Bord_n` read as a 0-category: the set of closed oriented compact `n`-manifolds up to
orientation-preserving diffeomorphism (the empty manifold included), so that an invariant is a
function `Bord_n → k`.
See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory, §3.4,
unnumbered, prose, subsection 'Targets for extended TQFTs'.
Catalogue: qt-not-reuse-of-the-symbol-bord-n-for-the-set-of-diffeomorphism-cla. -/
def DiffeoClass : Type (u + 1) :=
  Quot (IsOrientedDiffeomorphic (n := n))

/-- The class `[M] ∈ Bord_n` of a closed oriented `n`-manifold.
See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory, §3.4,
unnumbered, prose, subsection 'Targets for extended TQFTs'.
Catalogue: qt-not-reuse-of-the-symbol-bord-n-for-the-set-of-diffeomorphism-cla. -/
def toDiffeoClass (M : ClosedOrientedManifold.{u} n) : DiffeoClass.{u} n :=
  Quot.mk _ M

end ClosedOrientedManifold

namespace CategoryTheory

set_option linter.checkUnivs false in
/-- Comparison data `γ` between symmetric monoidal categories, `C` with left duals: objects
`γ(X)`, morphisms `γ(f) : γ(1) → γ(X)` for `f : 1 → X` only, an isomorphism `γ⁰ : 1 ≅ γ(1)`, and
isomorphisms `γ²_{X,Y} : γ(X) ⊗ γ(Y) ≅ γ(X ⊗ Y)`; no naturality or coherence is imposed.
See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory,
Appendix A.1, unnumbered, prose preceding Lemma A.1.
Catalogue: qt-con-comparison-data-gamma-for-a-candidate-symmetric-monoidal-fun. -/
structure MonoidalComparisonData (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] [RightRigidCategory C] (D : Type u') [Category.{v'} D]
    [MonoidalCategory D] [SymmetricCategory D] where
  /-- `γ(X)`. -/
  obj : C → D
  /-- `γ(f) : γ(1) → γ(X)` for `f : 1 → X`. -/
  map : ∀ {X : C}, (𝟙_ C ⟶ X) → (obj (𝟙_ C) ⟶ obj X)
  /-- `γ⁰ : 1 ≅ γ(1)`. -/
  unitIso : 𝟙_ D ≅ obj (𝟙_ C)
  /-- `γ²_{X,Y} : γ(X) ⊗ γ(Y) ≅ γ(X ⊗ Y)`. -/
  tensorIso : ∀ X Y : C, obj X ⊗ obj Y ≅ obj (X ⊗ Y)

end CategoryTheory
