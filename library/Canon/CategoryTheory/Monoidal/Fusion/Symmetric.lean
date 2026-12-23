import Canon.CategoryTheory.Monoidal.Center.Lagrangian
import Canon.CategoryTheory.Monoidal.TensorCategory.Tannakian
import Canon.CategoryTheory.Monoidal.TensorCategory.Symmetric
import Canon.RepresentationTheory.RegularAlgebra
import Mathlib.RepresentationTheory.Rep.Basic
import Mathlib.RepresentationTheory.Tannaka

noncomputable section

universe w v u v₁ u₁

open CategoryTheory MonoidalCategory

/-- The left regular representation of `G` on all functions `G → k`, as an object: the
representation under `Rep.regularAlgebra`. -/
abbrev Rep.funAlgebra (k : Type u) [CommRing k] (G : Type u) [Group G] : Rep.{u} k G :=
  (Rep.regularAlgebra k G).X

/-- The algebra structure of `Rep.regularAlgebra` on `Rep.funAlgebra`. -/
instance Rep.funAlgebraMonObj (k : Type u) [CommRing k] (G : Type u) [Group G] :
    MonObj (Rep.funAlgebra k G) :=
  (Rep.regularAlgebra k G).mon

namespace CategoryTheory

namespace ObjectProperty

variable (k : Type w) [Field k] {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D]
  [MonoidalCategory D] [BraidedCategory D]

def IsTannakianBraidedSubcategory (E : ObjectProperty D) : Prop :=
  ∃ _ : E.IsMonoidal, IsTannakian k E.FullSubcategory

def IsMaximalTannakian (E : ObjectProperty D) : Prop :=
  E.IsTannakianBraidedSubcategory k ∧
    ∀ E' : ObjectProperty D, E'.IsTannakianBraidedSubcategory k → E ≤ E' → E' ≤ E

end ObjectProperty

variable (k : Type w) [Field k] (E : Type u₁) [Category.{v₁} E] [Preadditive E] [Linear k E]
  [MonoidalCategory E]

/-- A braided category over the symmetric category `E`: a braided category `C` together with a
`k`-linear braided functor `E ⥤ C`, each of whose values is transparent in `C`, that is, braids
trivially twice with every object of `C`.  Thus the functor lands in the Müger centre of `C`.
It is neither asked to be full nor faithful, and `C` may be any `k`-linear braided category; when
`C` is a fusion category this is a braided fusion category over `E`.

See more: standard textbooks
Convention: the functor into the Müger centre is recorded by the composite functor into `C` with
the condition that its values lie in that centre; functors are additive and `k`-linear. -/
structure BraidedCategoryOver [SymmetricCategory E] (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [BraidedCategory C] where
  /-- The functor `E ⥤ C`. -/
  toFunctor : E ⥤ C
  [braided : toFunctor.Braided]
  [additive : toFunctor.Additive]
  [linear : toFunctor.Linear k]
  /-- The values of the functor lie in the Müger centre of `C`. -/
  obj_mem_mugerCenter (X : E) : BraidedCategory.mugerCenter C (toFunctor.obj X)

variable [BraidedCategory E] (C : Type u) [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C]

structure BraidedCategoryContaining where
  toFunctor : E ⥤ C
  [braided : toFunctor.Braided]
  [additive : toFunctor.Additive]
  [linear : toFunctor.Linear k]
  [full : toFunctor.Full]
  [faithful : toFunctor.Faithful]

attribute [instance] BraidedCategoryOver.braided BraidedCategoryOver.additive
  BraidedCategoryOver.linear BraidedCategoryContaining.braided BraidedCategoryContaining.additive
  BraidedCategoryContaining.linear BraidedCategoryContaining.full
  BraidedCategoryContaining.faithful

end CategoryTheory
