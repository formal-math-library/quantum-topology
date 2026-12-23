import Canon.CategoryTheory.Linear.FiniteAbelian
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero

namespace CategoryTheory.MultilinearInfinite

open CategoryTheory Limits

universe w v v₂ u u' u₂

/-- The functor `A i ⥤ ∏ j, A j` that puts its argument in the slot `i` and the fixed objects `x j`
in the other slots.

See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §2.2.1, unnumbered (prose
preceding Definition 2.2.4), pdf p. 39.
Catalogue: qt-def-multilinear-functor. -/
def insertFunctor {ι : Type w} [DecidableEq ι] {A : ι → Type u} [∀ i, Category.{v} (A i)]
    (x : ∀ j, A j) (i : ι) : A i ⥤ ∀ j, A j :=
  Functor.pi' fun j => if h : i = j then h ▸ 𝟭 (A i) else (Functor.const (A i)).obj (x j)

/-- A functor out of a product of linear categories, over any index type, is multilinear when it is
linear and right exact in each slot, the other variables being fixed.

See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §2.2.1, unnumbered (prose
preceding Definition 2.2.4), pdf p. 39.
Catalogue: qt-def-multilinear-functor. -/
def IsMultilinear (k : Type u') [Field k] {ι : Type w} [DecidableEq ι] {A : ι → Type u}
    [∀ i, Category.{v} (A i)] [∀ i, Preadditive (A i)] [∀ i, CategoryTheory.Linear k (A i)]
    {B : Type u₂} [Category.{v₂} B] [Preadditive B] [CategoryTheory.Linear k B]
    (F : (∀ i, A i) ⥤ B) : Prop :=
  ∀ (x : ∀ j, A j) (i : ι), (insertFunctor x i ⋙ F).IsRightExactLinear k

/-- The functor `∏_{n : ℕ} ModuleCat ℚ ⥤ ModuleCat ℚ` constant at the zero space.

See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §2.2.1, unnumbered (prose
preceding Definition 2.2.4), pdf p. 39.
Catalogue: qt-def-multilinear-functor. -/
abbrev zeroFunctor : (ℕ → ModuleCat.{0} ℚ) ⥤ ModuleCat.{0} ℚ :=
  (Functor.const _).obj (ModuleCat.of ℚ PUnit)

/-- Over the infinite index type `ℕ`, the functor `∏_{n : ℕ} Vect_ℚ → Vect_ℚ` constant at the
zero space is multilinear: for each slot and each value of the other variables, the functor of
that slot takes zero values, so it is additive, `ℚ`-linear and preserves finite colimits.
This is a degenerate example: the witness is the zero functor.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §2.2.1, unnumbered (prose
preceding Definition 2.2.4), pdf p. 39.
Catalogue: qt-def-multilinear-functor. -/
theorem isMultilinear_zeroFunctor : IsMultilinear ℚ zeroFunctor := fun x i => by
  have hZ : IsZero (ModuleCat.of ℚ PUnit) := ModuleCat.isZero_of_subsingleton _
  have hG : IsZero (insertFunctor x i ⋙ zeroFunctor) :=
    Functor.isZero _ fun _ => hZ
  have hG' : ∀ a, IsZero ((insertFunctor x i ⋙ zeroFunctor).obj a) := fun _ => hZ
  have hA : (insertFunctor x i ⋙ zeroFunctor).Additive :=
    { map_add := fun {_ Y} => (hG' Y).eq_of_tgt _ _ }
  refine ⟨hA, { map_smul := fun {_ Y} _ _ => (hG' Y).eq_of_tgt _ _ }, ?_⟩
  exact ⟨fun J _ _ => Functor.preservesColimitsOfShape_of_isZero _ hG J⟩

/-- The index type `ℕ` of `isMultilinear_zeroFunctor` is not finite, against the print's finite
index set.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §2.2.1, unnumbered (prose
preceding Definition 2.2.4), pdf p. 39.
Catalogue: qt-def-multilinear-functor. -/
theorem not_finite_nat : ¬ Finite ℕ :=
  not_finite_iff_infinite.2 inferInstance

end CategoryTheory.MultilinearInfinite
