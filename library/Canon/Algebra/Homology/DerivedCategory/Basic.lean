import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.CategoryTheory.Triangulated.TStructure.Induced
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT

universe w v u

open CategoryTheory Limits

namespace CochainComplex

variable (C : Type u) [Category.{v} C]

/-- A cochain complex `K` is bounded if its components vanish outside a finite range of
degrees: there are `a b : ℤ` with `K^i = 0` for `i < a` and for `i > b`. This is the strict
(componentwise) boundedness of the source, not the weaker vanishing of cohomology.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §1.5, unnumbered definition, p. 9.
Catalogue: rt-def-bounded-cochain-complex. -/
protected def bounded [HasZeroMorphisms C] : ObjectProperty (CochainComplex C ℤ) :=
  fun K ↦ ∃ (a b : ℤ), K.IsStrictlyGE a ∧ K.IsStrictlyLE b

/-- The full subcategory of `CochainComplex C ℤ` consisting of the bounded complexes.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §1.5, unnumbered definition, p. 9.
Catalogue: rt-def-bounded-cochain-complex. -/
abbrev Bounded [HasZeroMorphisms C] :=
  (CochainComplex.bounded C).FullSubcategory

/-- Unfolding `CochainComplex.bounded`.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §1.5, unnumbered definition, p. 9.
Catalogue: rt-def-bounded-cochain-complex. -/
@[simp]
lemma bounded_iff [HasZeroMorphisms C] (K : CochainComplex C ℤ) :
    CochainComplex.bounded C K ↔ ∃ (a b : ℤ), K.IsStrictlyGE a ∧ K.IsStrictlyLE b :=
  Iff.rfl

/-- Boundedness is invariant under isomorphism of complexes.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §1.5, unnumbered definition, p. 9.
Catalogue: rt-def-bounded-cochain-complex. -/
instance [HasZeroMorphisms C] : (CochainComplex.bounded C).IsClosedUnderIsomorphisms where
  of_iso := by
    rintro _ _ e ⟨a, b, _, _⟩
    exact ⟨a, b, isStrictlyGE_of_iso e a, isStrictlyLE_of_iso e b⟩

end CochainComplex

namespace DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- For objects `X Y` of an abelian category `C`, viewed as complexes concentrated in degree
`0`, and `n : ℤ`, the group `Hom^n(X, Y) := Hom_{D(C)}(X, Y[n])`. It vanishes for `n < 0` and
for `n ≥ 0` is `Ext^n(X, Y)` (Mathlib's `Abelian.Ext X Y n`, via `Abelian.Ext.homEquiv`).
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §1.1.8, unnumbered.
Catalogue: rt-not-ext-groups-morphisms-derived-category. -/
abbrev SingleShiftedHom (X Y : C) (n : ℤ) : Type w :=
  ShiftedHom ((singleFunctor C 0).obj X) ((singleFunctor C 0).obj Y) n

end DerivedCategory
