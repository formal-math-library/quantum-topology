import Canon.InfinityCat.PresentableTensorProduct

/-!
# Idempotent pairs of presentable infinity-categories

An object `c` of a presentable infinity-category `C` corresponds to the colimit-preserving
functor from spaces to `C` that sends the point to `c`.  The pair `(C, c)` is idempotent if
tensoring this functor with `C` gives equivalences from `C` to `C ⊗ C`.

## Main definitions

* `InfinityCat.IsIdempotentPresentable C c`: the pair `(C, c)` is idempotent.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

/-- A pair `(C, c)` of a presentable infinity-category and an object of it is *idempotent* if the
tensor product `P : C × C ⟶ T` exists and, for each such `P`, the two functors `C ⟶ T` given by
`x ↦ P (c, x)` and `x ↦ P (x, c)` are equivalences.  This says that the colimit-preserving functor
`e` from spaces to `C` with `e(*) = c` exhibits `C` as an idempotent object of `Pr^L`:
`InfinityCat.isIdempotentPresentable_iff_exhibitsIdempotentObject`.  The two functors are the maps
that tensoring `e` with `C` gives, read through the unit equivalences of `C` with its tensor product
with spaces: `e ⊗ C` sends `* ⊗ x = x` to `c ⊗ x`.

See more: lurie-ha p.720 ; lurie-ha p.717
Convention: the functor e from spaces with e(*) = c, unique up to contractible choice, is replaced by its value c and e ⊗ C by x ↦ P(c, x); small means w-small, C is a quasicategory of any universe u (the source's large is u = w + 1). -/
def IsIdempotentPresentable (C : SSet.{u}) (c : C _⦋0⦌) : Prop :=
  (∃ _ : C.Quasicategory, IsPresentable.{w} C) ∧
    (∃ (T : SSet.{u}) (P : C ⊗ C ⟶ T), IsPresentableTensorProduct.{w} P) ∧
    ∀ (T : SSet.{u}) (P : C ⊗ C ⟶ T), IsPresentableTensorProduct.{w} P →
      IsEquivalence (lift (SSet.const c) (𝟙 C) ≫ P) ∧
        IsEquivalence (lift (𝟙 C) (SSet.const c) ≫ P)

end InfinityCat
