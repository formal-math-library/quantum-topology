import Canon.InfinityCat.TensorPresentable

/-!
# Compactly generated infinity-categories

An infinity-category is compactly generated if it is presentable and every object is the colimit
of a small filtered diagram of objects of a small set of compact objects.

## Main definitions

* `InfinityCat.IsCompactlyGenerated C`: the infinity-category `C` is compactly generated.
-/

universe w u

open CategoryTheory

namespace InfinityCat

/-- An infinity-category is *compactly generated* if it has all small colimits, it is locally
small, and it has a small set of compact objects such that every object is the colimit of a small
filtered diagram with values in this set.

See more: lurie-htt p.519
Convention: small means `w`-small and an infinity-category is a quasicategory; compact means ℵ₀-compact. -/
def IsCompactlyGenerated (C : SSet.{u}) : Prop :=
  C.Quasicategory ∧ IsPresentableRelativeTo Cardinal.aleph0.{w} C

end InfinityCat
