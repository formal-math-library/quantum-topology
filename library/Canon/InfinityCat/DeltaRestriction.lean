/-
Some of the compatible tensor products of an infinity-category.
-/
import Canon.InfinityCat.DeltaMonoidal
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

/-!
# Forgetting some of the tensor products

An infinity-category with `N` compatible tensor products has, for every injection `σ` of `n`
axes into its `N` axes, an underlying infinity-category with `n` compatible tensor products:
the pullback along the inclusion of the axes `σ` of `Δᴺ`, the functor that puts the coordinate
`i` of an object of `Δⁿ` in the place `σ i` and `[1]` in the places that are not values of `σ`.
For one axis this is an underlying monoidal infinity-category, and for the first `n` of
`n + m` axes it is the underlying infinity-category with the first `n` tensor products.

The concatenation functor `Δⁿ × Δᵐ ⥤ Δⁿ⁺ᵐ` is defined here as well: the inclusion of the first
`n` axes is the concatenation with the corolla `([1], …, [1])` of `Δᵐ`.
-/

universe u

open CategoryTheory SSet Simplicial Limits

namespace InfinityCat

variable {n N : ℕ} {C C' : SSet.{u}}

namespace DeltaN

/-- The functor from `Δⁿ` to the simplex category that takes the coordinate `i`. -/
def coord (i : Fin n) : DeltaN.{u} n ⥤ SimplexCategory where
  obj X := X.shape i
  map f := f i

/-- The functor to `Δᴺ` with the given coordinate functors. -/
def ofFactors {A : Type u} [Category.{0} A] (G : Fin N → (A ⥤ SimplexCategory)) :
    A ⥤ DeltaN.{u} N where
  obj X := of fun j => (G j).obj X
  map f := fun j => (G j).map f
  map_id X := by funext j; exact (G j).map_id _
  map_comp f g := by funext j; exact (G j).map_comp _ _

/-- The functor on pairs used in the coordinate `j` by the concatenation functor: the
coordinate `j` of the first object for `j < n`, and the coordinate `j - n` of the second
object otherwise. -/
def appendFactor (n m : ℕ) (j : Fin (n + m)) : DeltaN.{u} n × DeltaN.{u} m ⥤ SimplexCategory :=
  Fin.addCases (fun i => CategoryTheory.Prod.fst (DeltaN.{u} n) (DeltaN.{u} m) ⋙ coord i)
    (fun i => CategoryTheory.Prod.snd (DeltaN.{u} n) (DeltaN.{u} m) ⋙ coord i) j

/-- The concatenation functor from `Δⁿ × Δᵐ` to `Δⁿ⁺ᵐ`: it sends `(I, J)` to the family with
the coordinates of `I` followed by the coordinates of `J`. -/
def append (n m : ℕ) : DeltaN.{u} n × DeltaN.{u} m ⥤ DeltaN.{u} (n + m) where
  obj X := of fun j => (appendFactor n m j).obj X
  map f := fun j => (appendFactor n m j).map f
  map_id X := by funext j; exact (appendFactor n m j).map_id _
  map_comp f g := by funext j; exact (appendFactor n m j).map_comp _ _

/-- The inclusion of the axes `σ` of `Δᴺ`, for an injection `σ` of the `n` axes of `Δⁿ` into
the `N` axes of `Δᴺ`: it sends `I` to the family with the coordinate `i` of `I` in the place
`σ i`, and `[1]` in the places that are not values of `σ`. -/
noncomputable def axes (σ : Fin n ↪ Fin N) : DeltaN.{u} n ⥤ DeltaN.{u} N :=
  ofFactors (Function.extend σ coord fun _ => (Functor.const _).obj ⦋1⦌)

end DeltaN

/-- The inclusion of the axes `σ` into the nerve of the opposite of `Δᴺ`. -/
noncomputable def NDelta.axes (σ : Fin n ↪ Fin N) : NDelta.{u} n ⟶ NDelta.{u} N :=
  nerveMap (DeltaN.axes.{u} σ).op

/-- A map `p : C ⟶ N((Δⁿ)ᵒᵖ)` is *the restriction to the axes `σ`* of `p' : C' ⟶ N((Δᴺ)ᵒᵖ)`,
for an injection `σ` of the `n` axes of `Δⁿ` into the `N` axes of `Δᴺ`, if it is a pullback of
`p'` along the inclusion of these axes: the map sending `I` to the family with the coordinate
`i` of `I` in the place `σ i` and `[1]` in the places that are not values of `σ`.  So the fibre
of `p` over `I` is the fibre of `p'` over that family.  For one axis, in any place, this is the
pullback along the inclusion `{[1]} × ⋯ × Δᵒᵖ × ⋯ × {[1]}` of that axis; for the first `n` of
`n + m` axes and an infinity-category `p'` with `n + m` compatible tensor products, `p` is its
underlying infinity-category with the first `n` of them.

Convention: the places that are not values of σ are filled with [1], as the source fills them when it keeps one axis, [m] ↦ ([1], …, [m], …, [1]), or the first n of n + m axes, I ↦ (I, [1], …, [1]); here any injection of axes is allowed. The fibre over ([1], …, [1]) is the underlying infinity-category, which every restriction keeps. A predicate on maps to the base, true of every pullback along the inclusion of the axes, so no pullback is chosen; any two are isomorphic over the base.

See more: haugseng-higher-morita p.62 ; haugseng-higher-morita p.96 -/
def IsDeltaRestriction (σ : Fin n ↪ Fin N) (p' : C' ⟶ NDelta.{u} N) (p : C ⟶ NDelta.{u} n) :
    Prop :=
  ∃ t : C ⟶ C', IsPullback t p p' (NDelta.axes.{u} σ)

end InfinityCat
