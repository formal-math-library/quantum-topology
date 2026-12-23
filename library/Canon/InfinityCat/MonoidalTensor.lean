import Canon.InfinityCat.DeltaMonoidal

/-!
# The tensor product and the unit of a monoidal infinity-category

A monoidal infinity-category is given here by the coCartesian fibration `p : C ⟶ N(Δᵒᵖ)` that
classifies a functor from `Δᵒᵖ` to infinity-categories with Segal's condition
(`InfinityCat.IsDeltaMonoidal 1 p`). The functor assigned to a map `[a] → [b]` of `Δ` is then a
functor, from the fibre over `[b]` to the fibre over `[a]`, associated to the edge of that map.

## Main definitions

* `InfinityCat.IsMonoidalProduct p T`: the functor `T : A × A ⟶ A`, for `A` the underlying
  infinity-category, is a tensor product of `p`.
* `InfinityCat.IsMonoidalUnit p x`: the object `x` of `A` is a unit object of `p`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

/-- The edge of `N(Δᵒᵖ)` from `[b]` to `[a]` given by a map `f : [a] ⟶ [b]` of the simplex
category. -/
def NDelta.edgeOf {a b : SimplexCategory} (f : a ⟶ b) :
    Edge (NDelta.pt.{u} fun _ : Fin 1 => b) (NDelta.pt fun _ : Fin 1 => a) :=
  nerve.edgeMk (Quiver.Hom.op
    (show DeltaN.of.{u} (fun _ : Fin 1 => a) ⟶ DeltaN.of fun _ => b from fun _ => f))

variable {C : SSet.{u}}

/-- Let `p : C ⟶ N(Δᵒᵖ)` be a monoidal infinity-category with underlying infinity-category
`A`, the fibre over `[1]`. A functor `T : A × A ⟶ A` is a *tensor product* of `p` if it is
naturally equivalent to a composite `G ≫ D`, where `D`, from the fibre over `[2]` to `A`, is a
functor associated to the edge of the map `d : [1] → [2]` with `d 0 = 0` and `d 1 = 2`, and
`G : A × A ⟶ C_[2]` is an inverse of the Segal equivalence `(F₀, F₁) : C_[2] ⟶ A × A`, whose
components are functors associated to the edges of the two cells `{0, 1}` and `{1, 2}` of
`[2]`: there are invertible natural transformations from the identity to `(F₀, F₁) ≫ G` and
from `G ≫ (F₀, F₁)` to the identity.

See more: gaitsgory-rozenblyum-vol1 p.72
Convention: functors on `Δᵒᵖ` are given by the coCartesian fibrations over `N(Δᵒᵖ)` that classify them, values at maps by associated functors; infinity-categories are quasicategories; every functor naturally equivalent to one built from a Segal inverse is a tensor product; if `p` is not monoidal, none is. -/
def IsMonoidalProduct (p : C ⟶ NDelta.{u} 1)
    (T : (deltaUnderlying 1 p : SSet.{u}) ⊗ (deltaUnderlying 1 p : SSet.{u}) ⟶
      (deltaUnderlying 1 p : SSet.{u})) : Prop :=
  IsDeltaMonoidal 1 p ∧
    ∃ (F₀ F₁ D : (fibre p (NDelta.pt fun _ => ⦋2⦌) : SSet.{u}) ⟶
        (deltaUnderlying 1 p : SSet.{u}))
      (G : (deltaUnderlying 1 p : SSet.{u}) ⊗ (deltaUnderlying 1 p : SSet.{u}) ⟶
        (fibre p (NDelta.pt fun _ => ⦋2⦌) : SSet.{u})),
      IsAssociatedFunctor p (NDelta.cellEdge (fun _ => ⦋2⦌) fun _ => (0 : Fin 2)) F₀ ∧
        IsAssociatedFunctor p (NDelta.cellEdge (fun _ => ⦋2⦌) fun _ => (1 : Fin 2)) F₁ ∧
        IsAssociatedFunctor p (NDelta.edgeOf (SimplexCategory.δ 1)) D ∧
        AreNaturallyEquivalent (𝟙 _) (lift F₀ F₁ ≫ G) ∧
        AreNaturallyEquivalent (G ≫ lift F₀ F₁) (𝟙 _) ∧ AreNaturallyEquivalent (G ≫ D) T

/-- Let `p : C ⟶ N(Δᵒᵖ)` be a monoidal infinity-category with underlying infinity-category
`A`, the fibre over `[1]`. An object `x` of `A` is a *unit object* of `p` if there are a
functor `U`, from the fibre over `[0]` to `A`, associated to the edge of the unique map
`[1] → [0]`, an object `y` of the fibre over `[0]`, and an invertible edge of `A` from `U y`
to `x`.

See more: gaitsgory-rozenblyum-vol1 p.72
Convention: as for the tensor product, the functor assigned to the map `⦋1⦌ → ⦋0⦌` is a functor associated to its edge of `N(Δᵒᵖ)`; the unit object is determined up to equivalence, and every object equivalent to a value of such a functor is a unit object; if `p` is not a monoidal infinity-category, no object is. -/
def IsMonoidalUnit (p : C ⟶ NDelta.{u} 1) (x : (deltaUnderlying 1 p : SSet.{u}) _⦋0⦌) : Prop :=
  IsDeltaMonoidal 1 p ∧
    ∃ (U : (fibre p (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) ⟶ (deltaUnderlying 1 p : SSet.{u}))
      (y : (fibre p (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) _⦋0⦌) (e : Edge (U.app _ y) x),
      IsAssociatedFunctor p (NDelta.edgeOf (SimplexCategory.σ 0)) U ∧ IsInvertibleEdge e

end InfinityCat
