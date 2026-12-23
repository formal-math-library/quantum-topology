import Canon.InfinityCat.TStructure

/-!
# The right completion of a t-structure

The right completion of a stable infinity-category with a t-structure is the infinity-category of
towers `G k`, indexed by the integers, in which every `G k → G l` with `k ≤ l` is the cover of
`G l` by an object of homological degrees at least `-k`.  The infinity-category maps to it by the
functor that sends an object to the tower of its covers.

## Main definitions

* `InfinityCat.IsTruncationEdge C P Q k e`: the edge `e` is the cover of its target in homological
  degrees at least `-k`.
* `InfinityCat.rightCompletion C P Q`: the right completion.
* `InfinityCat.IsCoverFunctor P Q F`: `F` is the functor to the right completion.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed SSet Simplicial
  Opposite

namespace InfinityCat

variable (C : SSet.{u}) (P Q : Set (C _⦋0⦌))

/-- The edge `e` is the top of a coexact triangle whose first corner is in homological degrees at
least `-k` and whose last corner is in degrees below `-k`: it exhibits its source as the cover
`τ_{≥ -k}` of its target.  The two classes may be any classes of objects of any simplicial set.

See more: lurie-ha p.37
Convention: P and Q are the connective and coconnective parts; the degrees are those of their shifts. -/
def IsTruncationEdge (k : ℤ) (e : Δ[1] ⟶ C) : Prop :=
  ∃ F : ((ihom (Δ[1] ⊗ Δ[1])).obj C) _⦋0⦌,
    IsCoexactTriangle C F ∧
      lift (𝟙 Δ[1]) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ homOfVertex F = e ∧
      squareCorner C F 0 0 ∈ connectiveFrom C P (-k) ∧
      squareCorner C F 1 1 ∈ coconnectiveUpTo C Q (-(k + 1))

/-- The edge `k ≤ l` of the nerve of a linearly ordered set, as a map from the interval. -/
noncomputable def orderEdge {I : Type u} [Preorder I] {k l : I} (h : k ≤ l) :
    (Δ[1] : SSet.{u}) ⟶ nerve I :=
  yonedaEquiv.symm (nerve.edgeMk (homOfLE h)).edge

/-- The right completion: the full subcategory of the functors `G : ℤ → C` in which every
`G k → G l`, `k ≤ l`, exhibits `G k` as the cover of `G l` in homological degrees at least `-k`.
It is defined for any classes `P` and `Q` of objects of any simplicial set `C`; in the source they
are the two parts of a t-structure on a stable infinity-category.

See more: lurie-ha p.46 ; lurie-ha p.44
Convention: the dual of the left completion, with the towers reindexed by k ↦ -k so that they are covariant in the integers. -/
noncomputable def rightCompletion : ((ihom (nerve (ULift.{u} ℤ))).obj C).Subcomplex :=
  fullSubcomplex _ {G | ∀ (k l : ℤ) (h : k ≤ l),
    IsTruncationEdge C P Q k (orderEdge (show ULift.up.{u} k ≤ ULift.up.{u} l from h) ≫ homOfVertex G)}

variable {C} in
/-- The functor `F` is the one from a stable infinity-category to its right completion that sends
each object to the tower of its covers: a natural transformation from `F x k` to `x`, for `k` in the
integers and `x` in `C`, exhibits `F x k` as the cover of `x` in homological degrees at least `-k`.

See more: lurie-ha p.45 ; lurie-ha p.44 ; lurie-ha p.46
Convention: the dual of the functor to the left completion, for any classes P and Q of objects of a simplicial set C; every t-structure has such a functor, and any two of them are naturally equivalent. -/
def IsCoverFunctor (F : C ⟶ (rightCompletion C P Q : SSet.{u})) : Prop :=
  ∃ θ : (nerve (ULift.{u} ℤ) ⊗ C) ⊗ Δ[1] ⟶ C,
    ι₀ ≫ θ = uncurry (F ≫ (rightCompletion C P Q).ι) ∧ ι₁ ≫ θ = snd (nerve (ULift.{u} ℤ)) C ∧
      ∀ (k : ℤ) (x : C _⦋0⦌), IsTruncationEdge C P Q k
        (lift (const (nerveEquiv.symm (ULift.up k), x)) (𝟙 Δ[1]) ≫ θ)

end InfinityCat
