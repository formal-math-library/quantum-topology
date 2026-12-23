import Canon.Bordism.Higher.BoundaryTheory
import Canon.Lemmas.HigherCat.CoherentNat

/-!
# The functor category in its two variables

A map `k : A ⟶ B` of `Γ`-objects restricts symmetric monoidal functors out of `B` to functors out
of `A`, and a map `i : C ⟶ C'` carries symmetric monoidal functors into `C` to functors into `C'`.
Both act on the whole n-fold simplicial space of functors, level by level: on the spaces of
objects and on the cells of every shape between functors.

## Main definitions

* `CobordismLurie.funPrecomp k C`: composition with `k` on the side of the source.
* `CobordismLurie.funPostcomp A i`: composition with `i` on the side of the target.
-/

open CategoryTheory MonoidalCategory Simplicial HigherCat

universe u

namespace CobordismLurie

variable {n : ℕ}

/-- Composition of symmetric monoidal functors with a map `k : A ⟶ B` of `Γ`-objects: the map of
n-fold simplicial spaces from the functors `B → C` to the functors `A → C`. At shape `K` it takes
a coherent transformation out of `B × Θ(K)` to the one out of `A × Θ(K)` whose value on a simplex
is the old value on the image of that simplex under `k × Θ(K)`.

See more: lurie-classification-tft-cobordism-hypothesis p.43
See more: lurie-classification-tft-cobordism-hypothesis p.36
Convention: functors are homotopy coherent transformations and k is strict, so the composite is taken simplex by simplex; A, B and C are arbitrary Γ-objects, wider than symmetric monoidal (∞,n)-categories. -/
def funPrecomp {A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (k : A ⟶ B)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) :
    symmMonoidalFun B C ⟶ symmMonoidalFun A C where
  app _ :=
    { app := fun _ => ↾fun φ =>
        ⟨fun m σ => ((k.app σ.left.1).app σ.left.2 ▷ _) ▷ (Δ[m] ⊗ _) ≫ φ.1 m σ,
          φ.2.precomp (Functor.uncurry.map k ▷ _)⟩
      naturality := fun _ _ f => (coherentNat.precomp
        (Functor.uncurry.map k ▷ _) (Functor.uncurry.obj C)).naturality f }
  naturality _ _ f := (symmMonoidalFun.precomp k C).naturality f

/-- Composition of symmetric monoidal functors with a map `i : C ⟶ C'` of `Γ`-objects: the map of
n-fold simplicial spaces from the functors `A → C` to the functors `A → C'`. At shape `K` it
takes a coherent transformation from `A × Θ(K)` to `C` to the one into `C'` obtained by applying
`i` to each of its values. When `i` is the inclusion of the part with duals this is the map of
functor categories in Remark 2.4.8.

See more: lurie-classification-tft-cobordism-hypothesis p.44
See more: lurie-classification-tft-cobordism-hypothesis p.42
Convention: functors are homotopy coherent transformations and i is strict, so the composite is taken value by value; A, C and C' are arbitrary Γ-objects, wider than symmetric monoidal (∞,n)-categories. -/
def funPostcomp (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    {C C' : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (i : C ⟶ C') :
    symmMonoidalFun A C ⟶ symmMonoidalFun A C' where
  app _ :=
    { app := fun _ => ↾fun φ =>
        ⟨fun m σ => φ.1 m σ ≫ (i.app σ.right.1).app σ.right.2,
          φ.2.postcomp (Functor.uncurry.map i)⟩
      naturality := fun _ _ f => (coherentNat.postcomp _ (Functor.uncurry.map i)).naturality f }
  naturality _ _ _ := coherentNat.precomp_postcomp _ (Functor.uncurry.map i)

end CobordismLurie
