import Canon.CategoryTheory.Enriched.DifferentialGraded

/-!
# Cocomplete differential graded categories

A differential graded category over a field `k` is cocomplete when it has infinite direct sums:
every family of its objects, finite or not, has a direct sum.  The direct sum is the one of the
homotopy theory of differential graded categories: the complex of morphisms out of it is the
product of the complexes of morphisms out of the summands up to quasi-isomorphism.

## Main definitions

* `CategoryTheory.EnrichedDGCategory.IsClosed k f`, `CategoryTheory.EnrichedDGCategory.IsBoundary
  k f`: the morphism `f` of some degree is closed, is a boundary.
* `CategoryTheory.EnrichedDGCategory.IsHomotopyDirectSum k X S inj`: the object `S` with the
  closed morphisms `inj i : X i → S` of degree `0` is a direct sum of the family `X`.
* `CategoryTheory.EnrichedDGCategory.IsCocomplete k C`: every family of objects of the
  differential graded category `C` has a direct sum.
-/

universe t w v u

namespace CategoryTheory.EnrichedDGCategory

variable (k : Type w) [CommRing k] {C : Type u} [EnrichedDGCategory.{v} k C]

/-- The morphism `f : X → Y` of degree `n` of a differential graded category is **closed**: the
differential vanishes on it. -/
def IsClosed {X Y : C} {n : ℤ} (f : (hom (k := k) X Y).X n) : Prop :=
  ∀ j, ((hom (k := k) X Y).d n j).hom f = 0

/-- The morphism `f : X → Y` of degree `n` of a differential graded category is a **boundary**:
it is the differential of a morphism `X → Y`. -/
def IsBoundary {X Y : C} {n : ℤ} (f : (hom (k := k) X Y).X n) : Prop :=
  ∃ (m : ℤ) (b : (hom (k := k) X Y).X m), ((hom (k := k) X Y).d m n).hom b = f

/-- The object `S` of a differential graded category, with closed morphisms `inj i` of degree
`0` from the objects `X i`, is a **direct sum** of the family `X`, in the homotopy invariant
sense: for every object `Y`, composition with the `inj i` is a quasi-isomorphism from the complex
of morphisms `S → Y` to the product of the complexes of morphisms `X i → Y`.  In every degree
`n`: each family of closed morphisms `z i : X i → Y` is `i ↦ g ∘ inj i` up to boundaries for a
closed morphism `g : S → Y`, and a closed morphism `g : S → Y` whose composites `g ∘ inj i` are
all boundaries is a boundary. -/
def IsHomotopyDirectSum {ι : Type t} (X : ι → C) (S : C)
    (inj : ∀ i, (hom (k := k) (X i) S).X 0) : Prop :=
  (∀ i, IsClosed k (inj i)) ∧
    ∀ (Y : C) (n : ℤ),
      (∀ z : ∀ i, (hom (k := k) (X i) Y).X n, (∀ i, IsClosed k (z i)) →
        ∃ g : (hom (k := k) S Y).X n, IsClosed k g ∧
          ∀ i, IsBoundary k (z i - comp (k := k) n 0 n (add_zero n) g (inj i))) ∧
      ∀ g : (hom (k := k) S Y).X n, IsClosed k g →
        (∀ i, IsBoundary k (comp (k := k) n 0 n (add_zero n) g (inj i))) → IsBoundary k g

variable (C) in
/-- A differential graded category `C` over `k` is **cocomplete** if it has infinite direct
sums: every family of objects of `C`, indexed by an arbitrary set, has a direct sum in `C`.

Convention: a direct sum is taken up to homotopy, as in the source, whose differential graded categories are stable and taken up to equivalence: composition with the inclusions is a quasi-isomorphism, and a direct sum on the nose is one; `k` is any commutative ring (the source: a field); the index sets are those of the universe `v` of the complexes of morphisms.

See more: gaitsgory-rozenblyum-vol1 p.13
See more: gaitsgory-rozenblyum-vol1 p.88 -/
def IsCocomplete : Prop :=
  ∀ (ι : Type v) (X : ι → C), ∃ (S : C) (inj : ∀ i, (hom (k := k) (X i) S).X 0),
    IsHomotopyDirectSum k X S inj

end CategoryTheory.EnrichedDGCategory
