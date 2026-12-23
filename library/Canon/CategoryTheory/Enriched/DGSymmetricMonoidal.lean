import Canon.CategoryTheory.Enriched.DifferentialGraded
import Mathlib.Algebra.Ring.NegOnePow

/-!
# Differential graded symmetric monoidal categories

A differential graded symmetric monoidal category is a differential graded category `C` with a
tensor product of objects and of morphisms, and with associativity and symmetry isomorphisms.
The tensor product of morphisms is a chain map `Hom (X, X') ⊗ Hom (Y, Y') → Hom (X ⊗ Y, X' ⊗ Y')`
that preserves identities and satisfies the interchange law with the Koszul sign. The
associativity and symmetry isomorphisms are closed of degree `0`; the former are natural, the
latter are natural up to the Koszul sign, and they satisfy the pentagon, the hexagon and the
symmetry axioms. No unit object is asked for.
-/

universe v u w

namespace CategoryTheory

namespace EnrichedDGCategory

/-- A differential graded symmetric monoidal structure on a differential graded category `C`
over `k`: a tensor product `⊗` of objects; a tensor product of morphisms, a chain map
`Hom (X, X') ⊗ Hom (Y, Y') → Hom (X ⊗ Y, X' ⊗ Y')` with `1 ⊗ 1 = 1` and
`(f ⊗ g) ∘ (f' ⊗ g') = (-1) ^ (|g| |f'|) (f ∘ f') ⊗ (g ∘ g')`; associativity isomorphisms
`a : (X ⊗ Y) ⊗ Z → X ⊗ (Y ⊗ Z)` and symmetry isomorphisms `s : X ⊗ Y → Y ⊗ X`, closed of degree
`0`, with `a ∘ ((f ⊗ g) ⊗ e) = (f ⊗ (g ⊗ e)) ∘ a` and `s ∘ (f ⊗ g) = (-1) ^ (|f| |g|) (g ⊗ f) ∘ s`,
subject to the pentagon axiom, the hexagon axiom and `s ∘ s = 1`.

Convention: no unit object is part of the structure (the source asks for none), and the base is
any commutative ring (the source: a field of characteristic zero). On closed morphisms of degree
`0` all the signs are `1`, and the rules are those of a symmetric monoidal category less its unit.

See more: costello-tcft-calabi-yau p.20
See more: costello-tcft-calabi-yau p.21 -/
class SymmetricMonoidal (k : Type w) [CommRing k] (C : Type u) [EnrichedDGCategory.{v} k C] where
  /-- The tensor product of two objects. -/
  tensorObj (X Y : C) : C
  /-- The tensor product `f ⊗ g` of morphisms `f` of degree `p` and `g` of degree `q`, of degree
  `p + q`. -/
  tensorHom {X X' Y Y' : C} (p q n : ℤ) (h : p + q = n) :
    (hom (k := k) X X').X p →ₗ[k] (hom (k := k) Y Y').X q →ₗ[k]
      (hom (k := k) (tensorObj X Y) (tensorObj X' Y')).X n
  /-- The tensor product of morphisms is a chain map: `d (f ⊗ g) = d f ⊗ g + (-1) ^ |f| f ⊗ d g`. -/
  d_tensorHom {X X' Y Y' : C} (p q n : ℤ) (h : p + q = n) (f : (hom (k := k) X X').X p)
      (g : (hom (k := k) Y Y').X q) :
    ((hom (k := k) (tensorObj X Y) (tensorObj X' Y')).d n (n - 1)).hom (tensorHom p q n h f g) =
      tensorHom (p - 1) q (n - 1) (by omega) (((hom (k := k) X X').d p (p - 1)).hom f) g +
        p.negOnePow •
          tensorHom p (q - 1) (n - 1) (by omega) f (((hom (k := k) Y Y').d q (q - 1)).hom g)
  /-- The tensor product of identities is the identity. -/
  tensorHom_id (X Y : C) :
    tensorHom 0 0 0 rfl (id (k := k) X) (id (k := k) Y) = id (k := k) (tensorObj X Y)
  /-- The interchange law: `(f ⊗ g) ∘ (f' ⊗ g') = (-1) ^ (|g| |f'|) (f ∘ f') ⊗ (g ∘ g')`. -/
  tensorHom_comp {X X' X'' Y Y' Y'' : C} (p q p' q' m m' n₁ n₂ n : ℤ) (hm : p + p' = m)
      (hm' : q + q' = m') (h₁ : p + q = n₁) (h₂ : p' + q' = n₂) (h : n₁ + n₂ = n)
      (h' : m + m' = n) (f : (hom (k := k) X' X'').X p) (g : (hom (k := k) Y' Y'').X q)
      (f' : (hom (k := k) X X').X p') (g' : (hom (k := k) Y Y').X q') :
    comp n₁ n₂ n h (tensorHom p q n₁ h₁ f g) (tensorHom p' q' n₂ h₂ f' g') =
      (q * p').negOnePow •
        tensorHom m m' n h' (comp p p' m hm f f') (comp q q' m' hm' g g')
  /-- The associativity isomorphism `(X ⊗ Y) ⊗ Z → X ⊗ (Y ⊗ Z)`, of degree `0`. -/
  associator (X Y Z : C) :
    (hom (k := k) (tensorObj (tensorObj X Y) Z) (tensorObj X (tensorObj Y Z))).X 0
  /-- The inverse `X ⊗ (Y ⊗ Z) → (X ⊗ Y) ⊗ Z` of the associativity isomorphism. -/
  associatorInv (X Y Z : C) :
    (hom (k := k) (tensorObj X (tensorObj Y Z)) (tensorObj (tensorObj X Y) Z)).X 0
  /-- The associativity isomorphism is closed: every differential vanishes on it. -/
  d_associator (X Y Z : C) (n : ℤ) :
    ((hom (k := k) (tensorObj (tensorObj X Y) Z) (tensorObj X (tensorObj Y Z))).d 0 n).hom
      (associator X Y Z) = 0
  /-- `a⁻¹ ∘ a = 1`. -/
  associatorInv_comp_associator (X Y Z : C) :
    comp 0 0 0 rfl (associatorInv X Y Z) (associator X Y Z) =
      id (k := k) (tensorObj (tensorObj X Y) Z)
  /-- `a ∘ a⁻¹ = 1`. -/
  associator_comp_associatorInv (X Y Z : C) :
    comp 0 0 0 rfl (associator X Y Z) (associatorInv X Y Z) =
      id (k := k) (tensorObj X (tensorObj Y Z))
  /-- The associativity isomorphisms are natural: `a ∘ ((f ⊗ g) ⊗ e) = (f ⊗ (g ⊗ e)) ∘ a`. -/
  associator_naturality {X X' Y Y' Z Z' : C} (p q r m m' n : ℤ) (hm : p + q = m)
      (hm' : q + r = m') (h : m + r = n) (h' : p + m' = n) (f : (hom (k := k) X X').X p)
      (g : (hom (k := k) Y Y').X q) (e : (hom (k := k) Z Z').X r) :
    comp 0 n n (zero_add n) (associator X' Y' Z') (tensorHom m r n h (tensorHom p q m hm f g) e) =
      comp n 0 n (add_zero n) (tensorHom p m' n h' f (tensorHom q r m' hm' g e))
        (associator X Y Z)
  /-- The symmetry isomorphism `X ⊗ Y → Y ⊗ X`, of degree `0`. -/
  braiding (X Y : C) : (hom (k := k) (tensorObj X Y) (tensorObj Y X)).X 0
  /-- The symmetry isomorphism is closed: every differential vanishes on it. -/
  d_braiding (X Y : C) (n : ℤ) :
    ((hom (k := k) (tensorObj X Y) (tensorObj Y X)).d 0 n).hom (braiding X Y) = 0
  /-- The symmetry axiom: `s ∘ s = 1`. -/
  braiding_comp_braiding (X Y : C) :
    comp 0 0 0 rfl (braiding Y X) (braiding X Y) = id (k := k) (tensorObj X Y)
  /-- The symmetry isomorphisms are natural up to the Koszul sign:
  `s ∘ (f ⊗ g) = (-1) ^ (|f| |g|) (g ⊗ f) ∘ s`. -/
  braiding_naturality {X X' Y Y' : C} (p q n : ℤ) (h : p + q = n) (h' : q + p = n)
      (f : (hom (k := k) X X').X p) (g : (hom (k := k) Y Y').X q) :
    comp 0 n n (zero_add n) (braiding X' Y') (tensorHom p q n h f g) =
      (p * q).negOnePow • comp n 0 n (add_zero n) (tensorHom q p n h' g f) (braiding X Y)
  /-- The pentagon axiom: `a ∘ a = (1 ⊗ a) ∘ a ∘ (a ⊗ 1)` from `((W ⊗ X) ⊗ Y) ⊗ Z` to
  `W ⊗ (X ⊗ (Y ⊗ Z))`. -/
  pentagon (W X Y Z : C) :
    comp 0 0 0 rfl (associator W X (tensorObj Y Z)) (associator (tensorObj W X) Y Z) =
      comp 0 0 0 rfl (tensorHom 0 0 0 rfl (id (k := k) W) (associator X Y Z))
        (comp 0 0 0 rfl (associator W (tensorObj X Y) Z)
          (tensorHom 0 0 0 rfl (associator W X Y) (id (k := k) Z)))
  /-- The hexagon axiom: `a ∘ s ∘ a = (1 ⊗ s) ∘ a ∘ (s ⊗ 1)` from `(X ⊗ Y) ⊗ Z` to
  `Y ⊗ (Z ⊗ X)`. -/
  hexagon (X Y Z : C) :
    comp 0 0 0 rfl (associator Y Z X)
        (comp 0 0 0 rfl (braiding X (tensorObj Y Z)) (associator X Y Z)) =
      comp 0 0 0 rfl (tensorHom 0 0 0 rfl (id (k := k) Y) (braiding X Z))
        (comp 0 0 0 rfl (associator Y X Z)
          (tensorHom 0 0 0 rfl (braiding X Y) (id (k := k) Z)))

end EnrichedDGCategory

end CategoryTheory
