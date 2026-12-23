/-
Monoids with a pointed set at each side as algebras over AssocRL.
-/
import Canon.InfinityCat.Models.TypeProductsCoCartesian
import Canon.InfinityCat.OperadAlgebra
import Canon.Lemmas.FactorizationHomology.AssocRL.Inert
import Mathlib.Algebra.Group.Action.Opposite

/-!
# Monoids with a pointed set at each side as algebras over `AssocRL`

In sets with the cartesian product, an algebra over `AssocRL` is a monoid `A` with a pointed set `P`
on which `A` acts from the right and a pointed set `Q` on which `A` acts from the left.  A
multimorphism multiplies its inputs in their order, and it puts the base point in the place of a
missing module element.

## Main definitions and results

* `ComparisonTheorems.IntervalAlgebra.AssocRL.Triples.Value`: the sets `A`, `P` and `Q` of the colours.
* `ComparisonTheorems.IntervalAlgebra.AssocRL.Triples.product`: the product of a list.
* `ComparisonTheorems.IntervalAlgebra.AssocRL.Triples.functor`: the algebra, with
  `ComparisonTheorems.IntervalAlgebra.AssocRL.Triples.isOperadMap_functor`.
-/

universe w

namespace ComparisonTheorems.IntervalAlgebra.AssocRL

namespace IsMultimorphism

variable {I : Type*} {σ : I → Colour} {l : List I}

/-- In a multimorphism to `L` every element after the first is coloured `M`. -/
theorem eq_nil_or_cons (h : IsMultimorphism σ l .L) (hl : l.Nodup) :
    l = [] ∨ ∃ i l', l = i :: l' ∧ (σ i = .M ∨ σ i = .L) ∧ ∀ j ∈ l', σ j = .M := by
  rcases l with _ | ⟨i, l'⟩
  · exact .inl rfl
  · refine .inr ⟨i, l', rfl, (h i List.mem_cons_self).1, fun j hj => ?_⟩
    obtain ⟨h₁, h₂, -⟩ := h j (List.mem_cons_of_mem _ hj)
    exact h₁.resolve_right fun h => (List.nodup_cons.1 hl).1 (Option.some.inj (h₂ h) ▸ hj)

/-- In a multimorphism to `R` every element before the last is coloured `M`. -/
theorem eq_nil_or_concat (h : IsMultimorphism σ l .R) (hl : l.Nodup) :
    l = [] ∨ ∃ l' i, l = l' ++ [i] ∧ (σ i = .M ∨ σ i = .R) ∧ ∀ j ∈ l', σ j = .M := by
  rcases l.eq_nil_or_concat' with rfl | ⟨l', i, rfl⟩
  · exact .inl rfl
  · refine .inr ⟨l', i, rfl, (h i (List.mem_append_right _ (List.mem_singleton_self i))).1,
      fun j hj => ?_⟩
    obtain ⟨h₁, -, h₂⟩ := h j (List.mem_append_left _ hj)
    refine h₁.resolve_right fun h => List.disjoint_of_nodup_append hl hj ?_
    exact List.mem_singleton.2 (Option.some.inj ((h₂ h).symm.trans List.getLast?_concat))

end IsMultimorphism

namespace Triples

/-- The sets of the three colours: the monoid `A`, the pointed set `P` on which it acts from the
right and the pointed set `Q` on which it acts from the left. -/
def Value (A P Q : Type) : Colour → Type
  | .zero => A
  | .neg => P
  | .pos => Q

/-- An element of one of the three sets. -/
abbrev Element (A P Q : Type) : Type :=
  Σ c, Value A P Q c

variable {A P Q : Type} [Monoid A] [MulAction Aᵐᵒᵖ P] [MulAction A Q] (p₀ : P) (q₀ : Q)

/-- The element of `A`. -/
def toMonoid : Element A P Q → A
  | ⟨.zero, a⟩ => a
  | ⟨.neg, _⟩ => 1
  | ⟨.pos, _⟩ => 1

/-- The product of an element of `P` with the next element. -/
def mulRight (p : P) : Element A P Q → P
  | ⟨.zero, a⟩ => MulOpposite.op (show A from a) • p
  | ⟨.neg, p'⟩ => p'
  | ⟨.pos, _⟩ => p

/-- The product of an element of `Q` with the element before it. -/
def mulLeft : Element A P Q → Q → Q
  | ⟨.zero, a⟩, q => (show A from a) • q
  | ⟨.neg, _⟩, q => q
  | ⟨.pos, q'⟩, _ => q'

/-- The product of a list, in the order of the list. -/
def product (l : List (Element A P Q)) : (c : Colour) → Value A P Q c
  | .zero => ((l.map toMonoid).prod : A)
  | .neg => (l.foldl mulRight p₀ : P)
  | .pos => (l.foldr mulLeft q₀ : Q)

/-- The unit of `A` and the base points of `P` and `Q`. -/
def basePoint : (c : Colour) → Value A P Q c
  | .zero => (1 : A)
  | .neg => p₀
  | .pos => q₀

end Triples

end ComparisonTheorems.IntervalAlgebra.AssocRL

open CategoryTheory SSet Simplicial InfinityCat

namespace ComparisonTheorems.IntervalAlgebra.AssocRL.Triples

variable {A P Q : Type} [Monoid A] [MulAction Aᵐᵒᵖ P] [MulAction A Q] (p₀ : P) (q₀ : Q)

/-- The product of a list with one element is this element. -/
theorem product_singleton (x : Element A P Q) : product p₀ q₀ [x] x.1 = x.2 := by
  obtain ⟨_ | _ | _, a⟩ := x
  · exact mul_one (show A from a)
  · rfl
  · rfl

omit [MulAction A Q] in
/-- Elements of `A`, one after the other from the right, act on `P` like their product. -/
theorem foldl_mulRight {l : List (Element A P Q)} (hl : ∀ x ∈ l, x.1 = .M) (p : P) :
    l.foldl mulRight p = MulOpposite.op (l.map toMonoid).prod • p := by
  induction l generalizing p with
  | nil => simp
  | cons x l ih =>
    obtain ⟨c, a⟩ := x
    obtain rfl : c = .M := hl _ List.mem_cons_self
    rw [List.foldl_cons, ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)), List.map_cons,
      List.prod_cons, MulOpposite.op_mul, mul_smul]
    rfl

omit [MulAction Aᵐᵒᵖ P] in
/-- Elements of `A`, one after the other from the left, act on `Q` like their product. -/
theorem foldr_mulLeft {l : List (Element A P Q)} (hl : ∀ x ∈ l, x.1 = .M) (q : Q) :
    l.foldr mulLeft q = (l.map toMonoid).prod • q := by
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨c, a⟩ := x
    obtain rfl : c = .M := hl _ List.mem_cons_self
    rw [List.foldr_cons, ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)), List.map_cons,
      List.prod_cons, mul_smul]
    rfl

section FlatMap

variable {J : Type} {τ : J → Colour} {φ : J → List (Element A P Q)} {l : List J}

/-- The products of a family of lists. -/
def products (τ : J → Colour) (φ : J → List (Element A P Q)) (j : J) : Element A P Q :=
  ⟨τ j, product p₀ q₀ (φ j) (τ j)⟩

/-- If all lists have their product in `A`, the product of their concatenation is the product of the
products. -/
theorem prod_flatMap (h : ∀ j ∈ l, τ j = .M) :
    ((l.flatMap φ).map toMonoid).prod = ((l.map (products p₀ q₀ τ φ)).map toMonoid).prod := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    have hj : toMonoid (products p₀ q₀ τ φ j) = ((φ j).map toMonoid).prod := by
      unfold products
      rw [h j List.mem_cons_self]
      rfl
    rw [List.flatMap_cons, List.map_append, List.prod_append,
      ih fun i hi => h i (List.mem_cons_of_mem _ hi), List.map_cons, List.map_cons, List.prod_cons,
      hj]

/-- The product of a concatenation is the product of the products. -/
theorem product_flatMap (hl : l.Nodup) {c : Colour} (h : IsMultimorphism τ l c)
    (hφ : ∀ j, τ j = .M → ∀ x ∈ φ j, x.1 = .M) :
    product p₀ q₀ (l.flatMap φ) c = product p₀ q₀ (l.map (products p₀ q₀ τ φ)) c := by
  have hM {l' : List J} (h : ∀ j ∈ l', τ j = .M) : ∀ x ∈ l'.flatMap φ, x.1 = .M := by
    intro x hx
    obtain ⟨j, hj, hx⟩ := List.mem_flatMap.1 hx
    exact hφ j (h j hj) x hx
  have hM' {l' : List J} (h : ∀ j ∈ l', τ j = .M) :
      ∀ x ∈ l'.map (products p₀ q₀ τ φ), x.1 = .M := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
    exact h j hj
  cases c
  · exact prod_flatMap (A := A) p₀ q₀ fun j hj => (h j hj).1.elim id id
  · obtain rfl | ⟨j, l', rfl, hj, hl'⟩ := h.eq_nil_or_cons hl
    · rfl
    · change List.foldl mulRight p₀ _ = List.foldl mulRight p₀ _
      rw [List.flatMap_cons, List.foldl_append, List.map_cons, List.foldl_cons,
        foldl_mulRight (hM hl'), foldl_mulRight (hM' hl'), prod_flatMap p₀ q₀ hl']
      congr 1
      unfold products
      cases h : τ j
      · exact foldl_mulRight (hφ j h) p₀
      · rfl
      · exact absurd hj (by rw [h]; decide)
  · obtain rfl | ⟨l', j, rfl, hj, hl'⟩ := h.eq_nil_or_concat hl
    · rfl
    · change List.foldr mulLeft q₀ _ = List.foldr mulLeft q₀ _
      rw [List.flatMap_append, List.foldr_append, List.map_append, List.foldr_append,
        List.flatMap_singleton, foldr_mulLeft (hM hl'), foldr_mulLeft (hM' hl'),
        prod_flatMap p₀ q₀ hl', List.map_singleton, List.foldr_cons, List.foldr_nil]
      congr 1
      unfold products
      cases h : τ j
      · exact foldr_mulLeft (hφ j h) q₀
      · exact absurd hj (by rw [h]; decide)
      · rfl

end FlatMap

/-- The elements given on a fibre, and the base points elsewhere. -/
def extend {n m : ℕ} (σ : Fin n → Colour) (α : Fin n → Option (Fin m)) (j : Fin m)
    (a : ∀ i, α i = some j → Value A P Q (σ i)) (i : Fin n) : Element A P Q :=
  ⟨σ i, if h : α i = some j then a i h else basePoint p₀ q₀ (σ i)⟩

omit [MulAction Aᵐᵒᵖ P] [MulAction A Q] in
/-- On the fibre of `j` the extended family is the given one. -/
theorem extend_of_eq {n m : ℕ} {σ : Fin n → Colour} {α : Fin n → Option (Fin m)} {j : Fin m}
    (a : ∀ i, α i = some j → Value A P Q (σ i)) {i : Fin n} (h : α i = some j) :
    extend p₀ q₀ σ α j a i = ⟨σ i, a i h⟩ := by
  unfold extend
  rw [dif_pos h]

/-- The algebra of a monoid with a pointed set at each side: a multimorphism goes to the product in
its order. -/
def functor : Operators.{1} ⥤ TypeProd where
  obj X := ⟨X.card, fun i => Value A P Q (X.colour i)⟩
  map {X Y} f := ⟨f.map, fun j a =>
    product p₀ q₀ ((f.fibre j).map (extend p₀ q₀ X.colour f.map j a)) (Y.colour j)⟩
  map_id X := TypeProd.hom_ext rfl fun j a => by
    change product p₀ q₀ [extend p₀ q₀ X.colour some j a j] (X.colour j) = _
    rw [extend_of_eq p₀ q₀ (α := some) a rfl]
    exact product_singleton p₀ q₀ ⟨X.colour j, a j rfl⟩
  map_comp {X Y Z} f g := TypeProd.hom_ext rfl fun k a => by
    change product p₀ q₀ (((g.fibre k).flatMap f.fibre).map _) _ = product p₀ q₀ _ _
    rw [List.map_flatMap]
    refine (product_flatMap p₀ q₀ (g.nodup_fibre k) (g.isMultimorphism k)
      fun j hj x hx => ?_).trans ?_
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
      have := f.isMultimorphism j
      rw [hj] at this
      exact (this i hi).1.elim id id
    · congr 1
      refine List.map_congr_left fun j hj => ?_
      have hj' := g.mem_fibre.1 hj
      rw [extend_of_eq p₀ q₀ _ hj']
      refine Sigma.ext rfl (heq_of_eq ?_)
      change product _ _ _ _ = product _ _ _ _
      congr 1
      refine List.map_congr_left fun i hi => ?_
      have hi' := f.mem_fibre.1 hi
      rw [extend_of_eq p₀ q₀ _ hi', extend_of_eq]

/-- **A monoid with a pointed set at each side is an algebra over `AssocRL`** in sets with the
cartesian product. -/
theorem isOperadMap_functor :
    IsOperadMap assocRL.2 TypeProd.proj (nerveMap (functor (A := A) p₀ q₀)) := by
  refine ⟨rfl, fun e ⟨h₁, h₂⟩ => ⟨h₁, ?_⟩⟩
  obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  refine (congrArg (IsCoCartesianEdge TypeProd.proj)
    (nerveMap_app_mk₁ (functor (A := A) p₀ q₀) f)).mpr
      (TypeProd.isCoCartesianEdge_of_bijective _ fun (j : Fin Y.card) => ?_)
  obtain ⟨h, hcol⟩ := (isInertEdgeOver_assocRL_iff f).1 ⟨h₁, h₂⟩
  obtain ⟨i, hi, huniq⟩ := h j
  have hij := Operators.fibre_eq_singleton h hi
  have hc := hcol i j hi
  have key : ∀ a : ∀ i', f.map i' = some j → Value A P Q (X.colour i'),
      product p₀ q₀ ((f.fibre j).map (extend p₀ q₀ X.colour f.map j a)) (Y.colour j) =
        hc ▸ a i hi := fun a => by
    rw [hij, List.map_singleton, extend_of_eq p₀ q₀ a hi]
    generalize Y.colour j = c at hc
    subst hc
    exact product_singleton p₀ q₀ ⟨X.colour i, a i hi⟩
  refine ⟨fun a b hab => funext fun i' => funext fun h => ?_,
    fun (c : Value A P Q (Y.colour j)) => ?_⟩
  · obtain rfl := huniq i' h
    have := (key a).symm.trans (hab.trans (key b))
    generalize Y.colour j = c at hc this
    subst hc
    exact this
  · obtain ⟨c', rfl⟩ : ∃ c' : Value A P Q (X.colour i), hc ▸ c' = c := by
      generalize Y.colour j = d at hc c
      subst hc
      exact ⟨c, rfl⟩
    exact ⟨fun i' h => (huniq i' h).symm ▸ c', key _⟩

end ComparisonTheorems.IntervalAlgebra.AssocRL.Triples
