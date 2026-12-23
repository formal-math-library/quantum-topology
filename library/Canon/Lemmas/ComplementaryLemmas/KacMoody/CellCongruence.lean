/-
Equality of spans of diagrams modulo relations.
-/
import Canon.Bicategory.Presented

/-!
# Equality modulo relations

In a 2-category given by generators and relations, two spans of diagrams from the word `x` to
the word `y` over the object `a` have the same class when their difference is a relation. This
file gives this congruence a name, `ComplementaryLemmas.BarPrime.Eqv`, and the rules for calculating
with it: it is an equivalence relation, it is kept by sums, by scalars, by vertical composition
and by writing words on both sides, and the interchange law holds for it.
-/

universe u₁ u₂ u₃ u₄

open PresentedBicategory

namespace ComplementaryLemmas.BarPrime

variable {X : Type u₁} {L : Type u₂} {G : Type u₃} {k : Type u₄} [CommRing k]

/-- Two spans of diagrams are congruent, from the word `x` to the word `y` over the object `a`,
when their difference is a relation. -/
def Eqv (k : Type u₄) [CommRing k] (act : L → X → X) (reg : G → X) (dom cod : G → List L)
    (R : X → List L → List L → Set (PreCell k L G)) (a : X) (x y : List L)
    (m n : PreCell k L G) : Prop :=
  m - n ∈ ideal k act reg dom cod R a x y

variable {act : L → X → X} {reg : G → X} {dom cod : G → List L}
  {R : X → List L → List L → Set (PreCell k L G)} {a b : X} {x y z p q : List L}
  {m n m' n' : PreCell k L G}

namespace Eqv

/-- Every span is congruent to itself. -/
theorem refl (m : PreCell k L G) : Eqv k act reg dom cod R a x y m m := by
  rw [Eqv, sub_self]
  exact zero_mem _

/-- Equal spans are congruent. -/
theorem of_eq (e : m = n) : Eqv k act reg dom cod R a x y m n :=
  e ▸ refl m

/-- The congruence is symmetric. -/
theorem symm (e : Eqv k act reg dom cod R a x y m n) : Eqv k act reg dom cod R a x y n m := by
  have e' := neg_mem e
  rwa [neg_sub] at e'

/-- The congruence is transitive. -/
theorem trans {l : PreCell k L G} (e : Eqv k act reg dom cod R a x y m n)
    (e' : Eqv k act reg dom cod R a x y n l) : Eqv k act reg dom cod R a x y m l := by
  have e'' := add_mem e e'
  rwa [sub_add_sub_cancel] at e''

instance : Trans (Eqv k act reg dom cod R a x y) (Eqv k act reg dom cod R a x y)
    (Eqv k act reg dom cod R a x y) :=
  ⟨trans⟩

/-- The congruence is kept by sums. -/
theorem add (e : Eqv k act reg dom cod R a x y m n) (e' : Eqv k act reg dom cod R a x y m' n') :
    Eqv k act reg dom cod R a x y (m + m') (n + n') := by
  have e'' := add_mem e e'
  rwa [← add_sub_add_comm] at e''

/-- The congruence is kept by scalars. -/
theorem smul (c : k) (e : Eqv k act reg dom cod R a x y m n) :
    Eqv k act reg dom cod R a x y (c • m) (c • n) := by
  have e' := Submodule.smul_mem _ c e
  rwa [smul_sub] at e'

/-- The congruence is kept by vertical composition on the right. -/
theorem mul_right (e : Eqv k act reg dom cod R a x y m n) {l : PreCell k L G}
    (hl : l ∈ cells k act reg dom cod a y z) :
    Eqv k act reg dom cod R a x z (m * l) (n * l) := by
  rw [Eqv, ← sub_mul]
  exact mul_mem_ideal_of_mem_cells e hl

/-- The congruence is kept by vertical composition on the left. -/
theorem mul_left {l : PreCell k L G} (hl : l ∈ cells k act reg dom cod a x y)
    (e : Eqv k act reg dom cod R a y z m n) :
    Eqv k act reg dom cod R a x z (l * m) (l * n) := by
  rw [Eqv, ← mul_sub]
  exact mul_mem_ideal_of_mem_cells' hl e

/-- The congruence is kept by writing words on both sides. -/
theorem whisk (e : Eqv k act reg dom cod R b x y m n) (u v : List L) (hb : wordAct act v a = b)
    {x' y' : List L} (hx : u ++ x ++ v = x') (hy : u ++ y ++ v = y') :
    Eqv k act reg dom cod R a x' y' (PresentedBicategory.whisk k u v m)
      (PresentedBicategory.whisk k u v n) := by
  subst hb hx hy
  rw [Eqv, ← map_sub]
  exact whisk_mem_ideal u v e

/-- The interchange law. -/
theorem exch (hm : m ∈ cells k act reg dom cod a x y) (hb : wordAct act x a = b)
    (hn : n ∈ cells k act reg dom cod b p q) :
    Eqv k act reg dom cod R a (p ++ x) (q ++ y)
      (PresentedBicategory.whisk k [] x n * PresentedBicategory.whisk k q [] m)
      (PresentedBicategory.whisk k p [] m * PresentedBicategory.whisk k [] y n) := by
  subst hb
  exact exchange_mem_ideal hm hn

end Eqv

end ComplementaryLemmas.BarPrime
