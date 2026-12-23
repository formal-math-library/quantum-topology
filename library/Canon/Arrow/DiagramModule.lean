import Canon.Arrow.DiagramOn
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.LinearAlgebra.Span.Defs

/-!
# The module of arrow diagrams on a skeleton

The module `A→(X; R)` of Ohtsuki's problem list (*Problems on invariants of knots and
3-manifolds*, Section 2.7): the module over a commutative ring `R` spanned by the arrow
diagrams on a skeleton `X`, subject to the 6T relation

`a₀₁·a₀₂ + a₀₁·a₁₂ + a₀₂·a₁₂ = a₀₂·a₀₁ + a₁₂·a₀₁ + a₁₂·a₀₂`.

Here three points of the skeleton are marked, away from the ends of the arrows of a diagram,
`aᵢⱼ` is a further arrow from the marked point `i` to the marked point `j`, and in a product
the ends of the first factor come before those of the second along the skeleton.

## Main definitions

* `Arrow.Marked`: arrow diagrams with numbered arrows and three marked points.
* `Arrow.Marked.insert`: the diagram with two further arrows at the marked points.
* `Arrow.sixTRelators`: the instances of the 6T relation.
* `Arrow.DiagramModule R V C`: the module `A→(X; R)`, with `Arrow.DiagramModule.of`.
-/

namespace Arrow

universe u v w

variable (V : Type u) [Quiver.{v} V] (C : Type w)

/-- The arrow diagrams with `n` numbered arrows and three marked points, numbered `0`, `1`
and `2`, on the skeleton with the oriented edges of the quiver `V` and the circles `C`. The
marked points are three further points of the skeleton, different from each other and from
the ends of the arrows, anywhere on the skeleton and in any order. The diagram is given by
the words met along the edges and the circles, whose letters are the ends of the arrows
(`Sum.inl (Sum.inl a)` for the tail and `Sum.inl (Sum.inr a)` for the head of the arrow `a`)
and the marked points `Sum.inr s`: no letter occurs twice in a word, and every letter lies on
exactly one edge or circle. -/
def Marked (n : ℕ) : Type (max u v w) :=
  {word : Quiver.Total V ⊕ C → List ((Fin n ⊕ Fin n) ⊕ Fin 3) //
    (∀ e, (word e).Nodup) ∧ ∀ x, ∃! e, x ∈ word e}

variable {V C}

/-- The ends at the marked point `s` of an arrow with the number `x` that runs from the marked
point `i` to the marked point `j`: its tail if `s = i`, and its head if `s = j`. -/
def endsAt {m : ℕ} (x : Fin m) (i j s : Fin 3) : List (Fin m ⊕ Fin m) :=
  (if s = i then [Sum.inl x] else []) ++ if s = j then [Sum.inr x] else []

/-- What a letter of a marked diagram with `n` arrows becomes when an arrow from the marked
point `i` to the marked point `j` and then an arrow from `k` to `l` are put in: the end of an
arrow stays, and a marked point is replaced by the ends there of the first new arrow, which
gets the number `n`, followed by those of the second, which gets the number `n + 1`. -/
def fill (n : ℕ) (i j k l : Fin 3) :
    (Fin n ⊕ Fin n) ⊕ Fin 3 → List (Fin (n + 2) ⊕ Fin (n + 2)) :=
  Sum.elim (fun x => [Sum.map (Fin.castAdd 2) (Fin.castAdd 2) x])
    fun s => endsAt (Fin.natAdd n 0) i j s ++ endsAt (Fin.natAdd n 1) k l s

/-- The letter of a marked diagram from which a letter of the filled diagram comes. -/
def origin (n : ℕ) (i j k l : Fin 3) :
    Fin (n + 2) ⊕ Fin (n + 2) → (Fin n ⊕ Fin n) ⊕ Fin 3 :=
  Sum.elim
    (Fin.addCases (fun a => Sum.inl (Sum.inl a)) fun b => Sum.inr (if b = 0 then i else k))
    (Fin.addCases (fun a => Sum.inl (Sum.inr a)) fun b => Sum.inr (if b = 0 then j else l))

theorem nodup_fill (n : ℕ) (i j k l : Fin 3) (a : (Fin n ⊕ Fin n) ⊕ Fin 3) :
    (fill n i j k l a).Nodup := by
  rcases a with x | s
  · exact List.nodup_singleton _
  · have h : (Fin.natAdd n 0 : Fin (n + 2)) ≠ Fin.natAdd n 1 := by simp [Fin.ext_iff]
    simp only [fill, Sum.elim_inr, endsAt]
    split_ifs <;> simp [h]

theorem mem_fill {n : ℕ} {i j k l : Fin 3} {z : Fin (n + 2) ⊕ Fin (n + 2)}
    {a : (Fin n ⊕ Fin n) ⊕ Fin 3} : z ∈ fill n i j k l a ↔ a = origin n i j k l z := by
  have h01 : (Fin.natAdd n 0 : Fin (n + 2)) ≠ Fin.natAdd n 1 := by simp [Fin.ext_iff]
  have hc : ∀ (x : Fin n) (b : Fin 2), (Fin.castAdd 2 x : Fin (n + 2)) ≠ Fin.natAdd n b :=
    fun x b h => by
      have := congrArg Fin.val h
      simp at this
      omega
  rcases z with t | t <;> induction t using Fin.addCases with
  | left t =>
    rcases a with (x | x) | s <;>
      simp [fill, origin, endsAt, hc, Fin.castAdd_inj, eq_comm]
  | right b =>
    rcases a with (x | x) | s
    · simp [fill, origin, endsAt, (hc _ _).symm]
    · simp [fill, origin, endsAt, (hc _ _).symm]
    · obtain rfl | rfl : b = 0 ∨ b = 1 := by omega
      · simp [fill, origin, endsAt, h01, eq_comm]
      · simp [fill, origin, endsAt, eq_comm]

theorem Marked.isEndWording_flatMap_fill {n : ℕ} (W : Marked V C n) (i j k l : Fin 3) :
    IsEndWording fun e => (W.1 e).flatMap (fill n i j k l) := by
  have key : ∀ (e : Quiver.Total V ⊕ C) (z : Fin (n + 2) ⊕ Fin (n + 2)),
      z ∈ (W.1 e).flatMap (fill n i j k l) ↔ origin n i j k l z ∈ W.1 e := by
    intro e z
    simp only [List.mem_flatMap, mem_fill]
    exact ⟨fun ⟨a, ha, h⟩ => h ▸ ha, fun h => ⟨_, h, rfl⟩⟩
  refine ⟨fun e => List.nodup_flatMap.2 ⟨fun a _ => nodup_fill n i j k l a, ?_⟩, fun z => ?_⟩
  · refine (W.2.1 e).imp ?_
    intro a b hab
    refine List.disjoint_left.2 fun z hza hzb => hab ?_
    rw [mem_fill.1 hza, mem_fill.1 hzb]
  · simpa only [key] using W.2.2 (origin n i j k l z)

/-- The arrow diagram with `n + 2` numbered arrows that a marked diagram with `n` arrows
gives when an arrow from the marked point `i` to the marked point `j` and then an arrow from
`k` to `l` are put in: at every marked point the ends of the first new arrow come before those
of the second along the skeleton. With `aᵢⱼ` for a new arrow from `i` to `j`, this is the
product `aᵢⱼ·aₖₗ`. -/
def Marked.insert {n : ℕ} (W : Marked V C n) (i j k l : Fin 3) : Numbered V C (n + 2) :=
  ⟨fun e => (W.1 e).flatMap (fill n i j k l), W.isEndWording_flatMap_fill i j k l⟩

/-- The instances of the 6T relation among the arrow diagrams on a skeleton, as formal
combinations with coefficients in `R`. An instance comes from a diagram with three marked
points `0`, `1` and `2`. With `aᵢⱼ` for a further arrow from the marked point `i` to the marked
point `j`, and with the ends of the first factor of a product before those of the second at
every marked point, it is

`a₀₁·a₀₂ + a₀₁·a₁₂ + a₀₂·a₁₂ - a₀₂·a₀₁ - a₁₂·a₀₁ - a₁₂·a₀₂`. -/
def sixTRelators (V : Type u) [Quiver.{v} V] (C : Type w) (R : Type*) [CommRing R] :
    Set (DiagramOn V C →₀ R) :=
  {r | ∃ (n : ℕ) (W : Marked V C n),
      r = Finsupp.single (DiagramOn.mk (W.insert 0 1 0 2)) 1 +
          Finsupp.single (DiagramOn.mk (W.insert 0 1 1 2)) 1 +
          Finsupp.single (DiagramOn.mk (W.insert 0 2 1 2)) 1 -
          Finsupp.single (DiagramOn.mk (W.insert 0 2 0 1)) 1 -
          Finsupp.single (DiagramOn.mk (W.insert 1 2 0 1)) 1 -
          Finsupp.single (DiagramOn.mk (W.insert 1 2 0 2)) 1}

noncomputable section

/-- The **module of arrow diagrams** `A→(X; R)` on a skeleton `X` over a commutative ring
`R`: the `R`-module generated by the arrow diagrams on `X` subject to all instances of the 6T
relation, that is, the quotient of the free `R`-module on the set of arrow diagrams on `X` by
the submodule that the 6T relations generate. The skeleton has the oriented edges of the
quiver `V` and the circles `C`. The three places of a 6T relation are any three points of the
skeleton, on one or on several edges or circles and in any order, and the arrows that do not
take part are arbitrary.

See more: ohtsuki-problems-invariants p.37
See more: ohtsuki-problems-invariants p.38
See more: ohtsuki-problems-invariants p.37
Convention: the 6T relation is a₀₁a₀₂ + a₀₁a₁₂ + a₀₂a₁₂ = a₀₂a₀₁ + a₁₂a₀₁ + a₁₂a₀₂, where aᵢⱼ is an arrow from the i-th to the j-th of three points and the ends of the first factor of a product come first along the skeleton; no other relation (FI, TC) is imposed. -/
def DiagramModule (R : Type*) [CommRing R] (V : Type u) [Quiver.{v} V] (C : Type w) : Type _ :=
  (DiagramOn V C →₀ R) ⧸ Submodule.span R (sixTRelators V C R)
deriving AddCommGroup, Module R

/-- The class in `A→(X; R)` of an arrow diagram on the skeleton. -/
def DiagramModule.of (R : Type*) [CommRing R] (D : DiagramOn V C) : DiagramModule R V C :=
  Submodule.Quotient.mk (Finsupp.single D 1)

end

end Arrow
