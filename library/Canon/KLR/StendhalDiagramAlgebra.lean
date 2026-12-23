/-
The algebra of Stendhal diagrams up to isotopy, after Webster, Knot invariants and higher
representation theory, §4.
-/
import Canon.KLR.TensorProductAlgebra
import Mathlib.Algebra.Algebra.NonUnitalSubalgebra
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Ring.Pi

/-!
# The algebra of Stendhal diagrams up to isotopy

Before any local relation is imposed, the Stendhal diagrams, taken up to isotopy, span an
algebra `T̃̃`: the product of two diagrams is the upper one stacked on the lower one when the
arrangements of the strands match, and zero otherwise. The diagrams without dots and crossings
are orthogonal idempotents `e(i, λ, κ)`, one for each Stendhal triple. The algebra has no unit,
but every element has a unit among the finite sums of these idempotents.

The red weights `λ` and the multiset `ν` of the black labels are the same at the bottom and at
the top of a diagram, so `T̃̃` is the direct sum of its blocks, spanned by the diagrams with
given `λ` and `ν`. A Stendhal diagram is a stack of generating pieces, each with a single dot or
a single crossing, and two stacks are isotopic diagrams exactly when one is obtained from the
other by exchanging the heights of pieces on different strands. So a block is presented by the
generating pieces and the relations of composition and of these exchanges. The algebra `T̃^λ`
of `KLR.StendhalAlgebra` is the quotient of a block by the local relations.

## Main definitions

* `KLR.StendhalAlgebra.DotRedRel`: a dot slides through the crossing of its strand with a red
  strand. This is a local relation of `T̃^λ`, not an isotopy.
* `KLR.StendhalAlgebra.DiagramRel`: the relations of composition and of isotopy.
* `KLR.StendhalDiagramAlgebra.Block k lam ν`: the block of the diagrams with red weights `lam`
  and black labels `ν`, with the classes `StendhalDiagramAlgebra.mk` of words in the generating
  pieces and the idempotents `StendhalDiagramAlgebra.idem`.
* `KLR.StendhalDiagramAlgebra k I`: the algebra `T̃̃`, with the inclusions
  `StendhalDiagramAlgebra.ofBlock` of the blocks and the idempotents
  `StendhalDiagramAlgebra.idempotent`.
-/

universe u v

namespace KLR

variable {I : Type u}

namespace StendhalAlgebra

variable {k : Type v} [CommRing k] {l : ℕ} {lam : Fin l → I → ℕ} {ν : Multiset I}

/-- The pairs of words that differ by sliding a dot through the crossing of its own black strand
with a red strand, in this order: the crossing towards the left of the red strand and the
crossing towards its right. In a step from `s` to `t` the black strand `h.strand` crosses a
red strand, so a dot on it below the crossing and a dot on it above the crossing lie on
different sides of the red strand: the two words are different diagrams, and they are equal
only after the local relation (4.1c) of the source and its mirror image. -/
def DotRedRel (p q : FreeAlgebra k (Gen lam ν)) : Prop :=
  (∃ m, ∃ s t : StendhalTriple lam ν, ∃ h : s.Step m t,
    p = upF h * dotF h.strand s ∧ q = dotF h.strand t * upF h) ∨
  (∃ m, ∃ s t : StendhalTriple lam ν, ∃ h : s.Step m t,
    p = downF h * dotF h.strand t ∧ q = dotF h.strand s * downF h)

/-- The relations between words in the generating pieces that hold for Stendhal diagrams up to
isotopy: the relations of composition (`IdemRel`), and those relations of `IsotopyRel` in which
no dot slides through the crossing of its own strand with a red strand, so that only dots and
crossings on different strands change their heights. -/
def DiagramRel (p q : FreeAlgebra k (Gen lam ν)) : Prop :=
  IdemRel p q ∨ (IsotopyRel p q ∧ ¬ DotRedRel p q)

end StendhalAlgebra

-- As for `KLR.StendhalAlgebra`, the derived structures are those of `RingQuot` itself.
set_option backward.inferInstanceAs.wrap false in
/-- The block of the algebra `T̃̃` of Stendhal diagrams up to isotopy, for the list
`lam = (λ₁, …, λ_ℓ)` of weights on the red strands and the multiset `ν` of the labels of the
black strands: the `k`-module spanned by the Stendhal diagrams with these strands, isotopic
diagrams being the same element, where the product `a * b` is the diagram `a` stacked on top of
`b` when the Stendhal triple at the bottom of `a` is the one at the top of `b`, and `0`
otherwise. No local relation is imposed.

It is the `k`-algebra with a generator for each diagram with straight strands, a single dot, a
single crossing of neighbouring black strands, or a single crossing of a black strand with a
neighbouring red strand, and the relations `StendhalAlgebra.DiagramRel`: the diagrams `e(s)`
with straight strands are orthogonal idempotents, each generator is a diagram from its bottom
triple to its top triple, and dots and crossings on different strands may change their heights.
A block has finitely many triples, and the sum of its `e(s)` is its unit. -/
def StendhalDiagramAlgebra.Block (k : Type v) [CommRing k] {l : ℕ} (lam : Fin l → I → ℕ)
    (ν : Multiset I) : Type (max u v) :=
  RingQuot (StendhalAlgebra.DiagramRel (k := k) (lam := lam) (ν := ν))
deriving Ring, Algebra k

namespace StendhalDiagramAlgebra

section Block

variable (k : Type v) [CommRing k] {l : ℕ} (lam : Fin l → I → ℕ) {ν : Multiset I}

/-- The element of a block of `T̃̃` that a word in the generating pieces is: the class of a
generator is its diagram, and a product is a stack, the left factor on top. -/
noncomputable def mk : FreeAlgebra k (StendhalAlgebra.Gen lam ν) →ₐ[k] Block k lam ν :=
  RingQuot.mkAlgHom k _

/-- The idempotent `e(s)` of a block of `T̃̃`, for the Stendhal triple `s = (i, κ)`: the diagram
without dots and crossings whose strands are arranged as in `s`, at the bottom and at the
top. -/
noncomputable def idem (s : StendhalTriple lam ν) : Block k lam ν :=
  mk k lam (StendhalAlgebra.idemF s)

end Block

/-- The strands of a Stendhal diagram, which are the same at its bottom and at its top: the
list `(λ₁, …, λ_ℓ)` of the weights of the red strands, as a number `ℓ` and a map `lam`, and the
multiset `ν` of the labels of the black strands. -/
abbrev Index (I : Type u) : Type u :=
  (Σ l : ℕ, Fin l → I → ℕ) × Multiset I

end StendhalDiagramAlgebra

/-- The algebra `T̃̃` of **Stendhal diagrams up to isotopy**: the `k`-module spanned by all
Stendhal diagrams, isotopic diagrams being the same element, where the product `a * b` is the
diagram `a` stacked on top of `b` when the Stendhal triple `(i, λ, κ)` at the bottom of `a` is
the one at the top of `b`, and `0` otherwise. No local relation is imposed.

The red weights `λ` and the multiset `ν` of the black labels of a diagram are the same at its
bottom and at its top, so the algebra is the direct sum of the blocks
`StendhalDiagramAlgebra.Block k lam ν` spanned by the diagrams with given `λ` and `ν`: an
element is a family of elements of the blocks, zero in all but finitely many of them, and the
operations are those of the blocks. There are infinitely many blocks, so `T̃̃` has no unit; it
is a non-unital subalgebra of the product of the blocks.

See more: webster-knot-invariants-higher-rep p.30
See more: webster-knot-invariants-higher-rep p.30
Convention: a weight λ is given by its values lam m i = α_i^∨(λ_m) on the simple coroots, and a diagram by its class in the block of its red weights and black labels, where it is a product of generating pieces with a single dot or crossing, x * y being x on top of y; an isotopy keeps the local form of a diagram at every moment (each point is on a single strand, a single dot or a transverse crossing), so no dot passes a crossing: the slide of a dot through a red crossing is the local relation (4.1c), imposed only in the quotient; a formal combination of diagrams is the family of its components in the blocks. -/
def StendhalDiagramAlgebra (k : Type v) [CommRing k] (I : Type u) :
    NonUnitalSubalgebra k
      (∀ b : StendhalDiagramAlgebra.Index I, StendhalDiagramAlgebra.Block k b.1.2 b.2) where
  carrier := {x | {b | x b ≠ 0}.Finite}
  add_mem' {x y} hx hy := (hx.union hy).subset fun b hb => by
    by_contra h
    rw [Set.mem_union, not_or] at h
    exact hb (by rw [Pi.add_apply, not_not.1 h.1, not_not.1 h.2, add_zero])
  mul_mem' {x y} hx _ := hx.subset fun b hb h => hb (by rw [Pi.mul_apply, h, zero_mul])
  zero_mem' := Set.finite_empty.subset fun b hb => hb rfl
  smul_mem' c x hx := hx.subset fun b hb h => hb (by rw [Pi.smul_apply, h, smul_zero])

namespace StendhalDiagramAlgebra

variable (k : Type v) [CommRing k] {l : ℕ} (lam : Fin l → I → ℕ)

open Classical in
/-- The inclusion of a block into `T̃̃`: an element of the block of the diagrams with red
weights `lam` and black labels `ν` is the family with this element in its block and zero in the
others. -/
noncomputable def ofBlock (ν : Multiset I) : Block k lam ν →ₙₐ[k] StendhalDiagramAlgebra k I where
  toFun x := ⟨Pi.single (M := fun b : Index I => Block k b.1.2 b.2) (⟨⟨l, lam⟩, ν⟩ : Index I) x,
    (Set.finite_singleton _).subset fun b hb => by
      by_contra h
      exact hb (Pi.single_eq_of_ne (M := fun b : Index I => Block k b.1.2 b.2)
        (i := (⟨⟨l, lam⟩, ν⟩ : Index I)) h x)⟩
  map_smul' c x := Subtype.ext
    (Pi.single_smul (f := fun b : Index I => Block k b.1.2 b.2) (⟨⟨l, lam⟩, ν⟩ : Index I) c x)
  map_zero' := Subtype.ext
    (Pi.single_zero (M := fun b : Index I => Block k b.1.2 b.2) (⟨⟨l, lam⟩, ν⟩ : Index I))
  map_add' x y := Subtype.ext
    (Pi.single_add (f := fun b : Index I => Block k b.1.2 b.2) (⟨⟨l, lam⟩, ν⟩ : Index I) x y)
  map_mul' x y := Subtype.ext
    (Pi.single_mul (α := fun b : Index I => Block k b.1.2 b.2) (⟨⟨l, lam⟩, ν⟩ : Index I) x y)

/-- The idempotent `e(i, λ, κ)` of `T̃̃`, for the Stendhal triple `s = (i, κ)` with red weights
`λ = lam`: the diagram without dots and crossings whose strands are arranged as in `s`, at the
bottom and at the top. -/
noncomputable def idempotent {ν : Multiset I} (s : StendhalTriple lam ν) :
    StendhalDiagramAlgebra k I :=
  ofBlock k lam ν (idem k lam s)

end StendhalDiagramAlgebra

end KLR
