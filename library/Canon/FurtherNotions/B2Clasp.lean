/-
Clasps of the B2 spider: clasped web spaces and the modules that clasps stand for.
-/
import Canon.Hopf.FDRep
import Canon.Lemmas.QuantumGroup.HighestWeight.WeightsSimple
import Canon.Lemmas.RootSystem.SmallRank
import Canon.Skein.Spider.B2Spider

/-!
# Clasped web spaces of the B2 spider

A clasp `[s]` ties together the ends of a web that read the word `s` of labels `1` and `2`.  It has
the weight `nλ₁ + kλ₂`, where `n` is the number of the letters `1` and `k` that of the letters `2`,
and stands for the irreducible module of `U_q(sp_4)` of this highest weight.  In a clasped web
space a web is zero if a path around one of its clasps crosses strands of too small a weight.

## Main definitions

* `FurtherNotions.B2Clasp.weight s`: the weight of a word.
* `FurtherNotions.B2Clasp.ClaspedWebSpace q C`: the clasped web space of a sequence of clasps.
* `FurtherNotions.B2Clasp.simpleRep q x`: the irreducible module `V(aλ₁ + bλ₂)`, `a = x 0`, `b = x 1`.
-/

universe u

open CategoryTheory MonoidalCategory Skein.B2

namespace FurtherNotions.B2Clasp

noncomputable section

/-- The weight `nλ₁ + kλ₂` of a word with `n` letters `1` and `k` letters `2`, given by its
coordinates `n` and `k`.  It is the highest weight of the tensor product of the modules for which
the letters stand, by theorem `Skein.B2.hasTopWeight_tensorWord`.  A path that also bisects `k'`
tetravalent vertices has the weight `nλ₁ + (k + k')λ₂`.  Such paths make no further web zero, by
theorem `AdditionalLemmas.B2Clasp.span_cutPath_eq_span_weight`.

See more: kuperberg-spiders p.17
See more: kuperberg-spiders p.16
Convention: the word is that of a clasp, or of the strands that a path crosses in a web of trivalent vertices; so there are no bisected tetravalent vertices, each of which the source counts as a strand `2`. -/
def weight (s : List signature.Colour) : Fin 2 → ℕ :=
  ![s.count Strand.single, s.count Strand.double]

/-- The weight `ν` is greater than or equal to the weight `μ`: it is `μ` plus multiples, by natural
numbers, of the simple roots `2λ₁ - λ₂` and `-2λ₁ + 2λ₂`. -/
def WeightLE (μ ν : Fin 2 → ℕ) : Prop :=
  ∃ a b : ℕ, (ν 0 : ℤ) = μ 0 + 2 * a - 2 * b ∧ (ν 1 : ℤ) = μ 1 - a + 2 * b

section Webs

variable {K : Type u} [CommRing K] (q : Kˣ)

/-- The object of the spider that is the word `s`. -/
abbrev ofWord (s : List signature.Colour) : Spider q where
  word := s

/-- The ends of a web with the clasps `A`, `[s]` and `B`. -/
theorem ofWord_tensor_eq {A B C : List (List signature.Colour)} {s : List signature.Colour}
    (h : A ++ s :: B = C) :
    ofWord q A.flatten ⊗ ofWord q s ⊗ ofWord q B.flatten = ofWord q C.flatten := by
  subst h
  rw [List.flatten_append, List.flatten_cons]
  rfl

/-- The webs on the joined word of the clasps `C` that have a partly convex clasp `[s]`: a path
around the clasp cuts the web into a part `z` between the path and the clasp and the part `y`
beyond, and the strands that it crosses read a word `t` whose weight is not greater than or equal
to that of `s`. -/
def partlyConvexWebs (C : List (List signature.Colour)) :
    Set (𝟙_ (Spider q) ⟶ ofWord q C.flatten) :=
  {x | ∃ (A B : List (List signature.Colour)) (s t : List signature.Colour) (h : A ++ s :: B = C)
    (y : 𝟙_ (Spider q) ⟶ ofWord q A.flatten ⊗ ofWord q t ⊗ ofWord q B.flatten)
    (z : ofWord q t ⟶ ofWord q s), ¬ WeightLE (weight s) (weight t) ∧
      x = y ≫ ofWord q A.flatten ◁ (z ▷ ofWord q B.flatten) ≫ eqToHom (ofWord_tensor_eq q h)}

/-- The clasped web space `W(C)` of a sequence `C = [s₁][s₂]⋯[s_k]` of clasps: the web space of
the joined word `s₁s₂⋯s_k` modulo the webs with a partly convex clasp.  A clasp `[s]` of a web is
partly convex if a path around it crosses strands whose weight is not greater than or equal to
the weight of `s`.

The source defines `W(C)` by a basis, the non-elliptic webs with non-convex clasps, and reads it as
this quotient as well.  The two agree: over a field in which `q` is no root of unity these webs are
a basis of the quotient, by `AdditionalLemmas.B2Clasp.linearIndependent_mk_basisWeb` and
`AdditionalLemmas.B2Clasp.span_mk_basisWeb_eq_top`.  Outside characteristic two the quotient is the image
of the internal clasps as well, by `AdditionalLemmas.B2Clasp.exists_claspedWebSpace_equiv_range`.

See more: kuperberg-spiders p.17
See more: kuperberg-spiders p.18
Convention: the source's reading as a quotient; our webs have trivalent vertices only, the tetravalent one being `H - A`, and a path that bisects it crosses the double edge of `H`, so it makes no further web zero; `q` is a unit `v` of any commutative ring, with `v ^ 2` the source's `q`. -/
def ClaspedWebSpace (C : List (List signature.Colour)) : Type u :=
  (𝟙_ (Spider q) ⟶ ofWord q C.flatten) ⧸ Submodule.span K (partlyConvexWebs q C)
deriving AddCommGroup, Module K

end Webs

section Modules

open QuantumGroup

variable {K : Type} [Field K] (q : Kˣ) [hq : Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)]

/-- The irreducible module `V(aλ₁ + bλ₂)` of `U_q(sp_4)` of highest weight `aλ₁ + bλ₂`, where
`a = x 0` and `b = x 1`, and `λ₁` is the fundamental weight of the short simple root.  It is the
simple quotient of a Verma module, which has finite dimension as `q` is not a root of unity, and the
only irreducible representation with a highest weight vector of this weight:
`AdditionalLemmas.B2Clasp.nonempty_iso_simpleRep_iff`.

For the signs of rotations Kuperberg puts it in odd degree when `a` is odd; the module here has no
grading.  It determines this degree, which is the parity of the powers of `q` by which `K₁` acts:
`AdditionalLemmas.B2Clasp.even_exponent_iff`.  An odd tensor product of these modules has no invariants,
graded or not.

See more: kuperberg-spiders p.11
See more: garoufalidis-le-q-holonomic p.26
Convention: the module of type 1, on which `K_i` multiplies the highest weight vector by `q ^ (d i * x i)`, `d = (1, 2)`, without the source's grading, which is odd for odd `a`; any field, `q` not a root of unity; only the case of `B₂`. -/
def simpleRep (x : Fin 2 → ℕ) :
    Hopf.FDRep K (Uq K q (RootDatum.rootLattice CartanDatum.typeB2)) where
  V := SimpleModule q (RootDatum.rootLattice CartanDatum.typeB2)
    (CartanDatum.typeB2.weight fun i => x i)
  finite := finiteDimensional_simpleModule
    CartanDatum.typeB2_isFiniteType_and_isIndecomposable.1 hq.out fun _ => Int.natCast_nonneg _
  ρ := Algebra.lsmul K K _

end Modules

end

end FurtherNotions.B2Clasp
