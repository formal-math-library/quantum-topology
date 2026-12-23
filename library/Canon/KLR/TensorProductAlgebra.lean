import Canon.KLR.Algebra
import Mathlib.Order.Hom.Basic
import Mathlib.Data.Sum.Basic

/-!
# Webster's tensor product algebras

For a set `I`, a commutative ring `k`, a matrix `Q` of polynomials in two variables (as for
`KLRAlgebra`), a list `lam = (λ₁, …, λ_ℓ)` of dominant weights, given by their values
`lam m i = λ_m^i` on the simple coroots, and a multiset `ν` of elements of `I`, this file
defines the algebra `T̃^λ` of Stendhal diagrams modulo local relations and Webster's tensor
product algebra `T^λ`, its quotient by the violated diagrams, in the block of the diagrams whose
black strands carry the labels in `ν`.

A Stendhal diagram has `ℓ` red strands, which never cross and carry the weights `λ₁, …, λ_ℓ`
from the left, and black strands, which carry elements of `I` and dots. The algebras are given
by generators and relations: the generators are the diagrams with a single dot or a single
crossing, one for each arrangement `(i, κ)` of the strands at the bottom.

## Main definitions

* `KLR.StendhalTriple lam ν`: the arrangements `(i, κ)` of the strands on a horizontal line.
* `KLR.StendhalAlgebra Q lam ν`: the algebra `T̃^λ` (in the block of `ν`), with generators
  `StendhalAlgebra.idem`, `dot`, `cross`, `up`, `down`.
* `KLR.TensorProductAlgebra Q lam ν`: the algebra `T^λ` (in the block of `ν`), with the
  idempotents `TensorProductAlgebra.idem`.
* `KLR.TensorProductAlgebra.grading c d Q lam ν`: the homogeneous elements of a given degree.
-/

universe u v

open Finset

namespace KLR

open KLRAlgebra (Seq lo hi evalTwo divDiff)

variable {I : Type u}

/-- A Stendhal triple `(i, λ, κ)` for the list `lam = (λ₁, …, λ_ℓ)` of the weights of the red
strands, read from the left (`lam m j` is the value of `λ_m` on the `j`-th simple coroot): the
sequence `i` of the labels of the black strands, read from the left, and a weakly increasing
map `κ` from the red strands to `{0, …, n}`, where `n` is the number of black strands;
`κ m` is the number of black strands on the left of the `m`-th red strand. It records in which
order red and black strands meet a horizontal line. The labels of the black strands are those
of the multiset `ν`, each as often as it occurs in `ν`.

Convention: strands are counted from 0; the list λ of the red weights is the parameter lam of the type, the same for all triples of one algebra T^λ; the multiset ν of the black labels is fixed, so the source's triples (i, λ, κ) with n black strands are the triples here for all ν of size n.

See more: webster-knot-invariants-higher-rep p.29 -/
structure StendhalTriple {l : ℕ} (lam : Fin l → I → ℕ) (ν : Multiset I) where
  /-- The labels of the black strands, read from the left. -/
  seq : Seq ν
  /-- The number of black strands on the left of each red strand. -/
  kappa : OrderHom (Fin l) (Fin (Multiset.card ν + 1))

namespace StendhalTriple

variable {l : ℕ} {lam : Fin l → I → ℕ} {ν : Multiset I}

/-- A triple is violated when its leftmost strand is black: some black strand lies on the left
of every red strand. For `l ≥ 1` this says that the first red strand has a black strand on its
left; without red strands it says that there is a black strand. -/
def IsViolated (s : StendhalTriple lam ν) : Prop :=
  ∃ a : Fin (Multiset.card ν), ∀ m, (a : ℕ) < s.kappa m

/-- The triple `(s_a i, κ)`: the labels of the black strands `a` and `a + 1` are exchanged. -/
abbrev swap (a : Fin (Multiset.card ν - 1)) (s : StendhalTriple lam ν) : StendhalTriple lam ν :=
  ⟨s.seq.swap a, s.kappa⟩

/-- The black strands `a` and `a + 1` are neighbours: no red strand stands between them, that
is, no red strand has exactly `a + 1` black strands on its left. -/
abbrev Adjacent (s : StendhalTriple lam ν) (a : Fin (Multiset.card ν - 1)) : Prop :=
  ∀ m, (s.kappa m : ℕ) ≠ (hi a : ℕ)

/-- `s.Step m t`: the triple `t` arises from `s` when the first black strand on the right of
the `m`-th red strand moves to its left. The sequence of labels is the same, `κ(m)` grows by
one and `κ` is unchanged at the other red strands. -/
def Step (s : StendhalTriple lam ν) (m : Fin l) (t : StendhalTriple lam ν) : Prop :=
  t.seq = s.seq ∧ (t.kappa m : ℕ) = Nat.succ (s.kappa m) ∧ ∀ m', m' ≠ m → t.kappa m' = s.kappa m'

/-- The black strand that changes sides in a step from `s` to `t`: the one with `κ_s(m)` black
strands on its left. -/
def Step.strand {s t : StendhalTriple lam ν} {m : Fin l} (h : s.Step m t) :
    Fin (Multiset.card ν) :=
  ⟨s.kappa m, by
    have h1 := (t.kappa m).isLt
    have h2 := h.2.1
    omega⟩

end StendhalTriple

namespace StendhalAlgebra

variable (k : Type v) [CommRing k]

/-- The generators of `T̃^λ`, in this order: the idempotents `e(i, κ)`; a dot on a black strand
of `e(i, κ)`; a crossing of two neighbouring black strands of `e(i, κ)`; for a step from `s` to
`t`, the crossing of a black and a red strand that leads from `s` to `t`, and the one that
leads back from `t` to `s`. -/
abbrev Gen {l : ℕ} (lam : Fin l → I → ℕ) (ν : Multiset I) : Type u :=
  StendhalTriple lam ν ⊕ (Fin (Multiset.card ν) × StendhalTriple lam ν) ⊕
    {x : Fin (Multiset.card ν - 1) × StendhalTriple lam ν // x.2.Adjacent x.1} ⊕
    {x : Fin l × StendhalTriple lam ν × StendhalTriple lam ν // x.2.1.Step x.1 x.2.2} ⊕
    {x : Fin l × StendhalTriple lam ν × StendhalTriple lam ν // x.2.1.Step x.1 x.2.2}

variable {k} {l : ℕ} {lam : Fin l → I → ℕ} {ν : Multiset I}

/-- The generator `e(i, κ)` in the free algebra, for `s = (i, κ)`. -/
def idemF (s : StendhalTriple lam ν) : FreeAlgebra k (Gen lam ν) :=
  FreeAlgebra.ι k (Sum3.in₀ s)

/-- The dot on the black strand `a` of `e(s)`, in the free algebra. -/
def dotF (a : Fin (Multiset.card ν)) (s : StendhalTriple lam ν) : FreeAlgebra k (Gen lam ν) :=
  FreeAlgebra.ι k (Sum3.in₁ (a, s))

/-- The crossing of the neighbouring black strands `a` and `a + 1` of `e(s)`, in the free
algebra. -/
def crossF (a : Fin (Multiset.card ν - 1)) (s : StendhalTriple lam ν) (h : s.Adjacent a) :
    FreeAlgebra k (Gen lam ν) :=
  FreeAlgebra.ι k (Sum3.in₂ (Sum3.in₀ ⟨(a, s), h⟩))

/-- The crossing from `s` to `t` in a step: a black strand passes from the right of the `m`-th
red strand to its left. In the free algebra. -/
def upF {m : Fin l} {s t : StendhalTriple lam ν} (h : s.Step m t) : FreeAlgebra k (Gen lam ν) :=
  FreeAlgebra.ι k (Sum3.in₂ (Sum3.in₁ ⟨(m, s, t), h⟩))

/-- The crossing from `t` back to `s` in a step from `s` to `t`: a black strand passes from the
left of the `m`-th red strand to its right. In the free algebra. -/
def downF {m : Fin l} {s t : StendhalTriple lam ν} (h : s.Step m t) : FreeAlgebra k (Gen lam ν) :=
  FreeAlgebra.ι k (Sum3.in₂ (Sum3.in₂ ⟨(m, s, t), h⟩))

/-- The relations of `T̃^λ` that say how diagrams are composed: the `e(s)` are orthogonal
idempotents with sum `1`, and each generator is a diagram from its bottom triple to its top
triple. A product `x * y` is the diagram `x` on top of `y`. -/
def IdemRel (p q : FreeAlgebra k (Gen lam ν)) : Prop :=
  (∃ s : StendhalTriple lam ν, p = idemF s * idemF s ∧ q = idemF s) ∨
  (∃ s t : StendhalTriple lam ν, s ≠ t ∧ p = idemF s * idemF t ∧ q = 0) ∨
  (p = ∑ᶠ s : StendhalTriple lam ν, idemF s ∧ q = 1) ∨
  (∃ a, ∃ s : StendhalTriple lam ν, p = idemF s * dotF a s * idemF s ∧ q = dotF a s) ∨
  (∃ a, ∃ s : StendhalTriple lam ν, ∃ h : s.Adjacent a,
    p = idemF (s.swap a) * crossF a s h * idemF s ∧ q = crossF a s h) ∨
  (∃ m, ∃ s t : StendhalTriple lam ν, ∃ h : s.Step m t,
    p = idemF t * upF h * idemF s ∧ q = upF h) ∨
  (∃ m, ∃ s t : StendhalTriple lam ν, ∃ h : s.Step m t,
    p = idemF s * downF h * idemF t ∧ q = downF h)

/-- The relations of `T̃^λ` that come from isotopies of diagrams: dots and crossings on
different strands may change their heights. In this order: two dots; a dot and a crossing of
two other black strands; two crossings of four different black strands; a dot and a crossing
of a black with a red strand (when the dot is on the strand that crosses, this is the relation
that dots pass through red strands); a crossing of two black strands and a crossing of another
black strand with a red one; two crossings of black with red strands, when the four strands are
different (both towards the left, both towards the right, one each way). -/
def IsotopyRel (p q : FreeAlgebra k (Gen lam ν)) : Prop :=
  (∃ a b, ∃ s : StendhalTriple lam ν, p = dotF a s * dotF b s ∧ q = dotF b s * dotF a s) ∨
  (∃ a b, ∃ s : StendhalTriple lam ν, ∃ h : s.Adjacent a, b ≠ lo a ∧ b ≠ hi a ∧
    p = crossF a s h * dotF b s ∧ q = dotF b (s.swap a) * crossF a s h) ∨
  (∃ a b, ∃ s : StendhalTriple lam ν, ∃ ha : s.Adjacent a, ∃ hb : s.Adjacent b,
    a ≠ b ∧ hi a ≠ lo b ∧ hi b ≠ lo a ∧
    p = crossF a (s.swap b) ha * crossF b s hb ∧ q = crossF b (s.swap a) hb * crossF a s ha) ∨
  (∃ b m, ∃ s t : StendhalTriple lam ν, ∃ h : s.Step m t,
    p = upF h * dotF b s ∧ q = dotF b t * upF h) ∨
  (∃ b m, ∃ s t : StendhalTriple lam ν, ∃ h : s.Step m t,
    p = downF h * dotF b t ∧ q = dotF b s * downF h) ∨
  (∃ a m, ∃ s t : StendhalTriple lam ν, ∃ h : s.Step m t, ∃ h' : (s.swap a).Step m (t.swap a),
    ∃ hs : s.Adjacent a, ∃ ht : t.Adjacent a,
    p = crossF a t ht * upF h ∧ q = upF h' * crossF a s hs) ∨
  (∃ a m, ∃ s t : StendhalTriple lam ν, ∃ h : s.Step m t, ∃ h' : (s.swap a).Step m (t.swap a),
    ∃ hs : s.Adjacent a, ∃ ht : t.Adjacent a,
    p = crossF a s hs * downF h ∧ q = downF h' * crossF a t ht) ∨
  (∃ m m', ∃ s t t' u : StendhalTriple lam ν, ∃ h1 : s.Step m t, ∃ h2 : t.Step m' u,
    ∃ h1' : s.Step m' t', ∃ h2' : t'.Step m u, m ≠ m' ∧
    p = upF h2 * upF h1 ∧ q = upF h2' * upF h1') ∨
  (∃ m m', ∃ s t t' u : StendhalTriple lam ν, ∃ h1 : s.Step m t, ∃ h2 : t.Step m' u,
    ∃ h1' : s.Step m' t', ∃ h2' : t'.Step m u, m ≠ m' ∧
    p = downF h1 * downF h2 ∧ q = downF h1' * downF h2') ∨
  (∃ m m', ∃ s t t' u : StendhalTriple lam ν, ∃ h1 : s.Step m t, ∃ h2 : u.Step m' t,
    ∃ h1' : t'.Step m' s, ∃ h2' : t'.Step m u, m ≠ m' ∧
    p = downF h2 * upF h1 ∧ q = upF h2' * downF h1')

/-- The relations of the Khovanov–Lauda–Rouquier algebra, for neighbouring black strands with
no red strand between them, with the signs of `KLRAlgebra`. In this order: a dot slides through
a crossing of strands with different labels (two relations); for equal labels it does so up to
`e(s)` (two relations); a double crossing is `0` for equal labels and `Q_{ij}` of the two dots
for different labels `i`, `j`; the braid relation for three neighbouring strands, without a
correction, and with the divided difference of `Q_{ij}` when the labels are `i`, `j`, `i` with
`i ≠ j`. -/
def BlackRel (Q : I → I → MvPolynomial (Fin 2) k) (p q : FreeAlgebra k (Gen lam ν)) : Prop :=
  (∃ a, ∃ s : StendhalTriple lam ν, ∃ h : s.Adjacent a, s.seq (lo a) ≠ s.seq (hi a) ∧
    p = crossF a s h * dotF (lo a) s ∧ q = dotF (hi a) (s.swap a) * crossF a s h) ∨
  (∃ a, ∃ s : StendhalTriple lam ν, ∃ h : s.Adjacent a, s.seq (lo a) ≠ s.seq (hi a) ∧
    p = crossF a s h * dotF (hi a) s ∧ q = dotF (lo a) (s.swap a) * crossF a s h) ∨
  (∃ a, ∃ s : StendhalTriple lam ν, ∃ h : s.Adjacent a, s.seq (lo a) = s.seq (hi a) ∧
    p = crossF a s h * dotF (lo a) s ∧ q = dotF (hi a) s * crossF a s h + idemF s) ∨
  (∃ a, ∃ s : StendhalTriple lam ν, ∃ h : s.Adjacent a, s.seq (lo a) = s.seq (hi a) ∧
    p = crossF a s h * dotF (hi a) s + idemF s ∧ q = dotF (lo a) s * crossF a s h) ∨
  (∃ a, ∃ s : StendhalTriple lam ν, ∃ h : s.Adjacent a, s.seq (lo a) = s.seq (hi a) ∧
    p = crossF a (s.swap a) h * crossF a s h ∧ q = 0) ∨
  (∃ a, ∃ s : StendhalTriple lam ν, ∃ h : s.Adjacent a, s.seq (lo a) ≠ s.seq (hi a) ∧
    p = crossF a (s.swap a) h * crossF a s h ∧
    q = evalTwo (Q (s.seq (lo a)) (s.seq (hi a))) (idemF s) (dotF (lo a) s) (dotF (hi a) s)) ∨
  (∃ a b, ∃ s : StendhalTriple lam ν, ∃ ha : s.Adjacent a, ∃ hb : s.Adjacent b, hi a = lo b ∧
    ¬ (s.seq (lo a) = s.seq (hi b) ∧ s.seq (lo a) ≠ s.seq (hi a)) ∧
    p = crossF a ((s.swap a).swap b) ha * crossF b (s.swap a) hb * crossF a s ha ∧
    q = crossF b ((s.swap b).swap a) hb * crossF a (s.swap b) ha * crossF b s hb) ∨
  (∃ a b, ∃ s : StendhalTriple lam ν, ∃ ha : s.Adjacent a, ∃ hb : s.Adjacent b, hi a = lo b ∧
    s.seq (lo a) = s.seq (hi b) ∧ s.seq (lo a) ≠ s.seq (hi a) ∧
    p = crossF a ((s.swap a).swap b) ha * crossF b (s.swap a) hb * crossF a s ha ∧
    q = crossF b ((s.swap b).swap a) hb * crossF a (s.swap b) ha * crossF b s hb +
      divDiff (Q (s.seq (lo a)) (s.seq (hi a))) (idemF s) (dotF (lo a) s) (dotF (hi a) s)
        (dotF (hi b) s))

/-- The relations of `T̃^λ` between black strands and a red strand with weight `λ_m`. In this
order: a black strand with label `i` that crosses the red strand and comes back is the
straight strand with `λ_m^i` dots (two relations, one for each side); a crossing of two black
strands passes through the red strand when the red strand crosses both (two relations, mirror
images of each other); when the red strand stands between the two black strands at the bottom
and at the top, the crossing on the right of the red strand is the crossing on its left, plus,
if the two black strands have the same label `i`, the sum over `a + b + 1 = λ_m^i` of the
straight diagrams with `a` dots on the left black strand and `b` dots on the right one. -/
def RedRel (lam : Fin l → I → ℕ) (p q : FreeAlgebra k (Gen lam ν)) : Prop :=
  (∃ m, ∃ s t : StendhalTriple lam ν, ∃ h : s.Step m t, p = downF h * upF h ∧
    q = dotF h.strand s ^ lam m (s.seq h.strand) * idemF s) ∨
  (∃ m, ∃ s t : StendhalTriple lam ν, ∃ h : s.Step m t, p = upF h * downF h ∧
    q = dotF h.strand t ^ lam m (s.seq h.strand) * idemF t) ∨
  (∃ a m, ∃ s t u : StendhalTriple lam ν, ∃ h1 : s.Step m t, ∃ h2 : t.Step m u,
    ∃ h1' : (s.swap a).Step m (t.swap a), ∃ h2' : (t.swap a).Step m (u.swap a),
    ∃ hs : s.Adjacent a, ∃ hu : u.Adjacent a, h1.strand = lo a ∧
    p = upF h2' * upF h1' * crossF a s hs ∧ q = crossF a u hu * upF h2 * upF h1) ∨
  (∃ a m, ∃ s t u : StendhalTriple lam ν, ∃ h1 : s.Step m t, ∃ h2 : t.Step m u,
    ∃ h1' : (s.swap a).Step m (t.swap a), ∃ h2' : (t.swap a).Step m (u.swap a),
    ∃ hs : s.Adjacent a, ∃ hu : u.Adjacent a, h1.strand = lo a ∧
    p = downF h1' * downF h2' * crossF a u hu ∧ q = crossF a s hs * downF h1 * downF h2) ∨
  (∃ a m, ∃ r s t : StendhalTriple lam ν, ∃ h1 : r.Step m s, ∃ h2 : s.Step m t,
    ∃ h1' : (r.swap a).Step m (s.swap a), ∃ h2' : (s.swap a).Step m (t.swap a),
    ∃ hr : r.Adjacent a, ∃ ht : t.Adjacent a, h1.strand = lo a ∧
    s.seq (lo a) ≠ s.seq (hi a) ∧
    p = upF h1' * crossF a r hr * downF h1 ∧ q = downF h2' * crossF a t ht * upF h2) ∨
  (∃ a m, ∃ r s t : StendhalTriple lam ν, ∃ h1 : r.Step m s, ∃ h2 : s.Step m t,
    ∃ h1' : (r.swap a).Step m (s.swap a), ∃ h2' : (s.swap a).Step m (t.swap a),
    ∃ hr : r.Adjacent a, ∃ ht : t.Adjacent a, h1.strand = lo a ∧
    s.seq (lo a) = s.seq (hi a) ∧
    p = upF h1' * crossF a r hr * downF h1 ∧
    q = downF h2' * crossF a t ht * upF h2 +
      ∑ j ∈ range (lam m (s.seq (lo a))),
        idemF s * dotF (lo a) s ^ j * dotF (hi a) s ^ (lam m (s.seq (lo a)) - 1 - j))

/-- The local relations of `T̃^λ`, between words in the generating diagrams:
`Rel Q lam ν p q` says that `p = q` is one of the defining relations. In the source's order:
* the relations (2.6a–2.6g) of the Khovanov–Lauda–Rouquier algebra, for neighbouring black
  strands with no red strand between them (`BlackRel`);
* (4.1a): a crossing of two black strands on one side of a red strand between them is the
  crossing on the other side, plus, for equal labels `i`, the sum over `a + b + 1 = λ_m^i` of
  the straight diagrams with `a` and `b` dots on the two black strands (in `RedRel`);
* (4.1b) and its mirror image: a crossing of two black strands passes through a red strand
  that crosses both (in `RedRel`);
* (4.1c) and its mirror image: a dot passes through a crossing of a black and a red strand
  (in `IsotopyRel`);
* (4.2), on both sides: a black strand with label `i` that crosses the red strand `λ_m` and
  comes back is the straight strand with `λ_m^i` dots (in `RedRel`);

and the relations of composition (`IdemRel`) and of isotopy (`IsotopyRel`).

Convention: a relation is a pair (p, q) in the free algebra on the generating diagrams, read p = q, with x * y the diagram x on top of y; the relations of composition and isotopy, implicit in the source's diagrams, are in the list; signs as in KLRAlgebra.

See more: webster-knot-invariants-higher-rep p.31
See more: webster-knot-invariants-higher-rep p.30 -/
def Rel (Q : I → I → MvPolynomial (Fin 2) k) (lam : Fin l → I → ℕ) (ν : Multiset I)
    (p q : FreeAlgebra k (Gen lam ν)) : Prop :=
  IdemRel p q ∨ IsotopyRel p q ∨ BlackRel Q p q ∨ RedRel lam p q

end StendhalAlgebra

-- The derived ring and algebra structures are those of `RingQuot` itself, not wrapped in
-- auxiliary definitions, so that the lemmas on `RingQuot` apply to the elements.
set_option backward.inferInstanceAs.wrap false in
/-- The algebra `T̃^λ` of Stendhal diagrams modulo local relations, for the list
`lam = (λ₁, …, λ_ℓ)` of weights on the red strands (`lam m i` is the value of `λ_m` on the
`i`-th simple coroot), in the block of the diagrams whose black strands have the labels in `ν`.
It is the `k`-algebra with a generator for each diagram with straight strands, a single dot, a
single crossing of neighbouring black strands, or a single crossing of a black strand with a
neighbouring red strand (in each direction), and the relations `StendhalAlgebra.Rel Q lam ν`:
the diagrams are composed along matching triples, crossings and dots far apart commute, the
black strands satisfy the relations of `KLRAlgebra Q ν`, dots and crossings of black strands
pass through red strands, up to a sum of dotted diagrams when a red strand stands between two
crossing strands of the same label, and a black strand with label `i` that crosses the red
strand `λ_m` twice gets `λ_m^i` dots.

Convention: a product x * y is the diagram x stacked on top of y; the signs of crossings of equal labels are those of KLRAlgebra; the multiset ν of the labels of the black strands is fixed, so this is the block of T̃^λ with black labels ν.

See more: webster-knot-invariants-higher-rep p.31
See more: webster-knot-invariants-higher-rep p.34
See more: webster-knot-invariants-higher-rep p.30 -/
def StendhalAlgebra {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)
    {l : ℕ} (lam : Fin l → I → ℕ) (ν : Multiset I) : Type (max u v) :=
  RingQuot (StendhalAlgebra.Rel Q lam ν)
deriving Ring, Algebra k

namespace StendhalAlgebra

variable {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k) {l : ℕ}
  (lam : Fin l → I → ℕ) (ν : Multiset I)

variable {ν}

/-- The quotient map from the free algebra on the generators onto `T̃^λ`. -/
noncomputable def mk : FreeAlgebra k (Gen lam ν) →ₐ[k] StendhalAlgebra Q lam ν :=
  RingQuot.mkAlgHom k (Rel Q lam ν)

/-- The idempotent `e(s)` of `T̃^λ`: the diagram with straight strands arranged as in `s`. -/
noncomputable def idem (s : StendhalTriple lam ν) : StendhalAlgebra Q lam ν :=
  mk Q lam (idemF s)

/-- A dot on the black strand `a` of `e(s)`. -/
noncomputable def dot (a : Fin (Multiset.card ν)) (s : StendhalTriple lam ν) :
    StendhalAlgebra Q lam ν :=
  mk Q lam (dotF a s)

/-- The crossing of the neighbouring black strands `a` and `a + 1` of `e(s)`. -/
noncomputable def cross (a : Fin (Multiset.card ν - 1)) (s : StendhalTriple lam ν)
    (h : s.Adjacent a) : StendhalAlgebra Q lam ν :=
  mk Q lam (crossF a s h)

/-- The diagram from `s` to `t` in which the first black strand on the right of the `m`-th red
strand crosses to its left. -/
noncomputable def up {m : Fin l} {s t : StendhalTriple lam ν} (h : s.Step m t) :
    StendhalAlgebra Q lam ν :=
  mk Q lam (upF h)

/-- The diagram from `t` to `s` in which the last black strand on the left of the `m`-th red
strand crosses to its right. -/
noncomputable def down {m : Fin l} {s t : StendhalTriple lam ν} (h : s.Step m t) :
    StendhalAlgebra Q lam ν :=
  mk Q lam (downF h)

/-- The degree of a generator of `T̃^λ`, for a form `c` on `I` (`c i j = i · j`) and integers
`d i` (the pairing of the `i`-th simple root with `λ_m` is `d i * lam m i`): an idempotent has
degree `0`, a dot on a strand with label `i` has degree `2 * d i`, a crossing of black strands
with labels `i`, `j` has degree `-(i · j)`, and a crossing of a black strand with label `i`
and the `m`-th red strand has degree `d i * lam m i`. -/
def genDegree (c : I → I → ℤ) (d : I → ℤ) (lam : Fin l → I → ℕ) : Gen lam ν → ℤ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun x => 2 * d (x.2.seq x.1))
    (Sum.elim (fun x => -c (x.1.2.seq (lo x.1.1)) (x.1.2.seq (hi x.1.1)))
      (Sum.elim (fun x => d (x.1.2.1.seq x.2.strand) * lam x.1.1 (x.1.2.1.seq x.2.strand))
        (fun x => d (x.1.2.1.seq x.2.strand) * lam x.1.1 (x.1.2.1.seq x.2.strand)))))

/-- The homogeneous elements of degree `n` of `T̃^λ`: the span of the products of generators
whose degrees add up to `n`. -/
noncomputable def grading (c : I → I → ℤ) (d : I → ℤ) (Q : I → I → MvPolynomial (Fin 2) k)
    (lam : Fin l → I → ℕ) (ν : Multiset I) (n : ℤ) : Submodule k (StendhalAlgebra Q lam ν) :=
  Submodule.span k {y | ∃ w : List (Gen lam ν), (w.map (genDegree c d lam)).sum = n ∧
    y = (w.map fun g => mk Q lam (FreeAlgebra.ι k g)).prod}

end StendhalAlgebra

namespace TensorProductAlgebra

variable {k : Type v} [CommRing k]

/-- The relations that kill the violated diagrams in `T̃^λ`: `e(s) = 0` for every violated
triple `s`. -/
def Rel (Q : I → I → MvPolynomial (Fin 2) k) {l : ℕ} (lam : Fin l → I → ℕ) (ν : Multiset I)
    (p q : StendhalAlgebra Q lam ν) : Prop :=
  ∃ s : StendhalTriple lam ν, s.IsViolated ∧ p = StendhalAlgebra.idem Q lam s ∧ q = 0

end TensorProductAlgebra

-- As for `KLR.StendhalAlgebra`, the derived structures are those of `RingQuot` itself.
set_option backward.inferInstanceAs.wrap false in
/-- Webster's tensor product algebra `T^λ` for the list `lam = (λ₁, …, λ_ℓ)` of weights, in the
block of the diagrams whose black strands have the labels in `ν`: the quotient of
`StendhalAlgebra Q lam ν` by the two-sided ideal generated by the violated diagrams, those in
which at some height a black strand is the leftmost strand. Such a diagram is a product with
an idempotent `e(s)` of a violated triple `s` as a factor, so the ideal is generated by these
idempotents.

Convention: the multiset ν of the labels of the black strands is fixed, so this is the summand of T^λ written T^λ_α in the source, with α equal to the sum of the λ_m minus the sum of the simple roots of the labels in ν.

See more: webster-knot-invariants-higher-rep p.31
See more: webster-knot-invariants-higher-rep p.32
See more: webster-knot-invariants-higher-rep p.30 -/
def TensorProductAlgebra {I : Type u} {k : Type v} [CommRing k]
    (Q : I → I → MvPolynomial (Fin 2) k) {l : ℕ} (lam : Fin l → I → ℕ) (ν : Multiset I) :
    Type (max u v) :=
  RingQuot (TensorProductAlgebra.Rel Q lam ν)
deriving Ring, Algebra k

namespace TensorProductAlgebra

variable {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k) {l : ℕ}
  (lam : Fin l → I → ℕ) (ν : Multiset I)

variable {ν}

/-- The quotient map from `T̃^λ` onto `T^λ`. -/
noncomputable def mk : StendhalAlgebra Q lam ν →ₐ[k] TensorProductAlgebra Q lam ν :=
  RingQuot.mkAlgHom k (Rel Q lam ν)

/-- The idempotent `e(i, κ)` of `T^λ`, for the Stendhal triple `s = (i, κ)`: the class of the
diagram without dots and crossings whose strands are arranged as in `s`.

See more: webster-knot-invariants-higher-rep p.30 -/
noncomputable def idem (s : StendhalTriple lam ν) : TensorProductAlgebra Q lam ν :=
  mk Q lam (StendhalAlgebra.idem Q lam s)

/-- The homogeneous elements of degree `n` of `T^λ`, for a form `c` on `I` (`c i j = i · j`,
the pairing of the simple roots) and integers `d i` with `i · i = 2 * d i`: the span of the
classes of the products of generators whose degrees add up to `n`, where a dot on a black
strand with label `i` has degree `2 * d i`, a crossing of black strands with labels `i`, `j`
has degree `-(i · j)`, and a crossing of a black strand with label `i` and the red strand with
weight `λ_m` has degree `d i * lam m i`. It is the image of the grading of `T̃^λ`: the degree
lives on diagrams, and `T^λ` inherits it as the quotient of `T̃^λ` by the violated diagrams, an
ideal generated in degree `0`.

Convention: the grading induced on the quotient T^λ by the degree of diagrams, as spans by degree; the source's case has c i j = α_i·α_j for a Cartan datum, c i i = 2 d i, ⟨α_i, λ_m⟩ = d i * lam m i and Q homogeneous; for other c, d the same spans are a default outside the source's setting.

See more: webster-knot-invariants-higher-rep p.30
See more: webster-knot-invariants-higher-rep p.31
See more: webster-knot-invariants-higher-rep p.32 -/
noncomputable def grading (c : I → I → ℤ) (d : I → ℤ) (Q : I → I → MvPolynomial (Fin 2) k)
    (lam : Fin l → I → ℕ) (ν : Multiset I) (n : ℤ) : Submodule k (TensorProductAlgebra Q lam ν) :=
  (StendhalAlgebra.grading c d Q lam ν n).map (mk Q lam).toLinearMap

end TensorProductAlgebra

end KLR
