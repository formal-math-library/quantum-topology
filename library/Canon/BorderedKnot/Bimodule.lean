/-
Type DA bimodules over the algebras of slices, and their box tensor product.
-/
import Canon.BorderedKnot.SliceAlgebra
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.Powerset

/-!
# Type DA bimodules

A type DA bimodule over two slice algebras is given by finitely many generators, each with a
state on the outgoing and a state on the incoming side, and by operations that take a generator
and a list of algebra elements of the incoming algebra to a combination of generators with
coefficients in the outgoing algebra.  The operations are recorded on pure elements.

## Main definitions

* `BorderedKnot.DAOperations`: generators, gradings and operations.
* `BorderedKnot.DAOperations.IsDABimodule`: the conditions of a graded, strictly unital type DA
  bimodule.
* `BorderedKnot.DAOperations.IsAdapted`: adapted to a one-manifold.
* `BorderedKnot.DAOperations.box`, `BorderedKnot.DAOperations.IsBoxDefined`: the box tensor
  product, and the compatibility that makes it defined.
* `BorderedKnot.DAOperations.cancel`: the operations that remain after pairs of generators joined
  by an arrow with coefficient one are cancelled.
-/

namespace BorderedKnot

/-- The data of a type DA bimodule over the slice algebras `B(m₂, k₂, S₂)` (outgoing) and
`B(m₁, k₁, S₁)` (incoming), short of its equations: a bimodule over the two rings of idempotents,
given by a finite basis of generators with the idempotent of each on either side, the Maslov and
Alexander gradings of the generators, and the maps `δ¹`, where `op x as y` is the coefficient of `y`
in `δ¹(x, a₁, …, aₗ)` and lies in the outgoing algebra.  It is given for pure elements `aᵢ`, and
this determines the maps `δ¹`, which are linear in every element of the incoming algebra
(`Checks.BorderedKnot.existsUnique_maps`).  A type DA bimodule is such data `X` with
`BorderedKnot.DAOperations.IsDABimodule X`.

See more: ozsvath-szabo-kauffman-states-bordered p.16
Convention: auxiliary data with no laws (`IsDABimodule` has them), the bimodule and maps `δ¹` that precede the structure equation, finite (p.46), on pure elements. The grading set of p.17 is `ℚ`, both algebras acting by their Alexander degree: the collapse of the multi-grading that `IsAdapted` restores. -/
structure DAOperations (m₂ k₂ : ℕ) (S₂ : Finset ℕ) (m₁ k₁ : ℕ) (S₁ : Finset ℕ) : Type 1 where
  /-- The generators. -/
  Gen : Type
  /-- There are finitely many generators. -/
  fintype : Fintype Gen
  /-- The idempotent of a generator in the outgoing algebra. -/
  left : Gen → IdemState m₂ k₂
  /-- The idempotent of a generator in the incoming algebra. -/
  right : Gen → IdemState m₁ k₁
  /-- The Maslov grading. -/
  maslov : Gen → ℤ
  /-- The Alexander grading. -/
  alexander : Gen → ℚ
  /-- The coefficient of a generator in the value of an operation. -/
  op : Gen → List (PureElement m₁ k₁ S₁) → Gen → SliceAlgebra m₂ k₂ S₂

namespace DAOperations

open SliceAlgebra

variable {m₃ k₃ m₂ k₂ m₁ k₁ : ℕ} {S₃ S₂ S₁ : Finset ℕ}

instance genFintype (X : DAOperations m₂ k₂ S₂ m₁ k₁ S₁) : Fintype X.Gen := X.fintype

/-- The inputs `as` can be fed to a generator with incoming state `x` and lead to the state
`y`: the first element starts at `x`, each starts where the one before ends, and the last ends
at `y`. -/
def Composable : IdemState m₁ k₁ → List (PureElement m₁ k₁ S₁) → IdemState m₁ k₁ → Prop
  | x, [], y => x = y
  | x, a :: as, y => a.left = x ∧ Composable a.right as y

/-- The sum of the doubled weights of a list of pure elements at a point. -/
def inputWeight (as : List (PureElement m₁ k₁ S₁)) (t : ℕ) : ℕ :=
  (as.map fun a => a.totalWeight t).sum

/-- The left side of the structure equation, at the generators `x`, `y` and the inputs `as`:
the differential of the output, the differential of each input, the product of each two
neighbouring inputs, and the composites of two operations. -/
noncomputable def relation (X : DAOperations m₂ k₂ S₂ m₁ k₁ S₁) (x : X.Gen)
    (as : List (PureElement m₁ k₁ S₁)) (y : X.Gen) : SliceAlgebra m₂ k₂ S₂ :=
  differential (X.op x as y) +
    (∑ j : Fin as.length, extend (fun b => X.op x (as.set (j : ℕ) b) y)
      (differential (basisElem as[(j : ℕ)]))) +
    (∑ j : Fin (as.length - 1),
      extend (fun b => X.op x (as.take (j : ℕ) ++ b :: as.drop ((j : ℕ) + 2)) y)
        (basisElem (as[(j : ℕ)]'(by omega)) * basisElem (as[(j : ℕ) + 1]'(by omega)))) +
    ∑ j ∈ Finset.range (as.length + 1), ∑ z : X.Gen, X.op x (as.take j) z * X.op z (as.drop j) y

/-- A graded, strictly unital type DA bimodule: the operations respect the idempotents and the
two gradings, an idempotent acts as the identity when it is the only input and gives zero among
several inputs, and the structure equation holds on pure elements. These are exactly the bimodules
of the source, with maps `δ¹` on the tensor products over idempotents:
`Checks.BorderedKnot.isDABimodule_iff_exists_isTypeDA`.

See more: ozsvath-szabo-kauffman-states-bordered p.16
See more: ozsvath-szabo-kauffman-states-bordered p.17
Convention: `δ¹` with `l` inputs has Maslov degree `l - 1` and Alexander degree zero; bimodules are strictly unital over the idempotents, as modules are on p.10. -/
structure IsDABimodule (X : DAOperations m₂ k₂ S₂ m₁ k₁ S₁) : Prop where
  outgoing : ∀ x as y, ∀ b : PureElement m₂ k₂ S₂, coeff (X.op x as y) b ≠ 0 →
    b.left = X.left x ∧ b.right = X.left y
  incoming : ∀ x as y, X.op x as y ≠ 0 → Composable (X.right x) as (X.right y)
  unit_self : ∀ x, X.op x [PureElement.idem (X.right x)] x =
    basisElem (PureElement.idem (X.left x))
  unit_other : ∀ x y, x ≠ y → X.op x [PureElement.idem (X.right x)] y = 0
  unit_among : ∀ x as y, 2 ≤ as.length → (∃ s, PureElement.idem s ∈ as) → X.op x as y = 0
  maslov_op : ∀ x as y, ∀ b : PureElement m₂ k₂ S₂, coeff (X.op x as y) b ≠ 0 →
    b.maslov + X.maslov y = X.maslov x + (as.map PureElement.maslov).sum + as.length - 1
  alexander_op : ∀ x as y, ∀ b : PureElement m₂ k₂ S₂, coeff (X.op x as y) b ≠ 0 →
    b.alexander + X.alexander y = X.alexander x + (as.map PureElement.alexander).sum
  structure_eq : ∀ x as y, X.relation x as y = 0

/-- The points of the two boundary lines of a piece of a diagram: `Sum.inl t` is the outgoing
point `t`, `Sum.inr t` the incoming point `t`. -/
def boundaryPoints (m₂ m₁ : ℕ) : Finset (ℕ ⊕ ℕ) :=
  (Finset.Icc 1 m₂).disjSum (Finset.Icc 1 m₁)

/-- Whether a boundary point is an upward point. -/
def IsUpward (S₂ S₁ : Finset ℕ) : ℕ ⊕ ℕ → Prop :=
  Sum.elim (· ∈ S₂) (· ∈ S₁)

/-- The one-manifold that matches each boundary point `p` with `W p`, oriented by the upward
points: a fixed-point-free involution of the boundary points whose arcs have one upward and one
downward end when both ends lie on the same side, and two ends of the same kind otherwise. -/
def IsOrientedMatching (m₂ : ℕ) (S₂ : Finset ℕ) (m₁ : ℕ) (S₁ : Finset ℕ)
    (W : ℕ ⊕ ℕ → ℕ ⊕ ℕ) : Prop :=
  ∀ p ∈ boundaryPoints m₂ m₁, W p ∈ boundaryPoints m₂ m₁ ∧ W (W p) = p ∧ W p ≠ p ∧
    ((IsUpward S₂ S₁ p ↔ IsUpward S₂ S₁ (W p)) ↔ p.isLeft ≠ (W p).isLeft)

/-- The operations are graded by the one-manifold of the matching `W`: they respect the Maslov
grading, and the Alexander grading lifts to a grading with one value on each arc, constant on the
two ends, such that on every arc the value changes by the difference of the weights of the inputs
and of the output at the ends of that arc, upward points counted negatively. -/
def IsGradedBy (X : DAOperations m₂ k₂ S₂ m₁ k₁ S₁) (W : ℕ ⊕ ℕ → ℕ ⊕ ℕ) : Prop :=
  IsOrientedMatching m₂ S₂ m₁ S₁ W ∧
    (∀ x as y, ∀ b : PureElement m₂ k₂ S₂, coeff (X.op x as y) b ≠ 0 →
      b.maslov + X.maslov y = X.maslov x + (as.map PureElement.maslov).sum + as.length - 1) ∧
    ∃ gr : X.Gen → ℕ ⊕ ℕ → ℚ,
      (∀ x, ∀ p ∈ boundaryPoints m₂ m₁, gr x (W p) = gr x p) ∧
      (∀ x, X.alexander x = (∑ p ∈ boundaryPoints m₂ m₁, gr x p) / 2) ∧
      ∀ x as y, ∀ b : PureElement m₂ k₂ S₂, coeff (X.op x as y) b ≠ 0 →
        ∀ p ∈ boundaryPoints m₂ m₁,
          let σ : ℕ ⊕ ℕ → ℚ := Sum.elim (fun t => if t ∈ S₂ then -1 else 1)
            (fun t => if t ∈ S₁ then -1 else 1)
          let out : ℕ ⊕ ℕ → ℚ := Sum.elim (fun t => (b.totalWeight t : ℚ) / 2) (fun _ => 0)
          let inp : ℕ ⊕ ℕ → ℚ := Sum.elim (fun _ => 0) (fun t => (inputWeight as t : ℚ) / 2)
          gr x p + (σ p * inp p + σ (W p) * inp (W p)) =
            gr y p + (σ p * out p + σ (W p) * out (W p))

/-- The one-manifold of the matching `W` allows `k₂` and `k₁` occupied intervals on its two lines.
If `s₂` and `s₁` arcs have both ends on the outgoing and on the incoming line, and `s₀` arcs run
from line to line, this means that `k₂ = s + s₂` and `k₁ = s + s₁` for some `s ≤ s₀ + 1`.  The
equations are doubled, since each arc with both ends on a line has two points there. -/
def AllowsOccupied (m₂ k₂ m₁ k₁ : ℕ) (W : ℕ ⊕ ℕ → ℕ ⊕ ℕ) : Prop :=
  ∃ s ≤ ((Finset.Icc 1 m₂).filter fun t => (W (.inl t)).isRight).card + 1,
    2 * k₂ = 2 * s + ((Finset.Icc 1 m₂).filter fun t => (W (.inl t)).isLeft).card ∧
      2 * k₁ = 2 * s + ((Finset.Icc 1 m₁).filter fun t => (W (.inr t)).isRight).card

/-- The operations are adapted to the one-manifold of the matching `W`: the generators are finitely
many, the operations are graded by `W`, and the two algebras have numbers of occupied intervals that
`W` allows.  A bimodule with a generator is adapted exactly if it is so in the words of the source,
for oriented intervals whose ends `W` exchanges
(`BorderedKnot.DAOperations.isAdapted_iff_exists_intervals`).

The source speaks of adapted type DA bimodules, so `IsDABimodule` is to be asked for besides.  It
chooses the two algebras, by these numbers, before it speaks of bimodules over them; here the
numbers are asked for as soon as there is a generator.

See more: ozsvath-szabo-kauffman-states-bordered p.46
See more: ozsvath-szabo-kauffman-states-bordered p.45
Convention: `IsDABimodule` is asked for separately, and zero bimodules may have any `k₂`, `k₁`; a class in `H¹(W, ∂W; ℚ)` is a function of boundary points constant on arcs, its sum over arcs the Alexander grading; upward points count negatively on either line, so identities are homogeneous. -/
def IsAdapted (X : DAOperations m₂ k₂ S₂ m₁ k₁ S₁) (W : ℕ ⊕ ℕ → ℕ ⊕ ℕ) : Prop :=
  X.IsGradedBy W ∧ (Nonempty X.Gen → AllowsOccupied m₂ k₂ m₁ k₁ W)

/-! ### The box tensor product -/

/-- One step of an iterated operation of `Y`: its inputs, the element it puts out and the
generator it leads to. -/
abbrev Step (Y : DAOperations m₂ k₂ S₂ m₁ k₁ S₁) : Type :=
  List (PureElement m₁ k₁ S₁) × PureElement m₂ k₂ S₂ × Y.Gen

/-- The coefficient of an iteration of `δ¹` that runs through the given steps. -/
def pathCoeff (Y : DAOperations m₂ k₂ S₂ m₁ k₁ S₁) [DecidableEq Y.Gen] :
    Y.Gen → List Y.Step → Y.Gen → ZMod 2
  | y, [], y' => if y = y' then 1 else 0
  | y, (as, b, z) :: r, y' => coeff (Y.op y as z) b * pathCoeff Y z r y'

open Classical in
/-- The multiplicity of `bs ⊗ z` in the `bs.length`-fold iterate of `δ¹` on `y` and the inputs
`as`: the sum of the coefficients of the finitely many runs of steps of `Y` that read `as`, put
out `bs` and end at `z`. -/
noncomputable def multiplicity (Y : DAOperations m₂ k₂ S₂ m₁ k₁ S₁) (y : Y.Gen)
    (as : List (PureElement m₁ k₁ S₁)) (bs : List (PureElement m₂ k₂ S₂)) (z : Y.Gen) : ZMod 2 :=
  ∑ᶠ steps : List Y.Step,
    if (steps.map fun s => s.1).flatten = as ∧ (steps.map fun s => s.2.1) = bs then
      Y.pathCoeff y steps z
    else 0

/-- The box tensor product of two type DA bimodules: the generators are the pairs with the same
state in the middle, the gradings add, and an operation feeds the outputs of the iterated
operations of `Y` to those of `X`.  On all elements of the incoming algebra its map `δ¹` is that of
the source, the map of `X` after the iterated map of `Y`
(`Checks.BorderedKnot.eventually_inputMaps_box`).  For type DA bimodules that are graded by
one-manifolds whose union has no closed component the product is defined, and it is a type DA
bimodule graded by the union (`BorderedKnot.DAOperations.isDABimodule_box_of_union`).  A product of
three does not depend on the bracketing then (`BorderedKnot.DAOperations.box_assoc_of_acyclic`).

See more: ozsvath-szabo-kauffman-states-bordered p.19
Convention: an infinite sum has the value 0; the product is used where `BorderedKnot.DAOperations.IsBoxDefined` holds. -/
noncomputable def box (X : DAOperations m₃ k₃ S₃ m₂ k₂ S₂)
    (Y : DAOperations m₂ k₂ S₂ m₁ k₁ S₁) : DAOperations m₃ k₃ S₃ m₁ k₁ S₁ where
  Gen := {p : X.Gen × Y.Gen // X.right p.1 = Y.left p.2}
  fintype := Subtype.fintype _
  left p := X.left p.1.1
  right p := Y.right p.1.2
  maslov p := X.maslov p.1.1 + Y.maslov p.1.2
  alexander p := X.alexander p.1.1 + Y.alexander p.1.2
  op p as q := ∑ᶠ bs : List (PureElement m₂ k₂ S₂),
    Y.multiplicity p.1.2 as bs q.1.2 • X.op p.1.1 bs q.1.1

/-- `X` is compatible with `Y` over the middle algebra, so that their box tensor product is
defined: for a pair of generators and inputs of `Y`, every sequence of algebra elements of large
enough length that appears with non-zero multiplicity in the iterated operation of `Y` on the
generator and the inputs is sent to zero by `X`. For type DA bimodules this holds exactly when the
sums in the definition of the box tensor product are finite
(`BorderedKnot.DAOperations.isBoxDefined_iff_finite_support`). It holds for all type DA bimodules
that are graded by one-manifolds whose union has no closed component:
`BorderedKnot.DAOperations.isDABimodule_box_of_union`.

See more: ozsvath-szabo-kauffman-states-bordered p.20
See more: ozsvath-szabo-kauffman-states-bordered p.46
Convention: `Y` is a type DA bimodule here, as on p.46: its inputs are held fixed and stand where p.20 has a second algebra of a type DD bimodule; the sequences are of basis elements. -/
def IsBoxDefined (X : DAOperations m₃ k₃ S₃ m₂ k₂ S₂) (Y : DAOperations m₂ k₂ S₂ m₁ k₁ S₁) :
    Prop :=
  ∀ (p : (X.box Y).Gen) (as : List (PureElement m₁ k₁ S₁)), ∃ N,
    ∀ bs : List (PureElement m₂ k₂ S₂), N ≤ bs.length →
      ∀ z, Y.multiplicity p.1.2 as bs z ≠ 0 → ∀ x', X.op p.1.1 bs x' = 0

/-- The bimodule over `B(0, 0, ∅)` with one generator and no operations but that of the unit:
the start of the slab by slab product. -/
noncomputable def empty : DAOperations 0 0 ∅ 0 0 ∅ where
  Gen := IdemState 0 0
  fintype := inferInstance
  left := id
  right := id
  maslov _ := 0
  alexander _ := 0
  op x as y :=
    open Classical in
    if x = y ∧ as = [PureElement.idem x] then basisElem (PureElement.idem x) else 0

/-! ### Cancellation of pairs -/

open Classical in
/-- An operation without the arrow with coefficient one that joins the two generators of a
cancelled pair. -/
noncomputable def reduced (X : DAOperations m₂ k₂ S₂ m₁ k₁ S₁) (Pair : X.Gen → X.Gen → Prop)
    (g : X.Gen) (as : List (PureElement m₁ k₁ S₁)) (h : X.Gen) : SliceAlgebra m₂ k₂ S₂ :=
  X.op g as h + if as = [] ∧ Pair g h then basisElem (PureElement.idem (X.left g)) else 0

open Classical in
/-- The product along a zigzag through cancelled pairs: each step runs forward to the target of
a pair and back along its arrow to the source. -/
noncomputable def zigzag (X : DAOperations m₂ k₂ S₂ m₁ k₁ S₁) (Pair : X.Gen → X.Gen → Prop) :
    X.Gen → List (List (PureElement m₁ k₁ S₁) × X.Gen × X.Gen) →
      List (PureElement m₁ k₁ S₁) → X.Gen → SliceAlgebra m₂ k₂ S₂
  | g, [], as, h => X.reduced Pair g as h
  | g, (bs, target, source) :: r, as, h =>
    if Pair source target then X.reduced Pair g bs target * zigzag X Pair source r as h else 0

/-- The generators that lie in no cancelled pair. -/
def IsUnpaired {X : DAOperations m₂ k₂ S₂ m₁ k₁ S₁} (Pair : X.Gen → X.Gen → Prop)
    (g : X.Gen) : Prop :=
  ∀ h, ¬ Pair g h ∧ ¬ Pair h g

open Classical in
/-- The bimodule that remains after cancelling the pairs of generators `(g, h)` with `Pair g h`,
which are to be joined by an arrow from `g` to `h` with coefficient one: the sum over zigzags.
It is equivalent to `X` (`BorderedKnot.DAOperations.IsCancellable.isEquivalentAlong_cancel`).

See more: ozsvath-szabo-kauffman-states-bordered p.92
Convention: the homological perturbation of the bimodule along the arrows of the pairs; it is used where the pairs are disjoint, each joined by such an arrow, and the sums are finite. -/
noncomputable def cancel (X : DAOperations m₂ k₂ S₂ m₁ k₁ S₁) (Pair : X.Gen → X.Gen → Prop) :
    DAOperations m₂ k₂ S₂ m₁ k₁ S₁ where
  Gen := {g : X.Gen // IsUnpaired Pair g}
  fintype := Subtype.fintype _
  left g := X.left g.1
  right g := X.right g.1
  maslov g := X.maslov g.1
  alexander g := X.alexander g.1
  op g as h :=
    ∑ᶠ p : List (List (PureElement m₁ k₁ S₁) × X.Gen × X.Gen) × List (PureElement m₁ k₁ S₁),
      if (p.1.map fun s => s.1).flatten ++ p.2 = as then X.zigzag Pair g.1 p.1 p.2 h.1 else 0

end DAOperations

end BorderedKnot
