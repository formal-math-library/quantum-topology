/-
Generators and relations of the enhanced `sl_2` foams of Blanchet and of Lauda, Queffelec and Rose.
-/
import Canon.Bicategory.Presented.Graded
import Canon.Bicategory.Shifted
import Canon.FoamCategories.Sl2.LadderWeb
import Canon.Lemmas.Bicategory.PresentedPathModel
import Canon.Lemmas.FurtherTheory.PresentedBaseChange
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# `sl_2` foams

Enhanced `sl_2` foams between ladder webs in the form of Lauda, Queffelec and Rose, with the sphere
with three dots a free central parameter. The coefficients are in a commutative ring `k`, which is
`ℤ` where none is given.

A foam is drawn as a sequence of elementary moves of ladder webs. Written beside arbitrary rungs,
these are

* the parameter, in any region;
* a dot on an upright labelled `1`, and a dot on a rung labelled `1`;
* the two saddles and digon cup and cap, which create and annihilate a rung followed by the
  opposite rung;
* the opening of a rung labelled `2` into two rungs labelled `1`, and minus their closing;
* the move of two rungs at different nodes past each other.

Foams are taken up to isotopy (`FoamCat.Sl2.IsotopyRelation`) and local relations
(`FoamCat.Sl2.LocalRelation`). The left of two uprights is the one with the smaller number; signs
are those of uprights drawn with the left sheet behind the right one.

The source lists local relations, which are equivalent to the relation of Blanchet's universal
construction: a combination of foams is zero when it evaluates to zero however it is closed off.
This is the form taken here. A closed foam evaluates to a sum over its colourings, by the formula of
Robert and Wagner for two pigments with opposite variables. Each summand is a product over the
elementary foams, so a foam between two ladders has such values too, one for every colouring of the
ladders, and a foam that closes it off multiplies them by factors of its own and adds them up. A
colouring puts one pigment on every facet labelled `1` and both on every facet labelled `2`.

* `FoamCat.Sl2.Gen m`: the generating foams, elementary moves over given labels.
* `FoamCat.Sl2.Colouring.evaluation`: the evaluation of combinations of foams by colourings.
* `FoamCat.Sl2.relations`: the relations of isotopy and the local relations.
* `FoamCat.Sl2.relationsZero`: these together with the vanishing of the parameter.
-/

open CategoryTheory PresentedBicategory

noncomputable section

namespace FoamCat.Sl2

variable {m : ℕ}

/-- The elementary foams from one ladder to another, before the labels of the uprights are fixed:
the parameter, dots on uprights and on rungs, the creation and annihilation of a rung followed by
the opposite one, the opening and closing of a rung labelled `2`, and the exchange of two rungs
labelled `1`. The indices are the words of rungs below and above the foam. These suffice: every foam
in space between two ladders evaluates like an integral combination of composites of them, by
`FoamCat.Sl2.Piece.exists_combination_of_isRealizedBy`.

The parameter is itself a foam, the closed sphere of a facet labelled `1` carrying three dots, to
polynomials in which the source reduces the closed foams. A digon with three dots in a sheet
labelled `2` is this sphere up to the relations, but over uprights labelled `0` no ladder can be
moved, so the sphere is an elementary piece of its own.

See more: lqr-khovanov-homology-skew p.49
See more: lqr-khovanov-homology-skew p.67
Convention: foams of p. 49 between ladder webs, cut into elementary moves; a piece fixes the webs below and above, `Gen` the labels over which it exists; `param` is the closed foam which p. 67 draws as a three-dotted sphere, not zero before p. 160; vertices occur where rungs meet uprights and where a rung labelled `2` opens; free spheres with fewer dots are no pieces but scalars. -/
inductive Piece (m : ℕ) : List (Rung m) → List (Rung m) → Type
  /-- The sphere with three dots. -/
  | param : Piece m [] []
  /-- A dot on the upright `j`. -/
  | dot (j : Fin m) : Piece m [] []
  /-- A dot on a rung labelled `1`. -/
  | rungDot (a : Step m) : Piece m [.single a] [.single a]
  /-- From no rung to the rung `a` after the opposite rung. -/
  | create (a : Step m) : Piece m [] [.single a, .single a.reverse]
  /-- From the rung `a` after the opposite rung to no rung. -/
  | annihilate (a : Step m) : Piece m [.single a, .single a.reverse] []
  /-- From a rung labelled `2` to two rungs labelled `1`. -/
  | split (a : Step m) : Piece m [.double a] [.single a, .single a]
  /-- From two rungs labelled `1` to a rung labelled `2`. -/
  | merge (a : Step m) : Piece m [.single a, .single a] [.double a]
  /-- From the rung `a` after the rung `b` to `b` after `a`. -/
  | exchange (a b : Step m) : Piece m [.single a, .single b] [.single b, .single a]

/-- The ladder below an elementary foam. -/
abbrev Piece.dom {s t : List (Rung m)} (_ : Piece m s t) : List (Rung m) := s

/-- The ladder above an elementary foam. -/
abbrev Piece.cod {s t : List (Rung m)} (_ : Piece m s t) : List (Rung m) := t

/-- Whether an elementary foam exists over the labels `ℓ`: both its words avoid the zero object
and reach the same labels, a dot on an upright needs the label `1`, and only rungs at different
nodes are exchanged. -/
def Piece.IsFoam {s t : List (Rung m)} (p : Piece m s t) (ℓ : Labels m) : Prop :=
  (wordAct Rung.act s (some ℓ)).isSome ∧
    wordAct Rung.act s (some ℓ) = wordAct Rung.act t (some ℓ) ∧
    match p with
    | .dot j => ℓ j = 1
    | .exchange a b => a.2 ≠ b.2
    | .param => True
    | .rungDot _ => True
    | .create _ => True
    | .annihilate _ => True
    | .split _ => True
    | .merge _ => True

instance {s t : List (Rung m)} (p : Piece m s t) (ℓ : Labels m) : Decidable (p.IsFoam ℓ) := by
  unfold Piece.IsFoam
  cases p <;> infer_instance

/-- The generating foams: an elementary foam together with the labels of the uprights in the region
below it, over which it exists. Every foam in space between two ladders evaluates like an integral
combination of composites of them, however it is closed off:
`FoamCat.Sl2.exists_mem_surfaceValues_of_isRealizedBy`.

See more: lqr-khovanov-homology-skew p.49
See more: lqr-khovanov-homology-skew p.65
See more: lqr-khovanov-homology-skew p.67
Convention: `Piece`s over the labels below, `param` being p. 67's three-dotted sphere, a closed foam; 2-facets are swept by 2-edges; 2-rungs are created by composites; each has degree `Gen.degree`, and degree zero between shifts is imposed where the 2-category is formed. -/
def Gen (m : ℕ) : Type := {g : Labels m × Σ s t, Piece m s t // g.2.2.2.IsFoam g.1}

/-- The region below a generating foam. -/
def Gen.reg (g : Gen m) : Option (Labels m) := some g.1.1

/-- The word below a generating foam. -/
def Gen.dom (g : Gen m) : List (Rung m) := g.1.2.1

/-- The word above a generating foam. -/
def Gen.cod (g : Gen m) : List (Rung m) := g.1.2.2.1

/-- The difference of the labels of the left and the right upright of a step. -/
def Step.gap (a : Step m) (ℓ : Labels m) : ℤ := (ℓ a.left : ℤ) - (ℓ a.right : ℤ)

/-- The degree of an elementary foam over the labels `ℓ`: `4` for the parameter, `2` for a dot,
`1 ∓ (ℓ_i - ℓ_{i+1})` for creation and annihilation in the direction `±1` at the node `i`, `-1`
for opening and closing a rung labelled `2`, and for an exchange, which takes rungs at different
nodes, `1` if these are neighbours with the same direction and `0` otherwise.

Convention: the source's degree of a foam with the sign changed, as for diagrams of Khovanov and Lauda: dots have degree `2`, and a foam from `W{t}` to `W'{t'}` has degree `t - t'`. -/
def Piece.degree {s t : List (Rung m)} : Piece m s t → Labels m → ℤ
  | .param, _ => 4
  | .dot _, _ => 2
  | .rungDot _, _ => 2
  | .create a, ℓ => 1 - (a.1 : ℤ) * a.gap ℓ
  | .annihilate a, ℓ => 1 - (a.1 : ℤ) * a.gap ℓ
  | .split _, _ => -1
  | .merge _, _ => -1
  | .exchange a b, _ =>
    if a.1 = b.1 ∧ ((a.2 : ℕ) = b.2 + 1 ∨ (b.2 : ℕ) = a.2 + 1) then 1 else 0

/-- The degree of a generating foam. -/
def Gen.degree (g : Gen m) : ℤ := g.1.2.2.2.degree g.1.1

/-- The combinations of diagrams of generating foams with coefficients in `k`. -/
abbrev Cell (m : ℕ) (k : Type := ℤ) [CommRing k] : Type := PreCell k (Rung m) (Gen m)

/-- The combinations of diagrams of foams from the ladder `u` to the ladder `v` over the labels
`x`. -/
abbrev foamCells (x : Option (Labels m)) (u v : List (Rung m)) : Submodule ℤ (Cell m) :=
  cells ℤ Rung.act Gen.reg Gen.dom Gen.cod x u v

/-- The elementary foam `p` with the word `u` above and `v` below, seen from `x`; it is zero if
there is no such foam. -/
def foamCell (x : Option (Labels m)) (u : List (Rung m)) {s t : List (Rung m)} (p : Piece m s t)
    (v : List (Rung m)) (k : Type := ℤ) [CommRing k] : Cell m k :=
  match wordAct Rung.act v x with
  | none => 0
  | some ℓ => if h : p.IsFoam ℓ then FreeAlgebra.ι k (u, ⟨(ℓ, ⟨s, t, p⟩), h⟩, v) else 0

/-- A colouring of `m` uprights at one height by two pigments: whether a pigment is on the facet
at an upright. -/
abbrev Colouring (m : ℕ) : Type := Bool → Fin m → Bool

namespace Colouring

/-- The number of pigments on an upright. -/
def number (R : Colouring m) (s : Fin m) : ℕ := (R false s).toNat + (R true s).toNat

/-- There are at most two pigments on an upright. -/
theorem number_le_two (R : Colouring m) (s : Fin m) : number R s ≤ 2 := by
  unfold number
  cases R false s <;> cases R true s <;> simp

/-- The labels of the uprights of a colouring: a facet has as many pigments as its label says. -/
def labels (R : Colouring m) : Labels m :=
  fun s => ⟨number R s, Nat.lt_succ_of_le (number_le_two R s)⟩

/-- The pigment `p` can be moved along the step `a`. -/
def CanMove (a : Step m) (p : Bool) (R : Colouring m) : Prop :=
  R p a.source = true ∧ R p a.target = false

/-- Whether a pigment can move is decidable. -/
instance (a : Step m) (p : Bool) (R : Colouring m) : Decidable (CanMove a p R) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The colouring after the pigment `p` has moved along the step `a`. -/
def move (a : Step m) (p : Bool) (R : Colouring m) : Colouring m :=
  fun c s => if c = p ∧ s = a.target then true else if c = p ∧ s = a.source then false else R c s

/-- The colourings `L` above and `R` below a rung: one or both pigments move along it. -/
def rungMove : Rung m → Colouring m → Colouring m → Prop
  | .single a, L, R => ∃ p, CanMove a p R ∧ L = move a p R
  | .double a, L, R => ∃ p, CanMove a p R ∧ CanMove a (!p) R ∧ L = move a (!p) (move a p R)

/-- A colouring is allowed over labels when it has these labels. -/
def fits (x : Option (Labels m)) (R : Colouring m) : Prop := x = some (labels R)

variable {K : Type*} [Field K] (x : Bool → K)

/-- The difference of the variables of two facets at the uprights of the step `a`, of the pigment
`t` at its target and `s` at its source: that of the right facet less that of the left one. -/
def across (a : Step m) (t s : Bool) : K := ((a.1 : ℤ) : K) * (x s - x t)

/-- The value of an elementary foam on the colourings of the levels of its lower ladder, listed
from the top down: the combination of the colourings of its upper ladder with the same ends, each
with its factor. The closing of two rungs labelled `1` is taken with the sign `-1`, and the sphere
with three dots is the square of a variable, as the two variables are opposite. -/
def pieceValue {s t : List (Rung m)} :
    Piece m s t → List (Colouring m) → (List (Colouring m) →₀ K)
  | .param, s => Finsupp.single s (x false ^ 2)
  | .dot j, [R] => Finsupp.single [R] (x (R true j))
  | .rungDot a, [L, R] => ∑ p, if L = move a p R then Finsupp.single [L, R] (x p) else 0
  | .create a, [R] =>
      ∑ p, if CanMove a.reverse p R then Finsupp.single [R, move a.reverse p R, R]
        (if R (!p) a.source then across x a p (!p) else 1) else 0
  | .annihilate a, [L, M, R] =>
      ∑ p, if L = R ∧ M = move a.reverse p R then Finsupp.single [R]
        (if R (!p) a.target then (across x a (!p) p)⁻¹ else 1) else 0
  | .split a, [L, R] => ∑ q, Finsupp.single [L, move a q R, R] 1
  | .merge a, [L, M, R] =>
      ∑ q, if M = move a q R then Finsupp.single [L, R] (-(across x a q (!q))⁻¹) else 0
  | .exchange a b, [L, M, R] =>
      ∑ p, ∑ q, if M = move b q R ∧ L = move a p M ∧ CanMove a p R then
        Finsupp.single [L, move a p R, R] (if a.target = b.source then across x a q p else 1) else 0
  | _, _ => 0

/-- The evaluation of a combination of foams, on the combinations of colourings of a ladder: the
elementary foams of a composite act one after the other, each on the levels that it meets. -/
def evaluation (c : Cell m) : Module.End K (List (Colouring m) →₀ K) :=
  pathOp ℤ (fun g : Gen m => pieceValue x g.1.2.2.2) c

/-- The variables of the two pigments, one the negative of the other. -/
def genericVar (p : Bool) : RatFunc ℚ := if p then RatFunc.X else -RatFunc.X

end Colouring

variable (x : Option (Labels m))

/-- Closing and then opening a rung labelled `2`, on two rungs labelled `1` with the words `u`
above and `v` below. -/
def mergeSplit (u : List (Rung m)) (a : Step m) (v : List (Rung m)) (k : Type := ℤ) [CommRing k] :
    Cell m k :=
  foamCell x u (.merge a) v k * foamCell x u (.split a) v k

/-- Passing the rung `a` and the rung `b` after it past each other, with the words `u` above and
`v` below: the exchange at different nodes, closing and opening a rung labelled `2` for equal
rungs. -/
def pass (u : List (Rung m)) (a b : Step m) (v : List (Rung m)) (k : Type := ℤ) [CommRing k] :
    Cell m k :=
  if a = b then mergeSplit x u a v k else foamCell x u (.exchange a b) v k

/-- Two steps have the same direction and neighbouring nodes. -/
def Adjacent (a b : Step m) : Prop :=
  a.1 = b.1 ∧ ((a.2 : ℕ) = b.2 + 1 ∨ (b.2 : ℕ) = a.2 + 1)

instance (a b : Step m) : Decidable (Adjacent a b) :=
  inferInstanceAs (Decidable (a.1 = b.1 ∧ ((a.2 : ℕ) = b.2 + 1 ∨ (b.2 : ℕ) = a.2 + 1)))

/-- The relations expressing isotopy of foams, seen from the labels `x`, between the words given
as the two indices; each member `ρ` stands for `ρ = 0`.

Each member lies in the span of the diagrams from `u` to `v`, where the empty diagram `1` is the
identity foam of the web `u = v` over `x`, and a product is a composite of composable foams. Where
the ladder `u` passes through the zero object there are no foams to deform, and no member but `0`.

Isotopic foams evaluate equally, however their surfaces in space are closed off
(`FoamCat.Sl2.sum_eq_zero_of_isotopyRelation`), so over `ℤ` these are local relations too
(`FoamCat.Sl2.IsotopyRelation.localRelation`). A deformation that is not made of these moves gives a
local relation all the same, as the local relations hold between all surfaces in space that evaluate
equally however they are closed off (`FoamCat.Sl2.localRelation_iff_surfaceValues`). The moves are
listed because foams are taken up to isotopy. Their coefficients are integral, so they are the same
over every ring.

See more: lqr-khovanov-homology-skew p.49
See more: lqr-khovanov-homology-skew p.50
Convention: isotopy rel boundary by generators, complete with `LocalRelation`, typed: members lie in `cells x u v`, products are composites, left first, `1` the identity foam of `u = v`; pieces apart change heights, zigzags and bulges straighten, dots and spheres move, exchanges, merge-splits turn, commute, passing back inverts. -/
inductive IsotopyRelation :
    ∀ {k : Type} [CommRing k], List (Rung m) → List (Rung m) → Cell m k → Prop
  /-- Two elementary foams side by side, with the rungs `mid` between them, can be made in
  either order. -/
  | interchange {s t s' t' : List (Rung m)} (p : Piece m s t) (q : Piece m s' t')
      (mid : List (Rung m)) (k : Type := ℤ) [CommRing k] :
      IsotopyRelation (s ++ mid ++ s') (t ++ mid ++ t')
        (foamCell x [] p (mid ++ s') k * foamCell x (t ++ mid) q [] k -
          foamCell x (s ++ mid) q [] k * foamCell x [] p (mid ++ t') k)
  /-- A cup and a cap on the left of a rung straighten. -/
  | zigzag_left (a : Step m) (hu : wordAct Rung.act [.single a] x ≠ none)
      (k : Type := ℤ) [CommRing k] :
      IsotopyRelation [.single a] [.single a]
      (foamCell x [] (.create a) [.single a] k *
        foamCell x [.single a] (.annihilate a.reverse) [] k - 1)
  /-- A cup and a cap on the right of a rung straighten. -/
  | zigzag_right (a : Step m) (hu : wordAct Rung.act [.single a] x ≠ none)
      (k : Type := ℤ) [CommRing k] :
      IsotopyRelation [.single a] [.single a]
      (foamCell x [.single a] (.create a.reverse) [] k *
        foamCell x [] (.annihilate a) [.single a] k - 1)
  /-- The parameter is central. -/
  | param_past (r : Rung m) (hu : wordAct Rung.act [r] x ≠ none) (k : Type := ℤ) [CommRing k] :
      IsotopyRelation [r] [r] (foamCell x [r] .param [] k - foamCell x [] .param [r] k)
  /-- A dot slides round the facet created with a rung and its opposite. -/
  | rungDot_create (a : Step m) (k : Type := ℤ) [CommRing k] :
      IsotopyRelation [] [.single a, .single a.reverse]
      (foamCell x [] (.create a) [] k * foamCell x [] (.rungDot a) [.single a.reverse] k -
        foamCell x [] (.create a) [] k * foamCell x [.single a] (.rungDot a.reverse) [] k)
  /-- A dot on an upright slides past a rung that does not meet it. -/
  | dot_past (r : Rung m) (j : Fin m) (hs : j ≠ r.step.source) (ht : j ≠ r.step.target)
      (hu : wordAct Rung.act [r] x ≠ none) (k : Type := ℤ) [CommRing k] :
      IsotopyRelation [r] [r] (foamCell x [r] (.dot j) [] k - foamCell x [] (.dot j) [r] k)
  /-- A rung that starts from an upright labelled `1` continues the facet of that upright. -/
  | dot_source (a : Step m) (ℓ : Labels m) (hx : x = some ℓ) (h : ℓ a.source = 1)
      (hu : wordAct Rung.act [.single a] x ≠ none) (k : Type := ℤ) [CommRing k] :
      IsotopyRelation [.single a] [.single a]
        (foamCell x [] (.rungDot a) [] k - foamCell x [.single a] (.dot a.source) [] k)
  /-- A rung that ends at an upright labelled `0` continues as the facet of that upright. -/
  | dot_target (a : Step m) (ℓ : Labels m) (hx : x = some ℓ) (h : ℓ a.target = 0)
      (k : Type := ℤ) [CommRing k] :
      IsotopyRelation [.single a] [.single a]
        (foamCell x [] (.rungDot a) [] k - foamCell x [] (.dot a.target) [.single a] k)
  /-- An exchange turned by a quarter is an exchange. -/
  | exchange_rotate (a b : Step m) (h : a.2 ≠ b.2) (k : Type := ℤ) [CommRing k] :
      IsotopyRelation [.single b, .single a.reverse] [.single a.reverse, .single b]
        (foamCell x [] (.create a.reverse) [.single b, .single a.reverse] k *
            foamCell x [.single a.reverse] (.exchange a b) [.single a.reverse] k *
            foamCell x [.single a.reverse, .single b] (.annihilate a) [] k -
          foamCell x [] (.exchange b a.reverse) [] k)
  /-- Closing and opening a rung labelled `2`, turned by a half turn, is the same move of the
  opposite rungs. -/
  | mergeSplit_rotate (a : Step m) (k : Type := ℤ) [CommRing k] :
      IsotopyRelation [.single a.reverse, .single a.reverse] [.single a.reverse, .single a.reverse]
        (foamCell x [] (.create a.reverse) [.single a.reverse, .single a.reverse] k *
            foamCell x [.single a.reverse] (.create a.reverse)
              [.single a, .single a.reverse, .single a.reverse] k *
            mergeSplit x [.single a.reverse, .single a.reverse] a
              [.single a.reverse, .single a.reverse] k *
            foamCell x [.single a.reverse, .single a.reverse, .single a] (.annihilate a)
              [.single a.reverse] k *
            foamCell x [.single a.reverse, .single a.reverse] (.annihilate a) [] k -
          mergeSplit x [] a.reverse [] k)
  /-- Unless they are neighbours with the same direction, rungs moved past each other and back
  are not moved. -/
  | exchange_inverse (a b : Step m) (h : a.2 ≠ b.2) (h' : ¬Adjacent a b)
      (hu : wordAct Rung.act [.single a, .single b] x ≠ none) (k : Type := ℤ) [CommRing k] :
      IsotopyRelation [.single a, .single b] [.single a, .single b]
        (foamCell x [] (.exchange a b) [] k * foamCell x [] (.exchange b a) [] k - 1)
  /-- Three rungs are brought into the opposite order in either way, unless the outer two are equal
  and the middle one is their neighbour with the same direction. -/
  | pass_triple (a b c : Step m) (hab : a = b ∨ a.2 ≠ b.2) (hbc : b = c ∨ b.2 ≠ c.2)
      (hac : a = c ∨ a.2 ≠ c.2) (h : a = c → ¬Adjacent a b) (k : Type := ℤ) [CommRing k] :
      IsotopyRelation [.single a, .single b, .single c] [.single c, .single b, .single a]
        (pass x [] a b [.single c] k * pass x [.single b] a c [] k * pass x [] b c [.single a] k -
          pass x [.single a] b c [] k * pass x [] a c [.single b] k * pass x [.single c] a b [] k)
  /-- A facet labelled `1` that bulges over to an empty upright and back again is straight. -/
  | detour (a : Step m) (ℓ : Labels m) (hx : x = some ℓ) (hs : ℓ a.source = 0)
      (ht : ℓ a.target = 1) (k : Type := ℤ) [CommRing k] :
      IsotopyRelation [] []
        (foamCell x [] (.create a) [] k * foamCell x [] (.annihilate a) [] k - 1)
  /-- A facet labelled `1` that runs along an empty upright does so also after straightening and
  bulging over again. -/
  | detour_inverse (a : Step m) (ℓ : Labels m) (hx : x = some ℓ) (hs : ℓ a.source = 0)
      (ht : ℓ a.target = 1) (k : Type := ℤ) [CommRing k] :
      IsotopyRelation [.single a, .single a.reverse] [.single a, .single a.reverse]
        (foamCell x [] (.annihilate a) [] k * foamCell x [] (.create a) [] k - 1)
  /-- A dot on the first rung slides through an exchange. -/
  | dot_exchange_left (a b : Step m) (h : a.2 ≠ b.2) (k : Type := ℤ) [CommRing k] :
      IsotopyRelation [.single a, .single b] [.single b, .single a]
        (foamCell x [] (.rungDot a) [.single b] k * foamCell x [] (.exchange a b) [] k -
          foamCell x [] (.exchange a b) [] k * foamCell x [.single b] (.rungDot a) [] k)
  /-- A dot on the second rung slides through an exchange. -/
  | dot_exchange_right (a b : Step m) (h : a.2 ≠ b.2) (k : Type := ℤ) [CommRing k] :
      IsotopyRelation [.single a, .single b] [.single b, .single a]
        (foamCell x [.single a] (.rungDot b) [] k * foamCell x [] (.exchange a b) [] k -
          foamCell x [] (.exchange a b) [] k * foamCell x [] (.rungDot b) [.single a] k)

open Colouring in
/-- The local relations of foams and their consequences, seen from the labels `x`, from the ladder
`u` to the ladder `v`: the combinations that evaluate to zero however they are closed off, that is,
on every colouring of `u`. They have one degree, as foams between shifted ladders do, and integral
coefficients, which are read over the ring `k`. Each member `ρ` stands for `ρ = 0`.

The theorem `FoamCat.Sl2.localRelation_iff_listed` says that these are the consequences of isotopies
and of the relations that the source lists, and `FoamCat.Sl2.localRelation_iff_surfaceValues` that
they are the combinations whose surfaces in space evaluate to zero however these are closed off.

See more: lqr-khovanov-homology-skew p.50
See more: lqr-khovanov-homology-skew p.54
See more: robert-wagner-closed-formula-evaluation p.24
Convention: Blanchet's relation of p. 54 (zero in every closure), equivalent by that page to the list of pp. 48-54; closures evaluated by Robert and Wagner's formula, `N = 2`, `X₁ + X₂ = 0`, one colouring of the boundary at a time; a dot is minus their variable, `merge` minus the foam closing two rungs. -/
def LocalRelation {k : Type} [CommRing k] (u v : List (Rung m)) (ρ : Cell m k) : Prop :=
  ∃ σ ∈ foamCells x u v, (∃ d, σ ∈ PreCell.homogeneousPart ℤ Gen.degree d) ∧
    (∀ s, IsPath fits rungMove x u s → evaluation genericVar σ (Finsupp.single s 1) = 0) ∧
    FurtherTheory.PresentedBaseChange.toRing k σ = ρ

/-- The relations of foams: isotopy, the local relations, and the vanishing of the zero
object. -/
def relations {k : Type} [CommRing k] (x : Option (Labels m)) (u v : List (Rung m)) :
    Set (Cell m k) :=
  {ρ | IsotopyRelation x u v ρ ∨ LocalRelation x u v ρ ∨
    (x = none ∧ u = [] ∧ v = [] ∧ ρ = 1)}

/-- The relations of foams together with the vanishing of the parameter. Between closed ladders they
kill exactly the combinations for which every closed foam that they complete evaluates to zero, by
the theorem `FoamCat.Sl2.FoamSanity.relationsZero_iff_closed_off`. -/
def relationsZero {k : Type} [CommRing k] (x : Option (Labels m)) (u v : List (Rung m)) :
    Set (Cell m k) :=
  {ρ | ρ ∈ relations x u v ∨ (u = [] ∧ v = [] ∧ ρ = foamCell x [] .param [] k)}

end FoamCat.Sl2
