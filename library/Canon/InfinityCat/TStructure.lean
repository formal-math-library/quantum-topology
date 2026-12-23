import Canon.AlgebraicTopology.Quasicategory.Presentable.Foundations
import Canon.AlgebraicTopology.Quasicategory.Stable.SuspensionSquare
import Canon.InfinityCat.Equivalence
import Canon.InfinityCat.FullSubcomplex

/-!
# t-structures on stable infinity-categories

A t-structure on a stable quasicategory is a t-structure on its homotopy category. It is stated
here on the quasicategory itself, through suspension squares and coexact triangles, so that no
triangulated structure on the homotopy category has to be supplied.

Indexing is homological: `connectiveFrom P n` is the part of degrees at least `n` and
`coconnectiveUpTo Q n` the part of degrees at most `n`, the shifts by `n` of `P` and of `Q`.

## Main definitions

* `InfinityCat.IsSuspension`: one object is a suspension of another.
* `InfinityCat.IsShift`: one object is the `n`-th shift of another.
* `InfinityCat.IsTStructure`: a pair of classes of objects is a t-structure.
* `InfinityCat.rightOrthogonal`: the coconnective part that a connective part determines.
* `InfinityCat.IsTExact`: a map respects both halves of two t-structures.
* `InfinityCat.IsClosedUnderFilteredColimits`: a class of objects is closed under small filtered
  colimits.
-/

universe w u

open CategoryTheory MonoidalCategory SSet Simplicial Opposite

namespace InfinityCat

variable (C : SSet.{u})

/-- The object `y` is a suspension of `x`: some pushout square `x → 0`, `x → 0'` has last corner
`y`.

See more: lurie-ha p.23
Convention: `C` is any simplicial set, the source's being pointed quasicategories; a suspension is any last corner of such a square, so it is unique up to equivalence only. -/
def IsSuspension (x y : C _⦋0⦌) : Prop :=
  ∃ F ∈ (suspensionDiagrams C).obj (op ⦋0⦌), squareCorner C F 0 0 = x ∧ squareCorner C F 1 1 = y

/-- `y` is reached from `x` by `n` successive suspensions, up to isomorphism in the homotopy
category. -/
def IsIteratedSuspension (n : ℕ) (x y : C _⦋0⦌) : Prop :=
  match n with
  | 0 => Nonempty (hoObj x ≅ hoObj y)
  | m + 1 => ∃ z, IsSuspension C x z ∧ IsIteratedSuspension m z y

/-- The object `y` is the shift `x[n]`: for `n ≥ 0` an `n`-fold suspension of `x`, for `n < 0`
an object of which `x` is the `(-n)`-fold suspension, all up to equivalence.

See more: lurie-ha p.24
Convention: `x[n]` is a relation, the source fixing one shift functor up to equivalence; `C` is any simplicial set, the source's being stable quasicategories. -/
def IsShift (n : ℤ) (x y : C _⦋0⦌) : Prop :=
  match n with
  | .ofNat m => IsIteratedSuspension C m x y
  | .negSucc m => IsIteratedSuspension C (m + 1) y x

/-- The pair `P`, `Q` of classes of objects, connective and coconnective, is a t-structure on
`C`: both are closed under equivalence; `P` is closed under suspension and `Q` under loops; a
map from an object of `P` to a loop of an object of `Q` is zero; and each object `x` lies in a
coexact triangle `x' → x → x''` with `x'` in `P` and `x''` a loop of an object of `Q`.

See more: lurie-ha p.37
See more: gaitsgory-rozenblyum-vol1 p.96
Convention: being zero is stated as the hom-set of the homotopy category having at most one element, all its hom-sets containing a zero map. -/
structure IsTStructure (P Q : Set (C _⦋0⦌)) : Prop where
  /-- The ambient quasicategory is stable. -/
  isStableCategory : IsStableCategory C
  /-- Connective objects are stable under equivalence. -/
  connective_of_iso {x y : C _⦋0⦌} : Nonempty (hoObj x ≅ hoObj y) → x ∈ P → y ∈ P
  /-- Coconnective objects are stable under equivalence. -/
  coconnective_of_iso {x y : C _⦋0⦌} : Nonempty (hoObj x ≅ hoObj y) → x ∈ Q → y ∈ Q
  /-- A suspension of a connective object is connective. -/
  connective_suspension {x y : C _⦋0⦌} : IsSuspension C x y → x ∈ P → y ∈ P
  /-- A loop of a coconnective object is coconnective. -/
  coconnective_loop {x y : C _⦋0⦌} : IsSuspension C x y → y ∈ Q → x ∈ Q
  /-- There is only the zero map from a connective object to a loop of a coconnective one. -/
  hom_subsingleton {x y y' : C _⦋0⦌} :
    x ∈ P → y ∈ Q → IsSuspension C y' y → Subsingleton (hoObj x ⟶ hoObj y')
  /-- Each object is an extension of a loop of a coconnective one by a connective one. -/
  exists_triangle (x : C _⦋0⦌) : ∃ F : ((ihom (Δ[1] ⊗ Δ[1])).obj C) _⦋0⦌,
    IsCoexactTriangle C F ∧ squareCorner C F 1 0 = x ∧ squareCorner C F 0 0 ∈ P ∧
      ∃ y ∈ Q, IsSuspension C (squareCorner C F 1 1) y

/-- The coconnective part determined by a connective part `P`: the objects `y` such that every
map from an object of `P` to a loop of `y` is zero.  In a stable category these are the suspensions
of the objects that are right orthogonal to `P` in the usual sense.

See more: lurie-ha p.37
Convention: this is `D≤0` when `P` is `D≥0`; the right orthogonal of `P` in the usual sense, the objects that receive only zero maps from `P`, is `D≤-1`, so degree at most `0` is tested on the loops `y[-1]`; `P` is any class of objects of any simplicial set, and an object without loops belongs to the orthogonal; when `P` is the connective part of a t-structure this is the coconnective part. -/
def rightOrthogonal (P : Set (C _⦋0⦌)) : Set (C _⦋0⦌) :=
  {y | ∀ x ∈ P, ∀ y', IsSuspension C y' y → Subsingleton (hoObj x ⟶ hoObj y')}

/-- The objects of degree at least `n` for a connective part `P`: the shifts `y[n]` of the
objects `y` of `P`.  The source has a t-structure on a triangulated category; here `C` may be any
simplicial set.

See more: lurie-ha p.37
Convention: homological indexing; a shift is meant up to equivalence; any class of objects is allowed for `P`. -/
def connectiveFrom (P : Set (C _⦋0⦌)) (n : ℤ) : Set (C _⦋0⦌) :=
  {x | ∃ y ∈ P, IsShift C n y x}

/-- The objects of degree at most `n` for a coconnective part `Q`: the shifts `y[n]` of the
objects `y` of `Q`, up to equivalence.  The source has a t-structure on a triangulated category;
here `C` may be any simplicial set.

See more: lurie-ha p.37
See more: gaitsgory-rozenblyum-vol1 p.219
Convention: homological indexing, so that cohomological degrees at least `n` are homological degrees at most `-n`; any class of objects is allowed for `Q`. -/
def coconnectiveUpTo (Q : Set (C _⦋0⦌)) (n : ℤ) : Set (C _⦋0⦌) :=
  {x | ∃ y ∈ Q, IsShift C n y x}

/-- The class `P` is closed under filtered colimits: the apex of a colimit cocone on a small
filtered diagram in `C` with values in `P` lies in `P`.  Only colimits that exist are asked about,
and `P` may be any class of objects; the source has the coconnective part of a t-structure on a
stable category with all small filtered colimits.

See more: lurie-ha p.129
See more: gaitsgory-rozenblyum-vol1 p.219
Convention: small refers to the universe `w`; `C` is any simplicial set. -/
def IsClosedUnderFilteredColimits (P : Set (C _⦋0⦌)) : Prop :=
  ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ C) (c : (coconeSpace p) _⦋0⦌),
    IsCardinalFiltered.{w} Cardinal.aleph0 K → IsColimitCocone c →
      (∀ k : K _⦋0⦌, p.app _ k ∈ P) → coconeApex c ∈ P

variable {C}

/-- The map `F` is t-exact: it carries connective objects to connective ones and coconnective
objects to coconnective ones.  The source has t-structures on stable categories; here the four
classes may be any classes of objects of any simplicial sets.

See more: gaitsgory-rozenblyum-vol1 p.219
See more: lurie-ha p.130
Convention: exactness of `F` as a functor of stable quasicategories is a separate hypothesis. -/
def IsTExact {D : SSet.{u}} (F : C ⟶ D) (P Q : Set (C _⦋0⦌)) (P' Q' : Set (D _⦋0⦌)) : Prop :=
  (∀ x ∈ P, F.app _ x ∈ P') ∧ ∀ x ∈ Q, F.app _ x ∈ Q'

/-- The map `F` restricts to an equivalence from the full subcategory on `S` to the full
subcategory on `T`.

See more: gaitsgory-rozenblyum-vol1 p.219
Convention: `F` is any map of simplicial sets; part of the condition is that it carries `S` into `T`. -/
def IsEquivalenceBetween {D : SSet.{u}} (F : C ⟶ D) (S : Set (C _⦋0⦌)) (T : Set (D _⦋0⦌)) :
    Prop :=
  ∃ G : (fullSubcomplex C S : SSet.{u}) ⟶ (fullSubcomplex D T : SSet.{u}),
    G ≫ (fullSubcomplex D T).ι = (fullSubcomplex C S).ι ≫ F ∧ IsEquivalence G

end InfinityCat
