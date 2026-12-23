/-
Holomorphic discs on the cone over a conormal torus and a fibre sphere, with punctures of either
sign.
-/
import Canon.KnotContact.CylindricalStructure
import Canon.KnotContact.LinkChord

/-!
# Punctured discs with boundary on the link

As for one conormal torus the domain is the closed half plane, with a positive puncture at
infinity and further punctures at increasing real points.  In the discs that the differential counts
these are negative.  In those that the product counts the last one is positive at a chord to `p`
from `K`, and the one at infinity is at a chord to `K` from `p`; the boundary arc between these two
is then the only one on the fibre.

## Main definitions

* `KnotContact.LinkDisc K p J`: the discs.
* `KnotContact.LinkDisc.IsSame`: equality up to the symmetries.
* `KnotContact.LinkDisc.IsDifferentialShape`, `KnotContact.LinkDisc.IsProductShape`: the two
  shapes of discs that are counted.
-/

open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KnotContact

/-- The cylinder over the segment of the Reeb flow of length `T` from `x`, in strip coordinates:
the beginning is at `im w = 0` and the covector grows with `re w`. -/
def flowCylinder (x : Phase) (T : ℝ) (w : ℂ) : Phase :=
  (x.1 + (w.im / Real.pi * T) • x.2, Real.exp (T / Real.pi * w.re) • x.2)

variable {K : SpaceKnot} {p : Space}

/-- The cylinder over a chord at a puncture: as it stands at an end where the covector grows with
`re w`, and turned about (`reversed`) at one where it decreases, the end of the chord then being at
`im w = 0`. -/
def LinkChord.cylinder (c : LinkChord K p) (reversed : Bool) (w : ℂ) : Phase :=
  flowCylinder c.start c.length (bif reversed then Real.pi * Complex.I - w else w)

/-- Near the end `σ` of the strip at the puncture `x` the map `u` converges exponentially to a
translate in the symplectisation of the cylinder `U`. -/
def IsAsymptoticToCylinder (u : ℂ → Phase) (x σ : ℝ) (U : ℂ → Phase) : Prop :=
  ∃ a : ℝ, 0 < a ∧ IsExpDecaying σ fun w =>
    ((u (x + Complex.exp w)).1 - (U w).1,
      ‖(U w).2‖⁻¹ • ((u (x + Complex.exp w)).2 - a • (U w).2))

/-- For a cylindrical almost complex structure, a holomorphic disc in the symplectisation with
boundary on the cone over the link, asymptotic to a Reeb chord at each puncture, of one of the two
kinds that are counted.  If the chords are nondegenerate, these are the holomorphic maps of the
closed unit disc without boundary points that send the rest of the circle into the cone over the
link and tend to Reeb chords at those points, in one of the two kinds:
`KnotContact.exists_linkDisc_iff_unitDisc`.  It is enough that the map tends to the chords: if these
are nondegenerate, it then converges exponentially, as is asked here, by
`KnotContact.exists_linkDisc_iff`.  The discs of the differential have one positive puncture, the
one at infinity.  Those of the product have two: the one at infinity, at a chord to `K` from `p`,
and the last finite one, at a chord to `p` from `K`, while the negative ones are at chords of `K`.

Convention: one type for the discs of both pages, with one positive puncture or two; `p` may lie on `K`, which the uses exclude; on the closed half plane, finite punctures increasing, so the boundary is counterclockwise; in `z = x + exp w` cylinders stand as they are, turned about at a finite positive puncture. In full: the domain is the closed half plane, with the finite punctures in increasing order, so that the boundary is counterclockwise; at a negative puncture the cylinder stands as it is in `z = x + exp w`, at a finite positive one it is turned about.

See more: ens-complete-knot-invariant p.8
See more: ens-complete-knot-invariant p.15 -/
structure LinkDisc (K : SpaceKnot) (p : Space) (J : Phase → Phase →L[ℝ] Phase) where
  /-- The number of finite punctures. -/
  arity : ℕ
  /-- The finite punctures. -/
  puncture : Fin arity → ℝ
  /-- They are listed along the boundary. -/
  puncture_strictMono : StrictMono puncture
  /-- The finite punctures that are positive. -/
  isPositive : Fin arity → Bool
  /-- The map. -/
  toFun : ℂ → Phase
  /-- The chord at infinity. -/
  top : LinkChord K p
  /-- The chords at the finite punctures. -/
  chord : Fin arity → LinkChord K p
  /-- All finite punctures are negative; or the last one alone is positive, at a chord to `p` from
  `K`, the chord at infinity is to `K` from `p`, and the other chords are pure. -/
  shape : (∀ i, isPositive i = false) ∨ top.IsToKnot ∧ ∃ i : Fin arity, (i : ℕ) + 1 = arity ∧
    isPositive i = true ∧ (chord i).IsFromKnot ∧ ∀ j ≠ i, isPositive j = false ∧ (chord j).IsPure
  /-- The map is smooth up to the boundary. -/
  contDiffOn : ContDiffOn ℝ ∞ toFun (puncturedHalf puncture)
  /-- It avoids the zero section. -/
  fibre_ne_zero : ∀ z ∈ puncturedHalf puncture, (toFun z).2 ≠ 0
  /-- It is holomorphic. -/
  holomorphic : ∀ z ∈ puncturedHalf puncture,
    fderivWithin ℝ toFun upperHalf z 1 +
      J (toFun z) (fderivWithin ℝ toFun upperHalf z Complex.I) = 0
  /-- The boundary is on the cone over the link. -/
  boundary : ∀ s : ℝ, (∀ i, s ≠ puncture i) → toFun s ∈ conormalCone K ∪ fibreCone p
  /-- At infinity it tends to its positive chord. -/
  asymptotic_top : IsAsymptoticToCylinder toFun 0 1 (top.cylinder false)
  /-- At the finite punctures it tends to their chords. -/
  asymptotic : ∀ i,
    IsAsymptoticToCylinder toFun (puncture i) (-1) ((chord i).cylinder (isPositive i))
  /-- The structure is cylindrical. -/
  cylindrical : IsCylindrical J

namespace LinkDisc

variable {J : Phase → Phase →L[ℝ] Phase}

/-- The discs `D` and `D'` are the same up to an automorphism of the domain that fixes infinity
and a translation in the symplectisation. For the discs that are counted, on a link that avoids `p`,
this says that the maps agree up to these symmetries, by `KnotContact.LinkDisc.isSame_iff`.

See more: ens-complete-knot-invariant p.16
Convention: the automorphisms are `z ↦ a z + b` with `a > 0`; with two positive punctures the one at the chord to `K` from `p` is the one at infinity, so no other automorphism is needed. -/
def IsSame (D D' : LinkDisc K p J) : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∃ b : ℝ, ∃ c : ℝ, 0 < c ∧ ∃ h : D.arity = D'.arity,
    D.top = D'.top ∧
    (∀ i, D'.chord (Fin.cast h i) = D.chord i ∧
      D'.isPositive (Fin.cast h i) = D.isPositive i ∧
      D.puncture i = a * D'.puncture (Fin.cast h i) + b) ∧
    ∀ z ∈ puncturedHalf D'.puncture,
      D'.toFun z = ((D.toFun (a * z + b)).1, c • (D.toFun (a * z + b)).2)

/-- The disc has one positive puncture: the shape that the differential counts. -/
def IsDifferentialShape (D : LinkDisc K p J) : Prop :=
  ∀ i, D.isPositive i = false

/-- The disc has two positive punctures: at infinity a chord to `K` from `p` and at the last
finite puncture a chord to `p` from `K`, the shape that the product counts. -/
def IsProductShape (D : LinkDisc K p J) : Prop :=
  D.top.IsToKnot ∧ ∃ h : 0 < D.arity,
    D.isPositive ⟨D.arity - 1, by omega⟩ = true ∧
    (D.chord ⟨D.arity - 1, by omega⟩).IsFromKnot ∧
    ∀ i : Fin D.arity, (i : ℕ) < D.arity - 1 → D.isPositive i = false

/-- The formal dimension of the moduli space, translation in the symplectisation included: the sum
of the degrees at positive punctures less that at negative ones. -/
def dimension (D : LinkDisc K p J) : ℤ :=
  (D.top.degree : ℤ) +
    ∑ i, if D.isPositive i then ((D.chord i).degree : ℤ) else -((D.chord i).degree : ℤ)

end LinkDisc

end KnotContact
