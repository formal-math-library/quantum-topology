/-
Categorified Jones–Wenzl projectors.
-/
import Canon.Khovanov.JonesWenzlProjector.Stacking
import Mathlib.Algebra.Homology.Homotopy

/-!
# Categorified Jones–Wenzl projectors

A categorified Jones–Wenzl projector on `n` strands is a complex of shifted crossingless
`(n, n)`-tangles, zero in positive degrees, whose one summand in degree `0` is the unshifted
identity tangle, all other summands turning back, whose shifts have the sign that goes with the
direction of its differentials, and which becomes contractible when a cap or a cup is attached.

## Main definitions

* `BarNatan.IsContractibleComplex`: the identity of a complex is homotopic to zero.
* `BarNatan.IsIdentityTangle`: a shifted smoothing is the identity tangle, up to its shift.
* `BarNatan.IsTurnbackTangle`: a shifted smoothing has an arc between two points of one edge.
* `BarNatan.turnbackComplex`: the turnback `e_i` as a complex in degree `0`.
* `BarNatan.IsContractibleUnderTurnbacks`: caps on top and cups below make a complex contractible.
* `BarNatan.IsCategorifiedProjector`: the axioms of a categorified projector.
-/

open CategoryTheory

namespace BarNatan

variable {R : Type} [CommRing R] {m n : ℕ}

/-- A diagram turns back when some bottom point is joined to a bottom point or some top point to
a top point; for equally many points at the bottom and at the top these are the diagrams with
fewer through strands than points on an edge. -/
def HasTurnback (D : TemperleyLiebB.Diagram m n) : Prop :=
  (∃ i j, D.1 (Sum.inl i) = Sum.inl j) ∨ ∃ i j, D.1 (Sum.inr i) = Sum.inr j

instance (D : TemperleyLiebB.Diagram m n) : Decidable (HasTurnback D) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- The **cap** at the places `i` and `i + 1` of `n` bottom points, as an `(n, n - 2)`-tangle:
these two bottom points are joined by an arc, and the other strands run up, in their order, to
the `n - 2` top points.  By `BarNatan.eq_capDiagram_iff` it is the only planar pairing that joins
these two bottom points and no two top points.  A cup on top of it, at the same places, gives the
standard generator of the Temperley–Lieb algebra and closes no circle
(`BarNatan.capDiagram_comp_cupDiagram`).

Convention: the places are numbered from `0`, so that this is the cap at `i + 1` of the sources.

See more: rozansky-infinite-torus-braid p.4 -/
def capDiagram : (n i : ℕ) → i + 1 < n → TemperleyLiebB.Diagram n (n - 2)
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | 1, _, h => absurd h (by omega)
  | _ + 2, i, h => TemperleyLiebB.Diagram.capAt i (by omega)

/-- The **cup** at the places `i` and `i + 1` of `n` top points, as an `(n - 2, n)`-tangle: these
two top points are joined by an arc, and the other strands run down, in their order, to the
`n - 2` bottom points; it is the reflection of the cap.  By `BarNatan.eq_cupDiagram_iff` it is the
only planar pairing that joins these two top points and no two bottom points.

Convention: the places are numbered from `0`, so that this is the cup at `i + 1` of the sources.

See more: rozansky-infinite-torus-braid p.4 -/
def cupDiagram (n i : ℕ) (h : i + 1 < n) : TemperleyLiebB.Diagram (n - 2) n :=
  (capDiagram n i h).flip

/-- A complex is **contractible** when its identity is chain homotopic to zero, that is, when it is
homotopy equivalent to the zero complex (`BarNatan.isContractibleComplex_iff_homotopyEquiv`). These
are the complexes that are zero up to homotopy (`BarNatan.isContractibleComplex_iff_isZero`).

See more: cooper-krushkal-categorification-jones-wenzl-projectors p.10 -/
def IsContractibleComplex {V : Type*} [Category V] [Preadditive V] {ι : Type*}
    {c : ComplexShape ι} (K : HomologicalComplex V c) : Prop :=
  Nonempty (Homotopy (𝟙 K) 0)

/-- A shifted smoothing with `n` points on either edge of a square **is the identity tangle**, up
to its shift: every bottom point is joined to the top point above it and there is no circle. Over a
nonzero ring these are the shifted smoothings isomorphic to the identity tangle with some shift
(`BarNatan.isIdentityTangle_iff`).

See more: cooper-krushkal-categorification-jones-wenzl-projectors p.11 -/
def IsIdentityTangle (X : ShiftedDotted R (n + n)) : Prop :=
  X.smoothing.toDiagram = TemperleyLiebB.Diagram.id n ∧ X.smoothing.loopCount = 0

/-- A shifted smoothing **has a turnback** when one of its arcs joins two bottom points or two top
points; neither its circles nor its shift matter.  With `n` points on either edge these are the
smoothings whose diagram is not the identity one, and over a nonzero ring those without an identity
tangle as a direct summand: `BarNatan.isTurnbackTangle_iff`.

See more: cooper-krushkal-categorification-jones-wenzl-projectors p.3 -/
def IsTurnbackTangle (X : ShiftedDotted R (m + n)) : Prop :=
  HasTurnback X.smoothing.toDiagram

variable (R) in
/-- The **turnback `e_i`** as a complex: the tangle that joins the bottom points `i` and `i + 1`,
joins the top points `i` and `i + 1` and is vertical elsewhere, without shift, in degree `0`.
Stacking it above and below a projector gives the axioms of the source
(`BarNatan.isCategorifiedProjector_iff_cooperKrushkal`); no other diagram has these arcs
(`TemperleyLiebB.Diagram.eq_cupCap_of_isCupCapAt`).

Convention: the places are numbered from `0`, so that this is `e_(i+1)` of the sources.

See more: cooper-krushkal-categorification-jones-wenzl-projectors p.5
See more: cooper-krushkal-categorification-jones-wenzl-projectors p.11 -/
noncomputable def turnbackComplex (sh : ComplexShape ℤ) (i : ℕ) (h : i + 1 < n) :
    HomologicalComplex (Mat_ (ShiftedDotted R (n + n))) sh :=
  diagramComplex R sh (Smoothing.ofDiagram (TemperleyLiebB.Diagram.cupCap i h))

/-- The complex of a turnback is bounded above. -/
theorem boundedAbove_turnbackComplex (sh : ComplexShape ℤ) (i : ℕ) (h : i + 1 < n) :
    boundedAbove (turnbackComplex R sh i h) :=
  boundedAbove_diagramComplex R sh _

variable {c : ComplexShape ℤ}

/-- A complex of tangles with `n` points on either edge, bounded above, is **contractible under
turnbacks** when a cap put on top of it, at any two neighbouring places, gives a contractible
complex, and so does a cup put below.  These are the complexes that every turnback `e_i` kills on
either side (`BarNatan.isContractibleUnderTurnbacks_iff`).

Convention: degrees are negated, so bounded above is the source's bounded below; both directions of the differential are allowed. Each turnback `e_i` is split into cap and cup, as in Rozansky: `C` is killed by `e_i` on a side exactly when it is killed by the arc of `e_i` that faces it.

See more: cooper-krushkal-categorification-jones-wenzl-projectors p.11 -/
def IsContractibleUnderTurnbacks (hc : StepsByOne c)
    (C : HomologicalComplex (Mat_ (ShiftedDotted R (n + n))) c) (hC : boundedAbove C) : Prop :=
  (∀ (i : ℕ) (h : i + 1 < n), IsContractibleComplex
    (stackComplex hc (diagramComplex R c (Smoothing.ofDiagram (capDiagram n i h))) C
      (boundedAbove_diagramComplex R c _) hC)) ∧
  ∀ (i : ℕ) (h : i + 1 < n), IsContractibleComplex
    (stackComplex hc C (diagramComplex R c (Smoothing.ofDiagram (cupDiagram n i h)))
      hC (boundedAbove_diagramComplex R c _))

/-- A **categorified Jones–Wenzl projector** on `n` strands: a complex `C` of formal direct sums
of shifted crossingless `(n, n)`-tangles, indexed by homological degree with differentials that
all raise or all lower the degree by one, such that

* `C` is zero in positive degrees;
* its one summand in degree `0` is the identity tangle without circles and with shift `0`, and
  every summand in another degree turns back, that is, has fewer than `n` through strands;
* all shifts are at least `0` when the differentials lower the degree and at most `0` when they
  raise it;
* attaching a cap on top, at any two neighbouring places, or a cup below gives a contractible
  complex.

Over a nonzero ring these are the axioms of Cooper and Krushkal: the term in degree `0` is
isomorphic to the identity tangle, no other term has this as a direct summand, and every turnback
`e_i` above or below makes the complex contractible
(`BarNatan.isCategorifiedProjector_iff_cooperKrushkal`).

Convention: degrees are negated, positive ones vanish. With falling differentials, `C₀ → C₋₁ → ⋯`, this is Cooper–Krushkal's definition, q-bound included; with rising ones, `⋯ → C₋₁ → C₀`, its mirror image, Rozansky's, shifts reversed. Turnbacks are split into caps and cups, as in Rozansky.

See more: cooper-krushkal-categorification-jones-wenzl-projectors p.11 -/
structure IsCategorifiedProjector (hc : StepsByOne c)
    (C : HomologicalComplex (Mat_ (ShiftedDotted R (n + n))) c) : Prop where
  /-- The complex is zero in positive degrees. -/
  isZero_of_pos : ∀ p : ℤ, 0 < p → Limits.IsZero (C.X p)
  /-- There is one summand in degree `0`. -/
  subsingleton_zero : Subsingleton (C.X 0).ι
  /-- The one summand that does not turn back is the unshifted identity, in degree `0`. -/
  exists_identity : ∃ x : Σ p, (C.X p).ι,
    x.1 = 0 ∧ ((C.X x.1).X x.2).shift = 0 ∧ IsIdentityTangle ((C.X x.1).X x.2) ∧
      ∀ y : Σ p, (C.X p).ι, y ≠ x → IsTurnbackTangle ((C.X y.1).X y.2)
  /-- If the differentials lower the degree, the shifts are at least `0`. -/
  shift_nonneg : c.Rel 0 (-1) → ∀ x : Σ p, (C.X p).ι, 0 ≤ ((C.X x.1).X x.2).shift
  /-- If the differentials raise the degree, the shifts are at most `0`. -/
  shift_nonpos : c.Rel (-1) 0 → ∀ x : Σ p, (C.X p).ι, ((C.X x.1).X x.2).shift ≤ 0
  /-- Caps on top make the complex contractible. -/
  cap_contractible : ∀ (i : ℕ) (h : i + 1 < n), IsContractibleComplex
    (stackComplex hc (diagramComplex R c (Smoothing.ofDiagram (capDiagram n i h))) C
      (boundedAbove_diagramComplex R c _) ⟨0, isZero_of_pos⟩)
  /-- Cups below make the complex contractible. -/
  cup_contractible : ∀ (i : ℕ) (h : i + 1 < n), IsContractibleComplex
    (stackComplex hc C (diagramComplex R c (Smoothing.ofDiagram (cupDiagram n i h)))
      ⟨0, isZero_of_pos⟩ (boundedAbove_diagramComplex R c _))

/-- A categorified projector is bounded above. -/
theorem IsCategorifiedProjector.boundedAbove {hc : StepsByOne c}
    {C : HomologicalComplex (Mat_ (ShiftedDotted R (n + n))) c}
    (hC : IsCategorifiedProjector hc C) : boundedAbove C :=
  ⟨0, hC.isZero_of_pos⟩

end BarNatan
