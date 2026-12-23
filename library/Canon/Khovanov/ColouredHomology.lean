/-
Coloured Khovanov homology of a framed link diagram from categorified Jones–Wenzl projectors.
-/
import Canon.BarNatan.DottedOperationAbove
import Canon.Khovanov.ColouredHomology.CutCable
import Canon.Khovanov.ColouredHomology.CrossingComplex
import Canon.Khovanov.ColouredHomology.DegreePart
import Canon.Khovanov.JonesWenzlProjector.Projector
import Canon.Lemmas.BarNatan.DottedPlanarLaws
import Canon.Lemmas.FurtherNotions.CutCable.CutBands
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Category.ModuleCat.Abelian

/-!
# Coloured Khovanov homology

A diagram of a framed oriented link with a colour `n i ≥ 1` on each component is cabled, every
band is cut open, the categorified Jones–Wenzl projector of its colour is glued into each gap and
every crossing is replaced by its formal complex.  Khovanov's field theory makes a complex of
bigraded vector spaces of the result, whose homology is the coloured Khovanov homology.

## Main definitions

* `Diagram.PD.cableNumPositive`, `Diagram.PD.cableNumNegative`: the numbers of positive and of
  negative crossings of the oriented cable.
* `Diagram.PD.cableBoxComplex`: the formal complex, before the global shifts; it is
  `Diagram.PD.cutCableComplex` for rising differentials.
* `Diagram.PD.colouredComplex`: the complex with projectors at marked points.
* `Diagram.PD.boxedHomology`: the homology with any complexes with rising differentials in the
  boxes.
* `Diagram.PD.colouredHomology`: the coloured homology, with the projectors in the boxes.
-/

open CategoryTheory

namespace Diagram

namespace PD

open BarNatan FurtherNotions.CutCable

variable {P : PD} {k : ℕ}

/-- The number of positive crossings of the cable in which the component `i` has `m i` parallel
copies, all oriented like it: a crossing of the cable has the sign of the crossing it replaces.

See more: cooper-krushkal-categorification-jones-wenzl-projectors p.16
See more: bar-natan-tangles-cobordisms p.26 -/
def cableNumPositive (P : PD) (o : P.Orientation) (m : P.Component → ℕ) : ℕ :=
  (Finset.univ.filter fun x : (P.cable m).Crossing => P.sign o (P.cableTriple m x).1 = 1).card

/-- The number of negative crossings of the cable in which the component `i` has `m i` parallel
copies, all oriented like it.

See more: cooper-krushkal-categorification-jones-wenzl-projectors p.16
See more: bar-natan-tangles-cobordisms p.26 -/
def cableNumNegative (P : PD) (o : P.Orientation) (m : P.Component → ℕ) : ℕ :=
  (Finset.univ.filter fun x : (P.cable m).Crossing => P.sign o (P.cableTriple m x).1 = -1).card

/-- What is put into the holes of a cut cable: crossing complexes, and `C j` in the box `j`. -/
noncomputable def cableHoles (R : Type) [CommRing R] (Q : PD) (n : Fin k → ℕ)
    {c : ComplexShape ℤ} {d : ℤ} (hd : c.Rel 0 d)
    (C : ∀ j, HomologicalComplex (Mat_ (ShiftedDotted R (n j + n j))) c) :
    ∀ i : Fin Q.numCrossings ⊕ₗ Fin k,
      HomologicalComplex (Mat_ (ShiftedDotted R (ArcDiagram.cutSizes (fun _ => 4) n i))) c
  | Sum.inl x => crossingHole R hd (Q.oddOver x)
  | Sum.inr j => C j

/-- These complexes are bounded above when those in the boxes are. -/
theorem boundedAbove_cableHoles (R : Type) [CommRing R] (Q : PD) (n : Fin k → ℕ)
    {c : ComplexShape ℤ} {d : ℤ} (hd : c.Rel 0 d)
    {C : ∀ j, HomologicalComplex (Mat_ (ShiftedDotted R (n j + n j))) c}
    (hC : ∀ j, boundedAbove (C j)) : ∀ i, boundedAbove (cableHoles R Q n hd C i)
  | Sum.inl x => boundedAbove_crossingHole R hd (Q.oddOver x)
  | Sum.inr j => hC j

/-- For rising differentials: crossing brackets, and `C j` in the box `j`. -/
noncomputable def cutSlots (R : Type) [CommRing R] (Q : PD) (n : Fin k → ℕ)
    (C : ∀ j, CochainComplex (Mat_ (ShiftedDotted R (n j + n j))) ℤ) :
    ∀ i : Fin Q.numCrossings ⊕ₗ Fin k,
      CochainComplex (Mat_ (ShiftedDotted R (ArcDiagram.cutSizes (fun _ => 4) n i))) ℤ :=
  cableHoles R Q n (show (ComplexShape.up ℤ).Rel 0 1 by simp) C

/-- They are bounded above when those in the boxes are. -/
theorem boundedAbove_cutSlots (R : Type) [CommRing R] (Q : PD) (n : Fin k → ℕ)
    {C : ∀ j, CochainComplex (Mat_ (ShiftedDotted R (n j + n j))) ℤ}
    (hC : ∀ j, boundedAbove (C j)) : ∀ i, boundedAbove (cutSlots R Q n C i) :=
  boundedAbove_cableHoles R Q n _ hC

variable {R : Type} [CommRing R] {o : P.Orientation} (e : P.Component ≃ Fin k) (n : Fin k → ℕ)
  (hn : ∀ i, 0 < n i) (cut : P.CutPoints o)

/-- The complex before the global shifts with any complexes bounded above in the boxes. -/
noncomputable def cableBoxComplex {c : ComplexShape ℤ} (hc : StepsByOne c) {d : ℤ}
    (hd : c.Rel 0 d) (C : ∀ j, HomologicalComplex (Mat_ (ShiftedDotted R (n j + n j))) c)
    (hC : ∀ j, boundedAbove (C j)) : HomologicalComplex (Mat_ (ShiftedDotted R 0)) c :=
  (cutCable e n hn cut).aboveComplexOp (isDrawable_cutCable e n hn cut) hc
    (cableHoles R _ n hd C) (boundedAbove_cableHoles R _ n hd hC)

/-- The same for rising differentials. -/
noncomputable def cutCableComplex
    (C : ∀ j, CochainComplex (Mat_ (ShiftedDotted R (n j + n j))) ℤ)
    (hC : ∀ j, boundedAbove (C j)) : CochainComplex (Mat_ (ShiftedDotted R 0)) ℤ :=
  cableBoxComplex e n hn cut (Or.inl rfl) (show (ComplexShape.up ℤ).Rel 0 1 by simp) C hC

variable (R) in
/-- **The complex of a coloured diagram** before the global shifts, with projectors at the marked
points `Ω`; by default there is one on each component, at its cut point or, on a component without
crossings, anywhere on the circle.  In the cable of the diagram every band is cut at its marked
points, the categorified Jones–Wenzl projector of its colour is glued into each gap, and every
crossing is replaced by its two smoothings and their saddle.  So every component, with crossings or
without, has its own colour and carries a projector; the differentials rise or fall, as `c` says.

With one colour on all components this is, up to homotopy equivalence and the global shifts, the
complex that Cooper and Krushkal associate to a link (their page 17): that of the link diagram in
`BarNatan.OrientedTangleDiagram.ColouredTangleCategory`, their category of page 16, with a projector
on every arc (test `nonempty_homotopyEquiv_forget_obj`).  Other projectors give a homotopy
equivalent complex, and so do other marked points, whatever the colours are (tests
`nonempty_homotopyEquiv_colouredComplex`, `nonempty_homotopyEquiv_of_marks`).

See more: lqr-khovanov-homology-skew p.166
See more: cooper-krushkal-categorification-jones-wenzl-projectors p.16
See more: rozansky-infinite-torus-braid p.2
See more: bar-natan-tangles-cobordisms p.24
See more: cooper-krushkal-categorification-jones-wenzl-projectors p.17
Convention: p. 17's complex of a link, an object of p. 16's category, before shifts by n₊, n₋ (in `colouredHomology`). Projector: one chosen; falling: Cooper–Krushkal's (degrees negated, series in q); rising: its mirror, Rozansky's. Own colour, by default one box per component, by idempotence as good as many. -/
noncomputable def colouredComplex {c : ComplexShape ℤ} (hc : StepsByOne c)
    (Ω : Σ (r : ℕ) (l : Fin r → ℕ), MarkedPoints o (colourMult e n) l :=
      ⟨k, n, cutMarks e n hn cut⟩) : HomologicalComplex (Mat_ (ShiftedDotted R 0)) c :=
  ((cutCable e n).1 Ω.2.2).aboveComplexOp (isDrawable Ω.2.2) hc
    (cableHoles R _ Ω.2.1 (rel_next_of_stepsByOne hc 0) fun j =>
      categorifiedProjector R hc (Ω.2.1 j))
    (boundedAbove_cableHoles R _ Ω.2.1 _ fun j => boundedAbove_categorifiedProjector R hc (Ω.2.1 j))

/-- The homology of a complex of circles in a bidegree of the diagram: the part of degree
`j - n₊ + 2 n₋` of Khovanov's field theory, where `idx` puts the homological degree `i + n₋`. -/
noncomputable def homologyPart {c : ComplexShape ℤ}
    (K : HomologicalComplex (Mat_ (ShiftedDotted R 0)) c) (idx : ℤ → ℤ) (i j : ℤ) :
    ModuleCat.{0} R :=
  haveI : Limits.HasFiniteBiproducts (ModuleCat.{0} R) := Abelian.hasFiniteBiproducts
  (((Mat_.lift (ShiftedDotted.tqftPart R ⋙ GradedObject.eval
        (j - cableNumPositive P o (colourMult e n) + 2 * cableNumNegative P o (colourMult e n)))
      ).mapHomologicalComplex c).obj K).homology
    (idx (i + cableNumNegative P o (colourMult e n)))

/-- The homology with any complexes bounded above with rising differentials in the boxes: the part
of degree `j - n₊ + 2 n₋` of Khovanov's field theory, in degree `i + n₋`. -/
noncomputable def boxedHomology
    (C : ∀ j, CochainComplex (Mat_ (ShiftedDotted R (n j + n j))) ℤ)
    (hC : ∀ j, boundedAbove (C j)) (i j : ℤ) : ModuleCat.{0} R :=
  homologyPart (o := o) e n (cutCableComplex e n hn cut C hC) id i j

variable (R) in
/-- **Coloured Khovanov homology** `H^{i,j}` of a diagram `P` of an oriented link with the colour
`n (e c)` on the component `c`.  To the complex of the coloured diagram, which has the categorified
projector of the colour in the box of each component, the shifts by `-n₋` in
the homological and by `n₊ - 2 n₋` in the quantum degree are applied, where `n₊` and `n₋` count
the positive and the negative crossings of the cable, then Khovanov's field theory, and this is
the homology in homological degree `i` and quantum degree `j`.  The degree `i` is that of
Bar-Natan, in which differentials rise; where those of the complexes fall it sits at index `-i`.

See more: cooper-krushkal-categorification-jones-wenzl-projectors p.16
See more: bar-natan-tangles-cobordisms p.26
See more: rozansky-infinite-torus-braid p.2
See more: bar-natan-tangles-cobordisms p.27
See more: lqr-khovanov-homology-skew p.166
Convention: the homology, by Khovanov's field theory, of a link's complex in p. 16's category, shifted as Bar-Natan's Kh. Either projector, one chosen: falling, Cooper–Krushkal's (degrees negated, in q); rising, its mirror, Rozansky's (bounded above, in q⁻¹). One box per component, own colour; any scalars. -/
noncomputable def colouredHomology {c : ComplexShape ℤ} (hc : StepsByOne c) (i j : ℤ) :
    ModuleCat.{0} R :=
  homologyPart (o := o) e n (colouredComplex R e n hn cut hc) (c.next 0 * ·) i j

/-- With rising differentials the complex is that of the boxes with the projectors in them. -/
theorem colouredComplex_up (hc : StepsByOne (ComplexShape.up ℤ)) :
    colouredComplex R e n hn cut hc = cutCableComplex e n hn cut
      (fun j => categorifiedProjector R hc (n j))
      fun j => boundedAbove_categorifiedProjector R hc (n j) := by
  have key : ∀ (d : ℤ) (hd : (ComplexShape.up ℤ).Rel 0 d),
      cableBoxComplex e n hn cut hc hd (fun j => categorifiedProjector R hc (n j))
          (fun j => boundedAbove_categorifiedProjector R hc (n j)) =
        cutCableComplex e n hn cut (fun j => categorifiedProjector R hc (n j))
          fun j => boundedAbove_categorifiedProjector R hc (n j) := by
    intro d hd
    obtain rfl : d = 1 := by simpa using hd.symm
    rfl
  exact key _ _

/-- With rising differentials it is the homology with the projectors in the boxes in degree
`i + n₋`. -/
theorem colouredHomology_up (hc : StepsByOne (ComplexShape.up ℤ)) (i j : ℤ) :
    colouredHomology R e n hn cut hc i j = boxedHomology e n hn cut
      (fun j => categorifiedProjector R hc (n j))
      (fun j => boundedAbove_categorifiedProjector R hc (n j)) i j := by
  have hd : (ComplexShape.up ℤ).next 0 = 1 := (ComplexShape.up ℤ).next_eq' (by simp)
  simp only [colouredHomology, boxedHomology, homologyPart, colouredComplex_up, hd, one_mul, id_eq]

end PD

end Diagram
