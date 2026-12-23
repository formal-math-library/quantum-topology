/-
The coloured complex of an oriented tangle diagram: cables with projectors on their bands.
-/
import Canon.BarNatan.DottedOperationAbove
import Canon.BarNatan.OrientedTangleDiagram
import Canon.Khovanov.ColouredHomology.CrossingComplex
import Canon.Khovanov.JonesWenzlProjector.Projector
import Canon.Khovanov.ColouredTangle.CableArcs
import Canon.Khovanov.ColouredTangle.GridArcs
import Canon.Lemmas.BarNatan.BandCut
import Canon.Lemmas.BarNatan.JonesWenzl.QuantumShift
import Mathlib.Algebra.Homology.CochainComplexOpposite

/-!
# The coloured complex of a tangle diagram

In a diagram of an oriented tangle every strand is replaced by `m` parallel strands.  A crossing
becomes a square grid of `m * m` crossings, and on every arc, between crossings or ends, the band
runs through a box with a complex of tangles on `m + m` points; a closed curve without crossings
gets one box.  Planar composition gives a complex over the tangles with `m` ends for each end of
the diagram, Cooper and Krushkal's `F(D)`, when the projector on `m` strands is in the boxes.

## Main definitions

* `BarNatan.cabledCrossing`: the complex of the grid that replaces one crossing.
* `BarNatan.OrientedTangleDiagram.boxedBracket`: the complex, before the global shifts, with any
  complexes in the boxes.
* `BarNatan.OrientedTangleDiagram.boxedTangleComplex`: this complex with the shifts.
* `BarNatan.OrientedTangleDiagram.boxedTangleComplexAlong`: the same for differentials of either
  direction.
* `BarNatan.OrientedTangleDiagram.colouredTangleComplex`: the complex with the projector in the
  boxes, in the source's degrees.
* `BarNatan.OrientedTangleDiagram.ColouredTangleCategory`: the category whose morphisms are the
  chain maps of these complexes, Cooper and Krushkal's `Kom_m(n)`.
-/

open CategoryTheory

namespace BarNatan

/-- The bracket `D([X₁], …, [X_d])` of the tangle that replaces a crossing in the cable with `m`
strands: a grid of `d = m * m` crossings, each with the same strand on top as the crossing, in the
disk with `4 * m` points, `m` at the place of each dart. Up to the shifts that the signs of the
crossings prescribe, it is the Khovanov complex of the tangle diagram that the grid makes, in any
orientation (`BarNatan.OrientedTangleDiagram.nonempty_dottedKhovanovComplex_iso_cabledCrossing`);
there is one for either choice of the strand on top (`BarNatan.exists_orientedTangleDiagram_grid`).
A quarter turn of the disk gives the cabled crossing with the other strand on top
(`BarNatan.nonempty_turnedRadial_cabledCrossing`).

See more: bar-natan-tangles-cobordisms p.25
Convention: it is unnormalised, the smoothings of each small crossing in degrees `0` and `1`; the positions on a side run counterclockwise. -/
noncomputable def cabledCrossing (R : Type) [CommRing R] (m : ℕ) (oddOver : Bool) :
    CochainComplex (Mat_ (ShiftedDotted R (4 * m))) ℤ :=
  (gridArcs m).aboveComplexOp (isDrawable_gridArcs m) (Or.inl rfl)
    (fun _ => crossingBracket R oddOver)
    fun _ => boundedAbove_crossingBracket R oddOver

theorem boundedAbove_cabledCrossing (R : Type) [CommRing R] (m : ℕ) (oddOver : Bool) :
    boundedAbove (cabledCrossing R m oddOver) :=
  boundedAbove_boundedAboveOperation _
    (ArcDiagram.isSlotAdditive_shiftedDotOp R _ (isDrawable_gridArcs m)) (Or.inl rfl) _ _

/-- A grid has no summand in a negative degree: every small crossing adds `0` or `1`. -/
theorem isZero_cabledCrossing_of_neg (R : Type) [CommRing R] (m : ℕ) (oddOver : Bool) {p : ℤ}
    (hp : p < 0) : Limits.IsZero ((cabledCrossing R m oddOver).X p) :=
  haveI : IsEmpty ((cabledCrossing R m oddOver).X p).ι :=
    ⟨fun (x : AboveIndex (fun _ : Fin m ×ₗ Fin m => crossingBracket R oddOver) p) => by
      have hs : 0 ≤ ∑ l, ((x.1 l).1 : ℤ) := Finset.sum_nonneg fun l _ => ?_
      · have := x.2; omega
      by_contra h
      exact (x.1 l).1.2 (HomologicalComplex.isZero_double_X _ _ _ (by omega) (by omega))⟩
  isZero_mat_of_isEmpty _

/-- A complex with rising differentials read in the direction of `c`: its degree `p` sits at the
index `c.next 0 * p`, so at `-p` when the differentials fall. -/
noncomputable def readAlong {V : Type*} [Category V] [Preadditive V] {c : ComplexShape ℤ}
    (hc : StepsByOne c) (K : CochainComplex V ℤ) : HomologicalComplex V c where
  X p := K.X (c.next 0 * p)
  d p q := K.d (c.next 0 * p) (c.next 0 * q)
  shape p q h := K.shape _ _ fun h' => h (by
    rcases hc with rfl | rfl <;> simp at h' ⊢ <;> omega)
  d_comp_d' _ _ _ _ _ := K.d_comp_d _ _ _

/-- In either direction the grid is bounded above. -/
theorem boundedAbove_readAlong_cabledCrossing (R : Type) [CommRing R] {c : ComplexShape ℤ}
    (hc : StepsByOne c) (m : ℕ) (oddOver : Bool) :
    boundedAbove (readAlong hc (cabledCrossing R m oddOver)) := by
  obtain ⟨N, hN⟩ := boundedAbove_cabledCrossing R m oddOver
  refine ⟨max N 0, fun p hp => ?_⟩
  rcases hc with rfl | rfl
  · exact hN _ (by simp; omega)
  · exact isZero_cabledCrossing_of_neg R m oddOver (by simp; omega)

/-- For rising differentials nothing is read differently. -/
theorem readAlong_up {V : Type*} [Category V] [Preadditive V]
    (hc : StepsByOne (ComplexShape.up ℤ)) (K : CochainComplex V ℤ) : readAlong hc K = K := by
  have e : ∀ p : ℤ, (ComplexShape.up ℤ).next 0 * p = p := fun p => by
    rw [(ComplexShape.up ℤ).next_eq' (show (ComplexShape.up ℤ).Rel 0 1 by simp), one_mul]
  refine HomologicalComplex.ext (funext fun p => congrArg K.X (e p)) fun p q _ => ?_
  have key : ∀ (a b : ℤ) (ha : a = p) (hb : b = q),
      K.d a b ≫ eqToHom (congrArg K.X hb) = eqToHom (congrArg K.X ha) ≫ K.d p q := by
    rintro _ _ rfl rfl
    simp
  exact key _ _ (e p) (e q)

namespace OrientedTangleDiagram

variable {s : List Bool} (T : OrientedTangleDiagram s)

/-- The boxes of the cabled diagram: one on each arc, named by the end at which it starts, and
one on each closed curve without crossings. -/
abbrev ArcBox : Type :=
  {i : Fin (s.length + T.numCrossings * 4) //
      T.start ((TangleDiagram.pointEquiv s.length T.numCrossings).symm i) = true} ⊕ₗ
    Fin T.arcs.loops

/-- The arc that carries a box, given by the end at which it starts. -/
def boxArc (j : T.ArcBox) :
    Option (Fin 1 → ArcEnd (Fin T.numCrossings) (fun _ => 4) s.length) :=
  Sum.elim (fun i => some fun _ => (TangleDiagram.pointEquiv s.length T.numCrossings).symm i.1)
    (fun _ => none) (ofLex j)

theorem exists_of_boxArc {z : Σ _ : T.ArcBox, Fin 1}
    {x : ArcEnd (Fin T.numCrossings) (fun _ => 4) s.length}
    (h : ArcDiagram.cutPoint T.boxArc z = some x) :
    ∃ i : {i : Fin (s.length + T.numCrossings * 4) //
        T.start ((TangleDiagram.pointEquiv s.length T.numCrossings).symm i) = true},
      z.1 = toLex (Sum.inl i) ∧
        x = (TangleDiagram.pointEquiv s.length T.numCrossings).symm i.1 := by
  obtain ⟨j, p⟩ := z
  obtain ⟨f, hf, rfl⟩ := ArcDiagram.cutPoint_eq_some_iff.1 h
  rcases j with i | l
  · obtain rfl := Option.some_inj.1 hf
    exact ⟨i, rfl, rfl⟩
  · cases hf

theorem isParallel_boxArc : T.arcs.IsParallel T.boxArc where
  isCut := by
    refine ⟨fun z z' x h h' => ?_, fun z z' x h h' => ?_⟩
    · obtain ⟨i, hi, rfl⟩ := T.exists_of_boxArc h
      obtain ⟨i', hi', e⟩ := T.exists_of_boxArc h'
      obtain rfl : i = i' := Subtype.ext ((Equiv.injective _) e)
      obtain ⟨j, p⟩ := z
      obtain ⟨j', p'⟩ := z'
      obtain rfl : j = j' := hi.trans hi'.symm
      rw [Subsingleton.elim p p']
    · obtain ⟨i, -, rfl⟩ := T.exists_of_boxArc h
      obtain ⟨i', -, e⟩ := T.exists_of_boxArc h'
      have hstart := T.start_pair ((TangleDiagram.pointEquiv s.length T.numCrossings).symm i.1)
      rw [e, i.2, i'.2] at hstart
      exact absurd hstart (by decide)
  next p p' _ hp := absurd hp (by omega)
  side_ne p p' _ hp := absurd hp (by omega)

/-- The marked points on the holes of the cabled diagram: `4 * m` at a crossing, `m + m` at a
box. -/
abbrev colouredSizes (m : ℕ) (c : Fin T.numCrossings ⊕ₗ T.ArcBox) : ℕ :=
  ArcDiagram.cutSizes (fun _ => 4 * m) (fun _ => m) c

theorem colouredSizes_eq (m : ℕ) (c : Fin T.numCrossings ⊕ₗ T.ArcBox) :
    T.colouredSizes m c = ArcDiagram.cutSizes (fun _ => 4) (fun _ => 1) c * m := by
  rcases c with c | j
  · rfl
  · exact (two_mul m).symm

/-- The arcs of the cable with its boxes.  In the diagram with a box of one strand on every arc,
the bottom of the box facing the end at which the arc starts, every arc becomes `m` parallel
arcs. -/
def colouredArcs (m : ℕ) :
    ArcDiagram (Fin T.numCrossings ⊕ₗ T.ArcBox) (T.colouredSizes m) (s.length * m) :=
  (ArcDiagram.cutBands T.arcs T.boxArc T.isParallel_boxArc.isCut).cable m (T.colouredSizes_eq m)

theorem isDrawable_colouredArcs (m : ℕ) : (T.colouredArcs m).IsDrawable :=
  ArcDiagram.isDrawable_cable _
    (ArcDiagram.isDrawable_cutBands T.isParallel_boxArc T.isRegions.1)

variable (R : Type) [CommRing R] (m : ℕ)

section

variable {c : ComplexShape ℤ}
  (G : Bool → HomologicalComplex (Mat_ (ShiftedDotted R (4 * m))) c)
  (C : HomologicalComplex (Mat_ (ShiftedDotted R (m + m))) c)

/-- What is put into the holes: at a crossing the grid `G` of its kind and `C` in every box. -/
noncomputable def colouredHoles :
    ∀ x, HomologicalComplex (Mat_ (ShiftedDotted R (T.colouredSizes m x))) c
  | Sum.inl x => G (T.oddOver x)
  | Sum.inr _ => C

theorem boundedAbove_colouredHoles (hG : ∀ ov, boundedAbove (G ov)) (hC : boundedAbove C) :
    ∀ x, boundedAbove (T.colouredHoles R m G C x)
  | Sum.inl x => hG (T.oddOver x)
  | Sum.inr _ => hC

/-- The complex before the global shifts, with differentials of either direction. -/
noncomputable def boxedBracketAlong (hc : StepsByOne c) (hG : ∀ ov, boundedAbove (G ov))
    (hC : boundedAbove C) : HomologicalComplex (Mat_ (ShiftedDotted R (s.length * m))) c :=
  (T.colouredArcs m).aboveComplexOp (T.isDrawable_colouredArcs m) hc
    (T.colouredHoles R m G C) (T.boundedAbove_colouredHoles R m G C hG hC)

end

variable (C : CochainComplex (Mat_ (ShiftedDotted R (m + m))) ℤ)

/-- What is put into the holes for rising differentials: the grid at a crossing and `C` in every
box. -/
noncomputable def colouredSlots :
    ∀ c, CochainComplex (Mat_ (ShiftedDotted R (T.colouredSizes m c))) ℤ :=
  T.colouredHoles R m (cabledCrossing R m) C

theorem boundedAbove_colouredSlots (hC : boundedAbove C) :
    ∀ c, boundedAbove (T.colouredSlots R m C c) :=
  T.boundedAbove_colouredHoles R m _ C (boundedAbove_cabledCrossing R m) hC

/-- The complex before the global shifts, with any complex bounded above in the boxes: every
strand is `m` parallel strands, every crossing the complex of its grid, and `C` is composed into
the band on every arc, bottom first along the orientation, and on every closed curve without
crossings. -/
noncomputable def boxedBracket (hC : boundedAbove C) :
    CochainComplex (Mat_ (ShiftedDotted R (s.length * m))) ℤ :=
  T.boxedBracketAlong R m (cabledCrossing R m) C (Or.inl rfl) (boundedAbove_cabledCrossing R m) hC

/-- `boxedBracket` shifted by `-m² n₋` in the homological and by `m² (n₊ - 2 n₋)` in the quantum
degree. -/
noncomputable def boxedTangleComplex (hC : boundedAbove C) :
    CochainComplex (Mat_ (ShiftedDotted R (s.length * m))) ℤ :=
  shiftedComplex
    (ShiftedDotted.shiftBy R (s.length * m) ((m * m : ℤ) * (T.numPositive - 2 * T.numNegative)))
    (-((m * m : ℤ) * T.numNegative)) (Or.inl rfl) (T.boxedBracket R m C hC)

/-- `boxedTangleComplex` for differentials of either direction.  When they fall, Bar-Natan's degree
`i` of a crossing is the degree `-i`. -/
noncomputable def boxedTangleComplexAlong {c : ComplexShape ℤ} (hc : StepsByOne c)
    (C : HomologicalComplex (Mat_ (ShiftedDotted R (m + m))) c) (hC : boundedAbove C) :
    HomologicalComplex (Mat_ (ShiftedDotted R (s.length * m))) c :=
  shiftedComplex
    (ShiftedDotted.shiftBy R (s.length * m) ((m * m : ℤ) * (T.numPositive - 2 * T.numNegative)))
    (c.next 0 * -((m * m : ℤ) * T.numNegative)) hc
    (T.boxedBracketAlong R m (fun ov => readAlong hc (cabledCrossing R m ov)) C hc
      (boundedAbove_readAlong_cabledCrossing R hc m) hC)

/-- With rising differentials nothing is read differently. -/
theorem boxedTangleComplexAlong_up (hc : StepsByOne (ComplexShape.up ℤ)) (hC : boundedAbove C) :
    T.boxedTangleComplexAlong R m hc C hC = T.boxedTangleComplex R m C hC := by
  have hd : (ComplexShape.up ℤ).next 0 = 1 :=
    (ComplexShape.up ℤ).next_eq' (show (ComplexShape.up ℤ).Rel 0 1 by simp)
  have key : ∀ (G : Bool → CochainComplex (Mat_ (ShiftedDotted R (4 * m))) ℤ)
      (hG : ∀ ov, boundedAbove (G ov)) (e : ℤ), G = cabledCrossing R m → e = 1 →
      shiftedComplex (ShiftedDotted.shiftBy R (s.length * m)
          ((m * m : ℤ) * (T.numPositive - 2 * T.numNegative)))
        (e * -((m * m : ℤ) * T.numNegative)) hc (T.boxedBracketAlong R m G C hc hG hC) =
        T.boxedTangleComplex R m C hC := by
    rintro _ _ _ rfl rfl
    rw [one_mul]
    rfl
  exact key _ _ _ (funext fun ov => readAlong_up hc _) hd

/-- **The coloured complex `F(T)` of an oriented tangle diagram** with the colour `m`: every strand
is replaced by `m` parallel strands, every crossing by its cabled crossing, and the `m`-th
categorified Jones–Wenzl projector is composed into the band on every arc, bottom first along the
orientation, and on every closed curve without crossings.  It lives over the crossingless tangles
with `m` ends for each end of the diagram.

Convention: objects are diagrams, as skein complexes (p.8), not any complex of flat diagrams, where F, not additive on ○ = ∅{1}⊕∅{-1}, has no meaning. Crossings cabled as pictured, p.8's shifts. One colour; one projector chosen; box per arc. 

Its differentials raise the degree and it is bounded below: the projector starts with the identity
tangle in degree `0`.  A crossing has its two smoothings in Bar-Natan's degrees `0` and `1`, and the
whole is shifted by `-m² n₋` in the homological and by `m² (n₊ - 2 n₋)` in the quantum degree, `n₊`
and `n₋` counting the positive and the negative crossings of the diagram, so that its cable, all
copies oriented alike, has `m²` times as many: each small crossing is resolved by the skein relation
of CK's page 8, shifts included.  The composition is that of complexes bounded above, so it is made
with all degrees negated.

The complex is defined for diagrams, the objects of
`BarNatan.OrientedTangleDiagram.ColouredTangleCategory`: by
`BarNatan.OrientedTangleDiagram.not_exists_additive_colouredTangleComplex` already for the colour
two no additive functor on flat diagrams and their cobordisms extends it.  Any complex homotopy
equivalent to a projector may take the place of this one, up to homotopy equivalence
(`BarNatan.OrientedTangleDiagram.nonempty_homotopyEquiv_colouredTangleComplex_of_model`).  For the
colour `1` the coloured complex is the Khovanov complex of the diagram, up to homotopy equivalence
(`BarNatan.OrientedTangleDiagram.nonempty_colouredTangleComplex_one_homotopyEquiv`), and diagrams of
one framed tangle have equivalent coloured complexes
(`BarNatan.OrientedTangleDiagram.nonempty_homotopyEquiv_colouredTangleComplex_of_eqvGen`).

See more: cooper-krushkal-categorification-jones-wenzl-projectors p.16
See more: cooper-krushkal-categorification-jones-wenzl-projectors p.8
See more: bar-natan-tangles-cobordisms p.26
See more: bar-natan-tangles-cobordisms p.24 -/
noncomputable def colouredTangleComplex :
    CochainComplex (Mat_ (ShiftedDotted R (s.length * m))) ℤ :=
  (ChainComplex.cochainComplexEquivalence _).functor.obj
    (T.boxedTangleComplexAlong R m (Or.inr rfl) (categorifiedProjector R (Or.inr rfl) m)
      (boundedAbove_categorifiedProjector R _ m))

/-- **The category `Kom_m`** of oriented tangle diagrams with the ends `s` for the colour `m`: the
objects are the diagrams, a morphism from `T` to `T'` is a chain map from the coloured complex
`F(T)` to `F(T')`, and identities and composition are those of chain maps.  An invariant of framed
tangles is an assignment whose value changes only up to homotopy equivalence in this category.

See more: cooper-krushkal-categorification-jones-wenzl-projectors p.16
See more: cooper-krushkal-categorification-jones-wenzl-projectors p.8
Convention: an object is one oriented diagram, standing for its skein complex (p.8), not any complex of flat diagrams, cabled crossings and all; one model of the projector fixed; morphisms are chain maps, as in the source's category of complexes, not homotopy classes. -/
def ColouredTangleCategory (s : List Bool) (R : Type) [CommRing R] (m : ℕ) : Type :=
  InducedCategory (CochainComplex (Mat_ (ShiftedDotted R (s.length * m))) ℤ)
    fun T : OrientedTangleDiagram s => T.colouredTangleComplex R m

/-- Morphisms, identities and composition are those of chain maps. -/
noncomputable instance ColouredTangleCategory.category {s : List Bool} {R : Type} [CommRing R]
    {m : ℕ} : Category (ColouredTangleCategory s R m) :=
  inferInstanceAs (Category (InducedCategory _ _))

/-- The functor from the category to complexes: a diagram goes to its coloured complex. -/
noncomputable def ColouredTangleCategory.forget {s : List Bool} {R : Type} [CommRing R] {m : ℕ} :
    ColouredTangleCategory s R m ⥤ CochainComplex (Mat_ (ShiftedDotted R (s.length * m))) ℤ :=
  inducedFunctor _

end OrientedTangleDiagram

end BarNatan
