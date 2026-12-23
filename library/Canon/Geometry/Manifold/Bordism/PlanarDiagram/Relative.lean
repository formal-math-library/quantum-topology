import Canon.Geometry.Manifold.Bordism.PlanarDiagram.Twist
import Canon.CategoryTheory.Bicategory.Monoidal.Semistrict
import Mathlib.Combinatorics.Quiver.Path
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Framed linear diagrams and relative framed planar diagrams

A framed linear diagram is a combinatorial description of a framed 1-bordism between two words of
signed points, and a relative framed planar diagram describes a framed 2-bordism between two such
1-bordisms by its graphic in the square `I²`.

## Main definitions

* `GenericMap.LinearEvent`, `GenericMap.FramedLinearDiagram`: linear diagrams, as sequences of
  events at points of the unit interval.
* `GenericMap.FramedPlanarData`: a planar diagram with a twist graphic, ordered sheets and labels.
* `GenericMap.RelativeFramedPlanarDiagram`: framed planar data between two framed linear diagrams.
-/

open Set CategoryTheory Bicategory
open scoped Manifold ContDiff Topology

noncomputable section

namespace GenericMap

/-- A finite sequence of signs: the positive and negative sheets over a chamber, from the first to
the last, or a tensor product of positively and negatively framed points. -/
abbrev SheetWord : Type := List ℤˣ

/-- An event of a framed linear diagram between the sheets `l` on its left and `r` on its right: a
point of the chambering set with a bijection of the sheets that keeps the signs; a left elbow, on
whose right a positive and a negative sheet are added next to each other; a right elbow, on whose
right a negative and a positive sheet next to each other are gone; or a twist of one sheet. -/
inductive LinearEvent : List ℤˣ → List ℤˣ → Type
  | chamber {l r : List ℤˣ} (σ : Fin l.length ≃ Fin r.length) (h : ∀ i, r.get (σ i) = l.get i) :
      LinearEvent l r
  | leftElbow (u v : List ℤˣ) : LinearEvent (u ++ v) (u ++ (1 :: -1 :: v))
  | rightElbow (u v : List ℤˣ) : LinearEvent (u ++ (-1 :: 1 :: v)) (u ++ v)
  | twist (l : List ℤˣ) (i : Fin l.length) (inverted : Bool) : LinearEvent l l

/-- The three kinds of events: chambering points, critical points and twists. -/
inductive LinearEventKind
  | chambering
  | critical
  | twist

/-- The kind of an event; both elbows are critical points. -/
def LinearEvent.kind {l r : List ℤˣ} : LinearEvent l r → LinearEventKind
  | .chamber .. => .chambering
  | .leftElbow .. | .rightElbow .. => .critical
  | .twist .. => .twist

instance : Quiver SheetWord := ⟨LinearEvent⟩

/-- The kinds of the events of a path, from the first to the last. -/
def pathKinds {a : SheetWord} : {b : SheetWord} → Quiver.Path a b → List LinearEventKind
  | _, .nil => []
  | _, .cons p e => pathKinds p ++ [LinearEvent.kind e]

/-- The events of a path, from the first to the last. -/
def pathEvents {a : SheetWord} : {b : SheetWord} → Quiver.Path a b →
    List (Σ l r : SheetWord, LinearEvent l r)
  | _, .nil => []
  | _, .cons p e => pathEvents p ++ [⟨_, _, e⟩]

/-- A framed linear diagram from the word `a` to the word `b`: a sequence of events that leads from
`a` to `b`, placed from left to right at points of the open unit interval. -/
structure FramedLinearDiagram (a b : SheetWord) where
  path : Quiver.Path a b
  pos : Fin path.length → ℝ
  strictMono : StrictMono pos
  mem_Ioo : ∀ j, pos j ∈ Ioo 0 1

namespace FramedLinearDiagram

variable {a b : SheetWord}

/-- The points of the diagram at which an event of the kind `κ` lies. -/
def eventSet (L : FramedLinearDiagram a b) (κ : LinearEventKind) : Set ℝ :=
  {x | ∃ j, L.pos j = x ∧ (pathKinds L.path)[j.1]? = some κ}

/-- The signed sheets over the point `x` of the interval, for `x` not the place of an event. -/
def wordAt (L : FramedLinearDiagram a b) (x : ℝ) : List ℤˣ :=
  (L.path.toList.reverse ++ [b]).getD {j | L.pos j < x}.toFinset.card b

/-- The linear diagram with the events of `p` at evenly spaced points. -/
def ofPath (p : Quiver.Path a b) : FramedLinearDiagram a b where
  path := p
  pos j := ((j : ℕ) + 1 : ℝ) / (p.length + 1)
  strictMono i j h := by dsimp only; gcongr; exact_mod_cast h
  mem_Ioo j := ⟨by positivity, (div_lt_one (by positivity)).2 (by have := j.2; norm_cast; omega)⟩

end FramedLinearDiagram

/-- The map `e` of ordered finite sets keeps the order and leaves out exactly the places `k` and
`k + 1`: the places below `k` stay, and the others move up by two. -/
def IsFoldShift {S S' : Type} {n n' : ℕ} (o : S ≃ Fin n) (o' : S' ≃ Fin n') (e : S → S')
    (k : ℕ) : Prop :=
  ∀ s, (o' (e s) : ℕ) = if (o s : ℕ) < k then (o s : ℕ) else (o s : ℕ) + 2

/-- The data of a relative framed planar diagram, without the two linear diagrams on its boundary:
an oriented planar diagram of the square with a twist graphic and with a special edge at each Morse
point, in which

* the sheets over each chamber are ordered. At a fold arc the two sheets folded together are
  neighbours, the first one being positive if the fold arc has them on its right (a left elbow) and
  negative if it has them on its left (a right elbow), and the order of the others is kept; at the
  special edge of a Morse point the two sheets folded together there change places;
* each arc of the twist graphic is straightforward or inverted, and lies on one sheet over each
  region that it meets. The sheet and the label are kept at interchanges with folds, two arcs that
  cross lie on different sheets, at a twist birth or death two arcs with different labels meet on
  the same sheet, and at a crossing point two arcs with different labels meet on the two sheets
  folded together. The arc at a Morse point lies on the positive one of the two sheets folded
  together there; it is straightforward at a cup and at an inverted cap, and inverted at a cap and
  at an inverted cup. The order of the arcs, the twist arc and the special edge at a Morse point
  from left to right is that of `morse_position`.

The source's chambering graph, in which one edge leaves each Morse point, is stored in two parts:
`chambering`, which avoids the Morse points, and the first piece `stem p` of the edge at each Morse
point `p`, up to a vertex of `chambering`. Where the edge is cut is a choice without meaning, like
that of the charts.

See more: pstragowski-dualizable-objects-bicategories p.111, pstragowski-dualizable-objects-bicategories p.110, pstragowski-dualizable-objects-bicategories p.78, pstragowski-dualizable-objects-bicategories p.103
Convention: a Morse point of index `(1, 1)`, `(1, -1)`, `(-1, 1)` or `(-1, -1)` is a cup, inverted cup, inverted cap or cap, with the labels of p.78 (the exponents in Figure 43, p.103, are the opposite ones). As Figure 49 is only a picture, `morse_position` is read off Figure 43. -/
structure FramedPlanarData extends OrientedPlanarDiagram (Icc 0 1) where
  /-- The twist graphic. -/
  twist : ComplementaryLemmas.TwistGraphic graphic
  /-- The first piece of the special edge at each Morse point. -/
  stem : graphic.morse → Set (Fin 2 → ℝ)
  isTwistAdapted : toPlanarDiagram.IsTwistAdapted twist stem
  /-- The order of the sheets over each chamber in a region of a chart. -/
  order : ∀ i r, ConnectedComponents ↥(toPlanarDiagram.regionSet i r \ chambering.wall stem) →
    toPlanarDiagram.RegionSheets i r ≃ Fin (Nat.card (toPlanarDiagram.RegionSheets i r))
  order_glue : ∀ i j y (h : y ∈ (cover i ∩ cover j) \ graphic.locus)
    (hy : y ∉ chambering.wall stem) s,
    (order j (.mk ⟨y, h.1.2, h.2⟩) (.mk ⟨y, ⟨_, rfl⟩, hy⟩)
      (sheetData.glue i j (.mk ⟨y, h⟩) s) : ℕ) =
      order i (.mk ⟨y, h.1.1, h.2⟩) (.mk ⟨y, ⟨_, rfl⟩, hy⟩) s
  order_fold : ∀ i c p (hp : p ∈ cover i ∩ graphic.smoothFold c), p ∉ chambering.wall stem →
    ∀ r r' (e : toPlanarDiagram.RegionSheets i r → toPlanarDiagram.RegionSheets i r'),
    (sheetData.loc i).IsInclAt (sheetData.arcs.wall i c (.mk ⟨p, hp⟩)) e →
    ∀ C C', IsSideAt C p (-graphic.foldIndex c) → IsSideAt C' p (graphic.foldIndex c) →
      ∃ k, IsFoldShift (order i r C) (order i r' C') e k ∧
        ∀ t, (order i r' C' t : ℕ) = k → sign i _ t = graphic.foldIndex c
  order_special : ∀ p : graphic.morse, ∀ᶠ q in 𝓝[stem p \ {p.1}] p.1, ∀ i r, p.1 ∈ cover i →
    ∀ C C', IsSideAt C q (-1) → IsSideAt C' q 1 →
      (∃ t, toPlanarDiagram.IsFoldedNear i r t p) ∧
      (∀ s, ¬ toPlanarDiagram.IsFoldedNear i r s p → order i r C' s = order i r C s) ∧
      ∀ t t', toPlanarDiagram.IsFoldedNear i r t p → toPlanarDiagram.IsFoldedNear i r t' p →
        t ≠ t' → order i r C' t = order i r C t'
  /-- The arcs of the twist graphic whose normal direction points to the left. -/
  inverted : twist.Arc → Bool
  /-- The sheet on which an arc of the twist graphic lies over a region of a chart. -/
  twistSheet : ∀ a i r, ConnectedComponents ↥(toPlanarDiagram.regionSet i r ∩ twist.arc a) →
    toPlanarDiagram.RegionSheets i r
  twistSheet_glue : ∀ a i j y (h : y ∈ (cover i ∩ cover j) \ graphic.locus) (hy : y ∈ twist.arc a),
    sheetData.glue i j (.mk ⟨y, h⟩)
        (twistSheet a i (.mk ⟨y, h.1.1, h.2⟩) (.mk ⟨y, ⟨_, rfl⟩, hy⟩)) =
      twistSheet a j (.mk ⟨y, h.1.2, h.2⟩) (.mk ⟨y, ⟨_, rfl⟩, hy⟩)
  twistSheet_fold : ∀ a i c p (hp : p ∈ cover i ∩ graphic.smoothFold c), p ∈ twist.arc a →
    ∀ r r' (e : toPlanarDiagram.RegionSheets i r → toPlanarDiagram.RegionSheets i r'),
    (sheetData.loc i).IsInclAt (sheetData.arcs.wall i c (.mk ⟨p, hp⟩)) e →
    ∀ᶠ y in 𝓝 p, ∀ᶠ y' in 𝓝 p, ∀ (h : y ∈ toPlanarDiagram.regionSet i r ∩ twist.arc a)
      (h' : y' ∈ toPlanarDiagram.regionSet i r' ∩ twist.arc a),
      e (twistSheet a i r (.mk ⟨y, h⟩)) = twistSheet a i r' (.mk ⟨y', h'⟩)
  twistSheet_arc : ∀ a b, a ≠ b → ∀ i r y (ha : y ∈ toPlanarDiagram.regionSet i r ∩ twist.arc a)
    (hb : y ∈ toPlanarDiagram.regionSet i r ∩ twist.arc b),
    twistSheet a i r (.mk ⟨y, ha⟩) ≠ twistSheet b i r (.mk ⟨y, hb⟩)
  twistSheet_turn : ∀ a b, a ≠ b → ∀ p ∈ twist.turn, p ∈ closure (twist.arc a) →
    p ∈ closure (twist.arc b) → inverted a ≠ inverted b ∧ ∀ i r, p ∈ cover i →
      ∀ᶠ y in 𝓝 p, ∀ᶠ y' in 𝓝 p, ∀ (h : y ∈ toPlanarDiagram.regionSet i r ∩ twist.arc a)
        (h' : y' ∈ toPlanarDiagram.regionSet i r ∩ twist.arc b),
        twistSheet a i r (.mk ⟨y, h⟩) = twistSheet b i r (.mk ⟨y', h'⟩)
  twistSheet_crossing : ∀ a b, a ≠ b → ∀ p ∈ twist.crossing, p ∈ closure (twist.arc a) →
    p ∈ closure (twist.arc b) → inverted a ≠ inverted b ∧ ∀ i r, p ∈ cover i →
      ∀ᶠ y in 𝓝 p, ∀ᶠ y' in 𝓝 p, ∀ (h : y ∈ toPlanarDiagram.regionSet i r ∩ twist.arc a)
        (h' : y' ∈ toPlanarDiagram.regionSet i r ∩ twist.arc b),
        toPlanarDiagram.IsFoldedAt i r (twistSheet a i r (.mk ⟨y, h⟩)) p ∧
          twistSheet a i r (.mk ⟨y, h⟩) ≠ twistSheet b i r (.mk ⟨y', h'⟩)
  twistSheet_morse : ∀ (p : graphic.morse) a, p.1 ∈ closure (twist.arc a) →
    (inverted a = true ↔ (graphic.morseIndex p).2 = -1) ∧ ∀ i r, p.1 ∈ cover i →
      ∀ᶠ y in 𝓝 p.1, ∀ h : y ∈ toPlanarDiagram.regionSet i r ∩ twist.arc a,
        sign i _ (twistSheet a i r (.mk ⟨y, h⟩)) = 1 ∧
          toPlanarDiagram.IsFoldedNear i r (twistSheet a i r (.mk ⟨y, h⟩)) p
  /-- At a Morse point the twist arc is on the left of the special edge exactly if it is inverted,
  and at a saddle it lies between the two fold arcs and the special edge. -/
  morse_position : ∀ (p : graphic.morse) a, p.1 ∈ closure (twist.arc a) →
    ∃ U ∈ 𝓝 p.1, ∀ y ∈ twist.arc a ∩ U,
      (∀ z ∈ stem p, z 1 = y 1 → (y 0 < z 0 ↔ inverted a = true)) ∧
      ((graphic.morseIndex p).1 ≠ (graphic.morseIndex p).2 → ∀ z ∈ graphic.locus ∩ U, z 1 = y 1 →
        (z 0 < y 0 ↔ inverted a = true))

namespace FramedPlanarData

variable (D : FramedPlanarData)

/-- The signs of the sheets over a chamber, in their order. -/
def chamberWord (i : D.ι) (r : ConnectedComponents ↥(D.cover i \ D.graphic.locus))
    (C : ConnectedComponents ↥(D.regionSet i r \ D.chambering.wall D.stem)) : SheetWord :=
  List.ofFn fun k => D.sign i _ ((D.order i r C).symm k)

/-- The event `ev` of a linear diagram is the one that the planar diagram shows at the point `p`,
read from left to right: the bijection of a chambering point is the change of the order of the
sheets, the place of an elbow is that of the two sheets folded together, and a twist has the label
and the sheet of the twist arc. -/
def IsEventAt (p : Fin 2 → ℝ) {l r : List ℤˣ} (ev : LinearEvent l r) : Prop :=
  match ev with
  | .chamber σ _ => ∃ i s C C', IsSideAt C p (-1) ∧ IsSideAt C' p 1 ∧ ∀ t (m : Fin _),
      (m : ℕ) = D.order i s C t → (σ m : ℕ) = D.order i s C' t
  | .leftElbow u _ => ∃ i c, ∃ hp : p ∈ D.cover i ∩ D.graphic.smoothFold c, ∃ s s',
      ∃ e : D.RegionSheets i s → D.RegionSheets i s',
      (D.sheetData.loc i).IsInclAt (D.sheetData.arcs.wall i c (.mk ⟨p, hp⟩)) e ∧
      ∃ C C', IsSideAt C p (-1) ∧ IsSideAt C' p 1 ∧
        IsFoldShift (D.order i s C) (D.order i s' C') e u.length
  | .rightElbow u _ => ∃ i c, ∃ hp : p ∈ D.cover i ∩ D.graphic.smoothFold c, ∃ s s',
      ∃ e : D.RegionSheets i s → D.RegionSheets i s',
      (D.sheetData.loc i).IsInclAt (D.sheetData.arcs.wall i c (.mk ⟨p, hp⟩)) e ∧
      ∃ C C', IsSideAt C p 1 ∧ IsSideAt C' p (-1) ∧
        IsFoldShift (D.order i s C) (D.order i s' C') e u.length
  | .twist _ k inv => ∃ a i s, ∃ (h : p ∈ D.regionSet i s ∩ D.twist.arc a)
      (h' : p ∉ D.chambering.wall D.stem), D.inverted a = inv ∧
        D.order i s (.mk ⟨p, h.1, h'⟩) (D.twistSheet a i s (.mk ⟨p, h⟩)) = (k : ℕ)

end FramedPlanarData

/-- The linear diagram `L` is the restriction of the planar diagram `D` to the horizontal line at
the height `t`. -/
def FramedLinearDiagram.IsSliceOf {a b : SheetWord} (L : FramedLinearDiagram a b)
    (D : FramedPlanarData) (t : ℝ) : Prop :=
  L.eventSet .critical = {x | ![x, t] ∈ D.graphic.locus} ∧
  L.eventSet .chambering = {x | ![x, t] ∈ D.chambering.wall D.stem} ∧
  L.eventSet .twist = {x | ![x, t] ∈ D.twist.locus} ∧
  (∀ x ∈ Ioo (0 : ℝ) 1, x ∉ range L.pos → ∀ i r
    (h : ![x, t] ∈ D.regionSet i r \ D.chambering.wall D.stem),
    D.chamberWord i r (.mk ⟨_, h⟩) = L.wordAt x) ∧
  ∀ (j : Fin L.path.length) l r ev, (pathEvents L.path)[j.1]? = some ⟨l, r, ev⟩ →
    D.IsEventAt ![L.pos j, t] ev

/-- A relative framed planar diagram between framed linear diagrams from the word `a` to the word
`b`: framed planar data in the square, with its restrictions to the top (`source`) and to the bottom
(`target`). It describes a framed 2-bordism between the framed 1-bordisms of these two diagrams.

See more: pstragowski-dualizable-objects-bicategories p.111
Convention: the second coordinate is the height, the top of the square being at height 1. -/
structure RelativeFramedPlanarDiagram (a b : SheetWord) extends FramedPlanarData where
  (source target : FramedLinearDiagram a b)
  isSliceOf_source : source.IsSliceOf toFramedPlanarData 1
  isSliceOf_target : target.IsSliceOf toFramedPlanarData 0

end GenericMap

namespace Manifold

def IsSufficientlyGenericFraming {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {w : Type*} [TopologicalSpace w]
    [ChartedSpace H w] (f : w → ℝ) (v : w → Matrix.specialOrthogonalGroup (Fin 2) ℝ)
    (γ : Set ℝ) : Prop :=
  (∀ x, (v x : Matrix (Fin 2) (Fin 2) ℝ) = -1 →
    mfderiv I 𝓘(ℝ) (fun y => (v y : Matrix (Fin 2) (Fin 2) ℝ) 1 0) x ≠ 0) ∧
  InjOn f {x | (v x : Matrix (Fin 2) (Fin 2) ℝ) = -1} ∧
  Disjoint (f '' {x | (v x : Matrix (Fin 2) (Fin 2) ℝ) = -1}) (f '' criticalSet I 𝓘(ℝ) f ∪ γ)

end Manifold

namespace Bordism

inductive FullyDualGen : List ℤˣ → List ℤˣ → Type
  | ev : FullyDualGen [1, -1] []
  | coev : FullyDualGen [] [-1, 1]
  | serre : FullyDualGen [1] [1]
  | serreInv : FullyDualGen [1] [1]

inductive FramedBordismGen : List ℤˣ → List ℤˣ → Type
  | ofFullyDual {x y : List ℤˣ} : FullyDualGen x y → FramedBordismGen x y
  | serreNeg : FramedBordismGen [-1] [-1]
  | serreNegInv : FramedBordismGen [-1] [-1]

inductive FullyDualStep : List ℤˣ → List ℤˣ → Type
  | whisker (u w : List ℤˣ) {x y : List ℤˣ} (g : FullyDualGen x y) :
      FullyDualStep (u ++ x ++ w) (u ++ y ++ w)

def FullyDualWord : Type := List ℤˣ

instance : Quiver FullyDualWord := ⟨FullyDualStep⟩

def FullyDualStep.hom {x y : List ℤˣ} (s : FullyDualStep x y) : @Quiver.Hom FullyDualWord _ x y :=
  s

def conjugateByDuality (g : FullyDualGen [1] [1]) : Quiver.Path (V := FullyDualWord) [-1] [-1] :=
  ((Quiver.Path.nil.cons (FullyDualStep.whisker [] [-1] .coev).hom).cons
    (FullyDualStep.whisker [-1] [-1] g).hom).cons (FullyDualStep.whisker [-1] [] .ev).hom

def FramedBordismGen.toFullyDual : {x y : List ℤˣ} → FramedBordismGen x y →
    Quiver.Path (V := FullyDualWord) x y
  | _, _, .ofFullyDual .ev => (FullyDualStep.whisker [] [] .ev).hom.toPath
  | _, _, .ofFullyDual .coev => (FullyDualStep.whisker [] [] .coev).hom.toPath
  | _, _, .ofFullyDual .serre => (FullyDualStep.whisker [] [] .serre).hom.toPath
  | _, _, .ofFullyDual .serreInv => (FullyDualStep.whisker [] [] .serreInv).hom.toPath
  | _, _, .serreNeg => conjugateByDuality .serreInv
  | _, _, .serreNegInv => conjugateByDuality .serre

end Bordism
