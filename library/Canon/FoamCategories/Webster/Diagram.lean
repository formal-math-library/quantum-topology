import Canon.FoamCategories.Webster.Braiding
import Canon.FoamCategories.Webster.GapSkip
import Canon.Lemmas.RibbonDiagram.RowComparison
import Canon.RibbonDiagram.GraphCat
import Canon.RibbonDiagram.TangleCat

/-!
# Diagrams of coloured framed tangles

A generic projection of an oriented framed tangle is cut by horizontal lines into slices with one
crossing, one cup or one cap each. A diagram is the sequence of these slices, read from the
bottom, with the row of signed colours between any two of them. Its class is the isotopy class of
the tangle it draws in the category of coloured ribbon graphs. The rows are turned by half a turn
about the vertical axis there, so that the leftmost end becomes the rightmost one: that category
puts the first tensor factor on the left, and the braiding of the quantum group that corresponds
to the positive crossing here has its tensor factors in the opposite order. The half turn keeps
the handedness of crossings and the blackboard framing.

## Main definitions

* `FoamCat.Webster.Diagram`: diagrams of coloured framed tangles in slices.
* `FoamCat.Webster.Diagram.tangleClass`: the isotopy class that a diagram draws.
* `FoamCat.Webster.Tangle`: the isotopy classes of tangles between two rows;
  `FoamCat.Webster.Diagram.Isotopic` and `FoamCat.Webster.Diagram.Draws` compare with them.
* `FoamCat.Webster.Diagram.append`, `FoamCat.Webster.Diagram.IsColouredBy`: stacking and the
  colours of the strands.
-/

universe v u w

open CategoryTheory MonoidalCategory RibbonDiagramB

namespace FoamCat.Webster

variable {P : Type w}

/-- A diagram of an oriented framed tangle with coloured strands, in slices with one crossing,
one cup or one cap, read from the bottom. Its bottom row `r` and its top row `s` list the ends
from left to right, each with the colour of its strand and `true` where the strand runs upward.
Every oriented, coloured ribbon tangle in `ℝ² × [0, 1]` has such a diagram: up to isotopy, the
ribbon tangles that are drawn by the diagrams from `r` to `s` are all those with the ends of these
rows (`FoamCat.Webster.Diagram.exists_drawsRibbon_isotopic_iff`).

Convention: strands are numbered from 0 at the left; a row records the colour of a strand and whether it runs upward, the source's label at a downward end being the dual colour; colours form any type. 

* `nil r` has no slice.
* `positive r i T`: a positive crossing of the `i`-th and the next strand, then `T`. A crossing
  is positive when it is right-handed with both strands directed upward, whatever their
  orientations are.
* `negative r i T`: the opposite crossing of these strands, which ends in the row `r`, then `T`.
* `cup r j h T`: a cup whose two ends are at the places `j` and `j + 1` of the row `r` above it,
  which carry one colour and opposite directions, then `T`.
* `cap r j h T`: a cap on such a pair of the row `r` below it, then `T`.

The framing is that of the page. These diagrams draw the same tangles as sweeps, planar diagrams in
general position (`Published2.Links.RibbonGraph.exists_sweep_iff`).  Every such diagram draws a
ribbon tangle in space (`FoamCat.Webster.Diagram.exists_drawsRibbon`), and, when every object is
that of exactly one colour, every isotopy class of coloured tangles between two rows is drawn by one
(`FoamCat.Webster.Diagram.exists_draws`).

See more: webster-knot-invariants-higher-rep p.83 -/
inductive Diagram : {n m : ℕ} → (Fin n → P × Bool) → (Fin m → P × Bool) → Type w
  | nil {n : ℕ} (r : Fin n → P × Bool) : Diagram r r
  | positive {n m : ℕ} (r : Fin n → P × Bool) {s : Fin m → P × Bool} (i : Fin (n - 1))
      (T : Diagram (r ∘ ⇑(crossingPerm i)⁻¹) s) : Diagram r s
  | negative {n m : ℕ} (r : Fin n → P × Bool) {s : Fin m → P × Bool} (i : Fin (n - 1))
      (T : Diagram r s) : Diagram (r ∘ ⇑(crossingPerm i)⁻¹) s
  | cup {n m : ℕ} (r : Fin (n + 2) → P × Bool) {s : Fin m → P × Bool} (j : Fin (n + 1))
      (h : r j.succ = ((r j.castSucc).1, !(r j.castSucc).2)) (T : Diagram r s) :
      Diagram (r ∘ gapSkip j) s
  | cap {n m : ℕ} (r : Fin (n + 2) → P × Bool) {s : Fin m → P × Bool} (j : Fin (n + 1))
      (h : r j.succ = ((r j.castSucc).1, !(r j.castSucc).2)) (T : Diagram (r ∘ gapSkip j) s) :
      Diagram r s

namespace Diagram

/-- The diagram `T'` stacked on the diagram `T`.  It draws the composite of the tangles, by
`FoamCat.Webster.Diagram.tangleClass_append`.

See more: webster-knot-invariants-higher-rep p.83
Convention: the slices of T come first, from the bottom. -/
def append : {n m q : ℕ} → {r : Fin n → P × Bool} → {s : Fin m → P × Bool} →
    {t : Fin q → P × Bool} → Diagram r s → Diagram s t → Diagram r t
  | _, _, _, _, _, _, nil _, T' => T'
  | _, _, _, _, _, _, positive r i T, T' => positive r i (T.append T')
  | _, _, _, _, _, _, negative r i T, T' => negative r i (T.append T')
  | _, _, _, _, _, _, cup r j h T, T' => cup r j h (T.append T')
  | _, _, _, _, _, _, cap r j h T, T' => cap r j h (T.append T')

/-- Every strand of the diagram has a colour in the set `S`: all the rows between its slices
have. These are exactly the diagrams whose colours come from `S` alone, read as diagrams with all
colours (`Checks.WebsterColours.isColouredBy_iff`).

See more: webster-knot-invariants-higher-rep p.84
Convention: every strand meets some row between two slices, so these rows carry all the colours. -/
def IsColouredBy (S : Set P) : {n m : ℕ} → {r : Fin n → P × Bool} → {s : Fin m → P × Bool} →
    Diagram r s → Prop
  | _, _, _, _, nil r => ∀ a, (r a).1 ∈ S
  | _, _, _, _, positive r _ T => (∀ a, (r a).1 ∈ S) ∧ T.IsColouredBy S
  | _, _, _, _, negative r _ T => (∀ a, (r a).1 ∈ S) ∧ T.IsColouredBy S
  | _, _, _, _, cup r _ _ T => (∀ a, (r a).1 ∈ S) ∧ T.IsColouredBy S
  | _, _, _, _, cap r _ _ T => (∀ a, (r a).1 ∈ S) ∧ T.IsColouredBy S

end Diagram

section Rows

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

/-- The rebracketing of a concatenation of two rows as their juxtaposition. -/
def splitRow : ∀ L M : List (V × Bool),
    listRow (L ++ M) ⟶ (listRow L).tensor (listRow M)
  | [], M => (λ_ (listRow M)).inv
  | [a], [] => (ρ_ (FreeMonoidalCategory.of a)).inv
  | [a], b :: M => 𝟙 ((FreeMonoidalCategory.of a).tensor (listRow (b :: M)))
  | a :: b :: L, M =>
    (FreeMonoidalCategory.of a ◁ splitRow (b :: L) M) ≫
      (α_ (FreeMonoidalCategory.of a) (listRow (b :: L)) (listRow M)).inv

/-- The rebracketing of a juxtaposition of two rows as their concatenation. -/
def joinRow : ∀ L M : List (V × Bool),
    (listRow L).tensor (listRow M) ⟶ listRow (L ++ M)
  | [], M => (λ_ (listRow M)).hom
  | [a], [] => (ρ_ (FreeMonoidalCategory.of a)).hom
  | [a], b :: M => 𝟙 ((FreeMonoidalCategory.of a).tensor (listRow (b :: M)))
  | a :: b :: L, M =>
    (α_ (FreeMonoidalCategory.of a) (listRow (b :: L)) (listRow M)).hom ≫
      (FreeMonoidalCategory.of a ◁ joinRow (b :: L) M)

/-- The row of a list of signed colours, as an object of the category of ribbon graphs. -/
abbrev graphRow (L : List (V × Bool)) : GraphCat V := listRow L

/-- A graph between two rows with parallel strands on both sides of it. -/
def place (L R : List (V × Bool)) {M M' : List (V × Bool)} (f : graphRow M ⟶ graphRow M') :
    graphRow (L ++ (M ++ R)) ⟶ graphRow (L ++ (M' ++ R)) :=
  GraphCat.rebracket (splitRow L (M ++ R)) ≫
    graphRow L ◁ (GraphCat.rebracket (splitRow M R) ≫ f ▷ graphRow R ≫
      GraphCat.rebracket (joinRow M' R)) ≫
      GraphCat.rebracket (joinRow L (M' ++ R))

/-- A graph with parallel strands on both sides of it, between two rows that are concatenations
around its ends. -/
def slice {K K' L R M M' : List (V × Bool)} (f : graphRow M ⟶ graphRow M')
    (hK : K = L ++ (M ++ R)) (hK' : K' = L ++ (M' ++ R)) : graphRow K ⟶ graphRow K' :=
  eqToHom (congrArg graphRow hK) ≫ place L R f ≫ eqToHom (congrArg graphRow hK'.symm)

variable (obj : P → V) {n : ℕ}

/-- An end with the object of its colour. -/
abbrev signed (e : P × Bool) : V × Bool := (obj e.1, e.2)

/-- The ends of a row from right to left, with the objects of their colours. -/
def rowList (r : Fin n → P × Bool) : List (V × Bool) :=
  List.ofFn fun a : Fin n => signed obj (r a.rev)

/-- A row of ends as a row of the category of ribbon graphs, turned by half a turn about the
vertical axis.

Convention: the ends are listed from right to left and bracketed to the right, a single end alone and no end as the empty row. -/
def rowObj (r : Fin n → P × Bool) : GraphCat V := graphRow (rowList obj r)

omit [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] in
/-- A row around two neighbours. -/
theorem rowList_eq_append (r : Fin n → P × Bool) (p : ℕ) (a b : Fin n)
    (ha : (a : ℕ) + p + 1 = n) (hb : (b : ℕ) + p + 2 = n) :
    rowList obj r = (rowList obj r).take p ++
      ([signed obj (r a), signed obj (r b)] ++ (rowList obj r).drop (p + 2)) := by
  have hlen : (rowList obj r).length = n := List.length_ofFn
  have h : ∀ (c : ℕ) (hc : c < (rowList obj r).length) (x : Fin n), (x : ℕ) + c + 1 = n →
      (rowList obj r)[c] = signed obj (r x) := fun c hc x hx => by
    simp only [rowList, List.getElem_ofFn]
    congr 2
    ext
    simp only [Fin.val_rev]
    omega
  conv_lhs => rw [← List.take_append_drop p (rowList obj r),
    List.drop_eq_getElem_cons (show p < (rowList obj r).length by omega),
    List.drop_eq_getElem_cons (show p + 1 < (rowList obj r).length by omega),
    h p (by omega) a (by omega), h (p + 1) (by omega) b (by omega)]
  rfl

omit [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] in
/-- A crossing changes two neighbours of a row. -/
theorem rowList_crossingPerm (r : Fin n → P × Bool) (i : Fin (n - 1)) :
    rowList obj (r ∘ ⇑(crossingPerm i)⁻¹) = (rowList obj r).take (n - 2 - i) ++
      ([signed obj (r (KLRAlgebra.lo i)), signed obj (r (KLRAlgebra.hi i))] ++
        (rowList obj r).drop (n - 2 - i + 2)) := by
  have hi := i.isLt
  have h1 : (crossingPerm i)⁻¹ = crossingPerm i := Equiv.swap_inv _ _
  rw [h1]
  refine List.ext_getElem (by simp [rowList]; omega) fun c h h' => ?_
  simp only [rowList, List.length_ofFn] at h
  simp only [rowList, List.getElem_append, List.length_take, List.length_ofFn,
    List.getElem_take, List.getElem_ofFn, List.getElem_drop, Function.comp_apply,
    List.length_cons, List.length_nil]
  have hlo : (KLRAlgebra.lo i : ℕ) = i := rfl
  have hhi : (KLRAlgebra.hi i : ℕ) = i + 1 := rfl
  have key : ∀ d : ℕ, (hd : d < n) →
      crossingPerm i (Fin.rev ⟨d, hd⟩) = if d = n - 2 - i then KLRAlgebra.lo i
        else if d = n - 2 - i + 1 then KLRAlgebra.hi i else Fin.rev ⟨d, hd⟩ := fun d hd => by
    rw [Equiv.swap_apply_def]
    split_ifs <;> simp only [Fin.ext_iff, Fin.val_rev] at * <;> omega
  rw [key c h]
  split_ifs
  all_goals first
    | omega
    | simp [show c - min (n - 2 - (i : ℕ)) n = 0 by omega]
    | simp [show c - min (n - 2 - (i : ℕ)) n = 1 by omega]
    | (congr 3; simp only [Fin.ext_iff]; omega)

omit [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] in
/-- Leaving out two neighbours of a row. -/
theorem rowList_gapSkip (r : Fin (n + 2) → P × Bool) (j : Fin (n + 1)) :
    rowList obj (r ∘ gapSkip j) =
      (rowList obj r).take (n - j) ++ (rowList obj r).drop (n - j + 2) := by
  have hj := j.isLt
  refine List.ext_getElem (by simp [rowList]; omega) fun c h h' => ?_
  simp only [rowList, List.length_ofFn] at h
  simp only [rowList, List.getElem_append, List.length_take, List.length_ofFn,
    List.getElem_take, List.getElem_ofFn, List.getElem_drop, Function.comp_apply]
  split_ifs with h2 <;>
    (congr 2; ext; rw [gapSkip_val]; simp only [Fin.val_rev]; split_ifs <;> omega)

/-- The cup with ends `(c, !b)` and `(c, b)`, in this order. -/
def cupClass (c : V) : (b : Bool) → (graphRow [] ⟶ graphRow [(c, !b), (c, b)])
  | false => GraphCat.homMk (RibbonDiagramB.cup c)
  | true => GraphCat.homMk ((RibbonDiagramB.cup c).comp
      ((RibbonDiagramB.crossingInv (.of (c, false)) (.of (c, true))).comp
        ((RibbonDiagramB.id (.of (c, false))).tensor (RibbonDiagramB.twistInv (.of (c, true))))))

/-- The cap with ends `(c, !b)` and `(c, b)`, in this order. -/
def capClass (c : V) : (b : Bool) → (graphRow [(c, !b), (c, b)] ⟶ graphRow [])
  | true => GraphCat.homMk (RibbonDiagramB.cap c)
  | false => GraphCat.homMk (((RibbonDiagramB.twist (.of (c, true))).tensor
      (RibbonDiagramB.id (.of (c, false)))).comp
        ((RibbonDiagramB.crossing (.of (c, true)) (.of (c, false))).comp (RibbonDiagramB.cap c)))

namespace Diagram

/-- The isotopy class of the tangle that a diagram draws, with the colours sent to objects by
`obj`, in the category of coloured ribbon graphs. The ribbon tangle in space that the diagram draws
has this class (`FoamCat.Webster.Diagram.DrawsRibbon.reads`), and, if `obj` is injective, diagrams
have the same class exactly when their tangles are isotopic
(`FoamCat.Webster.Diagram.isotopic_iff_isotopic_ribbonTangle`). Each slice becomes a crossing, a cup
or a cap beside parallel strands, after the half turn about the vertical axis: a positive crossing
with ends `x` and `y` at the bottom becomes the positive crossing with `y` on the left. The cup or
cap of an arc that is directed against the elementary one is that one followed by a crossing and a
full twist which undoes its curl.

This is the tangle that the source composes of elementary tangles. The functor that it then attaches
to them is another notion, `IsDiagramFunctor`.

See more: webster-knot-invariants-higher-rep p.83
Convention: this is the tangle T of the source, composed of its elementary tangles, and not the functor Φ(T), which is IsDiagramFunctor; rows of ribbon graphs list the ends from right to left, as the braiding of the tangle calculus has tensor factors in the opposite order to the source's. -/
def tangleClass : {n m : ℕ} → {r : Fin n → P × Bool} → {s : Fin m → P × Bool} →
    Diagram r s → (rowObj obj r ⟶ rowObj obj s)
  | _, _, _, _, nil _ => 𝟙 _
  | n, _, _, _, positive r i T =>
    slice (M := [signed obj (r (KLRAlgebra.hi i)), signed obj (r (KLRAlgebra.lo i))])
        (M' := [signed obj (r (KLRAlgebra.lo i)), signed obj (r (KLRAlgebra.hi i))])
        (GraphCat.homMk (RibbonDiagramB.crossing (.of (signed obj (r (KLRAlgebra.hi i))))
          (.of (signed obj (r (KLRAlgebra.lo i))))))
        (rowList_eq_append obj r (n - 2 - i) _ _ (by have := i.isLt; show (i : ℕ) + 1 + (n - 2 - i) + 1 = n; omega)
          (by have := i.isLt; show (i : ℕ) + (n - 2 - i) + 2 = n; omega))
        (rowList_crossingPerm obj r i) ≫ T.tangleClass
  | n, _, _, _, negative r i T =>
    slice (M := [signed obj (r (KLRAlgebra.lo i)), signed obj (r (KLRAlgebra.hi i))])
        (M' := [signed obj (r (KLRAlgebra.hi i)), signed obj (r (KLRAlgebra.lo i))])
        (GraphCat.homMk (RibbonDiagramB.crossingInv (.of (signed obj (r (KLRAlgebra.hi i))))
          (.of (signed obj (r (KLRAlgebra.lo i))))))
        (rowList_crossingPerm obj r i)
        (rowList_eq_append obj r (n - 2 - i) _ _ (by have := i.isLt; show (i : ℕ) + 1 + (n - 2 - i) + 1 = n; omega)
          (by have := i.isLt; show (i : ℕ) + (n - 2 - i) + 2 = n; omega)) ≫ T.tangleClass
  | _, _, _, _, cup (n := n) r j h T =>
    slice (cupClass (obj (r j.castSucc).1) (r j.castSucc).2)
        (rowList_gapSkip obj r j)
        ((rowList_eq_append obj r (n - j) j.succ j.castSucc (by have := j.isLt; simp; omega)
          (by have := j.isLt; simp; omega)).trans (by rw [h])) ≫ T.tangleClass
  | _, _, _, _, cap (n := n) r j h T =>
    slice (capClass (obj (r j.castSucc).1) (r j.castSucc).2)
        ((rowList_eq_append obj r (n - j) j.succ j.castSucc (by have := j.isLt; simp; omega)
          (by have := j.isLt; simp; omega)).trans (by rw [h]))
        (rowList_gapSkip obj r j) ≫ T.tangleClass

end Diagram

variable {m : ℕ}

/-- Two diagrams between the same rows draw isotopic coloured framed tangles: their classes in
ribbon graphs are equal. For one-to-one `obj` this holds exactly when the oriented, coloured ribbon
tangles in `ℝ² × [0, 1]` that the diagrams draw are ambient isotopic: a smooth motion of space,
fixed near the two levels, takes one to the other with its colours, directions and sides
(`FoamCat.Webster.Diagram.isotopic_iff_isotopic_ribbonTangle`).
`FoamCat.Webster.Diagram.exists_isotopic_iff_isotopic` gives these ribbon tangles slice by slice.

See more: webster-knot-invariants-higher-rep p.83
See more: webster-knot-invariants-higher-rep p.85
Convention: obj only reads colours as objects and is meant one-to-one, all such giving one relation; other obj forget colours, a default outside the domain; isotopy of the labelled tangles of p.83: fixing ends, keeping framing, orientations and colours, by generators and relations of coloured ribbon graphs. -/
def Diagram.Isotopic {r : Fin n → P × Bool} {s : Fin m → P × Bool} (T T' : Diagram r s) : Prop :=
  T.tangleClass obj = T'.tangleClass obj

/-- A coloured, oriented, framed tangle from the row `r` at the bottom to the row `s` at the top:
an isotopy class of ribbon graphs without coupons between the two rows. These classes are the same
as the ambient isotopy classes of the oriented, coloured ribbon tangles in `ℝ² × [0, 1]` with these
ends, composed by stacking (`FoamCat.Webster.exists_isotopyClasses_equiv_tangle`). A ribbon tangle
consists of disjoint, smoothly embedded bands and annuli, and an ambient isotopy is a smooth motion
of space that is fixed near the two levels. Closed components may have any object as colour.

See more: webster-knot-invariants-higher-rep p.83
Convention: colours are read as objects by obj, the rows turned by half a turn as for tangleClass; isotopy is that of the generators and relations of coloured ribbon graphs. -/
def Tangle (r : Fin n → P × Bool) (s : Fin m → P × Bool) : Type _ :=
  {f : rowObj obj r ⟶ rowObj obj s // GraphCat.tangles V f}

/-- The diagram draws the tangle. This is the isotopy class of the ribbon tangle that the diagram
draws in space (`FoamCat.Webster.exists_isotopyClasses_equiv_tangle`).

See more: webster-knot-invariants-higher-rep p.83 -/
def Diagram.Draws {r : Fin n → P × Bool} {s : Fin m → P × Bool} (T : Diagram r s)
    (f : Tangle obj r s) : Prop :=
  T.tangleClass obj = f.1

end Rows

end FoamCat.Webster
