/-
Diagrams of coloured G-graphs in the strip, their isotopy and their values.
-/
import Canon.Lemmas.TensorCat.GradingDual
import Canon.Lemmas.TensorCat.PivotalFunctorDual
import Canon.Lemmas.TensorCat.PivotalTrace
import Canon.RibbonDiagram.Basic
import Canon.TensorCat.GCrossed

/-!
# Diagrams of coloured `G`-graphs in the strip

A `G`-graph is a ribbon graph with a homotopy class of maps from its complement to a pointed space
whose fundamental group is `G`.  A braided `G`-crossed category colours it: an arc or a coupon has
one colour for each of its tracks, the classes of paths off the graph that lead to it from a base
point.  The coloured `G`-graphs in the strip `ℝ² × [0,1]` are given here by diagrams, as the
coloured ribbon graphs are by `RibbonDiagramB`.

The base point lies far in front of the picture.  From there a straight track leads to every piece
of the graph in sight, and the colours of a diagram are those of the straight tracks.  Where an arc
passes behind another one, the straight tracks of its two parts differ by a loop round the arc in
front, so the group acts on the colour.

## Main definitions

* `FurtherTheory.GraphHQFT.GraphDiagram`: diagrams of coloured `G`-graphs.
* `FurtherTheory.GraphHQFT.GraphDiagram.Isotopic`: two diagrams give isotopic graphs.
* `FurtherTheory.GraphHQFT.GraphDiagram.eval`: the morphism that a diagram gives.
-/

open CategoryTheory MonoidalCategory TensorCat
open RibbonDiagramB (dualRow)

universe w w' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] (S : BraidedGCrossed k G C)

/-- The colour of an arc along a straight track, by a system of tracks: an element `a` of `G` and an
object `U` of a degree `d`.  One track `γ` of the arc is chosen and has the colour `U`; the straight
track is `α γ` for a detour `α` with element `a`, and has the colour `T_a U`. -/
def Colour : Type (max w' u) :=
  G × Σ d : G, (S.grading.component d).FullSubcategory

/-- A row of signed colours with a bracketing, as for `RibbonDiagramB`: the ends of a graph on one
boundary line of the strip.  The sign `false` stands for the dual. -/
abbrev Row : Type (max w' u) :=
  FreeMonoidalCategory (Colour S × Bool)

variable {S}

namespace Colour

/-- The colour along the track that begins with a further detour, of element `g`. -/
def move (g : G) (V : Colour S) : Colour S :=
  (g * V.1, V.2)

/-- The object `T_a U` of a colour. -/
def obj (V : Colour S) : C :=
  (S.action.F V.1).obj V.2.2.obj

/-- The degree `a d a⁻¹` of a colour. -/
def degree (V : Colour S) : G :=
  V.1 * V.2.1 * V.1⁻¹

/-- The object of a colour has its degree. -/
theorem component_obj (V : Colour S) : S.grading.component V.degree V.obj :=
  S.map_component V.1 V.2.1 V.2.2.obj V.2.2.property

/-- Two further detours are one. -/
theorem move_move (g h : G) (V : Colour S) : (V.move h).move g = V.move (g * h) :=
  congrArg (fun a : G => ((a, V.2) : Colour S)) (mul_assoc g h V.1).symm

/-- A further detour conjugates the degree of a colour. -/
theorem degree_move (g : G) (V : Colour S) : (V.move g).degree = g * V.degree * g⁻¹ := by
  simp [degree, move, mul_assoc]

/-- A colour keeps its degree where its own degree acts on it. -/
theorem degree_move_degree (V : Colour S) : (V.move V.degree).degree = V.degree := by
  simp [degree_move]

/-- A colour and its image under its own degree act on it in the same way. -/
theorem move_degree_of_eq {V W : Colour S} (h : V.move V.degree = W) : V.move W.degree = W := by
  rw [← h, degree_move_degree]

end Colour

variable (S) in
/-- The row along the tracks that begin with a further detour, of element `g`. -/
def moveRow (g : G) : Row S ⥤ Row S :=
  FreeMonoidalCategory.project fun p => .of (p.1.move g, p.2)

/-- The degree of a row, the element of `G` of a loop round all its ends: the product of the degrees
of its colours, inverted where the sign is `false`. -/
def rowDegree : Row S → G
  | .of (V, true) => V.degree
  | .of (V, false) => V.degree⁻¹
  | .unit => 1
  | .tensor X Y => rowDegree X * rowDegree Y

/-- A further detour conjugates the degree of a row. -/
theorem rowDegree_moveRow (g : G) : ∀ X : Row S,
    rowDegree ((moveRow S g).obj X) = g * rowDegree X * g⁻¹
  | .of (V, true) => V.degree_move g
  | .of (V, false) => by
    change (V.move g).degree⁻¹ = g * V.degree⁻¹ * g⁻¹
    simp [V.degree_move g, mul_assoc]
  | .unit => by
    change 1 = g * 1 * g⁻¹
    simp
  | .tensor X Y => by
    change rowDegree ((moveRow S g).obj X) * rowDegree ((moveRow S g).obj Y) =
      g * (rowDegree X * rowDegree Y) * g⁻¹
    simp [rowDegree_moveRow g X, rowDegree_moveRow g Y, mul_assoc]

/-- Two further detours before a row are one. -/
theorem moveRow_moveRow (g h : G) : ∀ X : Row S,
    (moveRow S g).obj ((moveRow S h).obj X) = (moveRow S (g * h)).obj X
  | .of (V, ε) => congrArg (fun W => FreeMonoidalCategory.of (W, ε)) (V.move_move g h)
  | .unit => rfl
  | .tensor X Y => congrArg₂ FreeMonoidalCategory.tensor (moveRow_moveRow g h X)
      (moveRow_moveRow g h Y)

/-- A further detour before two rows that cross. -/
theorem moveRow_rowDegree_moveRow (g : G) {X Y Y' : Row S}
    (h : (moveRow S (rowDegree X)).obj Y = Y') :
    (moveRow S (rowDegree ((moveRow S g).obj X))).obj ((moveRow S g).obj Y) =
      (moveRow S g).obj Y' := by
  rw [rowDegree_moveRow, moveRow_moveRow, inv_mul_cancel_right, ← moveRow_moveRow, h]

/-- A further detour before the dual row. -/
theorem dualRow_moveRow (g : G) : ∀ X : Row S,
    dualRow ((moveRow S g).obj X) = (moveRow S g).obj (dualRow X)
  | .of (_, true) => rfl
  | .of (_, false) => rfl
  | .unit => rfl
  | .tensor X Y => congrArg₂ FreeMonoidalCategory.tensor (dualRow_moveRow g Y) (dualRow_moveRow g X)

/-- The dual row of the dual row is the row. -/
theorem dualRow_dualRow : ∀ X : Row S, dualRow (dualRow X) = X
  | .of (_, true) => rfl
  | .of (_, false) => rfl
  | .unit => rfl
  | .tensor X Y => congrArg₂ FreeMonoidalCategory.tensor (dualRow_dualRow X) (dualRow_dualRow Y)

variable [RightRigidCategory C]

variable (S) in
/-- The object of a row: the product, with its bracketing, of the objects of its colours, and of
their duals where the sign is `false`. -/
def rowFunctor : Row S ⥤ C :=
  FreeMonoidalCategory.project fun p => RibbonDiagramB.signedObj (p.1.obj, p.2)

/-- The object of a row has the degree of the row. -/
theorem component_rowDegree : ∀ X : Row S,
    S.grading.component (rowDegree X) ((rowFunctor S).obj X)
  | .of (V, true) => V.component_obj
  | .of (V, false) =>
    haveI := S.grading.monoidalPreadditive
    S.grading.of_exactPairing_right V.obj (V.objᘁ : C) V.component_obj
  | .unit => S.grading.unit_mem
  | .tensor X Y => S.grading.tensor_mem (component_rowDegree X) (component_rowDegree Y)

/-- The object of a colour after a further detour is the image under the action. -/
def Colour.moveIso (g : G) (V : Colour S) : (V.move g).obj ≅ (S.action.F g).obj V.obj :=
  ((S.action.γ g V.1).app V.2.2.obj).symm

/-- The same for the duals. -/
def Colour.moveDualIso (g : G) (V : Colour S) :
    ((V.move g).objᘁ : C) ≅ (S.action.F g).obj (V.objᘁ : C) :=
  letI := Functor.Monoidal.mapExactPairing (S.action.F g) V.obj (V.objᘁ : C)
  rightDualIso inferInstance (exactPairingCongrLeft (V.moveIso g))

/-- The object of a row after a further detour is the image under the action. -/
def moveIso (g : G) : ∀ X : Row S,
    (rowFunctor S).obj ((moveRow S g).obj X) ≅ (S.action.F g).obj ((rowFunctor S).obj X)
  | .of (V, true) => V.moveIso g
  | .of (V, false) => V.moveDualIso g
  | .unit => Functor.Monoidal.εIso (S.action.F g)
  | .tensor X Y => (moveIso g X ⊗ᵢ moveIso g Y) ≪≫ Functor.Monoidal.μIso (S.action.F g) _ _

variable (S) in
/-- A **diagram of a coloured `G`-graph** in the strip, from the row `X` on its source line to the
row `Y` on its target line: an expression in elementary graphs.

* `strands s`: parallel strands, for a morphism `s` of rows, which only changes the bracketing.
* `comp f g`: the graph `f` followed by the graph `g`.
* `tensor f g`: the graphs `f` and `g` side by side.
* `crossing X Y Y' h`: the strands of `X` pass in front of those of `Y` from left to right.  On the
  other side the straight tracks of `Y` differ by a loop round `X`, so the row `Y'` has the colours
  of `Y` along the tracks that begin with a further detour, of the degree of `X`.
* `crossingInv X Y Y' h`: the opposite crossing, from `Y'` beside `X` to `X` beside `Y`.
* `cup X X' h` and `cap X X' h`: parallel arcs, one inside the other, with all ends on the target
  line or on the source line.  They join the row `X` to its dual row `X'`.
* `coupon X Y f`: a coupon with the ends of `X` on its source side and those of `Y` on its target
  side, whose straight track is coloured by the morphism `f` between the objects of the two rows.

See more: turaev-virelizier-3-dimensional-homotopy p.12
See more: turaev-virelizier-3-dimensional-homotopy p.13
See more: turaev-virelizier-3-dimensional-homotopy p.28
Convention: graphs are given by diagrams, not by surfaces in space with a class of maps of the complement, and coloured by a system of tracks (p. 16); `T_g` is the `φ_{g⁻¹}` of the source; coupons with sides of different degrees, which no `G`-graph has, are not excluded, but their colour is `0`; circles occur. -/
inductive GraphDiagram : Row S → Row S → Type (max w' u v)
  | strands {X Y : Row S} (s : X ⟶ Y) : GraphDiagram X Y
  | comp {X Y Z : Row S} (f : GraphDiagram X Y) (g : GraphDiagram Y Z) : GraphDiagram X Z
  | tensor {X Y X' Y' : Row S} (f : GraphDiagram X Y) (g : GraphDiagram X' Y') :
      GraphDiagram (X.tensor X') (Y.tensor Y')
  | crossing (X Y Y' : Row S) (h : (moveRow S (rowDegree X)).obj Y = Y') :
      GraphDiagram (X.tensor Y) (Y'.tensor X)
  | crossingInv (X Y Y' : Row S) (h : (moveRow S (rowDegree X)).obj Y = Y') :
      GraphDiagram (Y'.tensor X) (X.tensor Y)
  | cup (X X' : Row S) (h : dualRow X = X') : GraphDiagram .unit (X.tensor X')
  | cap (X X' : Row S) (h : dualRow X = X') : GraphDiagram (X'.tensor X) .unit
  | coupon (X Y : Row S) (f : (rowFunctor S).obj X ⟶ (rowFunctor S).obj Y) : GraphDiagram X Y

namespace GraphDiagram

/-- The **conjugate** of a coloured `G`-graph, in terms of diagrams: the functor `T_g` acts on the
colours of the strands and of the coupons.  It is also the same graph coloured along the tracks that
begin with a further detour, of element `g`.

See more: turaev-virelizier-3-dimensional-homotopy p.14
Convention: `conj g` is the conjugation by `g⁻¹` of the source, since `T_g` is its `φ_{g⁻¹}`. -/
def conj (g : G) : ∀ {X Y : Row S}, GraphDiagram S X Y →
    GraphDiagram S ((moveRow S g).obj X) ((moveRow S g).obj Y)
  | _, _, .strands s => .strands ((moveRow S g).map s)
  | _, _, .comp f h => .comp (conj g f) (conj g h)
  | _, _, .tensor f h => .tensor (conj g f) (conj g h)
  | _, _, .crossing X Y Y' h => .crossing ((moveRow S g).obj X) ((moveRow S g).obj Y)
      ((moveRow S g).obj Y') (moveRow_rowDegree_moveRow g h)
  | _, _, .crossingInv X Y Y' h => .crossingInv ((moveRow S g).obj X) ((moveRow S g).obj Y)
      ((moveRow S g).obj Y') (moveRow_rowDegree_moveRow g h)
  | _, _, .cup X X' h => .cup ((moveRow S g).obj X) ((moveRow S g).obj X')
      ((dualRow_moveRow g X).trans (congrArg (moveRow S g).obj h))
  | _, _, .cap X X' h => .cap ((moveRow S g).obj X) ((moveRow S g).obj X')
      ((dualRow_moveRow g X).trans (congrArg (moveRow S g).obj h))
  | _, _, .coupon X Y f => .coupon ((moveRow S g).obj X) ((moveRow S g).obj Y)
      ((moveIso g X).hom ≫ (S.action.F g).map f ≫ (moveIso g Y).inv)

/-- Parallel strands. -/
abbrev id (X : Row S) : GraphDiagram S X X :=
  .strands (𝟙 X)

/-- The closure of a diagram: its ends on the two lines are joined by arcs that run on the left. -/
def closure {X : Row S} (f : GraphDiagram S X X) :
    GraphDiagram S FreeMonoidalCategory.unit FreeMonoidalCategory.unit :=
  (GraphDiagram.cup (dualRow X) X (dualRow_dualRow X)).comp <|
    ((id (dualRow X)).tensor f).comp <| .cap X (dualRow X) rfl

/-- The positive curl of a strand, with its loop on the right.  The strand passes behind itself, so
its own degree acts on its colour. -/
def curl (V W : Colour S) (h : V.move V.degree = W) :
    GraphDiagram S (.of (V, true)) (.of (W, true)) :=
  (GraphDiagram.strands (ρ_ (FreeMonoidalCategory.of (V, true))).inv).comp <|
    ((id (.of (V, true))).tensor (.cup (.of (V, true)) (.of (V, false)) rfl)).comp <|
    (GraphDiagram.strands (α_ (FreeMonoidalCategory.of (V, true)) (.of (V, true))
      (.of (V, false))).inv).comp <|
    ((GraphDiagram.crossing (.of (V, true)) (.of (V, true)) (.of (W, true))
      (congrArg (fun U => FreeMonoidalCategory.of (U, true)) h)).tensor
        (id (.of (V, false)))).comp <|
    (GraphDiagram.strands (α_ (FreeMonoidalCategory.of (W, true)) (.of (V, true))
      (.of (V, false))).hom).comp <|
    ((id (.of (W, true))).tensor (.cap (.of (V, false)) (.of (V, true)) rfl)).comp <|
    .strands (ρ_ (FreeMonoidalCategory.of (W, true))).hom

/-- The positive curl after a half-turn of the strand round its axis, with its loop on the left. -/
def turnedCurl (V W : Colour S) (h : V.move V.degree = W) :
    GraphDiagram S (.of (V, true)) (.of (W, true)) :=
  (GraphDiagram.strands (λ_ (FreeMonoidalCategory.of (V, true))).inv).comp <|
    ((GraphDiagram.cup (.of (W, false)) (.of (W, true)) rfl).tensor (id (.of (V, true)))).comp <|
    (GraphDiagram.strands (α_ (FreeMonoidalCategory.of (W, false)) (.of (W, true))
      (.of (V, true))).hom).comp <|
    ((id (.of (W, false))).tensor (.crossing (.of (W, true)) (.of (V, true)) (.of (W, true))
      (congrArg (fun U => FreeMonoidalCategory.of (U, true)) (Colour.move_degree_of_eq h)))).comp <|
    (GraphDiagram.strands (α_ (FreeMonoidalCategory.of (W, false)) (.of (W, true))
      (.of (W, true))).inv).comp <|
    ((GraphDiagram.cap (.of (W, true)) (.of (W, false)) rfl).tensor (id (.of (W, true)))).comp <|
    .strands (λ_ (FreeMonoidalCategory.of (W, true))).hom

/-- Two diagrams give **isotopic coloured `G`-graphs**: the smallest equivalence relation kept by
composition and juxtaposition that satisfies these rules.

* Planar moves: diagrams with the parallel strands form a monoidal category (`id_comp` to
  `rightUnitor`), and a coupon does not see the bracketing of its ends (`coupon_strands`).
* Moves of crossings: opposite crossings cancel (`crossing_inv`, `inv_crossing`), and a row crosses
  two rows side by side one after the other (`crossing_tensor`, `tensor_crossing`).  A graph slides
  in front of a row unchanged (`crossing_naturality_left`); behind the row `X` it slides into its
  conjugate by the degree of `X` (`crossing_naturality_right`).
* Moves of cups and caps: zigzags are straightened (`cup_cap`, `cap_cup`), and the cups of two rows
  side by side are nested (`cup_unit`, `cup_tensor`).  A graph turns upside down where it slides
  along cups, and it does not matter to which side: if `f` slides from the left to the right into
  `f'`, it also slides from the right to the left into `f'` (`cup_slide`).  The loop of a positive
  curl passes from one side of the strand to the other (`turn_curl`).

See more: turaev-virelizier-3-dimensional-homotopy p.28
Convention: isotopy in its combinatorial form, generated by moves of diagrams; the two forms agree by the presentation theorem for coloured ribbon graphs, the colours of straight tracks being carried along. -/
inductive Isotopic : ∀ {X Y : Row S}, GraphDiagram S X Y → GraphDiagram S X Y → Prop
  | refl {X Y : Row S} (f : GraphDiagram S X Y) : Isotopic f f
  | symm {X Y : Row S} {f g : GraphDiagram S X Y} : Isotopic f g → Isotopic g f
  | trans {X Y : Row S} {f g h : GraphDiagram S X Y} :
      Isotopic f g → Isotopic g h → Isotopic f h
  | comp {X Y Z : Row S} {f f' : GraphDiagram S X Y} {g g' : GraphDiagram S Y Z} :
      Isotopic f f' → Isotopic g g' → Isotopic (f.comp g) (f'.comp g')
  | tensor {X Y X' Y' : Row S} {f f' : GraphDiagram S X Y} {g g' : GraphDiagram S X' Y'} :
      Isotopic f f' → Isotopic g g' → Isotopic (f.tensor g) (f'.tensor g')
  | id_comp {X Y : Row S} (f : GraphDiagram S X Y) : Isotopic ((id X).comp f) f
  | comp_id {X Y : Row S} (f : GraphDiagram S X Y) : Isotopic (f.comp (id Y)) f
  | assoc {W X Y Z : Row S} (f : GraphDiagram S W X) (g : GraphDiagram S X Y)
      (h : GraphDiagram S Y Z) : Isotopic ((f.comp g).comp h) (f.comp (g.comp h))
  | tensor_comp {X Y Z X' Y' Z' : Row S} (f : GraphDiagram S X Y) (g : GraphDiagram S Y Z)
      (f' : GraphDiagram S X' Y') (g' : GraphDiagram S Y' Z') :
      Isotopic ((f.comp g).tensor (f'.comp g')) ((f.tensor f').comp (g.tensor g'))
  | strands_comp {X Y Z : Row S} (s : X ⟶ Y) (t : Y ⟶ Z) :
      Isotopic (.strands (s ≫ t)) ((GraphDiagram.strands s).comp (.strands t))
  | strands_tensor {X Y X' Y' : Row S} (s : X ⟶ Y) (t : X' ⟶ Y') :
      Isotopic (.strands (s ⊗ₘ t)) ((GraphDiagram.strands s).tensor (.strands t))
  | associator {X Y X' Y' X'' Y'' : Row S} (f : GraphDiagram S X Y) (g : GraphDiagram S X' Y')
      (h : GraphDiagram S X'' Y'') :
      Isotopic (((f.tensor g).tensor h).comp (.strands (α_ Y Y' Y'').hom))
        ((GraphDiagram.strands (α_ X X' X'').hom).comp (f.tensor (g.tensor h)))
  | leftUnitor {X Y : Row S} (f : GraphDiagram S X Y) :
      Isotopic (((id .unit).tensor f).comp (.strands (λ_ Y).hom))
        ((GraphDiagram.strands (λ_ X).hom).comp f)
  | rightUnitor {X Y : Row S} (f : GraphDiagram S X Y) :
      Isotopic ((f.tensor (id .unit)).comp (.strands (ρ_ Y).hom))
        ((GraphDiagram.strands (ρ_ X).hom).comp f)
  | coupon_strands {X X' Y Y' : Row S} (s : X' ⟶ X)
      (f : (rowFunctor S).obj X ⟶ (rowFunctor S).obj Y) (t : Y ⟶ Y') :
      Isotopic ((GraphDiagram.strands s).comp ((GraphDiagram.coupon X Y f).comp (.strands t)))
        (.coupon X' Y' ((rowFunctor S).map s ≫ f ≫ (rowFunctor S).map t))
  | crossing_inv (X Y Y' : Row S) (h : (moveRow S (rowDegree X)).obj Y = Y') :
      Isotopic ((GraphDiagram.crossing X Y Y' h).comp (.crossingInv X Y Y' h)) (id (X.tensor Y))
  | inv_crossing (X Y Y' : Row S) (h : (moveRow S (rowDegree X)).obj Y = Y') :
      Isotopic ((GraphDiagram.crossingInv X Y Y' h).comp (.crossing X Y Y' h)) (id (Y'.tensor X))
  | crossing_tensor (X Y Y' Z Z' : Row S) (h : (moveRow S (rowDegree X)).obj Y = Y')
      (h' : (moveRow S (rowDegree X)).obj Z = Z') :
      Isotopic ((GraphDiagram.strands (α_ X Y Z).hom).comp <|
          (GraphDiagram.crossing X (Y.tensor Z) (Y'.tensor Z')
            (congrArg₂ FreeMonoidalCategory.tensor h h')).comp <| .strands (α_ Y' Z' X).hom)
        (((GraphDiagram.crossing X Y Y' h).tensor (id Z)).comp <|
          (GraphDiagram.strands (α_ Y' X Z).hom).comp <|
            (id Y').tensor (.crossing X Z Z' h'))
  | tensor_crossing (X X' Y Y' Y'' : Row S) (h' : (moveRow S (rowDegree X')).obj Y = Y')
      (h : (moveRow S (rowDegree X)).obj Y' = Y'')
      (h'' : (moveRow S (rowDegree (X.tensor X'))).obj Y = Y'') :
      Isotopic ((GraphDiagram.strands (α_ X X' Y).inv).comp <|
          (GraphDiagram.crossing (X.tensor X') Y Y'' h'').comp <| .strands (α_ Y'' X X').inv)
        (((id X).tensor (.crossing X' Y Y' h')).comp <|
          (GraphDiagram.strands (α_ X Y' X').inv).comp <|
            (GraphDiagram.crossing X Y' Y'' h).tensor (id X'))
  | crossing_naturality_left {X X' : Row S} (f : GraphDiagram S X X')
      (hf : rowDegree X = rowDegree X') (Y Y' : Row S) (h : (moveRow S (rowDegree X)).obj Y = Y')
      (h' : (moveRow S (rowDegree X')).obj Y = Y') :
      Isotopic ((f.tensor (id Y)).comp (.crossing X' Y Y' h'))
        ((GraphDiagram.crossing X Y Y' h).comp ((id Y').tensor f))
  | crossing_naturality_right (X : Row S) {Y Y' : Row S} (f : GraphDiagram S Y Y') :
      Isotopic (((id X).tensor f).comp (.crossing X Y' _ rfl))
        ((GraphDiagram.crossing X Y _ rfl).comp ((f.conj (rowDegree X)).tensor (id X)))
  | cup_cap (X X' : Row S) (h : dualRow X = X') :
      Isotopic (((GraphDiagram.cup X X' h).tensor (id X)).comp <|
          (GraphDiagram.strands (α_ X X' X).hom).comp <| (id X).tensor (.cap X X' h))
        (.strands ((λ_ X).hom ≫ (ρ_ X).inv))
  | cap_cup (X X' : Row S) (h : dualRow X = X') :
      Isotopic (((id X').tensor (.cup X X' h)).comp <|
          (GraphDiagram.strands (α_ X' X X').inv).comp <| (GraphDiagram.cap X X' h).tensor (id X'))
        (.strands ((ρ_ X').hom ≫ (λ_ X').inv))
  | cup_unit : Isotopic (.cup .unit .unit rfl) (.strands (λ_ FreeMonoidalCategory.unit).inv)
  | cup_tensor (X X' Y Y' : Row S) (h : dualRow X = X') (h' : dualRow Y = Y') :
      Isotopic (.cup (X.tensor Y) (Y'.tensor X') (congrArg₂ FreeMonoidalCategory.tensor h' h))
        ((GraphDiagram.cup X X' h).comp <| (((GraphDiagram.strands (ρ_ X).inv).comp <|
          ((id X).tensor (.cup Y Y' h')).comp <| .strands (α_ X Y Y').inv).tensor (id X')).comp <|
            .strands (α_ (X.tensor Y) Y' X').hom)
  | cup_slide {X X' Y Y' : Row S} (hX : dualRow X = X') (hX' : dualRow X' = X)
      (hY : dualRow Y = Y') (hY' : dualRow Y' = Y) (f : GraphDiagram S X Y)
      (f' : GraphDiagram S Y' X') :
      Isotopic ((GraphDiagram.cup X X' hX).comp (f.tensor (id X')))
        ((GraphDiagram.cup Y Y' hY).comp ((id Y).tensor f')) →
      Isotopic ((GraphDiagram.cup X' X hX').comp ((id X').tensor f))
        ((GraphDiagram.cup Y' Y hY').comp (f'.tensor (id Y)))
  | turn_curl (V W : Colour S) (h : V.move V.degree = W) :
      Isotopic (curl V W h) (turnedCurl V W h)

variable [PivotalCategoryB C]

/-- The object of the dual row is a dual of the object of a row. -/
@[instance_reducible]
def rowPairing : ∀ X : Row S,
    ExactPairing ((rowFunctor S).obj X) ((rowFunctor S).obj (dualRow X))
  | .of (V, true) => (inferInstance : ExactPairing V.obj (V.objᘁ : C))
  | .of (V, false) => PivotalCategoryB.leftDualPairing V.obj
  | .unit => (inferInstance : ExactPairing (𝟙_ C) (𝟙_ C))
  | .tensor X Y => @ExactPairing.tensor C _ _ _ _ _ _ (rowPairing X) (rowPairing Y)

/-- The braiding of an object `A` of degree `g` with the object of a row, which it takes to the row
after a detour of element `g`. -/
def crossingIso {g : G} {A : C} (hA : S.grading.component g A) (Y : Row S) :
    A ⊗ (rowFunctor S).obj Y ≅ (rowFunctor S).obj ((moveRow S g).obj Y) ⊗ A :=
  S.braiding g A hA _ ≪≫ whiskerRightIso (moveIso g Y).symm A

/-- The **morphism `F(Ω)`** of the coloured `G`-graph `Ω` given by a diagram: composition and
juxtaposition go to those of `C`, crossings to the crossed braiding and its inverse, cups and caps to
the coevaluations and evaluations of both sides, and a coupon to its colour.

See more: turaev-virelizier-3-dimensional-homotopy p.28
Convention: the functor of the source, by its values on elementary graphs; a crossing goes to the crossed braiding `X ⊗ Y ≅ T_g Y ⊗ X`, where `g` is the degree of `X`. -/
def eval : ∀ {X Y : Row S}, GraphDiagram S X Y → ((rowFunctor S).obj X ⟶ (rowFunctor S).obj Y)
  | _, _, .strands s => (rowFunctor S).map s
  | _, _, .comp f g => eval f ≫ eval g
  | _, _, .tensor f g => eval f ⊗ₘ eval g
  | _, _, .crossing X Y _ rfl => (crossingIso (component_rowDegree X) Y).hom
  | _, _, .crossingInv X Y _ rfl => (crossingIso (component_rowDegree X) Y).inv
  | _, _, .cup X _ rfl => (rowPairing X).coevaluation'
  | _, _, .cap X _ rfl => (rowPairing X).evaluation'
  | _, _, .coupon _ _ f => f

end GraphDiagram

end FurtherTheory.GraphHQFT

end
