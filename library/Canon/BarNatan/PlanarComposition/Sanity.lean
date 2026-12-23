import Canon.BarNatan.PlanarComposition
import Canon.Lemmas.BarNatan.PlanarDegree
import Canon.Lemmas.BarNatan.PlanarFunctor
import Canon.Lemmas.BarNatan.PlanarGenus
import Canon.Lemmas.BarNatan.PlanarMapCompClosed
import Canon.Lemmas.BarNatan.PlanarRelations
import Canon.Lemmas.BarNatan.ReidemeisterTwo
import Mathlib.Data.Fin.VecNotation

/-!
# Tests for the planar composition of cobordisms

The gluing `BarNatan.ArcDiagram.map` of cobordisms placed into the holes of an arc diagram, from
which the cobordisms `BarNatan.TangleDiagram.cubeCob` of the cube of a tangle diagram are made:
the genus of the glued surface and its closed components; identities and composition; the
relations `S` and `T` in a hole; the additivity of the degree; and its extension
`BarNatan.ArcDiagram.mapClass` to formal combinations of cobordisms, whose class depends only on
the classes of the combinations, so that the gluing acts on the morphisms of the categories
`Cob3l`.

Cobordisms are placed into the holes of five arc diagrams: the diagram that closes a crossing, a
hook that closes one of the two arcs of a smoothing, a strand running through two holes next to a
closed arc, the radial diagram, and diagrams whose holes carry no marked points.  The glued
surfaces are computed: the saddle in a closed crossing becomes a pair of pants, the closed curve
made by the hook stays apart from the other arc and the product cobordism goes to the product
cobordism, handles add up along a strand, and closed components and loops of the pieces are kept.

The cobordisms `BarNatan.crossingCob` at a crossing are the product cobordism, two curtains,
between equal smoothings, and the saddle, a disk through all four points, between different
ones.  For the cobordisms `BarNatan.TangleDiagram.cubeCob` glued from them, five facts hold in
the cube of every tangle diagram: the cobordism from a state to itself is the product cobordism;
the cobordisms compose along a chain of states in which no crossing changes twice; the square
faces of the cube commute as squares of cobordisms; no cobordism between two states has a closed
component; and the weights of its components add up to minus the number of crossings at which
the states differ, so to `-1` along every edge.  Then they are computed along the edges of the
cubes of four diagrams: the kink, where the saddle joins a loop to the arc; the bigon, with two
saddles between arcs, a loop split off and merged back, and a commuting square face; a diagram
of two unlinked circles with two crossings, where the cobordism between the states `00` and
`11`, which do not span an edge, is a torus with two holes and is the composite of the edge
cobordisms either way around the square; and the left-handed trefoil, the knot whose cube the
source draws, where no edge carries a closed component, a circle is split by a pair of pants
along the edge from `110` to `111`, the weights add up to `-1` along the edge `⋆00`, and the
cobordism along the edge `01⋆` enters the differential of the bracket with a minus sign.
-/

namespace BarNatan

namespace PlanarCompositionSanity

open CategoryTheory ArcDiagram

section General

variable {k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ}

/-- The class in `Cob3l k` of a formal combination of cobordisms. -/
noncomputable def cls {O O' : Smoothing k} (x : Cobordism O O' →₀ ℤ) :
    Cob3l.of O ⟶ Cob3l.of O' :=
  (CategoryTheory.Quotient.functor (localRel k)).map (X := Cob3.freeOf O) (Y := Cob3.freeOf O') x

/-- The class of a cobordism, as a formal combination. -/
theorem cls_single {O O' : Smoothing k} (C : Cobordism O O') :
    cls (Finsupp.single C 1) = Cob3l.homMk C :=
  rfl

/-- The combination glued from single cobordisms, one in every hole, is the cobordism glued from
them: there is one choice of a cobordism from each, and the product of the coefficients is
`1`. -/
theorem mapClass_single (D : ArcDiagram ι ks k) {P P' : ∀ i, Smoothing (ks i)}
    (C : ∀ i, Cobordism (P i) (P' i)) :
    D.mapClass (fun i => Finsupp.single (C i) 1) = Cob3l.homMk (D.map C) :=
  D.mapClass_single C

/-- In a planar arc diagram, formal combinations with the same classes, hole by hole, are glued
to combinations with one class: the relations `S`, `T` and `4Tu` in the holes hold in the glued
surfaces. -/
theorem mapClass_cls_congr (D : ArcDiagram ι ks k) (hD : D.IsDrawable)
    {P P' : ∀ i, Smoothing (ks i)} (x y : ∀ i, Cobordism (P i) (P' i) →₀ ℤ)
    (h : ∀ i, cls (x i) = cls (y i)) : D.mapClass x = D.mapClass y :=
  (D.mapClass_eq_cobLift_map hD (X := fun i => Cob3l.of (P i)) (Y := fun i => Cob3l.of (P' i))
    x).trans ((congrArg ((D.cobLift hD).map (X := fun i => Cob3l.of (P i))
      (Y := fun i => Cob3l.of (P' i))) (funext h)).trans (D.mapClass_eq_cobLift_map hD
        (X := fun i => Cob3l.of (P i)) (Y := fun i => Cob3l.of (P' i)) y).symm)

/-- The surface glued from cobordisms in the holes of a planar arc diagram: its closed components
are those of the pieces, and twice the genus of a component is `2`, minus its boundary circles,
minus half the number of its boundary points, minus the weights of its pieces; this number is
even and not negative, so that nothing is rounded. -/
theorem map_genus (D : ArcDiagram ι ks k) (hD : D.IsDrawable)
    {P P' : ∀ i, Smoothing (ks i)} (C : ∀ i, Cobordism (P i) (P' i)) :
    (D.map C).closed = ∑ i, (C i).closed ∧
      ∀ x : Port (D.smoothing P) (D.smoothing P'), (2 * (D.map C).genus x : ℤ) =
        2 - circleCount (D.smoothing P) (D.smoothing P')
            (Finset.univ.filter fun y => D.outPort P P' y ∈ D.mapCls C (D.outPort P P' x))
          - (pointCount (Finset.univ.filter fun y =>
              D.outPort P P' y ∈ D.mapCls C (D.outPort P P' x)) / 2 : ℕ)
          - D.mapWeight C (D.mapCls C (D.outPort P P' x)) :=
  ⟨rfl, fun x =>
    (hD.exists_isCheckerboard fun i => (P i).even).elim fun t ht =>
      D.two_mul_mapGenus t ht (hD.smoothing_pair P) (hD.smoothing_pair P') C (D.outPort P P' x)⟩

/-- Product cobordisms placed into the holes of a planar arc diagram form the product cobordism,
and the gluing commutes with the composition of cobordisms, hole by hole. -/
theorem map_id_comp (D : ArcDiagram ι ks k) (hD : D.IsDrawable) :
    (∀ P : ∀ i, Smoothing (ks i),
        D.map (fun i => Cobordism.id (P i)) = Cobordism.id (D.smoothing P)) ∧
      ∀ (P P' P'' : ∀ i, Smoothing (ks i)) (C : ∀ i, Cobordism (P i) (P' i))
        (C' : ∀ i, Cobordism (P' i) (P'' i)),
        D.map (fun i => (C i).comp (C' i)) = (D.map C).comp (D.map C') :=
  ⟨fun P => D.map_id (hD.smoothing_pair P), fun P _ _ C C' =>
    (hD.exists_isCheckerboard fun i => (P i).even).elim fun t ht =>
      D.map_comp t ht (hD.smoothing_pair _) (hD.smoothing_pair _) (hD.smoothing_pair _) C C'⟩

/-- A closed sphere of a cobordism in a hole is a closed sphere of the glued surface, and one
more closed component of genus `g` of a cobordism in a hole is one more closed component of genus
`g` of the glued surface. -/
theorem map_closed_component (D : ArcDiagram ι ks k) {P P' : ∀ i, Smoothing (ks i)}
    (C : ∀ i, Cobordism (P i) (P' i)) (i₀ : ι) :
    (0 ∈ (C i₀).closed → 0 ∈ (D.map C).closed) ∧
      ∀ (C₀ : Cobordism (P i₀) (P' i₀)) (g : ℕ),
        D.map (Function.update C i₀ (C₀.addClosed g)) =
          (D.map (Function.update C i₀ C₀)).addClosed g :=
  ⟨D.zero_mem_closed_map C i₀, fun C₀ g => D.map_update_addClosed C i₀ C₀ g⟩

/-- Degrees add up: the degree of the surface glued from cobordisms in the holes of a planar arc
diagram is the sum of their degrees. -/
theorem map_degree (D : ArcDiagram ι ks k) (hD : D.IsDrawable) {P P' : ∀ i, Smoothing (ks i)}
    (C : ∀ i, Cobordism (P i) (P' i)) : (D.map C).degree = ∑ i, (C i).degree :=
  D.degree_map hD C

/-- The degree of a cobordism: its Euler characteristic minus half the number of its boundary
points.  Each component with boundary contributes its weight, and each closed component of genus
`g` contributes `2 - 2 * g`. -/
def degree {k : ℕ} {O O' : Smoothing k} (C : Cobordism O O') : ℤ :=
  ∑ K ∈ Finset.univ.image C.cls, partWeight O O' (K.sup C.genus) K +
    (C.closed.map fun g : ℕ => 2 - 2 * (g : ℤ)).sum

/-- Placing cobordisms into the holes commutes with vertical composition, in `Cob3l`. -/
theorem homMk_map_comp (D : ArcDiagram ι ks k) (hD : D.IsDrawable)
    {P P' P'' : ∀ i, Smoothing (ks i)} (C : ∀ i, Cobordism (P i) (P' i))
    (C' : ∀ i, Cobordism (P' i) (P'' i)) :
    Cob3l.homMk (D.map fun i => (C i).comp (C' i)) =
      Cob3l.homMk (D.map C) ≫ Cob3l.homMk (D.map C') :=
  (congrArg Cob3l.homMk ((map_id_comp D hD).2 _ _ _ C C')).trans (Cob3l.homMk_comp _ _).symm

end General

section Examples

/-- The smoothing without boundary points made of `n` loops. -/
def loops (n : ℕ) : Smoothing 0 :=
  ⟨fun i => i, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, Fin n⟩

/-- The smoothing with two boundary points: one arc. -/
def arc : Smoothing 2 := ⟨![1, 0], by decide, by decide, by decide, Fin 0⟩

/-- The connected cobordism of genus `g` between two smoothings. -/
def whole {k : ℕ} (O O' : Smoothing k) (g : ℕ) : Cobordism O O' where
  rel := ⊤
  decRel := fun _ _ => isTrue trivial
  rel_pair := fun _ => trivial
  rel_pair' := fun _ => trivial
  genus := fun _ => g
  genus_congr := fun _ _ _ => rfl
  closed := 0

/-- The saddle from the `0`-smoothing to the `1`-smoothing of a crossing. -/
def saddle : Cobordism (crossingSmoothing false false) (crossingSmoothing false true) :=
  whole _ _ 0

/-- The saddle read backwards. -/
def saddleBack : Cobordism (crossingSmoothing false true) (crossingSmoothing false false) :=
  whole _ _ 0

/-- The curtain over an arc with `g` handles. -/
def handle (g : ℕ) : Cobordism arc arc := whole arc arc g

/-- The disk bounded by a loop, as a cobordism to the empty smoothing. -/
def cap : Cobordism (loops 1) (loops 0) := whole _ _ 0

/-- The empty cobordism together with closed components of the given genera. -/
def closedOnly (c : Multiset ℕ) : Cobordism (loops 0) (loops 0) where
  rel := ⊤
  decRel := fun _ _ => isTrue trivial
  rel_pair := fun _ => trivial
  rel_pair' := fun _ => trivial
  genus := fun _ => 0
  genus_congr := fun _ _ _ => rfl
  closed := c

/-- The arc diagram that closes a crossing: one hole with four marked points, no marked point on
the outer circle, and two arcs outside the hole joining the darts `0`, `1` and the darts `2`,
`3`. -/
def closure : ArcDiagram (Fin 1) (fun _ => 4) 0 where
  pair x := Sum.elim Fin.elim0 (fun y => Sum.inr ⟨y.1, ![1, 0, 3, 2] y.2⟩) x
  pair_pair := by decide
  pair_ne := by decide
  loops := 0

/-- A strand through two holes, next to a closed arc: the outer point `q` is joined to the point
`q` of the hole `q`, and the two remaining points of the holes are joined to each other. -/
def strand : ArcDiagram (Fin 2) (fun _ => 2) 2 where
  pair x := Sum.elim (fun q => Sum.inr ⟨q, q⟩)
    (fun y => if y.1 = y.2 then Sum.inl y.1 else Sum.inr ⟨y.2, y.1⟩) x
  pair_pair := by decide
  pair_ne := by decide
  loops := 1

/-- The arc diagram with `d` holes without marked points, and no arcs. -/
def bare (d : ℕ) : ArcDiagram (Fin d) (fun _ => 0) 0 where
  pair x := x
  pair_pair := fun _ => rfl
  pair_ne := fun x => (Sum.elim Fin.elim0 (fun y => y.2.elim0) x : _)
  loops := 0

/-- A hook: one hole with four marked points and two marked points on the outer circle.  An arc
joins the points `0` and `1` of the hole, and the points `2` and `3` of the hole are joined to
the points `0` and `1` of the outer circle. -/
def hook : ArcDiagram (Fin 1) (fun _ => 4) 2 where
  pair x := Sum.elim (fun q => Sum.inr ⟨0, ![2, 3] q⟩)
    (fun y => ![Sum.inr ⟨0, 1⟩, Sum.inr ⟨0, 0⟩, Sum.inl 0, Sum.inl 1] y.2) x
  pair_pair := by decide
  pair_ne := by decide
  loops := 0

/-- The diagram that closes a crossing is planar. -/
theorem closure_isDrawable : closure.IsDrawable := by decide

/-- The strand next to a closed arc is planar. -/
theorem strand_isDrawable : strand.IsDrawable := by decide

/-- One hole without marked points forms a planar diagram. -/
theorem bare_one_isDrawable : (bare 1).IsDrawable := by decide

/-- Two holes without marked points form a planar diagram. -/
theorem bare_two_isDrawable : (bare 2).IsDrawable := by decide

/-- The hook is planar. -/
theorem hook_isDrawable : hook.IsDrawable := by decide

/-! ### The saddle in a closed crossing -/

/-- Closing the `0`-smoothing of the crossing gives one loop, closing the `1`-smoothing two. -/
theorem card_loop_closure :
    Fintype.card (closure.smoothing fun _ => crossingSmoothing false false).Loop = 1 ∧
      Fintype.card (closure.smoothing fun _ => crossingSmoothing false true).Loop = 2 := by
  decide +kernel

/-- The saddle placed into the closed crossing gives a pair of pants: a connected surface of
genus `0` without closed components. -/
theorem map_saddle_surface :
      (∀ x y, (closure.map fun _ => saddle).rel.r x y) ∧
      (∀ x, (closure.map fun _ => saddle).genus x = 0) ∧
      (closure.map fun _ => saddle).closed = 0 :=
  by decide +kernel

/-- The product cobordism of the `1`-smoothing placed into the closed crossing is a surface that
is not connected: it consists of two cylinders. -/
theorem map_id_closure :
    ¬ ∀ x y, (closure.map fun _ => Cobordism.id (crossingSmoothing false true)).rel.r x y := by
  decide +kernel

/-! ### A hook: the numbering of the marked points of a hole -/

/-- The product cobordism of the `1`-smoothing of a crossing, whose arcs join the points `0`, `1`
and the points `2`, `3`, placed into the hook: the arc of the hook closes the first arc of the
smoothing to a closed curve, and the second arc of the smoothing is prolonged to the outer
circle.  The glued surface is the product cobordism: the cylinder over the closed curve is not
joined to the curtain over the arc.  So the vertical lines over the marked points of the hole are
matched with the ports of the cobordism in the hole point by point, in the same order. -/
theorem map_hook_surface :
      Fintype.card (hook.smoothing fun _ => crossingSmoothing false true).Loop = 1 ∧
      (∀ l, ¬ (hook.map fun _ => Cobordism.id (crossingSmoothing false true)).rel.r
        (Sum.inl 0) (Sum.inr (Sum.inl l))) ∧
      hook.map (fun _ => Cobordism.id (crossingSmoothing false true)) =
        Cobordism.id (hook.smoothing fun _ => crossingSmoothing false true) :=
  ⟨by decide +kernel, by decide +kernel, hook.map_id (hook_isDrawable.smoothing_pair _)⟩

/-! ### Handles along a strand, and a closed arc -/

/-- Curtains with one and with two handles placed along the strand form a curtain with three
handles, which contains the vertical lines over both ends; the cylinder over the closed arc of the
diagram joins its bottom to its top, has genus `0`, and is not joined to the strand. -/
theorem map_handles_surface :
      (strand.map fun i => handle (i.val + 1)).rel.r (Sum.inl 0) (Sum.inl 1) ∧
      (∀ q : Fin 2, (strand.map fun i => handle (i.val + 1)).genus (Sum.inl q) = 3) ∧
      (strand.map fun i => handle (i.val + 1)).rel.r (Sum.inr (Sum.inl (Sum.inl (0 : Fin 1))))
        (Sum.inr (Sum.inr (Sum.inl (0 : Fin 1)))) ∧
      (strand.map fun i => handle (i.val + 1)).genus (Sum.inr (Sum.inl (Sum.inl (0 : Fin 1)))) = 0 ∧
      ¬ (strand.map fun i => handle (i.val + 1)).rel.r (Sum.inl 0)
        (Sum.inr (Sum.inl (Sum.inl (0 : Fin 1)))) :=
  by decide +kernel

/-- The radial diagram does not change a curtain with a handle: the glued surface contains the
vertical lines over both ends and has genus `1`. -/
theorem map_radial_surface :
      ((radial 2).map fun _ => handle 1).rel.r (Sum.inl 0) (Sum.inl 1) ∧
      ∀ q : Fin 2, ((radial 2).map fun _ => handle 1).genus (Sum.inl q) = 1 :=
  by decide +kernel

/-! ### Loops and closed components of the pieces -/

/-- A disk bounded by a loop of a piece is a disk bounded by the same loop of the result: its
weight is `1`. -/
theorem map_cap :
    ((bare 1).map fun _ => cap).weight
      (Sum.inr (Sum.inl (Sum.inr (Sum.inl ⟨0, (0 : Fin 1)⟩)))) = 1 := by
  decide +kernel

/-- The closed components of the result are those of the pieces: closed surfaces of genera `0`,
`5` in one hole and of genera `1`, `5` in the other give closed components of genera `0`, `5`,
`1`, `5`. -/
theorem map_closed_surface :
      ((bare 2).map fun i => closedOnly {i.val, 5}).closed = {0, 5, 1, 5} :=
  by decide +kernel

/-- Ports on one component of a piece lie on one component of the result: in the surface glued
from the cylinder over a loop in the diagram with one hole without marked points, the loop of the
bottom and the loop of the top lie on one component. -/
theorem map_cylinder_surface :
      ((bare 1).map fun _ => Cobordism.id (loops 1)).rel.r
        (Sum.inr (Sum.inl (Sum.inr (Sum.inl ⟨0, (0 : Fin 1)⟩))))
        (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨0, (0 : Fin 1)⟩)))) :=
  by decide +kernel

end Examples

/-! ### The cobordisms at a crossing -/

/-- From a smoothing of a crossing to itself, the cobordism is the product cobordism. -/
theorem crossingCob_self :
    ∀ o b, crossingCob o b b = Cobordism.id (crossingSmoothing o b) := by
  decide

/-- In a product cobordism at a crossing, the vertical lines over the opposite darts `0` and `2`
lie on different curtains. -/
theorem crossingCob_self_not_rel :
    ∀ o b, ¬ (crossingCob o b b).rel.r (Sum.inl 0) (Sum.inl 2) := by
  decide

/-- The saddle is connected: the four vertical lines lie on one component. -/
theorem crossingCob_saddle_rel : ∀ o b x y, (crossingCob o b (!b)).rel.r x y := by
  decide

/-- The saddle is a disk: its component has genus `0`. -/
theorem crossingCob_saddle_genus : ∀ o b x, (crossingCob o b (!b)).genus x = 0 := by
  decide

/-- The saddle has no closed components. -/
theorem crossingCob_saddle_closed : ∀ o b, (crossingCob o b (!b)).closed = 0 := by
  decide

/-- The saddle has weight `-1`: Euler characteristic `1`, and four boundary points. -/
theorem crossingCob_saddle_weight : ∀ o b, (crossingCob o b (!b)).weight (Sum.inl 0) = -1 := by
  decide

/-- Between the two smoothings of a crossing, the cobordism is the connected surface of genus
`0` between them, in either direction. -/
theorem crossingCob_eq_saddle :
    crossingCob false false true = saddle ∧ crossingCob false true false = saddleBack := by
  decide

/-- A saddle followed by the opposite saddle is not the product cobordism: the two curtains are
joined by a tube. -/
theorem crossingCob_saddle_comp_rel :
    ∀ o b x y, ((crossingCob o b (!b)).comp (crossingCob o (!b) b)).rel.r x y := by
  decide

/-- A saddle followed by the opposite saddle has genus `0`. -/
theorem crossingCob_saddle_comp_genus :
    ∀ o b x, ((crossingCob o b (!b)).comp (crossingCob o (!b) b)).genus x = 0 := by
  decide

/-! ### Pieces made of saddles -/

/-- Four saddles at one crossing, made one after the other, form a surface with a handle; in the
closed crossing it becomes a connected surface of genus `2` with two boundary circles, of Euler
characteristic `-4`: the handles of the pieces are counted in the glued surface. -/
theorem map_four_saddles_genus :
    ∀ x, (closure.map fun _ => (((crossingCob false false true).comp
      (crossingCob false true false)).comp (crossingCob false false true)).comp
      (crossingCob false true false)).genus x = 2 := by
  decide +kernel

/-- A closed surface of genus `3` next to a saddle in a closed crossing is a closed surface of
genus `3` of the glued surface. -/
theorem map_saddle_addClosed :
    (closure.map fun _ => (crossingCob false false true).addClosed 3).closed = {3} := by
  decide +kernel

/-- The diagram that closes a crossing, next to a free circle. -/
def closureCircle : ArcDiagram (Fin 1) (fun _ => 4) 0 where
  pair := closure.pair
  pair_pair := closure.pair_pair
  pair_ne := closure.pair_ne
  loops := 1

/-- Next to a saddle in a closed crossing, the free circle of the diagram gives a cylinder: its
bottom and its top lie on one component. -/
theorem map_saddle_circle :
    (closureCircle.map fun _ => crossingCob false false true).rel.r
      (Sum.inr (Sum.inl (Sum.inl (0 : Fin 1)))) (Sum.inr (Sum.inr (Sum.inl (0 : Fin 1)))) := by
  decide +kernel

/-! ### The cube of every tangle diagram -/

/-- For every tangle diagram, the cobordism from a state to itself is the product cobordism of
the smoothing in that state: where no crossing changes, no saddle is made. -/
theorem cubeCob_self {k : ℕ} (T : TangleDiagram k) (s : T.State) :
    T.cubeCob s s = Cobordism.id (T.smoothing s) :=
  (congrArg T.arcs.map (funext fun c => crossingCob_self (T.oddOver c) (s c))).trans
    (T.arcs.map_id (T.planar.smoothing_pair _))

/-- For every tangle diagram, the cobordisms between its states compose along a chain of three
states in which no crossing changes twice: the cobordism from the first state to the second
followed by the cobordism from the second to the third is the cobordism from the first to the
third.  So, when the state `u` is obtained from `s` by changing several crossings from their
`0`-smoothing to their `1`-smoothing, the cobordism from `s` to `u` is the composite of the edge
cobordisms of the source along any path of edges of the cube from `s` to `u`. -/
theorem cubeCob_comp {k : ℕ} (T : TangleDiagram k) (s s₁ u : T.State)
    (h : ∀ c, s₁ c = s c ∨ s₁ c = u c) :
    (T.cubeCob s s₁).comp (T.cubeCob s₁ u) = T.cubeCob s u :=
  (T.planar.exists_isCheckerboard fun _ => by decide).elim fun t ht =>
    (T.arcs.map_comp t ht (T.planar.smoothing_pair _) (T.planar.smoothing_pair _)
      (T.planar.smoothing_pair _) (fun c => crossingCob (T.oddOver c) (s c) (s₁ c))
      (fun c => crossingCob (T.oddOver c) (s₁ c) (u c))).symm.trans
      (congrArg T.arcs.map (funext fun c => by
        have key : ∀ o b b₁ b₂ : Bool, b₁ = b ∨ b₁ = b₂ →
            (crossingCob o b b₁).comp (crossingCob o b₁ b₂) = crossingCob o b b₂ := by decide
        exact key _ _ _ _ (h c)))

/-- The square faces of the cube of every tangle diagram commute as squares of cobordisms.  For
a state `s` and two different crossings `c` and `c'`, let `u` be the state with the `1`-smoothing
at both that agrees with `s` elsewhere: the cobordism that changes `c` followed by the one that
changes `c'` is the cobordism that changes `c'` followed by the one that changes `c`.  When `c`
and `c'` have their `0`-smoothing in `s`, these are the two ways around a square face of the
cube: two saddles at different crossings may be made in either order. -/
theorem cubeCob_square {k : ℕ} (T : TangleDiagram k) (s u : T.State) (c c' : T.Crossing)
    (hc : c ≠ c') (hu : u = Function.update (Function.update s c true) c' true) :
    (T.cubeCob s (Function.update s c true)).comp (T.cubeCob (Function.update s c true) u) =
      (T.cubeCob s (Function.update s c' true)).comp
        (T.cubeCob (Function.update s c' true) u) := by
  subst hu
  refine (cubeCob_comp T _ _ _ fun d => ?_).trans (cubeCob_comp T _ _ _ fun d => ?_).symm
  · by_cases hd : d = c'
    · subst hd
      exact Or.inl (Function.update_of_ne (Ne.symm hc) _ _)
    · exact Or.inr (Function.update_of_ne hd _ _).symm
  · by_cases hd : d = c
    · subst hd
      exact Or.inl (Function.update_of_ne hc _ _)
    · refine Or.inr ?_
      rw [Function.update_comm hc]
      exact (Function.update_of_ne hd _ _).symm

/-- The cobordism between two states of a tangle diagram has no closed components, whatever the
diagram and the states: saddles and curtains have none. -/
theorem cubeCob_closed {k : ℕ} (T : TangleDiagram k) (s s' : T.State) :
    (T.cubeCob s s').closed = 0 :=
  (show (T.cubeCob s s').closed = ∑ c, (crossingCob (T.oddOver c) (s c) (s' c)).closed from
    rfl).trans (Finset.sum_eq_zero fun c _ => by
      have key : ∀ o b b' : Bool, (crossingCob o b b').closed = 0 := by decide
      exact key _ _ _)

/-- For every tangle diagram, the weights of the components of the cobordism between two states
add up to minus the number of crossings at which the states differ: each of these crossings
contributes a saddle, of Euler characteristic `-1`, and nothing else does.  In particular the
weights of the components of the cobordism along an edge of the cube of any diagram add up to
`-1`, the degree of a saddle. -/
theorem cubeCob_sum_weight {k : ℕ} (T : TangleDiagram k) (s s' : T.State) :
    ∑ r ∈ Finset.univ.image (T.cubeCob s s').cls,
        partWeight _ _ (r.sup (T.cubeCob s s').genus) r =
      -((Finset.univ.filter fun c => s c ≠ s' c).card : ℤ) := by
  have h := ArcDiagram.degree_map T.arcs T.planar
    fun c => crossingCob (T.oddOver c) (s c) (s' c)
  have key : ∀ o b b' : Bool, (crossingCob o b b').degree = if b ≠ b' then -1 else 0 := by
    decide
  have h' : (T.cubeCob s s').degree = ∑ c, if s c ≠ s' c then (-1 : ℤ) else 0 :=
    h.trans (Finset.sum_congr rfl fun c _ => key _ _ _)
  unfold Cobordism.degree at h'
  rw [cubeCob_closed T s s', Multiset.map_zero, Multiset.sum_zero, add_zero] at h'
  rw [h', Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    mul_neg, mul_one]

/-! ### The cube of the kink -/

/-- Both smoothings of a kink join the two ends. -/
theorem pair_smoothing_kink : ∀ (b : Bool) (s : Fin 1 → Bool) q,
    ((TangleDiagram.kink b).smoothing s).pair q = if q = 0 then 1 else 0 := by
  decide +kernel

/-- The kink with the first passage of the strand under has a loop in its `1`-smoothing and none
in its `0`-smoothing; the other kink has a loop in its `0`-smoothing and none in its
`1`-smoothing. -/
theorem card_loop_smoothing_kink : ∀ (b : Bool) (s : Fin 1 → Bool),
    Fintype.card (((TangleDiagram.kink b).smoothing s).Loop) = if (b == s 0) then 1 else 0 := by
  decide +kernel

/-- The cobordism from the smoothing of a kink without loop to itself is the product
cobordism. -/
theorem cubeCob_kink_self : ∀ (b : Bool),
    (TangleDiagram.kink b).cubeCob (fun _ => !b) (fun _ => !b) =
      Cobordism.id ((TangleDiagram.kink b).smoothing fun _ => !b) := by
  decide +kernel

/-- The cobordism along the edge of the cube of a kink is connected: the saddle joins the loop
to the arc. -/
theorem cubeCob_kink_edge_rel : ∀ (b : Bool) x y,
    ((TangleDiagram.kink b).cubeCob (fun _ => false) (fun _ => true)).rel.r x y := by
  decide +kernel

/-- The cobordism along the edge of the cube of a kink has genus `0`. -/
theorem cubeCob_kink_edge_genus : ∀ (b : Bool) x,
    ((TangleDiagram.kink b).cubeCob (fun _ => false) (fun _ => true)).genus x = 0 := by
  decide +kernel

/-- The cobordism along the edge of the cube of a kink has no closed components. -/
theorem cubeCob_kink_edge_closed : ∀ (b : Bool),
    ((TangleDiagram.kink b).cubeCob (fun _ => false) (fun _ => true)).closed = 0 := by
  decide +kernel

/-! ### The cube of the bigon -/

/-- The smoothings `00`, `10` and `11` of the bigon join the ends `0` and `1`, and the ends `2`
and `3`; the smoothing `01` joins the ends `0` and `3`, and the ends `1` and `2`, as the two
parallel strands do. -/
theorem pair_smoothing_bigon : ∀ (s : Fin 2 → Bool) q, (TangleDiagram.bigon.smoothing s).pair q =
    if s = ![false, true] then ![3, 2, 1, 0] q else ![1, 0, 3, 2] q := by
  decide +kernel

/-- Among the four smoothings of the bigon, only the smoothing `10` has a loop. -/
theorem card_loop_smoothing_bigon : ∀ s : Fin 2 → Bool,
    Fintype.card ((TangleDiagram.bigon.smoothing s).Loop) =
      if s = ![true, false] then 1 else 0 := by
  decide +kernel

/-- The cobordisms along the edge of the cube of the bigon from the smoothing `00` to the
smoothing `01`, and from `01` to `11`, are saddles between two arcs: all four vertical lines lie
on one component. -/
theorem cubeCob_bigon_saddle_rel :
    (∀ x y, (TangleDiagram.bigon.cubeCob ![false, false] ![false, true]).rel.r x y) ∧
      ∀ x y, (TangleDiagram.bigon.cubeCob ![false, true] ![true, true]).rel.r x y := by
  have h1 : ∀ x y, bigonA01.rel.r x y := by decide +kernel
  have h2 : ∀ x y, bigonD01.rel.r x y := by decide +kernel
  exact ⟨fun x y => bigonA01_cubeCob ▸ h1 x y, fun x y => bigonD01_cubeCob ▸ h2 x y⟩

/-- Along the edge of the cube of the bigon from the smoothing `00` to the smoothing `10` a loop
is split off an arc, and along the edge from `10` to `11` it is merged into the other arc: the
vertical lines over the ends `0` and `2` stay on different components. -/
theorem cubeCob_bigon_split_not_rel :
    ¬ (TangleDiagram.bigon.cubeCob ![false, false] ![true, false]).rel.r
        (Sum.inl 0) (Sum.inl 2) ∧
      ¬ (TangleDiagram.bigon.cubeCob ![true, false] ![true, true]).rel.r
        (Sum.inl 0) (Sum.inl 2) := by
  have h1 : ¬ bigonA10.rel.r (Sum.inl 0) (Sum.inl 2) := by decide +kernel
  have h2 : ¬ bigonD10.rel.r (Sum.inl 0) (Sum.inl 2) := by decide +kernel
  exact ⟨fun h => h1 (bigonA10_cubeCob ▸ h), fun h => h2 (bigonD10_cubeCob ▸ h)⟩

/-- The cobordisms along the four edges of the cube of the bigon have no closed components. -/
theorem cubeCob_bigon_edge_closed :
    (TangleDiagram.bigon.cubeCob ![false, false] ![false, true]).closed = 0 ∧
      (TangleDiagram.bigon.cubeCob ![false, false] ![true, false]).closed = 0 ∧
      (TangleDiagram.bigon.cubeCob ![false, true] ![true, true]).closed = 0 ∧
      (TangleDiagram.bigon.cubeCob ![true, false] ![true, true]).closed = 0 := by
  rw [bigonA01_cubeCob, bigonA10_cubeCob, bigonD01_cubeCob, bigonD10_cubeCob]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- The square face of the cube of the bigon commutes as a square of cobordisms: the two saddles
are apart, and may be made in either order. -/
theorem cubeCob_bigon_square :
    (TangleDiagram.bigon.cubeCob ![false, false] ![false, true]).comp
        (TangleDiagram.bigon.cubeCob ![false, true] ![true, true]) =
      (TangleDiagram.bigon.cubeCob ![false, false] ![true, false]).comp
        (TangleDiagram.bigon.cubeCob ![true, false] ![true, true]) := by
  rw [bigonA01_cubeCob, bigonA10_cubeCob, bigonD01_cubeCob, bigonD10_cubeCob]
  exact bigon_comp.1

/-! ### A pair of states that is not an edge -/

/-- The diagram of the Hopf link with one crossing changed, a diagram of two unlinked circles
with two crossings. -/
def unlinkTwo : TangleDiagram 0 :=
  TangleDiagram.ofTable 0 2 ![7, 6, 5, 4, 3, 2, 1, 0] ![true, false] 4
    ![0, 1, 2, 3, 0, 3, 2, 1] 0

/-- The smoothings `00` and `11` of the diagram have one circle, the smoothings `01` and `10`
have two. -/
theorem card_loop_smoothing_unlinkTwo : ∀ s : Fin 2 → Bool,
    Fintype.card ((unlinkTwo.smoothing s).Loop) = if s 0 = s 1 then 1 else 2 := by
  decide +kernel

/-- Between the states `00` and `11`, which differ at both crossings and do not span an edge of
the cube, the cobordism is connected of genus `1`, a torus with two holes: its weight is
`-2`. -/
theorem cubeCob_unlinkTwo_diagonal :
    (∀ x y, (unlinkTwo.cubeCob ![false, false] ![true, true]).rel.r x y) ∧
      ∀ x, (unlinkTwo.cubeCob ![false, false] ![true, true]).genus x = 1 ∧
        (unlinkTwo.cubeCob ![false, false] ![true, true]).weight x = -2 := by
  decide +kernel

/-- The cobordism between the states `00` and `11` is the composite of the cobordisms along the
two edges of the cube between them, either way around the square: on pairs of states that are
not edges, the cobordism is the composite of the edge cobordisms of the source. -/
theorem cubeCob_unlinkTwo_square :
    (unlinkTwo.cubeCob ![false, false] ![false, true]).comp
        (unlinkTwo.cubeCob ![false, true] ![true, true]) =
      unlinkTwo.cubeCob ![false, false] ![true, true] ∧
    (unlinkTwo.cubeCob ![false, false] ![true, false]).comp
        (unlinkTwo.cubeCob ![true, false] ![true, true]) =
      unlinkTwo.cubeCob ![false, false] ![true, true] :=
  ⟨cubeCob_comp unlinkTwo _ _ _ (show ∀ c : Fin 2, ![false, true] c = ![false, false] c ∨
      ![false, true] c = ![true, true] c by decide),
    cubeCob_comp unlinkTwo _ _ _ (show ∀ c : Fin 2, ![true, false] c = ![false, false] c ∨
      ![true, false] c = ![true, true] c by decide)⟩

/-! ### The cube of the left-handed trefoil -/

/-- The standard diagram of the left-handed trefoil: the closure of three half twists of two
strands.  The strands leave the crossing `c` at its darts `0` and `1` and arrive at the next
crossing at its darts `3` and `2`, and the strand through the darts `1` and `3` is the
overcrossing.  The picture has five regions. -/
def trefoil : TangleDiagram 0 :=
  TangleDiagram.ofTable 0 3 ![7, 6, 9, 8, 11, 10, 1, 0, 3, 2, 5, 4] (fun _ => true) 5
    ![0, 1, 2, 3, 0, 4, 2, 1, 0, 3, 2, 4] 0

/-- The numbers of circles of the eight smoothings of the trefoil: three for the state `000`,
two for the states with one `1`, one for the states with two, and two for the state `111`. -/
theorem card_loop_smoothing_trefoil : ∀ s : trefoil.State,
    Fintype.card ((trefoil.smoothing s).Loop) =
      if ∀ c, s c = true then 2 else 3 - (Finset.univ.filter fun c => s c = true).card := by
  decide +kernel

/-- The cobordisms along the twelve edges of the cube of the trefoil have no closed
components. -/
theorem cubeCob_trefoil_edge_closed : ∀ (s : trefoil.State) (c : trefoil.Crossing),
    s c = false → (trefoil.cubeCob s (Function.update s c true)).closed = 0 := by
  decide +kernel

/-- Along the edge of the cube of the trefoil from the state `110` to the state `111`, the
circle is split into two: every component of the cobordism has genus `0` and Euler
characteristic `-1`, so that the cobordism is a pair of pants. -/
theorem cubeCob_trefoil_split :
    ∀ x, (trefoil.cubeCob ![true, true, false] ![true, true, true]).genus x = 0 ∧
      (trefoil.cubeCob ![true, true, false] ![true, true, true]).weight x = -1 := by
  decide +kernel

/-- The signs of the source's cube are not part of the cobordisms along its edges: they enter
with the differential of the bracket, whose entry along an edge is the cobordism multiplied by
the sign of the edge.  On the edge `01⋆` of the cube of the trefoil, from the state `010` to the
state `011`, with the crossings in their usual order, this entry is minus the cobordism. -/
theorem cubeEdge_trefoil_01x :
    cubeEdge trefoil.cubeFreeMap (inferInstance : LinearOrder (Fin 3)) ![false, true, false]
        ![false, true, true] =
      -Cob3.freeMk (trefoil.cubeCob ![false, true, false] ![false, true, true]) := by
  have h : IsCubeEdge (ι := Fin 3) ![false, true, false] ![false, true, true] := by decide
  have hs : cubeSign (inferInstance : LinearOrder (Fin 3)) ![false, true, false]
      ![false, true, true] = -1 := by decide
  exact (if_pos h).trans ((congrArg (· • trefoil.cubeFreeMap ![false, true, false]
    ![false, true, true]) hs).trans (neg_one_zsmul _))

/-- Along the edge `⋆00` of the cube of the trefoil, from the state `000` with three circles to
the state `100` with two, the cobordism has no closed components and the weights of its
components add up to `-1`, the degree of one saddle. -/
theorem cubeCob_trefoil_merge :
    (trefoil.cubeCob ![false, false, false] ![true, false, false]).closed = 0 ∧
      ∑ r ∈ Finset.univ.image (trefoil.cubeCob ![false, false, false] ![true, false, false]).cls,
          partWeight _ _
            (r.sup (trefoil.cubeCob ![false, false, false] ![true, false, false]).genus) r = -1 :=
  ⟨cubeCob_closed trefoil _ _, (cubeCob_sum_weight trefoil _ _).trans (by decide)⟩

end PlanarCompositionSanity

end BarNatan
