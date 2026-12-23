/-
The entries of the chain maps that the Khovanov bracket attaches to the three Reidemeister moves.
-/
import Canon.Lemmas.BarNatan.CircleContraction
import Canon.Lemmas.BarNatan.SplittingHomotopy

/-!
# The chain maps of the Reidemeister moves, by their entries

The proof that the Khovanov bracket is invariant under the Reidemeister moves (Bar-Natan,
*Khovanov's homology for tangles and cobordisms*, Section 4.3) builds, for each move, chain maps
between the brackets of its two sides that are mutually inverse up to homotopy.  This file writes
these chain maps down, by their entries between the smoothings of the two sides, for the local
forms of the moves: `TangleDiagram.kink b` and `TangleDiagram.strand`, `TangleDiagram.bigon` and
`TangleDiagram.parallel`, `TangleDiagram.triangle h` and `TangleDiagram.triangle' h`.

* All the cobordisms that occur are made of disks (`BarNatan.Cobordism.disks`, and
  `BarNatan.Cobordism.curtains` between smoothings with the same arcs), except for the two terms
  of the first move, a curtain with a punctured torus and a curtain joined to the loop
  (`BarNatan.Cob3l.handleSubTube`).
* For the first move (Figure 5 of the source) the entries are explicit: `BarNatan.kinkEntry`,
  `BarNatan.kinkEntryInv`.
* For the second move (Figure 6) the bracket of the bigon is a square, one of whose smoothings
  has a circle.  The cap and the cup of this circle form a homotopy `h`
  (`BarNatan.circleHomotopy`) that contracts three of the four smoothings, and the chain maps
  are `(1 - h d) ι` and `ι' (1 - d h)`, where `ι` and `ι'` identify the fourth smoothing with the
  parallel strands: `BarNatan.bigonEntry`, `BarNatan.bigonEntryInv`.
* For the third move (Figure 8 and Lemma 4.5) each of the two brackets is the cone of a
  morphism out of (or into) the bracket of a bigon with a third strand; the homotopies `h` and
  `h'` of the two bigons contract three smoothings on each side, and the remaining five
  smoothings of the two sides are the five ways to join six points without crossings, so that
  they are matched by their arcs, by `ι`.  The morphisms `G̃₀` and `F̃₀` of Figure 8 are
  `BarNatan.coneRetract` and `BarNatan.coneInclusion`, and the chain map
  `BarNatan.triangleEntry` is `G̃₀` of the first side, `ι` and `F̃₀` of the second, which is
  `(1 - h d) ι (1 - d' h')`; `BarNatan.triangleEntryInv` is its mirror image.  This is the
  composite of the two homotopy equivalences of Lemma 4.5 with the identification of the cones.
-/

open CategoryTheory

namespace BarNatan

open TangleDiagram

section Kink

/-- **The chain map of the first Reidemeister move that removes a curl** (the morphism `G` of
Figure 5 of the source), by its entries from the smoothings of the curl `kink b` to the strand.
The only non-zero entry is the one from the smoothing with a circle, the state `b` of the
crossing: the curtain with a disk that caps the circle off when `b` is false (the circle is in
the `0`-smoothing, as in the figure), and the curtain with a punctured torus on the circle minus
the curtain joined to the circle when `b` is true.

See more: bar-natan-tangles-cobordisms p.15
See more: bar-natan-tangles-cobordisms p.16
Convention: this is the source's `G`, from the bracket of the curl to that of the strand; the source draws the curl `kink false`, whose `0`-smoothing has the circle, and there `G⁰` is a vertical curtain union a cup; for the mirror curl `kink true` the value is the picture of `F⁰` upside down. -/
noncomputable def kinkEntry (b : Bool) (s : Fin 1 → Bool) (t : strand.State) :
    Cob3l.of ((kink b).smoothing s) ⟶ Cob3l.of (strand.smoothing t) :=
  if s = ![b] then
    if b then Cob3l.handleSubTube _ _ else Cob3l.homMk (Cobordism.disks _ _)
  else 0

/-- **The chain map of the first Reidemeister move that creates a curl** (the morphism `F` of
Figure 5 of the source), by its entries from the strand to the smoothings of the curl `kink b`.
The only non-zero entry is the one to the smoothing with a circle, the state `b` of the
crossing: the curtain with a punctured torus on the circle minus the curtain joined to the
circle when `b` is false (the circle is in the `0`-smoothing, as in the figure), and the curtain
with a disk that creates the circle when `b` is true.

See more: bar-natan-tangles-cobordisms p.15
See more: bar-natan-tangles-cobordisms p.16
Convention: this is the source's `F`, from the bracket of the strand to that of the curl (the source checks `d F⁰ = 0`); it draws `kink false`, whose `0`-smoothing has the circle, and there `F⁰` is a punctured torus beside the curtain minus a saddle; for the mirror curl `kink true` it is `G⁰` upside down. -/
noncomputable def kinkEntryInv (b : Bool) (t : strand.State) (s : Fin 1 → Bool) :
    Cob3l.of (strand.smoothing t) ⟶ Cob3l.of ((kink b).smoothing s) :=
  if s = ![b] then
    if b then Cob3l.homMk (Cobordism.disks _ _) else Cob3l.handleSubTube _ _
  else 0

end Kink

section Bigon

/-- **The chain map of the second Reidemeister move that separates two strands** (the morphism
`G` of Figure 6 of the source), by its entries from the smoothings of the bigon to the parallel
strands.  The smoothing `10` of the bigon has a circle; the homotopy `h` of this circle
contracts the smoothings `00`, `10` and `11`, and the smoothing `01` is the pair of parallel
strands.  The chain map is `(1 - h d) ι`: the product cobordism on the smoothing `01`, and on
the smoothing with the circle minus the disk that caps the circle off followed by the saddle
from `00` to `01`.

See more: bar-natan-tangles-cobordisms p.16
See more: bar-natan-tangles-cobordisms p.17
Convention: the entries carry the signs of the cube of the bigon whose crossings are ordered by their numbers. -/
noncomputable def bigonEntry (s : bigon.State) (t : parallel.State) :
    Cob3l.of (bigon.smoothing s) ⟶ Cob3l.of (parallel.smoothing t) :=
  reducedHom (cubeDiff bigon.cubeEdgeMap inferInstance)
    (circleHomotopy bigon.smoothing inferInstance ![false, false] ![true, false] ![true, true])
    (cubeDiff parallel.cubeEdgeMap inferInstance) 0
    (circleIdent bigon.smoothing parallel.smoothing ![false, false] ![true, false] ![true, true]
      (fun _ => ![]) fun _ => 1) s t

/-- **The chain map of the second Reidemeister move that passes a strand over another one**
(the morphism `F` of Figure 6 of the source), by its entries from the parallel strands to the
smoothings of the bigon.  It is `ι' (1 - d h)`, for the homotopy `h` that contracts the circle
of the smoothing `10`: the product cobordism to the smoothing `01`, and to the smoothing with
the circle the saddle from `01` to `11` followed by the disk that creates the circle, the
homotopy carrying the sign `-1` of the edge from `10` to `11`.

See more: bar-natan-tangles-cobordisms p.16
See more: bar-natan-tangles-cobordisms p.17
Convention: the entries carry the signs of the cube of the bigon whose crossings are ordered by their numbers. -/
noncomputable def bigonEntryInv (t : parallel.State) (s : bigon.State) :
    Cob3l.of (parallel.smoothing t) ⟶ Cob3l.of (bigon.smoothing s) :=
  reducedHom (cubeDiff parallel.cubeEdgeMap inferInstance) 0
    (cubeDiff bigon.cubeEdgeMap inferInstance)
    (circleHomotopy bigon.smoothing inferInstance ![false, false] ![true, false] ![true, true])
    (circleIdentInv bigon.smoothing parallel.smoothing ![false, false] ![true, false]
      ![true, true] (fun _ => ![]) fun _ => 1) t s

end Bigon

section Triangle

/-- The crossing at which a bracket of three strands at the heights `h` is cut into a cone: the
crossing of the two strands other than one that lies above or below both of them.  The strand
`0` is such a strand unless it is the middle one, and then the strand `1` is one; the crossing
`1` is that of the strands `0` and `2`, the crossing `2` that of the strands `1` and `2`. -/
def triangleCut (h : Equiv.Perm (Fin 3)) : Fin 3 :=
  if h 0 = 1 then 1 else 2

/-- An edge at the circle of the bigon: an edge of a cube of smoothings inside one of the two
layers of the cone on the crossing `c` (the crossing `c` is smoothed alike at its two ends),
whose two ends have the same arcs and differ by one circle, which is at one of them. -/
def IsCircleEdge (X : (Fin 3 → Bool) → Smoothing 6) (c : Fin 3) (s t : Fin 3 → Bool) : Prop :=
  IsCubeEdge s t ∧ s c = t c ∧ (X s).pair = (X t).pair ∧
    Fintype.card (X s).Loop + Fintype.card (X t).Loop = 1

instance (X : (Fin 3 → Bool) → Smoothing 6) (c : Fin 3) (s t : Fin 3 → Bool) :
    Decidable (IsCircleEdge X c s t) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- The homotopy `h₀` of Lemma 4.5 on the layer with the bigon, that of Figure 6: against each
of the edges at the circle, with the sign of the edge, the cobordism made of disks, which is the
curtains on the arcs with the disk that caps the circle off, or with the disk that creates it. -/
noncomputable def layerHomotopy (X : (Fin 3 → Bool) → Smoothing 6) (c : Fin 3) :
    cubeSum X ⟶ cubeSum X :=
  fun s t => if IsCircleEdge X c t s then
    cubeSign inferInstance t s • Cob3l.homMk (Cobordism.disks (X s) (X t)) else 0

/-- A smoothing of the cone that is left after the layer with the bigon is replaced by the
strong deformation retract: no edge at the circle starts or ends at it. -/
def IsConeVertex (X : (Fin 3 → Bool) → Smoothing 6) (c : Fin 3) (a : Fin 3 → Bool) : Prop :=
  ∀ b, ¬ IsCircleEdge X c a b ∧ ¬ IsCircleEdge X c b a

instance (X : (Fin 3 → Bool) → Smoothing 6) (c : Fin 3) (a : Fin 3 → Bool) :
    Decidable (IsConeVertex X c a) :=
  inferInstanceAs (Decidable (∀ _, _))

/-- The differentials `d₀`, `d₁` of the two layers of the cone on the crossing `c`: the entries of
`D` between the smoothings that smooth `c` alike. -/
noncomputable def layerDiff (X : (Fin 3 → Bool) → Smoothing 6) (c : Fin 3)
    (D : cubeSum X ⟶ cubeSum X) : cubeSum X ⟶ cubeSum X :=
  fun a b => if a c = b c then D a b else 0

/-- The morphism `Ψ` of Lemma 4.4 whose cone is the bracket: the entries of `D` from the one
layer to the other, at the edges along the crossing `c`. -/
noncomputable def coneMorphism (X : (Fin 3 → Bool) → Smoothing 6) (c : Fin 3)
    (D : cubeSum X ⟶ cubeSum X) : cubeSum X ⟶ cubeSum X :=
  fun a b => if a c = b c then 0 else D a b

/-- The retraction `G₀` of Lemma 4.5, that of Figure 6, with the identity on the other layer:
`1 - h₀ d₀`. -/
noncomputable def layerRetraction (X : (Fin 3 → Bool) → Smoothing 6) (c : Fin 3)
    (D : cubeSum X ⟶ cubeSum X) : cubeSum X ⟶ cubeSum X :=
  𝟙 (cubeSum X) - layerHomotopy X c ≫ layerDiff X c D

/-- The inclusion `F₀` of Lemma 4.5, that of Figure 6, with the identity on the other layer:
`1 - d₀ h₀`. -/
noncomputable def layerInclusion (X : (Fin 3 → Bool) → Smoothing 6) (c : Fin 3)
    (D : cubeSum X ⟶ cubeSum X) : cubeSum X ⟶ cubeSum X :=
  𝟙 (cubeSum X) - layerDiff X c D ≫ layerHomotopy X c

/-- The morphism `G̃₀` of Figure 8 from a bracket, the cone of `Ψ`, onto the cone in which the
layer with the bigon is replaced by its retract, as a matrix of two layers: `G₀` inside a layer,
and between the layers the homotopy followed by `Ψ`, with the sign of the cube.  It has no entry
into a smoothing that is contracted. -/
noncomputable def coneRetract (X : (Fin 3 → Bool) → Smoothing 6) (c : Fin 3)
    (D : cubeSum X ⟶ cubeSum X) : cubeSum X ⟶ cubeSum X :=
  fun a b => if IsConeVertex X c b then
    if a c = b c then layerRetraction X c D a b
    else -(layerHomotopy X c ≫ coneMorphism X c D) a b
  else 0

/-- The morphism `F̃₀` of Figure 8 from the smaller cone into the bracket, as a matrix of two
layers: `F₀` inside a layer, and between the layers `Ψ` followed by the homotopy, with the sign
of the cube; the latter is zero unless the bigon is in the target layer of `Ψ` (the second half of
Lemma 4.5). -/
noncomputable def coneInclusion (X : (Fin 3 → Bool) → Smoothing 6) (c : Fin 3)
    (D : cubeSum X ⟶ cubeSum X) : cubeSum X ⟶ cubeSum X :=
  fun a b => if IsConeVertex X c a then
    if a c = b c then layerInclusion X c D a b
    else -(coneMorphism X c D ≫ layerHomotopy X c) a b
  else 0

/-- The sign at the vertex `a` of the passage from the cube, whose crossings are ordered by
number, to the cone on the crossing `c` (Lemma 4.4), in which that crossing comes first: the
sign of the edge of the cube at `c` that ends at `a`. -/
def coneSign (c : Fin 3) (a : Fin 3 → Bool) : ℤ :=
  if a c then cubeSign inferInstance (Function.update a c false) a else 1

/-- The sign that Figure 9 puts on the identification of the two cones: `-1` in the highest
degree of the cone, `1` below. -/
def figureNineSign (X : (Fin 3 → Bool) → Smoothing 6) (c : Fin 3) (a : Fin 3 → Bool) : ℤ :=
  if ∀ b, IsConeVertex X c b → cubeHeight b ≤ cubeHeight a then -1 else 1

/-- The identification of the cones of the two sides by isotopy: a smoothing of the one cone
goes to the smoothing of the other that is the same picture, the same arcs and no circle, by the
product cobordism, with the sign of Figure 9 carried from the cones to the two cubes. -/
noncomputable def coneIdent (X Y : (Fin 3 → Bool) → Smoothing 6) (c : Fin 3) :
    cubeSum X ⟶ cubeSum Y :=
  fun a b =>
    if hab : IsConeVertex X c a ∧ IsConeVertex Y c b ∧ Fintype.card (X a).Loop = 0 ∧
        Fintype.card (Y b).Loop = 0 ∧ (Y b).pair = (X a).pair then
      (coneSign c a * coneSign c b * figureNineSign X c a) •
        Cob3l.homMk (Cobordism.curtains (X a) (Y b) hab.2.2.2.2)
    else 0

/-- **The chain map of the third Reidemeister move** (Lemma 4.5 with Figure 8, and Figure 9 of
the source), by its entries from the smoothings of the triangle `triangle h` to those of
`triangle' h`.  Either bracket is the cone on the crossing `triangleCut h`, one layer of which
has a bigon; the homotopy `h` of its circle contracts three smoothings.  The two cones that are
left have the same five pictures and are identified by them, `ι`, with the signs of Figure 9:
`-1` in the highest degree, `1` below.  The chain map is the composite of `G̃₀` of Figure 8 on
the first triangle, the identification of the two cones and `F̃₀` of Figure 8 on the second,
which is `(1 - h d) ι (1 - d' h')`: the homotopy equivalence of Lemma 4.5 from the bracket of the
first triangle onto its cone, `ι`, and the homotopy equivalence of Lemma 4.5 into the bracket of
the second triangle.  For the heights `0`, `1`, `2` the signed product cobordisms among its
entries are one with the sign `-1` and five with `+1`, and its entry between the two smoothings
with a circle is, up to sign, the cobordism that Remark 4.6 singles out, a monkey saddle with a
cap and a cup.  For every order of the heights it is, up to sign and up to homotopy, the only
homotopy equivalence of degree `0` between the two brackets, so that the choices in the
construction do not matter.

See more: bar-natan-tangles-cobordisms p.19
See more: bar-natan-tangles-cobordisms p.20
See more: bar-natan-tangles-cobordisms p.21
Convention: Remark 4.6 unravelled at all six height orders (cut at two strands the third passes wholly over or under): Figure 8's G̃₀, isotopy, F̃₀, with h₀ Figure 6's signed as cube edges and, on isotopies, -1 in top degree (Figure 9) times cube reordering; unique up to sign and homotopy. -/
noncomputable def triangleEntry (h : Equiv.Perm (Fin 3)) (s : (triangle h).State)
    (t : (triangle' h).State) :
    Cob3l.of ((triangle h).smoothing s) ⟶ Cob3l.of ((triangle' h).smoothing t) :=
  (coneRetract (triangle h).smoothing (triangleCut h)
      (cubeDiff (triangle h).cubeEdgeMap inferInstance) ≫
    coneIdent (triangle h).smoothing (triangle' h).smoothing (triangleCut h) ≫
    coneInclusion (triangle' h).smoothing (triangleCut h)
      (cubeDiff (triangle' h).cubeEdgeMap inferInstance)) s t

/-- **The chain map of the third Reidemeister move, backwards** (Lemma 4.5 with Figure 8 of
the source), by its entries from the smoothings of `triangle' h` to those of `triangle h`: the
mirror image `(1 - h' d') ι' (1 - d h)` of `BarNatan.triangleEntry`, with the same homotopies
and the identification `ι'` of the five smoothings that are not contracted read backwards.
It is a homotopy inverse of `BarNatan.triangleEntry`, the two making the homotopically
invertible morphisms of Remark 4.6, and it is, up to sign and up to homotopy, the only homotopy
equivalence of degree `0` in its direction.

See more: bar-natan-tangles-cobordisms p.19
See more: bar-natan-tangles-cobordisms p.20
See more: bar-natan-tangles-cobordisms p.21
Convention: the other of Remark 4.6's two invertible morphisms: G̃₀ of the second side (1 - h'd', h' Lemma 4.5's h₀), the cone identification backwards, F̃₀ of the first side (1 - dh). All six height orders; crossings ordered by number; reordering signs, -1 on the retract in the second variant, as forwards. -/
noncomputable def triangleEntryInv (h : Equiv.Perm (Fin 3)) (t : (triangle' h).State)
    (s : (triangle h).State) :
    Cob3l.of ((triangle' h).smoothing t) ⟶ Cob3l.of ((triangle h).smoothing s) :=
  reducedHom (cubeDiff (triangle' h).cubeEdgeMap inferInstance)
    (circleHomotopy (triangle' h).smoothing inferInstance
      (triangleEdge (triangle h).oddOver false) (triangleCircle (triangle h).oddOver)
      (triangleEdge (triangle h).oddOver true))
    (cubeDiff (triangle h).cubeEdgeMap inferInstance)
    (circleHomotopy (triangle h).smoothing inferInstance
      (triangleEdge (triangle h).oddOver false) (triangleCircle (triangle h).oddOver)
      (triangleEdge (triangle h).oddOver true))
    (circleIdentInv (triangle h).smoothing (triangle' h).smoothing
      (triangleEdge (triangle h).oddOver false) (triangleCircle (triangle h).oddOver)
      (triangleEdge (triangle h).oddOver true) (triangleIdent (triangle h).oddOver)
      (triangleSign (triangle h).oddOver)) t s

end Triangle

end BarNatan
