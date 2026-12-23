/-
The satellite functor of a framed tangle: cables and the chain maps of dots and annuli.
-/
import Canon.BarNatan.DottedKob
import Canon.CategoryTheory.Preadditive.Graded
import Canon.FoamCategories.Kirby.ColouredExtension
import Canon.FoamCategories.Kirby.Framing
import Canon.FoamCategories.Kirby.LocalMove

/-!
# The satellite of a framed tangle

The framing thickens each closed component of a framed tangle to an annulus, and `n` essential
circles in it become `n` parallels of the component.  A diagram of the cable is cut into a tower:
at every level a junction, then the cabled layer.  A dot is put at a marked point of its
component.  An annulus between two neighbouring parallels is given by its movie: a small circle is
born at the marked point, isotopies stretch it segment by segment along the component until its
ends meet, and a saddle joins them.

The degrees are Khovanov's for the directed cable, less what a normalisation `ν` takes off for its
writhe: half of the writhe, which handle slides need, unless `ν` says otherwise.

## Main definitions

* `FoamCat.cableTower`: the tower of a cable.
* `FoamCat.TangleMarking.annulusTower`: the towers of the movie of an annulus.
* `FoamCat.IsAnnulusBirth`, `FoamCat.IsAnnulusDeath`: the maps of annuli, by their movies.
* `FoamCat.IsSatelliteFunctor`: the satellite functor of a framed tangle.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

variable {r : ℕ} {u v : List Bool}

/-- The strands at the level `j` of a diagram with bottom ends directed as `u`. -/
def levelWord (u : List Bool) (ls : List (TangleLayer r)) : ℕ → List (TangleStrand r)
  | 0 => u.map fun b => (none, b)
  | j + 1 => (ls[j]?).elim [] (Layer.cod TangleStrand.reverse PEmpty.elim)

/-- The numbers of the segments of a layer at its points below. -/
def bottomSlots (l : TangleLayer r) : List ℕ :=
  let p := l.1.length
  match l.2.1 with
  | .inl f => f.elim
  | .inr (.inl _) => List.range p ++ [p, p] ++ List.range' (p + 1) l.2.2.length
  | .inr (.inr (.inl _)) => List.range p ++ List.range' (p + 1) l.2.2.length
  | .inr (.inr (.inr _)) => List.range p ++ [p, p + 1] ++ List.range' (p + 2) l.2.2.length

/-- The numbers of the segments of a layer at its points above. -/
def topSlots (l : TangleLayer r) : List ℕ :=
  let p := l.1.length
  match l.2.1 with
  | .inl f => f.elim
  | .inr (.inl _) => List.range p ++ List.range' (p + 1) l.2.2.length
  | .inr (.inr (.inl _)) => List.range p ++ [p, p] ++ List.range' (p + 1) l.2.2.length
  | .inr (.inr (.inr _)) => List.range p ++ [p + 1, p] ++ List.range' (p + 2) l.2.2.length

/-- The place, from the left, of a turnback after the first `a` of the parallels of the strand `x`,
or after all of them: they are counted from the left along the direction of `x`, and there are `A`
of them below the turnback and `B` above. -/
def turnbackPlace (a : ℕ) (x : TangleStrand r) (A B : ℕ) : ℕ :=
  if x.2 then min a (min A B) else min A B - a

/-- The pieces of a junction, from the strands at its level with their multiplicities below and
above: where these differ by two a turnback takes up the two parallels more, `off` counting what
lies to the left. -/
def junctionWord (a : ℕ) : ℕ → List (TangleStrand r × ℕ × ℕ) → List PlanarPiece
  | _, [] => []
  | off, (x, A, B) :: R =>
    let place := off + turnbackPlace a x A B
    (if B = A + 2 then [.cup place] else if A = B + 2 then [.cap place] else []) ++
      junctionWord a (off + B) R

/-- The junction at the strands `w` with the multiplicities `A` below and `B` above. -/
def rowWord (a : ℕ) (w : List (TangleStrand r)) (A B : List ℕ) : List PlanarPiece :=
  junctionWord a 0 (w.zip (A.zip B))

/-- The number of crossings of the sign `ε` in a diagram. -/
def crossingCount (ε : ℤ) (ls : List (TangleLayer r)) : ℕ :=
  ls.countP fun l => match l.2.1 with
    | .inr (.inr (.inr (x, y, o))) => crossingSign x y o = ε
    | _ => false

/-- The multiplicities of a cable: `m i` for the component `i` and one for an arc. -/
def cableBase (m : Fin r → ℕ) : Option (Fin r) → ℕ
  | none => 1
  | some i => m i

/-- The multiplicity of each segment in a cable. -/
def segmentBase (ls : List (TangleLayer r)) (m : Fin r → ℕ) (s : ℕ × ℕ) : ℕ :=
  (segmentAt ls s).elim 0 fun σ => cableBase m σ.strand.1

/-- The multiplicities with two parallels more on the segments in `J`. -/
abbrev grownMultiplicity (ls : List (TangleLayer r)) (m : Fin r → ℕ) (J : List (ℕ × ℕ))
    (s : ℕ × ℕ) : ℕ :=
  segmentBase ls m s + if s ∈ J then 2 else 0

/-- The cable of a layer whose segment `s` becomes `μ s` parallels, directed alternately. -/
def cabledLayer (l : TangleLayer r) (μ : ℕ → ℕ) : List (TangleLayer r) :=
  cableLayer (fun s => ((layerSegments l 0)[s]?).elim [] fun σ => parallelStrands (μ s) σ.strand) l

/-- The stage in a tower of the junction at the level `j`, two stages making up each level. -/
abbrev junctionPosition (j : ℕ) : ℕ := 2 * j

/-- The cables of the layers of a diagram, in which the segment `s` becomes `μ s` parallels. -/
abbrev cabledLayers (ls : List (TangleLayer r)) (μ : ℕ × ℕ → ℕ) : List (List (TangleLayer r)) :=
  List.zipWith cabledLayer ls ((List.range ls.length).map fun j s => μ (j, s))

/-- A diagram cut into the blocks `D`, as a tower of stages: there is a junction below each block
and one at the top, the junction number `j` with the pieces `J j`.  The shifts of all stages add up
to those of Khovanov's complex of the diagram. -/
def blockTower (D : List (List (TangleLayer r))) (J : ℕ → List PlanarPiece) : List TowerStage :=
  let stages := D.map fun ls => TowerStage.balanced (ls.map PlanarPiece.ofLayer)
  let pos : ℤ := crossingCount 1 D.flatten
  let neg : ℤ := crossingCount (-1) D.flatten
  let h := -neg - (stages.map TowerStage.hShift).sum
  let d := pos - 2 * neg - (stages.map TowerStage.qShift).sum
  (List.range (D.length + 1)).flatMap fun j =>
    ⟨if j = 0 then h else 0, if j = 0 then d else 0, J j⟩ :: stages[j]?.toList

/-- **The cable of a framed tangle**, as a tower of stages: the component `i` becomes `m i`
parallels with alternating directions.  There is an empty junction at every level and a cabled layer
above each junction but the last.  Together the stages are the diagram of the cable, in which a cup
becomes nested cups, a cap nested caps and a crossing a grid of crossings
(`FoamCat.flatMap_word_cableTower`).  If the tangle draws a link, they draw its cable in a tube with
the framing of the diagram (`FoamCat.FramedTangle.IsDiagramOf.exists_wordReading_cableTower`).  The
complex of this tower is the Khovanov complex of the oriented tangle diagram of the cable, whose
parallels are directed alternately (`FoamCat.nonempty_cableTower_homotopyEquiv`).

Convention: the cable alone, p.44's blackboard cable as a list of words, directed as in HRW p.67; its complex is `towerComplex`, p.67's functor `IsSatelliteFunctor`. Degrees are Khovanov's for the directed cable, split among the stages; p.45's half of the writhe comes off in `normalizedTower`. In full: p.44's diagram of a cable, as words, directed as in HRW p.67, in the degrees of the directed cable's complex, so with Khovanov's shifts `-n₋` and `n₊ - 2n₋`, split among the stages: half the crossings come off both, rounded down, in the layers, and the lowest junction makes up the difference. p.45's half of the writhe, fixed by parities of `m`, comes off in satellites that ask for it (`normalizedTower`); a shift is immaterial (HRW p.68).

See more: ren-willis-khovanov-homology-exotic p.44
See more: hrw-kirby-color-khovanov p.67
See more: glw-annular-khovanov-homology p.22
See more: ren-willis-khovanov-homology-exotic p.45
See more: hrw-kirby-color-khovanov p.68
See more: bar-natan-tangles-cobordisms p.24
See more: sullivan-zhang-kirby-belts-categorified p.18 -/
def cableTower (T : FramedTangle r u v) (m : Fin r → ℕ) : List TowerStage :=
  blockTower (cabledLayers T.layers (segmentBase T.layers m)) fun _ => []

/-- The tower `S` of a diagram of writhe `w` with the degrees `ν w` off, or half of the writhe if no
`ν` is given.  The writhe is the difference of the shifts `n₊ - 2n₋` and `-n₋` of Khovanov's
complex. -/
def normalizedTower (ν : Option (ℤ → ℤ × ℤ)) (S : List TowerStage) : List TowerStage :=
  let w := (S.map TowerStage.qShift).sum - (S.map TowerStage.hShift).sum
  let d := ν.elim (w / 2, 3 * w / 2) fun ν => ν w
  S.modifyHead (.addShift (-d.1) (-d.2))

variable {k : Type} [CommRing k]

/-- A choice, for every closed component, of a way once around it; the component is marked at
the point where this way begins. -/
abbrev TangleMarking (T : FramedTangle r u v) : Type :=
  {path : Fin r → List (ℕ × ℕ) // ∀ i, IsCircuit T.layers i (path i)}

/-- The segments of each component in order. -/
abbrev TangleMarking.path {T : FramedTangle r u v} (M : TangleMarking T) :
    Fin r → List (ℕ × ℕ) :=
  M.1

variable {T : FramedTangle r u v}

/-- The way of each component goes once around it. -/
theorem TangleMarking.isCircuit (M : TangleMarking T) (i : Fin r) :
    IsCircuit T.layers i (M.path i) :=
  M.2 i

/-- The marked point of a component: a level and a place. -/
def TangleMarking.point (M : TangleMarking T) (i : Fin r) : ℕ × ℕ :=
  ((M.path i).head?.bind (segmentAt T.layers)).elim (0, 0) Segment.tail

/-- A tower with the quantum shifts `q i` added to the junctions at the marked points. -/
def TangleMarking.addShifts (M : TangleMarking T) (q : Fin r → ℤ) (S : List TowerStage) :
    List TowerStage :=
  S.mapIdx fun p x =>
    (x.1, x.2.1 + ∑ i, if junctionPosition (M.point i).1 = p then q i else 0, x.2.2)

/-- The tuple of colours `q^(t j) c^(m j)`. -/
abbrev powerTuple (k : Type) [CommRing k] (t : Fin r → ℤ) (m : Fin r → ℕ) :
    Fin r → ShiftedDottedTL k :=
  fun j => ShiftedDottedTL.obj k (t j) (m j)

/-- A generator with `a` strands on its left and `b` on its right in the colour of the component
`i`, the identity in the other colours. -/
def tupleGen (g : DottedTLGen) (t : Fin r → ℤ) (m : Fin r → ℕ) (i : Fin r) (a b : ℕ)
    (hn : a + g.dom + b = m i) :
    powerTuple k t m ⟶ powerTuple k (Function.update t i (t i - g.degree))
      (Function.update m i (a + g.cod + b)) :=
  fun l => if h : l = i then
      eqToHom (by subst h; rfl) ≫
        ShiftedDottedTL.gen (t := t i) (s := t i - g.degree) g a b hn rfl (by ring) ≫
          eqToHom (by subst h; simp [powerTuple])
    else eqToHom (by simp [powerTuple, h])

/-- The tower of the cable of the colours `q^(t j) c^(m j)`: `m j` parallels, in the normalisation
`ν`, and the shift `-t j` at the marked point. -/
def TangleMarking.colourTower (M : TangleMarking T) (t : Fin r → ℤ) (m : Fin r → ℕ)
    (ν : Option (ℤ → ℤ × ℤ) := none) : List TowerStage :=
  M.addShifts (fun j => -t j) (normalizedTower ν (cableTower T m))

/-- The multiplicities of the strands at a level, in the layer below it. -/
def belowMultiplicities (u : List Bool) (ls : List (TangleLayer r)) (base : Option (Fin r) → ℕ)
    (μ : ℕ × ℕ → ℕ) : ℕ → List ℕ
  | 0 => (levelWord u ls 0).map fun x => base x.1
  | i + 1 => (ls[i]?).elim [] fun l => (topSlots l).map fun s => μ (i, s)

/-- The multiplicities of the strands at a level, in the layer above it. -/
def aboveMultiplicities (u : List Bool) (ls : List (TangleLayer r)) (base : Option (Fin r) → ℕ)
    (μ : ℕ × ℕ → ℕ) (j : ℕ) : List ℕ :=
  (ls[j]?).elim ((levelWord u ls j).map fun x => base x.1) fun l =>
    (bottomSlots l).map fun s => μ (j, s)

/-- The place from the left at the marked level of the parallel `a` of `n`, counted from the left
along the component `i`. -/
def TangleMarking.markedStrand (M : TangleMarking T) (m : Fin r → ℕ) (i : Fin r) (a : ℕ) : ℕ :=
  let w := levelWord u T.layers (M.point i).1
  ((w.take (M.point i).2).map fun x => cableBase m x.1).sum +
    if (w[(M.point i).2]?).elim true Prod.snd then a else m i - 1 - a

/-- A chain map made of discs: all components of the cobordism between two summands are discs
without dots. -/
def IsDiscMap {n : ℕ} {X Y : TangleKom k n} (f : X.1 ⟶ Y.1) : Prop :=
  ∀ i x y, ∃ C : Cobordism ((X.1.X i).X x).smoothing ((Y.1.X i).X y).smoothing,
    (DottedCobordism.ofCobordism C).IsDisks ∧
      (f.f i x y).hom = Cob3Dotl.homMk k (DottedCobordism.ofCobordism C)

/-- A birth, a saddle or a death in the stage number `pos`, whose word changes from `w` to `w'` by
discs, stacked with identities. -/
def IsMorseMove {n b : ℕ} (pos : ℕ) (w w' : List PlanarPiece) {S S' : List TowerStage}
    {hS : towerAfter n S = b} {hS' : towerAfter n S' = b}
    (f : towerObj k n S hS ⟶ towerObj k n S' hS') : Prop :=
  ∃ (pre post : List TowerStage) (x x' : TowerStage)
    (q : towerAfter (towerAfter n pre) [x'] = towerAfter (towerAfter n pre) [x])
    (Ψ : (towerComplex k (towerAfter n pre) [x]).1 ⟶
      (castTop q (towerComplex k (towerAfter n pre) [x'])).1),
    pre.length = pos ∧ x.word = w ∧ x'.word = w' ∧ IsDiscMap Ψ ∧ IsLocalMove pre post Ψ f

/-- The stages `B` and `B'` are isotopic diagrams on `n` strands: their words are those of diagrams
of directed strands that are regularly isotopic. -/
def AreIsotopic (n : ℕ) (B B' : List TowerStage) : Prop :=
  ∃ (r : ℕ) (s s' : List (TangleStrand r)) (D D' : {ls : List (TangleLayer r) //
      IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim s ls s'}),
    s.length = n ∧ D.1.map PlanarPiece.ofLayer = B.flatMap TowerStage.word ∧
      D'.1.map PlanarPiece.ofLayer = B'.flatMap TowerStage.word ∧ RegularIsotopic D D'

/-- The map of an isotopy of the three stages from the number `pos` on: a homotopy equivalence of
their complexes, stacked with identities. -/
def IsIsotopyMove {n b : ℕ} (pos : ℕ) {S S' : List TowerStage} {hS : towerAfter n S = b}
    {hS' : towerAfter n S' = b} (f : towerObj k n S hS ⟶ towerObj k n S' hS') : Prop :=
  ∃ (pre post : List TowerStage) (x y z x' y' z' : TowerStage)
    (q : towerAfter (towerAfter n pre) [x', y', z'] = towerAfter (towerAfter n pre) [x, y, z])
    (Ψ : HomotopyEquiv (towerComplex k (towerAfter n pre) [x, y, z]).1
      (castTop q (towerComplex k (towerAfter n pre) [x', y', z'])).1),
    pre.length = pos ∧ AreIsotopic (towerAfter n pre) [x, y, z] [x', y', z'] ∧
      IsLocalMove pre post Ψ.hom f

/-- **The diagrams of the movie of an annulus** that is born between the parallels `a` and `a + 1`
of the component `i`, as towers.  At first there is a small circle at the marked point.  After `p`
steps it runs along the first `p` segments of the component, which so have two parallels more, and
turns back at the ends of this way.  At last its two turnbacks are back to back at the marked point.
Regular isotopies lead from each diagram to the next (`FoamCat.TangleMarking.annulusTower_movie`).

The maps of the movie add to these degrees the shifts of the colours at the marked points, and a
further one at that of `i`, with which they have degree zero.

See more: glw-annular-khovanov-homology p.28
See more: hrw-kirby-color-khovanov p.68
See more: bar-natan-tangles-cobordisms p.30
Convention: the half of GLW's movie in which a small circle grows, HRW's annulus of p.68 from `m i` parallels to two more; the circle that shrinks meanwhile is another annulus. One diagram for each segment passed, the last also for later `p`; `a` beyond `m i` counts as `m i`. Degrees as for `cableTower`. In full: only the component that grows, for HRW's annulus of p.68, from `m i` parallels to two more. A diagram for each segment that the circle has passed, the last also for later `p`; the maps add the colours' shifts at the marked points, and there `δ` besides, by which they have degree zero. -/
def TangleMarking.annulusTower (M : TangleMarking T) (m : Fin r → ℕ) (i : Fin r) (a p : ℕ) :
    List TowerStage :=
  let μ := grownMultiplicity T.layers m ((M.path i).take p)
  blockTower (cabledLayers T.layers μ) fun j =>
    let turnbacks := rowWord a (levelWord u T.layers j)
    let below := belowMultiplicities u T.layers (cableBase m) μ j
    let above := aboveMultiplicities u T.layers (cableBase m) μ j
    if (M.point i).1 = j ∧ (p = 0 ∨ (M.path i).length ≤ p) then
      let middle := below.set (M.point i).2 (if p = 0 then m i + 2 else m i)
      turnbacks below middle ++ turnbacks middle above
    else turnbacks below above

/-- The towers of the movie of an annulus in the degrees of satellites: those of `colourTower`, with
the shift at the marked point of `i` changed by `δ`. -/
def TangleMarking.movieTower (M : TangleMarking T) (t : Fin r → ℤ) (m : Fin r → ℕ) (i : Fin r)
    (a : ℕ) (δ : ℤ) (p : ℕ) (ν : Option (ℤ → ℤ × ℤ) := none) : List TowerStage :=
  M.addShifts (fun j => -t j + if j = i then δ else 0) (normalizedTower ν (M.annulusTower m i a p))

variable {ν : Option (ℤ → ℤ × ℤ)}

/-- The maps `φ p`, from the tower `S 0` to `S p`, stretch a small circle along the first `p`
segments of the way `P`, one segment after another, by isotopies of a segment and the two junctions
at its ends. -/
def IsStretching (P : List (ℕ × ℕ)) {n b : ℕ} {S : ℕ → List TowerStage}
    (h : ∀ p, towerAfter n (S p) = b)
    (φ : ∀ p, towerObj k n _ (h 0) ≅ towerObj k n _ (h p)) : Prop :=
  φ 0 = Iso.refl _ ∧ ∀ p < P.length,
    IsIsotopyMove (junctionPosition (P.getD p (0, 0)).1) ((φ p).inv ≫ (φ (p + 1)).hom)

/-- **The map of an annulus born between two parallels** `a` and `a + 1` of the component `i`, from
the cable with the multiplicities `m` to that with `m'`: a small circle is born at the marked point,
isotopies stretch it once along the component, and a saddle joins its ends; elsewhere it is the
identity.  The birth and the saddle are made of discs.  Both cables have the degrees of the
normalisation `ν`.  Over a field the maps of an annulus between two parallels are the unit multiples
of one of them (`FoamCat.exists_isAnnulusBirth_iff_smul`).

See more: hrw-kirby-color-khovanov p.68
See more: hrw-kirby-color-khovanov p.20
See more: bar-natan-tangles-cobordisms p.30
Convention: p.68's annulus (the cup of p.20) by its movie (p.30), up to a unit, the freedom that a functoriality fix removes: for an isotopy any homotopy equivalence of the stages moved; over a field all maps so made are unit multiples of each other. `a` counts from the left along the component. In full: p.68's annulus (the cup of p.20) by a movie as on p.30, up to a unit, the freedom that a functoriality fix removes: discs for the birth and the saddle, any homotopy equivalence of the three stages moved for an isotopy. It is the identity elsewhere. -/
def IsAnnulusBirth (M : TangleMarking T) (t t' : Fin r → ℤ) (m m' : Fin r → ℕ) (i : Fin r) (a : ℕ)
    (hX : towerAfter u.length (M.colourTower t m ν) = v.length)
    (hY : towerAfter u.length (M.colourTower t' m' ν) = v.length)
    (f : towerObj k u.length (M.colourTower t m ν) hX ⟶
      towerObj k u.length (M.colourTower t' m' ν) hY) : Prop :=
  let S (p : ℕ) := M.movieTower t m i a (-1) p ν
  a ≤ m i ∧ t' = t ∧ m' = Function.update m i (m i + 2) ∧
    ∃ (h : ∀ p, towerAfter u.length (S p) = v.length)
      (φ : ∀ p, towerObj k u.length _ (h 0) ≅ towerObj k u.length _ (h p))
      (b : towerObj k u.length _ hX ⟶ towerObj k u.length _ (h 0))
      (s : towerObj k u.length _ (h (M.path i).length) ⟶ towerObj k u.length _ hY),
      (∃ g, IsMorseMove (junctionPosition (M.point i).1) [] [.cup g, .cap g] b) ∧
        IsStretching (M.path i) h φ ∧
        (∃ g, IsMorseMove (junctionPosition (M.point i).1) [.cap g, .cup g] [] s) ∧
        f = b ≫ (φ (M.path i).length).hom ≫ s

/-- **The map of an annulus dying between two parallels** `a` and `a + 1` of the component `i`, from
the cable with the multiplicities `m'` to that with `m`: a saddle at the marked point cuts the two
parallels, isotopies shrink them along the component to a small circle, and this dies; elsewhere it
is the identity.  The saddle and the death are made of discs.  Both cables have the degrees of the
normalisation `ν`.  Over a field the maps of an annulus between two parallels are the unit multiples
of one of them (`FoamCat.exists_isAnnulusDeath_iff_smul`).  Over a field of characteristic zero
there is a functor on the dotted Temperley-Lieb category whose values at the caps are such maps
(`FoamCat.exists_isSatelliteFunctor_normalised`).

See more: hrw-kirby-color-khovanov p.68
See more: hrw-kirby-color-khovanov p.20
See more: bar-natan-tangles-cobordisms p.30
Convention: p.68's annulus (the cap of p.20) by its movie (p.30), up to a unit, the freedom that a functoriality fix removes: for an isotopy any homotopy equivalence of the stages moved; over a field all maps so made are unit multiples of each other. `a` counts from the left along the component. In full: p.68's annulus (the cap of p.20) by a movie as on p.30, up to a unit, the freedom that a functoriality fix removes: discs for the saddle and the death, any homotopy equivalence of the three stages moved for an isotopy. It is the identity elsewhere. -/
def IsAnnulusDeath (M : TangleMarking T) (t' t : Fin r → ℤ) (m' m : Fin r → ℕ) (i : Fin r) (a : ℕ)
    (hY : towerAfter u.length (M.colourTower t' m' ν) = v.length)
    (hX : towerAfter u.length (M.colourTower t m ν) = v.length)
    (f : towerObj k u.length (M.colourTower t' m' ν) hY ⟶
      towerObj k u.length (M.colourTower t m ν) hX) : Prop :=
  let S (p : ℕ) := M.movieTower t m i a 1 p ν
  a ≤ m i ∧ t' = t ∧ m' = Function.update m i (m i + 2) ∧
    ∃ (h : ∀ p, towerAfter u.length (S p) = v.length)
      (φ : ∀ p, towerObj k u.length _ (h 0) ≅ towerObj k u.length _ (h p))
      (s : towerObj k u.length _ hY ⟶ towerObj k u.length _ (h (M.path i).length))
      (d : towerObj k u.length _ (h 0) ⟶ towerObj k u.length _ hX),
      (∃ g, IsMorseMove (junctionPosition (M.point i).1) [] [.cap g, .cup g] s) ∧
        IsStretching (M.path i) h φ ∧
        (∃ g, IsMorseMove (junctionPosition (M.point i).1) [.cup g, .cap g] [] d) ∧
        f = s ≫ (φ (M.path i).length).inv ≫ d

/-- The maps of the generator `g` with `a` parallels of the component `i` before it: those of a dot
on the next parallel at the marked point, or of an annulus between two parallels. -/
def TangleMarking.IsGeneratorMap (M : TangleMarking T) (g : DottedTLGen) (t t' : Fin r → ℤ)
    (m m' : Fin r → ℕ) (i : Fin r) (a : ℕ)
    (hX : towerAfter u.length (M.colourTower t m ν) = v.length)
    (hY : towerAfter u.length (M.colourTower t' m' ν) = v.length)
    (f : towerObj k u.length (M.colourTower t m ν) hX ⟶
      towerObj k u.length (M.colourTower t' m' ν) hY) : Prop :=
  match g with
  | .dot => IsDotMap (M.markedStrand m i a) (junctionPosition (M.point i).1) _ _ hX hY f
  | .cup => IsAnnulusBirth M t t' m m' i a hX hY f
  | .cap => IsAnnulusDeath M t t' m m' i a hX hY f

/-- **The satellite functor of a framed tangle.**  For a framed link its homology is functorial
Khovanov homology of the cables, with the maps of annuli and dots
(`FoamCat.IsSatelliteFunctor.nonempty_iso_khovanovCabling`).

The functor `Φ` is `k`-linear in each variable and takes a tuple of colours `q^t cⁿ` to the complex
of the corresponding cable, shifted by their degrees, by natural isomorphisms `e`: a dot goes to the
dotted strand at the marked point, a cup and a cap to the maps of the annuli born and dying between
neighbouring parallels.  In characteristic zero there is one
(`FoamCat.exists_isSatelliteFunctor_normalised`), and any two are isomorphic
(`FoamCat.IsSatelliteFunctor.nonempty_iso_normalised`); for a round circle its homology is the
polynomial representation (`FoamCat.nonempty_iso_unknotFunctor_of_isSatelliteFunctor`).

In the source the functor is Khovanov homology after the cabling of surfaces in space.  Every framed
link in space has a diagram `T` of its mirror image (`RefinedNotions.exists_drawsMirror`), every `T`
without ends is one (`RefinedNotions.exists_tube_drawsMirror`), and the homology of `Φ` is that functor
on all surfaces without dots, so on all annuli (`RefinedNotions.nonempty_iso_dotFree_khovanovCabling`;
the mirror image and the degrees of `ν w = (0, w)` belong to `gl₂` homology).  For an unknot of
framing zero it is that functor with dots too (`RefinedNotions.nonempty_iso_khovanovCabling_unknot`).
It extends to `ABN` in one way (`RefinedNotions.exists_annularFunctor`).  That for other links one
isomorphism serves annuli and dots at once is not proved here: it rests on GLW p.28, by which the
annuli in space have the movies used here.

See more: hrw-kirby-color-khovanov p.67
See more: hrw-kirby-color-khovanov p.68
See more: glw-annular-khovanov-homology p.28
See more: ren-willis-khovanov-homology-exotic p.45
See more: ren-willis-khovanov-homology-exotic p.44
See more: glw-annular-khovanov-homology p.23
See more: sullivan-zhang-kirby-belts-categorified p.26
See more: hrw-kirby-color-khovanov p.21
Convention: p.67's functor on `dTL` (p.68) before homology, to complexes up to homotopy, unique up to isomorphism in char. 0. Annuli by GLW's movies (p.28), up to units (p.23): p.67 leaves the fix open. `ν = some 0`: p.67's degrees; no `ν`: half the writhe off (Ren–Willis p.45). `q^t` and dots lower degrees. In full: `ν = some 0` gives p.67's functor before homology, with complexes up to homotopy as values; without `ν` half of the writhe `w` is off, `(w/2, 3w/2)` rounded down (Ren–Willis p.45), as handle slides need. Annuli have their maps by the movies of GLW p.28, up to units (p.23): `Φ`, a functor, is the fix that p.67 leaves open, any two being isomorphic in characteristic zero. On `dTL`, as `ABN = Mat dTL` (p.21). `w` depends on the parities of the colours alone; orientations only shift (p.68). Tangles need complexes (Sullivan–Zhang p.26). -/
def IsSatelliteFunctor (T : FramedTangle r u v)
    (Φ : (Fin r → ShiftedDottedTL k) ⥤ TangleHomotopyCategory k (u.length + v.length))
    (ν : Option (ℤ → ℤ × ℤ) := none) : Prop :=
  (∀ (i : Fin r) (rest : {j : Fin r // j ≠ i} → ShiftedDottedTL k),
    (Prod.sectR rest (ShiftedDottedTL k) ⋙ colourInsert i ⋙ Φ).Additive ∧
      (Prod.sectR rest (ShiftedDottedTL k) ⋙ colourInsert i ⋙ Φ).Linear k) ∧
  ∃ (M : TangleMarking T)
    (hM : ∀ t m, towerAfter u.length (M.colourTower t m ν) = v.length)
    (e : ∀ t m, Φ.obj (powerTuple k t m) ≅ towerObj k u.length (M.colourTower t m ν) (hM t m)),
    ∀ (g : DottedTLGen) (t : Fin r → ℤ) (m : Fin r → ℕ) (i : Fin r) (a b : ℕ)
      (hn : a + g.dom + b = m i),
      ∃ f, M.IsGeneratorMap g t _ m _ i a (hM t m) (hM _ _) f ∧
        Φ.map (tupleGen g t m i a b hn) ≫ (e _ _).hom = (e t m).hom ≫ f

end FoamCat

end
