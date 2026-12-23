/-
Dotted cobordisms placed into the holes of an arc diagram.
-/
import Canon.BarNatan.Cob3Dot
import Canon.BarNatan.PlanarComposition

/-!
# Planar composition of dotted cobordisms

Dotted cobordisms placed into the holes of an arc diagram `D` form a dotted cobordism between
the smoothings obtained by placing their bottoms and their tops into the holes of `D`.  The
surface is the one glued from the underlying cobordisms (`BarNatan.ArcDiagram.map`): the
cobordisms sit in the cylinders over the holes and are joined by the curtains over the arcs of
`D`.  The dots stay where they are, so a component of the glued surface carries the dots of all
the components of the cobordisms in the holes that it is made of.  Extended to formal
combinations of dotted cobordisms, linearly in each hole, this gluing gives the operation of a
planar arc diagram on the morphisms of the categories `Cob3Dotl R k`.

## Main definitions

* `BarNatan.ArcDiagram.dotMap`: the planar composition of dotted cobordisms, the dotted
  cobordism obtained by placing dotted cobordisms into the holes of an arc diagram.
* `BarNatan.ArcDiagram.dotMapClass`: the class in `Cob3Dotl` of the formal combination of dotted
  cobordisms glued from formal combinations of dotted cobordisms, linearly in each hole.
* `BarNatan.ArcDiagram.dotlMap`: the operation of a planar arc diagram on families of morphisms
  of the categories `Cob3Dotl`, induced by `BarNatan.ArcDiagram.dotMapClass` on the classes of
  `BarNatan.Cob3Dotl.homSetoid`.
-/

open CategoryTheory

namespace BarNatan

variable {k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ}

/-- The formal combinations of dotted cobordisms from the smoothing of `X` to the smoothing of
`Y` that represent one morphism of `Cob3Dotl R k`: two of them are equivalent when they are
related by the local relations and their composites.  A morphism from `X` to `Y` in
`Cob3Dotl R k` is, by the construction of a quotient category, a class of this equivalence
relation. -/
def Cob3Dotl.homSetoid (R : Type) [CommRing R] (X Y : Cob3Dotl R k) : Setoid (X.as ⟶ Y.as) where
  r := HomRel.CompClosure (dottedRel R k) (X := X.as) (Y := Y.as)
  iseqv := (HomRel.compClosure_eq_self (dottedRel R k)).symm ▸ Congruence.equivalence

namespace ArcDiagram

variable {O O' : ∀ i, Smoothing (ks i)}

/-- The number of dots on the component with set of places `K` of the surface obtained by
placing the dotted cobordisms `C i` into the holes of `D`: the sum of the numbers of dots of the
components of the `C i` it is made of.  The curtains over the arcs of `D` and the cylinders over
its closed arcs carry no dot. -/
def mapDots (D : ArcDiagram ι ks k) (C : ∀ i, DottedCobordism (O i) (O' i))
    (K : Finset (D.MapVertex O O')) : ℕ :=
  ∑ i, ((Finset.univ.filter fun p => D.holePort O O' i p ∈ K).image (C i).toCobordism.cls).sum
    fun r => r.sup (C i).dots

/-- The **planar composition of dotted cobordisms**: the dotted cobordism obtained by placing
the dotted cobordism `C i` into the cylinder over the hole `i` of the arc diagram `D`, for every
`i`.  Its surface is glued from the surfaces of the `C i` as in `BarNatan.ArcDiagram.map`:
inside the cylinder over the output disk, the `C i` sit in the cylinders over the holes and are
joined along the vertical lines over the marked points of the holes by the curtains over the
arcs of `D`, and the cylinders over the closed arcs of `D` are added.  The weight of a component
of the glued surface is the sum of the weights of the components of the `C i` it contains, which
gives its genus.  The dots are kept: a component of the glued surface carries the dots of all
the components of the `C i` that it contains, and the components without boundary are those of
the `C i`, each with its genus and its dots.

Convention: this is the placing of cobordisms into the cylindrical holes of Section 5, for the dotted cobordisms of Section 11.2; for a planar arc diagram the formula for the genus is exact, outside planar arc diagrams it is rounded down, negative values read as `0`.

See more: bar-natan-tangles-cobordisms p.23
See more: bar-natan-tangles-cobordisms p.51 -/
def dotMap (D : ArcDiagram ι ks k) (C : ∀ i, DottedCobordism (O i) (O' i)) :
    DottedCobordism (D.smoothing O) (D.smoothing O') where
  rel := (D.map fun i => (C i).toCobordism).rel
  decRel := (D.map fun i => (C i).toCobordism).decRel
  rel_pair := (D.map fun i => (C i).toCobordism).rel_pair
  rel_pair' := (D.map fun i => (C i).toCobordism).rel_pair'
  genus := (D.map fun i => (C i).toCobordism).genus
  genus_congr := (D.map fun i => (C i).toCobordism).genus_congr
  dots := fun x => D.mapDots C (D.mapCls (fun i => (C i).toCobordism) (D.outPort O O' x))
  dots_congr := fun _ _ h => congrArg (D.mapDots C) (Finset.filter_congr fun _ _ =>
    ⟨fun hz => (D.mapGlue fun i => (C i).toCobordism).trans
        ((D.mapGlue fun i => (C i).toCobordism).symm h) hz,
      fun hz => (D.mapGlue fun i => (C i).toCobordism).trans h hz⟩)
  closed := ∑ i, (C i).closed

variable (R : Type) [CommRing R]

/-- The class in `Cob3Dotl R k` of the formal combination of dotted cobordisms obtained by
placing formal combinations of dotted cobordisms `x i` into the holes of the arc diagram `D`,
linearly in each hole: the sum, over all choices of one dotted cobordism from each of the `x i`,
of the class of the dotted cobordism glued from the chosen ones by `BarNatan.ArcDiagram.dotMap`,
multiplied by the product of their coefficients. -/
noncomputable def dotMapClass (D : ArcDiagram ι ks k) {O O' : ∀ i, Smoothing (ks i)}
    (x : ∀ i, DottedCobordism (O i) (O' i) →₀ R) :
    Cob3Dotl.of R (D.smoothing O) ⟶ Cob3Dotl.of R (D.smoothing O') :=
  ∑ c ∈ Fintype.piFinset fun i => (x i).support,
    (∏ i, x i (c i)) • Cob3Dotl.homMk R (D.dotMap c)

/-- The operation of a planar arc diagram `D` on the morphisms of the categories `Cob³•/l` of
dotted cobordisms modulo the local relations: a family of morphisms `f i` of
`Cob3Dotl R (ks i)`, one for each hole of `D`, is sent to the morphism of `Cob3Dotl R k`
obtained by placing the `f i` into the cylinders over the holes of `D`.  A morphism of
`Cob3Dotl` is a class of formal combinations of dotted cobordisms, and the operation is the map
that the gluing `BarNatan.ArcDiagram.dotMapClass` of formal combinations, linear in each hole,
induces on families of classes: its value at the `f i` is the class of the combination glued
from any combinations whose classes are the `f i`.  A function passes to a finite family of
quotients when it takes one value on families that are equivalent member by member; here this
asks that combinations related hole by hole by the local relations be glued to combinations
with one class.  The definition states this as a condition, and gives zero if it fails.  In a
planar arc diagram the local relations in a hole hold in the glued surfaces, so the condition
holds and zero is never given for want of it.

Convention: this is the operation of Section 5 on morphisms, formed for the dotted cobordisms of Section 11.2 over any commutative ring; the value is the class glued from any combinations representing the morphisms if that class is the same for all of them, zero if not: in a planar diagram it always is.

See more: bar-natan-tangles-cobordisms p.23
See more: bar-natan-tangles-cobordisms p.51 -/
noncomputable def dotlMap (D : ArcDiagram ι ks k) (_hD : D.IsDrawable)
    {X Y : ∀ i, Cob3Dotl R (ks i)} (f : ∀ i, X i ⟶ Y i) :
    Cob3Dotl.of R (D.smoothing fun i => Cob3Dotl.smoothing R (X i)) ⟶
      Cob3Dotl.of R (D.smoothing fun i => Cob3Dotl.smoothing R (Y i)) :=
  open Classical in
  if h : ∀ x y : ∀ i, (X i).as ⟶ (Y i).as,
      (∀ i, HomRel.CompClosure (dottedRel R (ks i)) (x i) (y i)) →
        D.dotMapClass R x = D.dotMapClass R y then
    Quotient.finLiftOn (S := fun i => Cob3Dotl.homSetoid R (X i) (Y i)) f
      (fun x => D.dotMapClass R x) h
  else 0

end ArcDiagram

end BarNatan
