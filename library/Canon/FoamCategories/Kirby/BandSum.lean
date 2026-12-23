/-
Band sums of a component of a framed tangle with the push-off of a closed one.
-/
import Canon.FoamCategories.Kirby.Framing
import Canon.FoamCategories.Kirby.Satellite

/-!
# Framed band sums

A component `J` of a framed tangle is slid over a closed component `K` by replacing `J` with the
band sum of its ribbon with that of the push-off `K⁺` of `K`.  Shrinking the band by an isotopy
leaves the picture used here: `J` runs next to `K` at some level, `K⁺` is the parallel of `K`
on that side, and a cap and a cup replace the two neighbouring strands.

## Main definitions

* `FoamCat.IsFramedBandSum`: a framed band sum, up to framed isotopy.
-/

open Diagram.Layered

namespace FoamCat

variable {r : ℕ} {u v : List Bool}

/-- The strands that replace a strand `x` when the component `i` gets a push-off with the name
`c`: on the left of its direction if `side` holds, and run against it if `flip` holds. -/
def pushOffStrands (i : Fin r) (c : Option (Fin r)) (side flip : Bool) (x : TangleStrand r) :
    List (TangleStrand r) :=
  if x.1 = some i then
    let y : TangleStrand r := (c, x.2 != flip)
    if side = x.2 then [y, x] else [x, y]
  else [x]

/-- A diagram with the component `i` doubled by its push-off in the blackboard framing. -/
def pushOffLayers (i : Fin r) (c : Option (Fin r)) (side flip : Bool)
    (ls : List (TangleLayer r)) : List (TangleLayer r) :=
  ls.flatMap fun l => cableLayer
    (fun s => ((layerSegments l 0)[s]?).elim [] fun σ => pushOffStrands i c side flip σ.strand) l

/-- The diagram `T'` is the band sum of `T` along a short band at one level between a strand `z`
of the component `J`, other than `i`, and the strand `w` of `i` beside it: `i` is doubled on the
side of `z`, the push-off takes the name of that component and the direction opposite to `z` at
the band, and there a cap and a cup replace the two of them. -/
def IsShortBandSum (T T' : FramedTangle r u v) (i : Fin r) (J : Option (Fin r)) : Prop :=
  ∃ (j : ℕ) (p q : List (TangleStrand r)) (z w : TangleStrand r),
    w.1 = some i ∧ z.1 ≠ some i ∧ z.1 = J ∧
    ((levelWord u T.layers j = p ++ [z, w] ++ q ∧
        let D := pushOffStrands i z.1 w.2 (w.2 == z.2)
        let push := pushOffLayers i z.1 w.2 (w.2 == z.2)
        T'.layers = push (T.layers.take j) ++
          [(p.flatMap D, .cap z.reverse, w :: q.flatMap D), (p.flatMap D, .cup z, w :: q.flatMap D)]
          ++ push (T.layers.drop j)) ∨
      (levelWord u T.layers j = p ++ [w, z] ++ q ∧
        let D := pushOffStrands i z.1 (!w.2) (w.2 == z.2)
        let push := pushOffLayers i z.1 (!w.2) (w.2 == z.2)
        T'.layers = push (T.layers.take j) ++
          [(p.flatMap D ++ [w], .cap z, q.flatMap D),
            (p.flatMap D ++ [w], .cup z.reverse, q.flatMap D)]
          ++ push (T.layers.drop j)))

/-- **A framed band sum**: `T'` is obtained from `T` by replacing the component `J`, one of the
closed components other than `i` or, for `none`, an arc, with its framed band sum with the
push-off of the closed component `i` along a band.  The sum keeps the name of the component, and
all other components keep their names.

See more: gompf-scharlemann-thompson-property-2r p.3
See more: hrw-kirby-color-khovanov p.3
Convention: the band misses the ribbon between the component and its push-off, as a slide over a handle requires (otherwise invariance fails); it is then shrunk by framed isotopy, so this is a short band sum up to framed isotopy of the diagrams before and after. -/
def IsFramedBandSum (T T' : FramedTangle r u v) (i : Fin r) (J : Option (Fin r)) : Prop :=
  J ≠ some i ∧ ∃ T₀ T₁ : FramedTangle r u v,
    T.IsFramedIsotopic T₀ ∧ IsShortBandSum T₀ T₁ i J ∧ T₁.IsFramedIsotopic T'

end FoamCat
