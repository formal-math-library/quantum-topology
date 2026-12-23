import Canon.Lemmas.BarNatan.ReidemeisterThreeDefs

/-!
# Identities of the second Reidemeister move in the cube of the triangle after the move

The face `010`, `110`, `011`, `111` of the cube of models of the triangle after the third
Reidemeister move is a square as in the second Reidemeister move: its smoothing `010` has a
circle.  This file checks the identities `BarNatan.SquareIds` for this square, read in its two
directions, by evaluating the composites of the cobordisms in the kernel.
-/

namespace BarNatan

set_option maxRecDepth 100000 in
/-- The identities of the second Reidemeister move for the square `110`, `010`, `111`,
`011` of the cube of models of the triangle after the move, whose smoothing `010` has a
circle; the cobordisms along the four edges enter through their labels. -/
theorem triSquareR_c1f
    (aC : Cobordism (triModelR ![true, true, false]) (triModelR ![false, true, false]))
    (aP : Cobordism (triModelR ![true, true, false]) (triModelR ![true, true, true]))
    (dC : Cobordism (triModelR ![false, true, false]) (triModelR ![false, true, true]))
    (dP : Cobordism (triModelR ![true, true, true]) (triModelR ![false, true, true]))
    (haC : aC = Cobordism.ofLabel (portLabel ![0, 0, 1, 1, 2, 2] 0 0) (by decide) (by decide))
    (haP : aP = Cobordism.ofLabel (portLabel ![0, 0, 1, 1, 0, 0] 0 0) (by decide) (by decide))
    (hdC : dC = Cobordism.ofLabel (portLabel ![0, 0, 1, 1, 2, 2] 2 0) (by decide) (by decide))
    (hdP : dP = Cobordism.ofLabel (portLabel ![0, 0, 1, 1, 0, 0] 0 0) (by decide) (by decide)) :
    SquareIds aC aP dC dP
      (Cobordism.ofLabel (portLabel ![0, 0, 1, 1, 2, 2] 3 3) (by decide) (by decide))
      (Cobordism.ofLabel (portLabel ![0, 0, 1, 1, 2, 2] 3 3) (by decide) (by decide))
      (Cobordism.ofLabel (portLabel ![0, 0, 1, 1, 0, 0] 3 3) (by decide) (by decide))
      (Cobordism.ofLabel (portLabel ![0, 0, 1, 1, 0, 0] 3 3) (by decide) (by decide))
      (Cobordism.ofLabel (puncturedLabel ![0, 0, 1, 1, 2, 2] 3 4 2 0) (by decide)
        (by decide)) := by
  subst haC haP hdC hdP
  decide +kernel

set_option maxRecDepth 100000 in
/-- The identities of the second Reidemeister move for the square `011`, `010`, `111`,
`110` of the cube of models of the triangle after the move, whose smoothing `010` has a
circle; the cobordisms along the four edges enter through their labels. -/
theorem triSquareR_c1b
    (aC : Cobordism (triModelR ![false, true, true]) (triModelR ![false, true, false]))
    (aP : Cobordism (triModelR ![false, true, true]) (triModelR ![true, true, true]))
    (dC : Cobordism (triModelR ![false, true, false]) (triModelR ![true, true, false]))
    (dP : Cobordism (triModelR ![true, true, true]) (triModelR ![true, true, false]))
    (haC : aC = Cobordism.ofLabel (portLabel ![0, 0, 1, 1, 2, 2] 0 2) (by decide) (by decide))
    (haP : aP = Cobordism.ofLabel (portLabel ![0, 0, 1, 1, 0, 0] 0 0) (by decide) (by decide))
    (hdC : dC = Cobordism.ofLabel (portLabel ![0, 0, 1, 1, 2, 2] 0 0) (by decide) (by decide))
    (hdP : dP = Cobordism.ofLabel (portLabel ![0, 0, 1, 1, 0, 0] 0 0) (by decide) (by decide)) :
    SquareIds aC aP dC dP
      (Cobordism.ofLabel (portLabel ![0, 0, 1, 1, 2, 2] 3 3) (by decide) (by decide))
      (Cobordism.ofLabel (portLabel ![0, 0, 1, 1, 2, 2] 3 3) (by decide) (by decide))
      (Cobordism.ofLabel (portLabel ![0, 0, 1, 1, 0, 0] 3 3) (by decide) (by decide))
      (Cobordism.ofLabel (portLabel ![0, 0, 1, 1, 0, 0] 3 3) (by decide) (by decide))
      (Cobordism.ofLabel (puncturedLabel ![0, 0, 1, 1, 2, 2] 3 4 0 2) (by decide)
        (by decide)) := by
  subst haC haP hdC hdP
  decide +kernel

end BarNatan
