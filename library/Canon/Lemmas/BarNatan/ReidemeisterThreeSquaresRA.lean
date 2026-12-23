import Canon.Lemmas.BarNatan.ReidemeisterThreeDefs

/-!
# Identities of the second Reidemeister move in the cube of the triangle after the move

The face `000`, `010`, `100`, `110` of the cube of models of the triangle after the third
Reidemeister move is a square as in the second Reidemeister move: its smoothing `010` has a
circle.  This file checks the identities `BarNatan.SquareIds` for this square, read in its two
directions, by evaluating the composites of the cobordisms in the kernel.
-/

namespace BarNatan

set_option maxRecDepth 100000 in
/-- The identities of the second Reidemeister move for the square `000`, `010`, `100`,
`110` of the cube of models of the triangle after the move, whose smoothing `010` has a
circle; the cobordisms along the four edges enter through their labels. -/
theorem triSquareR_c2f
    (aC : Cobordism (triModelR ![false, false, false]) (triModelR ![false, true, false]))
    (aP : Cobordism (triModelR ![false, false, false]) (triModelR ![true, false, false]))
    (dC : Cobordism (triModelR ![false, true, false]) (triModelR ![true, true, false]))
    (dP : Cobordism (triModelR ![true, false, false]) (triModelR ![true, true, false]))
    (haC : aC = Cobordism.ofLabel (portLabel ![0, 0, 1, 1, 2, 2] 0 1) (by decide) (by decide))
    (haP : aP = Cobordism.ofLabel (portLabel ![0, 0, 0, 0, 1, 1] 0 0) (by decide) (by decide))
    (hdC : dC = Cobordism.ofLabel (portLabel ![0, 0, 1, 1, 2, 2] 0 0) (by decide) (by decide))
    (hdP : dP = Cobordism.ofLabel (portLabel ![0, 0, 0, 0, 1, 1] 0 0) (by decide) (by decide)) :
    SquareIds aC aP dC dP
      (Cobordism.ofLabel (portLabel ![0, 0, 1, 1, 2, 2] 3 3) (by decide) (by decide))
      (Cobordism.ofLabel (portLabel ![0, 0, 1, 1, 2, 2] 3 3) (by decide) (by decide))
      (Cobordism.ofLabel (portLabel ![0, 0, 0, 0, 1, 1] 3 3) (by decide) (by decide))
      (Cobordism.ofLabel (portLabel ![0, 0, 0, 0, 1, 1] 3 3) (by decide) (by decide))
      (Cobordism.ofLabel (puncturedLabel ![0, 0, 1, 1, 2, 2] 3 4 0 1) (by decide)
        (by decide)) := by
  subst haC haP hdC hdP
  decide +kernel

set_option maxRecDepth 100000 in
/-- The identities of the second Reidemeister move for the square `110`, `010`, `100`,
`000` of the cube of models of the triangle after the move, whose smoothing `010` has a
circle; the cobordisms along the four edges enter through their labels. -/
theorem triSquareR_c2b
    (aC : Cobordism (triModelR ![true, true, false]) (triModelR ![false, true, false]))
    (aP : Cobordism (triModelR ![true, true, false]) (triModelR ![true, false, false]))
    (dC : Cobordism (triModelR ![false, true, false]) (triModelR ![false, false, false]))
    (dP : Cobordism (triModelR ![true, false, false]) (triModelR ![false, false, false]))
    (haC : aC = Cobordism.ofLabel (portLabel ![0, 0, 1, 1, 2, 2] 0 0) (by decide) (by decide))
    (haP : aP = Cobordism.ofLabel (portLabel ![0, 0, 0, 0, 1, 1] 0 0) (by decide) (by decide))
    (hdC : dC = Cobordism.ofLabel (portLabel ![0, 0, 1, 1, 2, 2] 1 0) (by decide) (by decide))
    (hdP : dP = Cobordism.ofLabel (portLabel ![0, 0, 0, 0, 1, 1] 0 0) (by decide) (by decide)) :
    SquareIds aC aP dC dP
      (Cobordism.ofLabel (portLabel ![0, 0, 1, 1, 2, 2] 3 3) (by decide) (by decide))
      (Cobordism.ofLabel (portLabel ![0, 0, 1, 1, 2, 2] 3 3) (by decide) (by decide))
      (Cobordism.ofLabel (portLabel ![0, 0, 0, 0, 1, 1] 3 3) (by decide) (by decide))
      (Cobordism.ofLabel (portLabel ![0, 0, 0, 0, 1, 1] 3 3) (by decide) (by decide))
      (Cobordism.ofLabel (puncturedLabel ![0, 0, 1, 1, 2, 2] 3 4 1 0) (by decide)
        (by decide)) := by
  subst haC haP hdC hdP
  decide +kernel

end BarNatan
