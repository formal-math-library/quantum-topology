import Canon.Lemmas.BarNatan.ReidemeisterThreeDefs

/-!
# Identities of the second Reidemeister move in the cube of the triangle before the move

The face `000`, `010`, `100`, `110` of the cube of models of the triangle before the third
Reidemeister move is a square as in the second Reidemeister move: its smoothing `010` has a
circle.  This file checks the identities `BarNatan.SquareIds` for this square, read in its two
directions, by evaluating the composites of the cobordisms in the kernel.
-/

namespace BarNatan

set_option maxRecDepth 100000 in
/-- The identities of the second Reidemeister move for the square `000`, `010`, `100`,
`110` of the cube of models of the triangle before the move, whose smoothing `010` has a
circle; the cobordisms along the four edges enter through their labels. -/
theorem triSquareL_c2f
    (aC : Cobordism (triModelL ![false, false, false]) (triModelL ![false, true, false]))
    (aP : Cobordism (triModelL ![false, false, false]) (triModelL ![true, false, false]))
    (dC : Cobordism (triModelL ![false, true, false]) (triModelL ![true, true, false]))
    (dP : Cobordism (triModelL ![true, false, false]) (triModelL ![true, true, false]))
    (haC : aC = Cobordism.ofLabel (portLabel ![0, 1, 1, 2, 2, 0] 0 0) (by decide) (by decide))
    (haP : aP = Cobordism.ofLabel (portLabel ![0, 1, 1, 0, 0, 0] 0 0) (by decide) (by decide))
    (hdC : dC = Cobordism.ofLabel (portLabel ![0, 1, 1, 2, 2, 0] 2 0) (by decide) (by decide))
    (hdP : dP = Cobordism.ofLabel (portLabel ![0, 1, 1, 0, 0, 0] 0 0) (by decide) (by decide)) :
    SquareIds aC aP dC dP
      (Cobordism.ofLabel (portLabel ![0, 1, 1, 2, 2, 0] 3 3) (by decide) (by decide))
      (Cobordism.ofLabel (portLabel ![0, 1, 1, 2, 2, 0] 3 3) (by decide) (by decide))
      (Cobordism.ofLabel (portLabel ![0, 1, 1, 0, 0, 0] 3 3) (by decide) (by decide))
      (Cobordism.ofLabel (portLabel ![0, 1, 1, 0, 0, 0] 3 3) (by decide) (by decide))
      (Cobordism.ofLabel (puncturedLabel ![0, 1, 1, 2, 2, 0] 3 4 2 0) (by decide)
        (by decide)) := by
  subst haC haP hdC hdP
  decide +kernel

set_option maxRecDepth 100000 in
/-- The identities of the second Reidemeister move for the square `110`, `010`, `100`,
`000` of the cube of models of the triangle before the move, whose smoothing `010` has a
circle; the cobordisms along the four edges enter through their labels. -/
theorem triSquareL_c2b
    (aC : Cobordism (triModelL ![true, true, false]) (triModelL ![false, true, false]))
    (aP : Cobordism (triModelL ![true, true, false]) (triModelL ![true, false, false]))
    (dC : Cobordism (triModelL ![false, true, false]) (triModelL ![false, false, false]))
    (dP : Cobordism (triModelL ![true, false, false]) (triModelL ![false, false, false]))
    (haC : aC = Cobordism.ofLabel (portLabel ![0, 1, 1, 2, 2, 0] 0 2) (by decide) (by decide))
    (haP : aP = Cobordism.ofLabel (portLabel ![0, 1, 1, 0, 0, 0] 0 0) (by decide) (by decide))
    (hdC : dC = Cobordism.ofLabel (portLabel ![0, 1, 1, 2, 2, 0] 0 0) (by decide) (by decide))
    (hdP : dP = Cobordism.ofLabel (portLabel ![0, 1, 1, 0, 0, 0] 0 0) (by decide) (by decide)) :
    SquareIds aC aP dC dP
      (Cobordism.ofLabel (portLabel ![0, 1, 1, 2, 2, 0] 3 3) (by decide) (by decide))
      (Cobordism.ofLabel (portLabel ![0, 1, 1, 2, 2, 0] 3 3) (by decide) (by decide))
      (Cobordism.ofLabel (portLabel ![0, 1, 1, 0, 0, 0] 3 3) (by decide) (by decide))
      (Cobordism.ofLabel (portLabel ![0, 1, 1, 0, 0, 0] 3 3) (by decide) (by decide))
      (Cobordism.ofLabel (puncturedLabel ![0, 1, 1, 2, 2, 0] 3 4 0 2) (by decide)
        (by decide)) := by
  subst haC haP hdC hdP
  decide +kernel

end BarNatan
