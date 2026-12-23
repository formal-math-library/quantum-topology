import Canon.Lemmas.BarNatan.ReidemeisterThreeDefs

/-!
# Identities of the second Reidemeister move in the cube of the triangle before the move

The face `010`, `110`, `011`, `111` of the cube of models of the triangle before the third
Reidemeister move is a square as in the second Reidemeister move: its smoothing `010` has a
circle.  This file checks the identities `BarNatan.SquareIds` for this square, read in its two
directions, by evaluating the composites of the cobordisms in the kernel.
-/

namespace BarNatan

set_option maxRecDepth 100000 in
/-- The identities of the second Reidemeister move for the square `110`, `010`, `111`,
`011` of the cube of models of the triangle before the move, whose smoothing `010` has a
circle; the cobordisms along the four edges enter through their labels. -/
theorem triSquareL_c1f
    (aC : Cobordism (triModelL ![true, true, false]) (triModelL ![false, true, false]))
    (aP : Cobordism (triModelL ![true, true, false]) (triModelL ![true, true, true]))
    (dC : Cobordism (triModelL ![false, true, false]) (triModelL ![false, true, true]))
    (dP : Cobordism (triModelL ![true, true, true]) (triModelL ![false, true, true]))
    (haC : aC = Cobordism.ofLabel (portLabel ![0, 1, 1, 2, 2, 0] 0 2) (by decide) (by decide))
    (haP : aP = Cobordism.ofLabel (portLabel ![0, 1, 1, 1, 1, 0] 0 0) (by decide) (by decide))
    (hdC : dC = Cobordism.ofLabel (portLabel ![0, 1, 1, 2, 2, 0] 1 0) (by decide) (by decide))
    (hdP : dP = Cobordism.ofLabel (portLabel ![0, 1, 1, 1, 1, 0] 0 0) (by decide) (by decide)) :
    SquareIds aC aP dC dP
      (Cobordism.ofLabel (portLabel ![0, 1, 1, 2, 2, 0] 3 3) (by decide) (by decide))
      (Cobordism.ofLabel (portLabel ![0, 1, 1, 2, 2, 0] 3 3) (by decide) (by decide))
      (Cobordism.ofLabel (portLabel ![0, 1, 1, 1, 1, 0] 3 3) (by decide) (by decide))
      (Cobordism.ofLabel (portLabel ![0, 1, 1, 1, 1, 0] 3 3) (by decide) (by decide))
      (Cobordism.ofLabel (puncturedLabel ![0, 1, 1, 2, 2, 0] 3 4 1 2) (by decide)
        (by decide)) := by
  subst haC haP hdC hdP
  decide +kernel

set_option maxRecDepth 100000 in
/-- The identities of the second Reidemeister move for the square `011`, `010`, `111`,
`110` of the cube of models of the triangle before the move, whose smoothing `010` has a
circle; the cobordisms along the four edges enter through their labels. -/
theorem triSquareL_c1b
    (aC : Cobordism (triModelL ![false, true, true]) (triModelL ![false, true, false]))
    (aP : Cobordism (triModelL ![false, true, true]) (triModelL ![true, true, true]))
    (dC : Cobordism (triModelL ![false, true, false]) (triModelL ![true, true, false]))
    (dP : Cobordism (triModelL ![true, true, true]) (triModelL ![true, true, false]))
    (haC : aC = Cobordism.ofLabel (portLabel ![0, 1, 1, 2, 2, 0] 0 1) (by decide) (by decide))
    (haP : aP = Cobordism.ofLabel (portLabel ![0, 1, 1, 1, 1, 0] 0 0) (by decide) (by decide))
    (hdC : dC = Cobordism.ofLabel (portLabel ![0, 1, 1, 2, 2, 0] 2 0) (by decide) (by decide))
    (hdP : dP = Cobordism.ofLabel (portLabel ![0, 1, 1, 1, 1, 0] 0 0) (by decide) (by decide)) :
    SquareIds aC aP dC dP
      (Cobordism.ofLabel (portLabel ![0, 1, 1, 2, 2, 0] 3 3) (by decide) (by decide))
      (Cobordism.ofLabel (portLabel ![0, 1, 1, 2, 2, 0] 3 3) (by decide) (by decide))
      (Cobordism.ofLabel (portLabel ![0, 1, 1, 1, 1, 0] 3 3) (by decide) (by decide))
      (Cobordism.ofLabel (portLabel ![0, 1, 1, 1, 1, 0] 3 3) (by decide) (by decide))
      (Cobordism.ofLabel (puncturedLabel ![0, 1, 1, 2, 2, 0] 3 4 2 1) (by decide)
        (by decide)) := by
  subst haC haP hdC hdP
  decide +kernel

end BarNatan
