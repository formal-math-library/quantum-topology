import Canon.Lemmas.BarNatan.ReidemeisterThreeDefs

/-!
# Compatibility identities of the third Reidemeister move

Bar-Natan proves the invariance of the Khovanov bracket under the third Reidemeister move from
the second: one face of each of the two cubes is a square of the second move, the other faces
agree, and the cobordisms along the edges between the faces are compatible with the inclusions
(or the retractions) of the second move.  This file checks the compatibility, for the six
orders of the heights of the three strands, by evaluating composites of cobordisms between the
models in the kernel; the cobordisms along the edges of the cubes enter through their labels.
-/

namespace BarNatan

set_option maxRecDepth 100000 in
/-- The third Reidemeister move for the heights `h 0 < h 1 < h 2`: the inclusions of the two
squares of the second move agree along the edges at the vertex `01`. -/
theorem triCompat_TTT_01
    (vL : Cobordism (tableSmoothing ![5, 2, 1, 4, 3, 0] 1) (tableSmoothing ![5, 2, 1, 4, 3, 0] 0))
    (vR : Cobordism (tableSmoothing ![3, 2, 1, 0, 5, 4] 0) (tableSmoothing ![5, 2, 1, 4, 3, 0] 0))
    (hvL : vL = Cobordism.ofLabel (portLabel ![0, 1, 1, 2, 2, 0] 1 0) (by decide) (by decide))
    (hvR : vR = Cobordism.ofLabel (portLabel ![0, 1, 1, 0, 0, 0] 0 0) (by decide) (by decide)) :
    (Cobordism.ofLabel (portLabel ![0, 1, 1, 0, 0, 0] 3 3) (by decide) (by decide) :
        Cobordism (tableSmoothing ![3, 2, 1, 0, 5, 4] 0) (tableSmoothing ![5, 2, 1, 4, 3, 0]
            1)).comp vL = vR := by
  subst hvL hvR
  rw [Cobordism.comp_eq_compSearch]
  decide +kernel

set_option maxRecDepth 100000 in
/-- The third Reidemeister move for the heights `h 0 < h 1 < h 2`: the inclusions of the two
squares of the second move agree along the edges at the vertex `10`. -/
theorem triCompat_TTT_10
    (vL : Cobordism (tableSmoothing ![3, 2, 1, 0, 5, 4] 0) (tableSmoothing ![1, 0, 3, 2, 5, 4] 0))
    (vR : Cobordism (tableSmoothing ![1, 0, 3, 2, 5, 4] 1) (tableSmoothing ![1, 0, 3, 2, 5, 4] 0))
    (hvL : vL = Cobordism.ofLabel (portLabel ![0, 0, 0, 0, 1, 1] 0 0) (by decide) (by decide))
    (hvR : vR = Cobordism.ofLabel (portLabel ![0, 0, 1, 1, 2, 2] 2 0) (by decide) (by decide)) :
    vL = (Cobordism.ofLabel (portLabel ![0, 0, 0, 0, 1, 1] 3 3) (by decide) (by decide) :
        Cobordism (tableSmoothing ![3, 2, 1, 0, 5, 4] 0) (tableSmoothing ![1, 0, 3, 2, 5, 4]
            1)).comp vR := by
  subst hvL hvR
  rw [Cobordism.comp_eq_compSearch]
  decide +kernel

set_option maxRecDepth 100000 in
/-- The third Reidemeister move for the heights `h 0 < h 2 < h 1`: the retractions of the two
squares of the second move agree along the edges at the vertex `01`. -/
theorem triCompat_TTF_01
    (vL : Cobordism (tableSmoothing ![5, 2, 1, 4, 3, 0] 0) (tableSmoothing ![5, 2, 1, 4, 3, 0] 1))
    (vR : Cobordism (tableSmoothing ![5, 2, 1, 4, 3, 0] 0) (tableSmoothing ![3, 2, 1, 0, 5, 4] 0))
    (hvL : vL = Cobordism.ofLabel (portLabel ![0, 1, 1, 2, 2, 0] 0 1) (by decide) (by decide))
    (hvR : vR = Cobordism.ofLabel (portLabel ![0, 1, 1, 0, 0, 0] 0 0) (by decide) (by decide)) :
    vL.comp (Cobordism.ofLabel (portLabel ![0, 1, 1, 0, 0, 0] 3 3) (by decide) (by decide) :
        Cobordism (tableSmoothing ![5, 2, 1, 4, 3, 0] 1) (tableSmoothing ![3, 2, 1, 0, 5, 4] 0)) =
            vR := by
  subst hvL hvR
  rw [Cobordism.comp_eq_compSearch]
  decide +kernel

set_option maxRecDepth 100000 in
/-- The third Reidemeister move for the heights `h 0 < h 2 < h 1`: the retractions of the two
squares of the second move agree along the edges at the vertex `10`. -/
theorem triCompat_TTF_10
    (vL : Cobordism (tableSmoothing ![1, 0, 3, 2, 5, 4] 0) (tableSmoothing ![3, 2, 1, 0, 5, 4] 0))
    (vR : Cobordism (tableSmoothing ![1, 0, 3, 2, 5, 4] 0) (tableSmoothing ![1, 0, 3, 2, 5, 4] 1))
    (hvL : vL = Cobordism.ofLabel (portLabel ![0, 0, 0, 0, 1, 1] 0 0) (by decide) (by decide))
    (hvR : vR = Cobordism.ofLabel (portLabel ![0, 0, 1, 1, 2, 2] 0 2) (by decide) (by decide)) :
    vL = vR.comp (Cobordism.ofLabel (portLabel ![0, 0, 0, 0, 1, 1] 3 3) (by decide) (by decide) :
        Cobordism (tableSmoothing ![1, 0, 3, 2, 5, 4] 1) (tableSmoothing ![3, 2, 1, 0, 5, 4] 0)) :=
            by
  subst hvL hvR
  rw [Cobordism.comp_eq_compSearch]
  decide +kernel

set_option maxRecDepth 100000 in
/-- The third Reidemeister move for the heights `h 1 < h 2 < h 0`: the inclusions of the two
squares of the second move agree along the edges at the vertex `01`. -/
theorem triCompat_FFT_01
    (vL : Cobordism (tableSmoothing ![3, 2, 1, 0, 5, 4] 0) (tableSmoothing ![1, 0, 3, 2, 5, 4] 0))
    (vR : Cobordism (tableSmoothing ![1, 0, 3, 2, 5, 4] 1) (tableSmoothing ![1, 0, 3, 2, 5, 4] 0))
    (hvL : vL = Cobordism.ofLabel (portLabel ![0, 0, 0, 0, 1, 1] 0 0) (by decide) (by decide))
    (hvR : vR = Cobordism.ofLabel (portLabel ![0, 0, 1, 1, 2, 2] 2 0) (by decide) (by decide)) :
    vL = (Cobordism.ofLabel (portLabel ![0, 0, 0, 0, 1, 1] 3 3) (by decide) (by decide) :
        Cobordism (tableSmoothing ![3, 2, 1, 0, 5, 4] 0) (tableSmoothing ![1, 0, 3, 2, 5, 4]
            1)).comp vR := by
  subst hvL hvR
  rw [Cobordism.comp_eq_compSearch]
  decide +kernel

set_option maxRecDepth 100000 in
/-- The third Reidemeister move for the heights `h 1 < h 2 < h 0`: the inclusions of the two
squares of the second move agree along the edges at the vertex `10`. -/
theorem triCompat_FFT_10
    (vL : Cobordism (tableSmoothing ![5, 2, 1, 4, 3, 0] 1) (tableSmoothing ![5, 2, 1, 4, 3, 0] 0))
    (vR : Cobordism (tableSmoothing ![3, 2, 1, 0, 5, 4] 0) (tableSmoothing ![5, 2, 1, 4, 3, 0] 0))
    (hvL : vL = Cobordism.ofLabel (portLabel ![0, 1, 1, 2, 2, 0] 1 0) (by decide) (by decide))
    (hvR : vR = Cobordism.ofLabel (portLabel ![0, 1, 1, 0, 0, 0] 0 0) (by decide) (by decide)) :
    (Cobordism.ofLabel (portLabel ![0, 1, 1, 0, 0, 0] 3 3) (by decide) (by decide) :
        Cobordism (tableSmoothing ![3, 2, 1, 0, 5, 4] 0) (tableSmoothing ![5, 2, 1, 4, 3, 0]
            1)).comp vL = vR := by
  subst hvL hvR
  rw [Cobordism.comp_eq_compSearch]
  decide +kernel

set_option maxRecDepth 100000 in
/-- The third Reidemeister move for the heights `h 2 < h 1 < h 0`: the retractions of the two
squares of the second move agree along the edges at the vertex `01`. -/
theorem triCompat_FFF_01
    (vL : Cobordism (tableSmoothing ![1, 0, 3, 2, 5, 4] 0) (tableSmoothing ![3, 2, 1, 0, 5, 4] 0))
    (vR : Cobordism (tableSmoothing ![1, 0, 3, 2, 5, 4] 0) (tableSmoothing ![1, 0, 3, 2, 5, 4] 1))
    (hvL : vL = Cobordism.ofLabel (portLabel ![0, 0, 0, 0, 1, 1] 0 0) (by decide) (by decide))
    (hvR : vR = Cobordism.ofLabel (portLabel ![0, 0, 1, 1, 2, 2] 0 2) (by decide) (by decide)) :
    vL = vR.comp (Cobordism.ofLabel (portLabel ![0, 0, 0, 0, 1, 1] 3 3) (by decide) (by decide) :
        Cobordism (tableSmoothing ![1, 0, 3, 2, 5, 4] 1) (tableSmoothing ![3, 2, 1, 0, 5, 4] 0)) :=
            by
  subst hvL hvR
  rw [Cobordism.comp_eq_compSearch]
  decide +kernel

set_option maxRecDepth 100000 in
/-- The third Reidemeister move for the heights `h 2 < h 1 < h 0`: the retractions of the two
squares of the second move agree along the edges at the vertex `10`. -/
theorem triCompat_FFF_10
    (vL : Cobordism (tableSmoothing ![5, 2, 1, 4, 3, 0] 0) (tableSmoothing ![5, 2, 1, 4, 3, 0] 1))
    (vR : Cobordism (tableSmoothing ![5, 2, 1, 4, 3, 0] 0) (tableSmoothing ![3, 2, 1, 0, 5, 4] 0))
    (hvL : vL = Cobordism.ofLabel (portLabel ![0, 1, 1, 2, 2, 0] 0 1) (by decide) (by decide))
    (hvR : vR = Cobordism.ofLabel (portLabel ![0, 1, 1, 0, 0, 0] 0 0) (by decide) (by decide)) :
    vL.comp (Cobordism.ofLabel (portLabel ![0, 1, 1, 0, 0, 0] 3 3) (by decide) (by decide) :
        Cobordism (tableSmoothing ![5, 2, 1, 4, 3, 0] 1) (tableSmoothing ![3, 2, 1, 0, 5, 4] 0)) =
            vR := by
  subst hvL hvR
  rw [Cobordism.comp_eq_compSearch]
  decide +kernel

set_option maxRecDepth 100000 in
/-- The third Reidemeister move for the heights `h 1 < h 0 < h 2`: the retractions of the two
squares of the second move agree along the edges at the vertex `01`. -/
theorem triCompat_FTT_01
    (vL : Cobordism (tableSmoothing ![1, 0, 3, 2, 5, 4] 0) (tableSmoothing ![5, 4, 3, 2, 1, 0] 0))
    (vR : Cobordism (tableSmoothing ![1, 0, 3, 2, 5, 4] 0) (tableSmoothing ![1, 0, 3, 2, 5, 4] 1))
    (hvL : vL = Cobordism.ofLabel (portLabel ![0, 0, 1, 1, 0, 0] 0 0) (by decide) (by decide))
    (hvR : vR = Cobordism.ofLabel (portLabel ![0, 0, 1, 1, 2, 2] 0 1) (by decide) (by decide)) :
    vL = vR.comp (Cobordism.ofLabel (portLabel ![0, 0, 1, 1, 0, 0] 3 3) (by decide) (by decide) :
        Cobordism (tableSmoothing ![1, 0, 3, 2, 5, 4] 1) (tableSmoothing ![5, 4, 3, 2, 1, 0] 0)) :=
            by
  subst hvL hvR
  rw [Cobordism.comp_eq_compSearch]
  decide +kernel

set_option maxRecDepth 100000 in
/-- The third Reidemeister move for the heights `h 1 < h 0 < h 2`: the retractions of the two
squares of the second move agree along the edges at the vertex `10`. -/
theorem triCompat_FTT_10
    (vL : Cobordism (tableSmoothing ![5, 2, 1, 4, 3, 0] 0) (tableSmoothing ![5, 2, 1, 4, 3, 0] 1))
    (vR : Cobordism (tableSmoothing ![5, 2, 1, 4, 3, 0] 0) (tableSmoothing ![5, 4, 3, 2, 1, 0] 0))
    (hvL : vL = Cobordism.ofLabel (portLabel ![0, 1, 1, 2, 2, 0] 0 0) (by decide) (by decide))
    (hvR : vR = Cobordism.ofLabel (portLabel ![0, 1, 1, 1, 1, 0] 0 0) (by decide) (by decide)) :
    vL.comp (Cobordism.ofLabel (portLabel ![0, 1, 1, 1, 1, 0] 3 3) (by decide) (by decide) :
        Cobordism (tableSmoothing ![5, 2, 1, 4, 3, 0] 1) (tableSmoothing ![5, 4, 3, 2, 1, 0] 0)) =
            vR := by
  subst hvL hvR
  rw [Cobordism.comp_eq_compSearch]
  decide +kernel

set_option maxRecDepth 100000 in
/-- The third Reidemeister move for the heights `h 2 < h 0 < h 1`: the inclusions of the two
squares of the second move agree along the edges at the vertex `01`. -/
theorem triCompat_TFF_01
    (vL : Cobordism (tableSmoothing ![5, 2, 1, 4, 3, 0] 1) (tableSmoothing ![5, 2, 1, 4, 3, 0] 0))
    (vR : Cobordism (tableSmoothing ![5, 4, 3, 2, 1, 0] 0) (tableSmoothing ![5, 2, 1, 4, 3, 0] 0))
    (hvL : vL = Cobordism.ofLabel (portLabel ![0, 1, 1, 2, 2, 0] 0 0) (by decide) (by decide))
    (hvR : vR = Cobordism.ofLabel (portLabel ![0, 1, 1, 1, 1, 0] 0 0) (by decide) (by decide)) :
    (Cobordism.ofLabel (portLabel ![0, 1, 1, 1, 1, 0] 3 3) (by decide) (by decide) :
        Cobordism (tableSmoothing ![5, 4, 3, 2, 1, 0] 0) (tableSmoothing ![5, 2, 1, 4, 3, 0]
            1)).comp vL = vR := by
  subst hvL hvR
  rw [Cobordism.comp_eq_compSearch]
  decide +kernel

set_option maxRecDepth 100000 in
/-- The third Reidemeister move for the heights `h 2 < h 0 < h 1`: the inclusions of the two
squares of the second move agree along the edges at the vertex `10`. -/
theorem triCompat_TFF_10
    (vL : Cobordism (tableSmoothing ![5, 4, 3, 2, 1, 0] 0) (tableSmoothing ![1, 0, 3, 2, 5, 4] 0))
    (vR : Cobordism (tableSmoothing ![1, 0, 3, 2, 5, 4] 1) (tableSmoothing ![1, 0, 3, 2, 5, 4] 0))
    (hvL : vL = Cobordism.ofLabel (portLabel ![0, 0, 1, 1, 0, 0] 0 0) (by decide) (by decide))
    (hvR : vR = Cobordism.ofLabel (portLabel ![0, 0, 1, 1, 2, 2] 1 0) (by decide) (by decide)) :
    vL = (Cobordism.ofLabel (portLabel ![0, 0, 1, 1, 0, 0] 3 3) (by decide) (by decide) :
        Cobordism (tableSmoothing ![5, 4, 3, 2, 1, 0] 0) (tableSmoothing ![1, 0, 3, 2, 5, 4]
            1)).comp vR := by
  subst hvL hvR
  rw [Cobordism.comp_eq_compSearch]
  decide +kernel
end BarNatan
