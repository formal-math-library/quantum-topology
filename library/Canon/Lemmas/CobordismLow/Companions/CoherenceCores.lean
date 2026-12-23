import Canon.Lemmas.CobordismLow.Companions.CoherenceMaps
import Canon.Lemmas.CobordismLow.Companions.Tensor

/-!
# Coherence of the structural cores

The cores of the structural relabellings satisfy the equations that the data of a symmetric
monoidal bicategory asks of them.

## Main results

* `CobordismLow.FramedBordism.SquareCore.pentagon`, `left_triangle`, `middle_triangle`,
  `right_triangle`, `hexagon`, `hexagon_symm`, `braid_symm`.
-/

open Set

noncomputable section

namespace CobordismLow.FramedBordism.SquareCore

variable {X X' X'' Y Y' Y'' Z Z' W W' : FramedPoints}

/-- The composite of the cores of two relabellings is the core of their composite. -/
theorem comp_toFun {M : FramedBordism X Y} {N : FramedBordism X' Y'} {P : FramedBordism X'' Y''}
    {e : X.Bijection X'} {e' : Y.Bijection Y'} {f : X'.Bijection X''} {f' : Y'.Bijection Y''}
    (r : Relabelling e e' M N) (s : Relabelling f f' N P) :
    (ofMap r.toFun : SquareCore M N).comp (ofMap s.toFun : SquareCore N P) =
      ofMap (r.trans s).toFun :=
  comp_ofMap r.isFramedMap.mapsTo

variable (M : FramedBordism X X') (N : FramedBordism Y Y') (P : FramedBordism Z Z')
  (Q : FramedBordism W W')

/-- The core of the rebracketing. -/
abbrev assocCore : SquareCore ((M.disjUnion N).disjUnion P) (M.disjUnion (N.disjUnion P)) :=
  ofMap (Relabelling.assoc M N P).toFun

/-- The core of the inverse rebracketing. -/
abbrev assocInvCore : SquareCore (M.disjUnion (N.disjUnion P)) ((M.disjUnion N).disjUnion P) :=
  ofMap (Relabelling.assoc M N P).symm.toFun

/-- The core of the exchange. -/
abbrev braidCore : SquareCore (M.disjUnion N) (N.disjUnion M) :=
  ofMap (Relabelling.braid M N).toFun

/-- The pentagon of the cores. -/
theorem pentagon :
    ((assocCore M N P).disjUnion (ofMap (Relabelling.refl Q).toFun : SquareCore Q Q)).comp
        ((assocCore M (N.disjUnion P) Q).comp
          ((ofMap (Relabelling.refl M).toFun : SquareCore M M).disjUnion (assocCore N P Q))) =
      (assocCore (M.disjUnion N) P Q).comp (assocCore M N (P.disjUnion Q)) := by
  simp only [disjUnion_ofMap, comp_toFun]
  exact ofMap_congr (Relabelling.eqOn_pentagon M N P Q)

/-- The triangle of an empty first summand of the cores. -/
theorem left_triangle :
    (assocCore (FramedBordism.id FramedPoints.empty) M N).comp
        (ofMap (Relabelling.leftUnit (M.disjUnion N)).toFun :
          SquareCore ((FramedBordism.id FramedPoints.empty).disjUnion (M.disjUnion N))
            (M.disjUnion N)) =
      (ofMap (Relabelling.leftUnit M).toFun :
          SquareCore ((FramedBordism.id FramedPoints.empty).disjUnion M) M).disjUnion
        (ofMap (Relabelling.refl N).toFun : SquareCore N N) := by
  simp only [disjUnion_ofMap, comp_toFun]
  exact ofMap_congr (Relabelling.eqOn_left_triangle M N)

/-- The triangle of an empty middle summand of the cores. -/
theorem middle_triangle :
    (assocCore M (FramedBordism.id FramedPoints.empty) N).comp
        ((ofMap (Relabelling.refl M).toFun : SquareCore M M).disjUnion
          (ofMap (Relabelling.leftUnit N).toFun :
            SquareCore ((FramedBordism.id FramedPoints.empty).disjUnion N) N)) =
      (ofMap (Relabelling.rightUnit M).toFun :
          SquareCore (M.disjUnion (FramedBordism.id FramedPoints.empty)) M).disjUnion
        (ofMap (Relabelling.refl N).toFun : SquareCore N N) := by
  simp only [disjUnion_ofMap, comp_toFun]
  exact ofMap_congr (Relabelling.eqOn_middle_triangle M N)

/-- The triangle of an empty last summand of the cores. -/
theorem right_triangle :
    (assocCore M N (FramedBordism.id FramedPoints.empty)).comp
        ((ofMap (Relabelling.refl M).toFun : SquareCore M M).disjUnion
          (ofMap (Relabelling.rightUnit N).toFun :
            SquareCore (N.disjUnion (FramedBordism.id FramedPoints.empty)) N)) =
      (ofMap (Relabelling.rightUnit (M.disjUnion N)).toFun :
          SquareCore ((M.disjUnion N).disjUnion (FramedBordism.id FramedPoints.empty))
            (M.disjUnion N)) := by
  simp only [disjUnion_ofMap, comp_toFun]
  exact ofMap_congr (Relabelling.eqOn_right_triangle M N)

/-- The hexagon of the cores. -/
theorem hexagon :
    (assocCore M N P).comp ((braidCore M (N.disjUnion P)).comp (assocCore N P M)) =
      ((braidCore M N).disjUnion (ofMap (Relabelling.refl P).toFun : SquareCore P P)).comp
        ((assocCore N M P).comp
          ((ofMap (Relabelling.refl N).toFun : SquareCore N N).disjUnion (braidCore M P))) := by
  simp only [disjUnion_ofMap, comp_toFun]
  exact ofMap_congr (Relabelling.eqOn_hexagon M N P)

/-- The hexagon of the inverse cores. -/
theorem hexagon_symm :
    (assocInvCore M N P).comp ((braidCore (M.disjUnion N) P).comp (assocInvCore P M N)) =
      ((ofMap (Relabelling.refl M).toFun : SquareCore M M).disjUnion (braidCore N P)).comp
        ((assocInvCore M P N).comp
          ((braidCore M P).disjUnion (ofMap (Relabelling.refl N).toFun : SquareCore N N))) := by
  simp only [disjUnion_ofMap, comp_toFun]
  exact ofMap_congr (Relabelling.eqOn_hexagon_symm M N P)

/-- The core of an exchange is that of the inverse exchange. -/
theorem braid_symm : braidCore M N = ofMap (Relabelling.braid N M).symm.toFun :=
  rfl

end CobordismLow.FramedBordism.SquareCore
