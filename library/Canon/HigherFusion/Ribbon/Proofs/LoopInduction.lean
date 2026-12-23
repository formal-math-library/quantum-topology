import Canon.HigherFusion.Ribbon.Proofs.GapTurnFactors
import Canon.Lemmas.HigherFusion.Ribbon.DetPosLoopInduction

/-!
# Induction over loops of frames

The families over a point of paths of frames that end at the identity are the loops of matrices
of positive determinant, and a homotopy of loops is such a family over the interval.  Hence a
property of these loops holds for all once it holds for the constant one and for one turn about
the last axis, is kept by products, and passes along families over the interval.

## Main results

* `HigherFusion.FramePath.loop_induction`: the induction.
-/

open scoped Matrix Real

open HigherBord

noncomputable section

namespace HigherFusion

namespace FramePath

/-- The loop of matrices of a path of frames over a point that ends at the identity. -/
def toLoop (η : FramePath 0) (h : η.rot = 1) :
    Path (1 : ↥(Matrix.DetPos (Fin 3))) 1 where
  toFun t := ⟨η.frame (ExtSimplex.vertex 0, t), η.det_pos _ t⟩
  continuous_toFun :=
    (η.frame.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _
  source' := Subtype.ext (η.frame_zero _)
  target' := Subtype.ext ((η.frame_one _).trans (by rw [h]; rfl))

/-- The path of frames over a point of a loop of matrices. -/
def ofLoop (ℓ : Path (1 : ↥(Matrix.DetPos (Fin 3))) 1) : FramePath 0 where
  rot := 1
  frame := ⟨fun q => (ℓ q.2).1, continuous_subtype_val.comp (ℓ.continuous.comp continuous_snd)⟩
  frame_zero _ := congrArg Subtype.val ℓ.source
  frame_one _ := congrArg Subtype.val ℓ.target
  det_pos _ t := (ℓ t).2

/-- A path that ends at the identity is that of its loop. -/
theorem ofLoop_toLoop (η : FramePath 0) (h : η.rot = 1) : ofLoop (η.toLoop h) = η :=
  FramePath.ext h.symm (ContinuousMap.ext fun q =>
    congrArg (fun s => η.frame (s, q.2)) (extSimplex_zero_subsingleton (ExtSimplex.vertex 0) q.1))

/-- A vertex of the interval in the first coordinate after the zeroth. -/
theorem map_const_apply_one (x : Fin 2) (s : ExtSimplex 0) :
    (ExtSimplex.map (OrderHom.const (Fin 1) x) s).1 1 = if x = 1 then 1 else 0 := by
  have hs : s.1 0 = 1 := (Fin.sum_univ_one _).symm.trans s.2
  fin_cases x <;>
    simp [ExtSimplex.map, ExtSimplex.pushforward, hs]

/-- A homotopy of loops as a family of loops over the interval. -/
def ofHomotopy {p q : Path (1 : ↥(Matrix.DetPos (Fin 3))) 1} (F : Path.Homotopy p q) :
    FramePath 1 where
  rot := 1
  frame := ⟨fun y => (F (Set.projIcc 0 1 zero_le_one (y.1.1 1), y.2)).1,
    continuous_subtype_val.comp (F.continuous.comp (Continuous.prodMk
      (continuous_projIcc.comp ((continuous_apply (1 : Fin 2)).comp
        (continuous_subtype_val.comp continuous_fst))) continuous_snd))⟩
  frame_zero _ := congrArg Subtype.val (F.source _)
  frame_one _ := congrArg Subtype.val (F.target _)
  det_pos _ _ := (F _).2

/-- Its beginning is the first loop. -/
theorem comap_zero_ofHomotopy {p q : Path (1 : ↥(Matrix.DetPos (Fin 3))) 1}
    (F : Path.Homotopy p q) : (ofHomotopy F).comap (OrderHom.const (Fin 1) 0) = ofLoop p :=
  FramePath.ext rfl (ContinuousMap.ext fun y => congrArg Subtype.val (by
    change F (Set.projIcc 0 1 zero_le_one
      ((ExtSimplex.map (OrderHom.const (Fin 1) 0) y.1).1 1), y.2) = p y.2
    rw [map_const_apply_one, if_neg (by decide), Set.projIcc_left]
    exact F.apply_zero _))

/-- Its end is the second loop. -/
theorem comap_one_ofHomotopy {p q : Path (1 : ↥(Matrix.DetPos (Fin 3))) 1}
    (F : Path.Homotopy p q) : (ofHomotopy F).comap (OrderHom.const (Fin 1) 1) = ofLoop q :=
  FramePath.ext rfl (ContinuousMap.ext fun y => congrArg Subtype.val (by
    change F (Set.projIcc 0 1 zero_le_one
      ((ExtSimplex.map (OrderHom.const (Fin 1) 1) y.1).1 1), y.2) = q y.2
    rw [map_const_apply_one, if_pos rfl, Set.projIcc_right]
    exact F.apply_one _))

/-- The loop of the turn of the first coordinate plane is the turn about the last axis. -/
theorem ofLoop_planeTurn :
    ofLoop (planeTurn 0 1 (by decide)) =
      axisPath (ContinuousMap.const (ExtSimplex 0) (2 * π)) :=
  FramePath.ext
    (ContinuousMap.ext fun _ => Subtype.ext (Subtype.ext (by
      change (1 : Matrix (Fin 3) (Fin 3) ℝ) = axisMatrix (2 * π)
      simp [axisMatrix, ← Matrix.one_fin_three])))
    (ContinuousMap.ext fun y => by
      change Matrix.planeRotation (0 : Fin 3) 1 (Circle.exp (2 * π * (y.2 : ℝ)) : ℂ) =
        axisMatrix ((y.2 : ℝ) * (2 * π))
      rw [mul_comm (2 * π)]
      generalize (y.2 : ℝ) * (2 * π) = θ
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [Matrix.planeRotation_apply, axisMatrix, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
          Complex.exp_ofReal_mul_I_im])

/-- **Induction over loops of frames.**  A property of the paths of frames over a point that end at
the identity holds for all when it holds for the constant path and one turn about the last axis,
is kept by products and passes from the beginning to the end of families over the interval. -/
theorem loop_induction {P : FramePath 0 → Prop} (one : P 1)
    (turn : P (axisPath (ContinuousMap.const (ExtSimplex 0) (2 * π))))
    (mul : ∀ p q : FramePath 0, p.rot = 1 → q.rot = 1 → P p → P q → P (p * q))
    (family : ∀ H : FramePath 1, H.rot = 1 → P (H.comap (OrderHom.const (Fin 1) 0)) →
      P (H.comap (OrderHom.const (Fin 1) 1)))
    (η : FramePath 0) (hη : η.rot = 1) : P η := by
  rw [← ofLoop_toLoop η hη]
  refine detPosLoop_induction (Q := fun ℓ => P (ofLoop ℓ)) one
    (ofLoop_planeTurn ▸ turn) (fun p q r h hp hq => ?_) (fun p q ⟨F⟩ hp => ?_) _
  · have e : ofLoop p * ofLoop q = ofLoop r :=
      FramePath.ext (one_mul _) (ContinuousMap.ext fun y => (h y.2).symm)
    exact e ▸ mul _ _ rfl rfl hp hq
  · exact comap_one_ofHomotopy F ▸
      family (ofHomotopy F) rfl ((comap_zero_ofHomotopy F).symm ▸ hp)

end FramePath

end HigherFusion

end
