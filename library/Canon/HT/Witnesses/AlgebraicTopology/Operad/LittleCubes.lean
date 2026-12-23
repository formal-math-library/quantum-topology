import Canon.AlgebraicTopology.Operad.LittleCubes

open Operad

namespace HT.Witnesses.AlgebraicTopology.Operad.LittleCubes

/-- The centred little square `[1/4, 3/4]²`, a proper little `2`-cube: `xᵢ = 1/4`, `yᵢ = 3/4`
(May, The Geometry of Iterated Loop Spaces, Definition 4.1). -/
noncomputable def centredSquare : LittleCube 2 where
  lo _ := 1 / 4
  hi _ := 3 / 4
  zero_le_lo _ := by norm_num
  lo_lt_hi _ := by norm_num
  hi_le_one _ := by norm_num

/-- The little cube `[1/4, 3/4]² × 1 × 1 × ⋯` of `J^∞`: `(xᵢ, yᵢ) = (1/4, 3/4)` for `i < 2` and
`(0, 1)` beyond (May, The Geometry of Iterated Loop Spaces, §4, following Definition 4.1). -/
noncomputable def centredSquareInfty : LittleCubeInfty where
  lo i := if i < 2 then 1 / 4 else 0
  hi i := if i < 2 then 3 / 4 else 1
  zero_le_lo i := by split_ifs <;> norm_num
  lo_lt_hi i := by split_ifs <;> norm_num
  hi_le_one i := by split_ifs <;> norm_num
  exists_eq := ⟨2, fun i hi ↦ by simp only [if_neg (not_lt.2 hi), and_self]⟩

/-- May's colimit operad `𝒞_∞ = colim 𝒞ₙ`: the operad `littleCubesInfty` of tuples of disjoint
little cubes in `J^∞`, with the inclusions `ιₙ : 𝒞ₙ → 𝒞_∞` and the union topology
(May, The Geometry of Iterated Loop Spaces, §4, following Definition 4.1). -/
noncomputable def mayColimit : LittleCubesColimit := littleCubesColimit

end HT.Witnesses.AlgebraicTopology.Operad.LittleCubes

