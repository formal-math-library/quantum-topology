import Canon.AlgebraicTopology.TQFT.Defect.GrayCategory

namespace GrayCategoryStarCylinderOrient

open Set

/-- On the axis of `D²_{p,ε} × J`, the point `(0, 0, t)` lies on a `1`-stratum whose orientation
is a positive multiple of `ε_{p+1} e_z` (the Lean entry `ε (Fin.last p).castSucc`; the multiple
is `1`). Module: `Canon.AlgebraicTopology.TQFT.Defect.GrayCategory`.
Catalogue: qt-con-the-folding-map-m1-on-1-strata. -/
theorem starCylinder_orient_axis (p : ℕ) (ε : Fin (p + 2) → ℤˣ) (J : Set ℝ) (t : ℝ) :
    ((starCylinder p ε J).strat.label ![0, 0, t]).1 = 1 ∧
      ∃ c : ℝ, 0 < c ∧ (starCylinder p ε J).strat.orient ![0, 0, t] =
        c • ((((ε (Fin.last p).castSucc : ℤˣ) : ℤ) : ℝ) •
          ExteriorAlgebra.ι ℝ (Pi.single 2 1 : Fin 3 → ℝ)) := by
  have hinit : Fin.init (![0, 0, t] : Fin 3 → ℝ) = 0 := by
    ext i; fin_cases i <;> rfl
  refine ⟨?_, 1, one_pos, ?_⟩
  · show ((starDisc p ε).strat.label (Fin.init ![0, 0, t])).1 + 1 = 1
    rw [hinit]; simp [starDisc]
  · show ExteriorAlgebra.map (StratifiedModel.snocZero 2) ((starDisc p ε).strat.orient
        (Fin.init ![0, 0, t])) * ExteriorAlgebra.ι ℝ (Pi.single (Fin.last 2) 1) = _
    rw [hinit]
    simp only [starDisc, one_smul]
    rw [if_pos trivial, AlgHom.commutes, ← Algebra.smul_def]
    rfl

/-- At a point `y` of `D²_{p,ε} × J` on a `3`-stratum (a sector), the orientation is a positive
multiple of `ε_{p+2} e_x ∧ e_y ∧ e_z` (the Lean entry `ε (Fin.last (p + 1))`; the multiple is
`1`). Module: `Canon.AlgebraicTopology.TQFT.Defect.GrayCategory`.
Catalogue: qt-con-the-folding-map-m1-on-1-strata. -/
theorem starCylinder_orient_sector (p : ℕ) (ε : Fin (p + 2) → ℤˣ) (J : Set ℝ) (y : Fin 3 → ℝ)
    (hy : ((starCylinder p ε J).strat.label y).1 = 3) :
    ∃ c : ℝ, 0 < c ∧ (starCylinder p ε J).strat.orient y =
      c • ((((ε (Fin.last (p + 1)) : ℤˣ) : ℤ) : ℝ) •
        ExteriorAlgebra.ιMulti ℝ 3 ![Pi.single 0 1, Pi.single 1 1, Pi.single 2 1]) := by
  have hl : ((starDisc p ε).strat.label (Fin.init y)).1 = 2 := by
    have h := hy
    change ((starDisc p ε).strat.label (Fin.init y)).1 + 1 = 3 at h
    omega
  have hs0 : StratifiedModel.snocZero 2 (Pi.single 0 1 : Fin 2 → ℝ) = Pi.single 0 1 := by
    ext i; fin_cases i <;> simp [StratifiedModel.snocZero]
  have hs1 : StratifiedModel.snocZero 2 (Pi.single 1 1 : Fin 2 → ℝ) = Pi.single 1 1 := by
    ext i; fin_cases i <;> simp [StratifiedModel.snocZero]
  have hM : ExteriorAlgebra.ιMulti ℝ 3 ![Pi.single 0 1, Pi.single 1 1, Pi.single 2 1] =
      ExteriorAlgebra.ι ℝ (Pi.single 0 1 : Fin 3 → ℝ) * ExteriorAlgebra.ι ℝ (Pi.single 1 1) *
        ExteriorAlgebra.ι ℝ (Pi.single 2 1) := by
    simp [ExteriorAlgebra.ιMulti_succ_apply, Matrix.vecTail, mul_assoc]
  refine ⟨1, one_pos, ?_⟩
  show ExteriorAlgebra.map (StratifiedModel.snocZero 2) ((starDisc p ε).strat.orient
      (Fin.init y)) * ExteriorAlgebra.ι ℝ (Pi.single (Fin.last 2) 1) = _
  dsimp only [starDisc] at hl ⊢
  split_ifs at hl ⊢ with h0 h1
  · simp at hl
  · have hl2 : (Fin.last 2 : Fin 3) = 2 := rfl
    rw [map_smul, map_mul, ExteriorAlgebra.map_apply_ι, ExteriorAlgebra.map_apply_ι, hs0, hs1,
      hM, hl2, one_smul, smul_mul_assoc]

end GrayCategoryStarCylinderOrient
