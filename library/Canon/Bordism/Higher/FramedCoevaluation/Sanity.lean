import Canon.Bordism.Higher.FoldedStrip.Sanity
import Canon.Bordism.Higher.FramedCoevaluation

/-!
# Tests of the coevaluation at a framed square

At the standard framing the coevaluation is the strip `coev(-1)` of the pair of strips, and it is
not `coev(1)`.  At every framing `F` it starts at the empty manifold, ends at the two sheets framed
by `F (dx, dy)` and `F (dx, -dy)`, and turns through a half turn in between, against the sense of
the evaluation.
-/

namespace HigherBord.FramedCoevaluationSanity

open CategoryTheory Opposite Bundle Simplicial FoldedStripSanity

open scoped Real

/-- What a triple of the coevaluation at `F` satisfies. -/
theorem data {F : C(openSquare, Matrix.GeneralLinearGroup (Fin 2) ℝ)} {z : Triple}
    (hz : z ∈ (PBordFrGamma.coevaluationAt F).1.2 0) :
    coord z 0 = 1 - 2 * height z * (1 - height z) ∧
      ∃ z₀ ∈ (PBordFrGamma.coevaluationStrip (-1)).1.2 0, z₀.1 = z.1 ∧
        ∃ t : openSquare, (∀ i, t.1 i = coord z i) ∧ ∀ i, image z i =
          (F t : Matrix (Fin 2) (Fin 2) ℝ).mulVec (fun j => image z₀ j) i := by
  obtain ⟨x, u, hx, hu, rfl⟩ := (StrSimplex.mem_graphInf_levelSurface _ _ _ _ _).1 hz
  obtain ⟨z₀, hz₀, h₀⟩ : ∃ z₀ ∈ (PBordFrGamma.coevaluationStrip (-1)).1.2 0,
      z₀ = ((x.toInf, (extendZero 1 u.1, u.2)), (⟨PUnit.unit,
        stripForm (π + ((-1 : ℤ) : ℝ) * π * stripTurn (1 - x.1 0)) (-stripSpeed (x.1 0)) u⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin 2))
            (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))))) :=
    ⟨_, (StrSimplex.mem_graphInf_levelSurface _ _ _ _ _).2 ⟨x, u, hx, hu, rfl⟩, rfl⟩
  subst h₀
  refine ⟨(coevaluation_data hz₀).1.1, _, hz₀, rfl, stripCoord ⟨x, hx⟩, fun _ => rfl, fun i => ?_⟩
  simp [image, framedStripForm, ← sub_eq_add_neg]

/-- The source of every coevaluation is the empty manifold. -/
theorem coevaluationAt_source (F : C(openSquare, Matrix.GeneralLinearGroup (Fin 2) ℝ)) :
    ((((PBordFrGamma 2 2).obj (1 : ℕ)).map (endVertex 0)).app (op ⦋0⦌)
      (PBordFrGamma.coevaluationAt F)).1.2 0 = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun z hz => ?_
  obtain ⟨hz, hbox⟩ := hz
  have hX : coord z 0 < 1 / 4 := (hbox 0).2
  obtain ⟨h0, -⟩ := data hz
  nlinarith [sq_nonneg (height z - 1 / 2)]

/-- Over the last interval the coevaluation at `F` is `M`, framed by `F (dx, dy)`, below and its
dual, framed by `F (dx, -dy)`, above. -/
theorem coevaluationAt_target (F : C(openSquare, Matrix.GeneralLinearGroup (Fin 2) ℝ)) (z : Triple)
    (hz : z ∈ (PBordFrGamma.coevaluationAt F).1.2 0) (hX : 3 / 4 ≤ coord z 0) :
    ∃ t : openSquare, (∀ i, t.1 i = coord z i) ∧
      ((height z < 1 / 4 ∧ ∀ i, image z i =
          (F t : Matrix (Fin 2) (Fin 2) ℝ).mulVec ![dCoord z 0, dCoord z 1] i) ∨
        (3 / 4 < height z ∧ ∀ i, image z i =
          (F t : Matrix (Fin 2) (Fin 2) ℝ).mulVec ![dCoord z 0, -dCoord z 1] i)) := by
  obtain ⟨-, z₀, hz₀, h1, t, ht, hi⟩ := data hz
  have hc : ∀ i, coord z₀ i = coord z i := fun i => by simp [coord, h1]
  have hh : height z₀ = height z := by simp [height, h1]
  have hd : ∀ i, dCoord z₀ i = dCoord z i := fun i => by simp [dCoord, h1]
  refine ⟨t, ht, ?_⟩
  rcases coevaluationStrip_target (-1) odd_neg_one z₀ hz₀ (by rw [hc]; exact hX) with
    ⟨hl, h0, h1'⟩ | ⟨hl, h0, h1'⟩
  · refine Or.inl ⟨hh ▸ hl, fun i => ?_⟩
    rw [hi, ← hd, ← hd]
    congr 2
    funext j
    fin_cases j
    · exact h0
    · exact h1'
  · refine Or.inr ⟨hh ▸ hl, fun i => ?_⟩
    rw [hi, ← hd, ← hd]
    congr 2
    funext j
    fin_cases j
    · exact h0
    · exact h1'

/-- Both ends are there: every height in `(0, 1)` and every `y` occur, with every tangent
vector. -/
theorem exists_coevaluationAt (F : C(openSquare, Matrix.GeneralLinearGroup (Fin 2) ℝ)) {H Y : ℝ}
    (hH : 0 < H ∧ H < 1) (hY : 0 < Y ∧ Y < 1) (dH dY : ℝ) :
    ∃ z ∈ (PBordFrGamma.coevaluationAt F).1.2 0,
      height z = H ∧ coord z 1 = Y ∧ dHeight z = dH ∧ dCoord z 1 = dY := by
  obtain ⟨z₀, hz₀, h1, h2, h3, h4⟩ := exists_coevaluation (-1) hH hY dH dY
  obtain ⟨x, u, hx, hu, rfl⟩ := (StrSimplex.mem_graphInf_levelSurface _ _ _ _ _).1 hz₀
  exact ⟨_, (StrSimplex.mem_graphInf_levelSurface _ _ _ _ _).2 ⟨x, u, hx, hu, rfl⟩,
    h1, h2, h3, h4⟩

/-- At the share `s` of the way from the dual down to `M` the vector along the strip goes to a
positive multiple of `F` applied to the direction `π - π s`: it has turned back by `π s`, against
the sense in which the evaluation turns forward. -/
theorem coevaluationAt_turning (F : C(openSquare, Matrix.GeneralLinearGroup (Fin 2) ℝ)) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ∃ z ∈ (PBordFrGamma.coevaluationAt F).1.2 0, ∃ w > 0, ∃ t : openSquare,
      (∀ i, t.1 i = coord z i) ∧ height z = 3 / 4 - s / 2 ∧ dHeight z = -1 ∧ dCoord z 1 = 0 ∧
        ∀ i, image z i = (F t : Matrix (Fin 2) (Fin 2) ℝ).mulVec
          ![Real.cos (π - π * s) * w, Real.sin (π - π * s) * w] i := by
  obtain ⟨z, hz, h1, -, h3, h4⟩ := exists_coevaluationAt F
    (H := 3 / 4 - s / 2) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    (Y := 1 / 2) ⟨by norm_num, by norm_num⟩ (-1) 0
  obtain ⟨-, z₀, hz₀, hp, t, ht, hi⟩ := data hz
  obtain ⟨-, -, hi0, hi1⟩ := coevaluation_data hz₀
  have g1 : height z₀ = 3 / 4 - s / 2 := by rw [← h1]; simp [height, hp]
  have g3 : dHeight z₀ = -1 := by rw [← h3]; simp [dHeight, hp]
  have g4 : dCoord z₀ 1 = 0 := by rw [← h4]; simp [dCoord, hp]
  have harg : π + ((-1 : ℤ) : ℝ) * π * s = π - π * s := by push_cast; ring
  rw [g1, g3, g4, show 1 - (3 / 4 - s / 2) = 1 / 4 + s / 2 by ring,
    stripTurn_values.2.2.1 s hs, harg] at hi0 hi1
  refine ⟨z, hz, _, stripSpeed_pos (3 / 4 - s / 2), t, ht, h1, h3, h4, fun i => ?_⟩
  rw [hi]
  congr 2
  funext j
  fin_cases j
  · exact hi0.trans (by simp)
  · exact hi1.trans (by simp)

/-- At the standard framing the coevaluation is `coev(-1)` of the pair of strips. -/
theorem coevaluationAt_one :
    PBordFrGamma.coevaluationAt 1 = PBordFrGamma.dualityStrips.2 (-1) := by
  refine Subtype.ext (Prod.ext rfl (funext fun _ => Set.ext fun z => ?_))
  refine (StrSimplex.mem_graphInf_levelSurface _ _ _ _ z).trans
    (Iff.trans ?_ (StrSimplex.mem_graphInf_levelSurface _ _ _ _ z).symm)
  refine exists_congr fun x => exists_congr fun u => exists_congr fun hx =>
    and_congr_right fun _ => ?_
  have h : framedStripForm 1 (stripCoord ⟨x, hx⟩) (π - π * stripTurn (1 - x.1 0))
      (-stripSpeed (x.1 0)) u =
      stripForm (π + ((-1 : ℤ) : ℝ) * π * stripTurn (1 - x.1 0)) (-stripSpeed (x.1 0)) u := by
    simp [framedStripForm, ← sub_eq_add_neg]
  rw [h]

/-- It is not the right adjoint `coev(1)` of the evaluation. -/
theorem coevaluationAt_one_ne :
    PBordFrGamma.coevaluationAt 1 ≠ PBordFrGamma.dualityStrips.2 1 := fun h =>
  absurd (coevaluationStrip_injective (coevaluationAt_one.symm.trans h)) (by decide)

end HigherBord.FramedCoevaluationSanity
