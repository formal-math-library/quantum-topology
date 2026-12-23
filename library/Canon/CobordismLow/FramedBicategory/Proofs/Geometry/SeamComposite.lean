import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.SeamSplit

/-!
# Turning along seams of vertical composites

The turning of a vertical composite along a seam is the sum of the turnings of its two pieces, so
a collar turned by a whole number of turns below a 2-bordism adds that number.

## Main results

* `CobordismLow.FramedTwoBordism.IsVertComp.seamWinding_eq`: the turning of a vertical composite
  along a seam is the sum of the turnings of its pieces.
-/

open Set Topology Filter

noncomputable section

namespace CobordismLow

open FramedSurface

namespace FramedSurface.IsSeamBand

variable {A U : FramedSurface} {J : Set ℝ} {a b : ℝ} {x : ℝ × Ambient}

/-- Along a line of a band the first row of the change of frame is continuous. -/
theorem continuous_seamRow (h : IsSeamBand A U J a b) (hx : ((0 : ℝ), x) ∈ A.carrier)
    (hxJ : x.1 ∈ J) : Continuous (seamRow A U x) := by
  have hM : Continuous fun s : ℝ ↦ changeMatrix A U (s, x) :=
    h.contDiffOn_changeMatrix.continuousOn.comp_continuous (Continuous.prodMk_left x)
      fun s ↦ ⟨h.mem_line hx s, hxJ⟩
  exact Complex.equivRealProdCLM.symm.continuous.comp
    (((continuous_apply 0).comp ((continuous_apply 0).comp hM)).prodMk
      ((continuous_apply 1).comp ((continuous_apply 0).comp hM)))

/-- Along a line of a band the first row of the change of frame does not vanish. -/
theorem seamRow_ne_zero (h : IsSeamBand A U J a b) (hx : ((0 : ℝ), x) ∈ A.carrier)
    (hxJ : x.1 ∈ J) (s : ℝ) : seamRow A U x s ≠ 0 := by
  intro h0
  have hp := rowNorm_pos_of_det_ne_zero (h.det2_changeMatrix_ne_zero (h.mem_line hx s) hxJ)
  have h00 : changeMatrix A U ((s, x) : SurfaceSpace) 0 0 = 0 := congrArg Complex.re h0
  have h01 : changeMatrix A U ((s, x) : SurfaceSpace) 0 1 = 0 := congrArg Complex.im h0
  simp [rowNorm, h00, h01] at hp

/-- The turning on an interval of heights depends only on the framing there. -/
theorem seamWinding_congr_Icc {U' : FramedSurface} {a' b' s t : ℝ} (h : IsSeamBand A U J a b)
    (h' : IsSeamBand A U' J a' b') (hx : ((0 : ℝ), x) ∈ A.carrier) (hxJ : x.1 ∈ J) (hst : s ≤ t)
    (he : ∀ r ∈ Icc s t, U.frame (r, x) = U'.frame (r, x)) :
    seamWinding A U s t x = seamWinding A U' s t x := by
  refine winding_congr (h.continuous_seamRow hx hxJ) (h.seamRow_ne_zero hx hxJ)
    (h'.continuous_seamRow hx hxJ) (h'.seamRow_ne_zero hx hxJ) fun r hr ↦ ?_
  have hm : changeMatrix A U (r, x) = changeMatrix A U' (r, x) :=
    changeMatrix_eq (h.mem_line hx r) (by
      rw [he r (uIcc_of_le hst ▸ hr), h'.recombine_changeMatrix (h.mem_line hx r) hxJ])
  simp only [seamRow, hm]

/-- The turning on an interval of heights where the framings agree is zero. -/
theorem seamWinding_eq_zero_Icc {s t : ℝ} (h : IsSeamBand A U J a b)
    (hx : ((0 : ℝ), x) ∈ A.carrier) (hxJ : x.1 ∈ J) (hst : s ≤ t)
    (he : ∀ r ∈ Icc s t, U.frame (r, x) = A.frame (r, x)) : seamWinding A U s t x = 0 := by
  rw [h.seamWinding_congr_Icc (U' := A)
    ⟨h.isHeightInvariant, h.isOpen, fun _ _ ↦ Iff.rfl, h.lt, fun _ _ _ _ ↦ rfl⟩ hx hxJ hst he]
  exact seamWinding_eq_zero (fun _ ↦ rfl) s t

end FramedSurface.IsSeamBand

namespace FramedTwoBordism

variable {X Y : FramedPoints} {M N P : FramedBordism X Y} {S : FramedTwoBordism M N}
  {T : FramedTwoBordism N P} {W : FramedTwoBordism M P}

/-- The turning of a vertical composite is the sum of the turnings of its pieces. -/
theorem IsVertComp.seamWinding_eq (h : IsVertComp S T W) {A : FramedSurface} {J : Set ℝ}
    {a₁ b₁ a₂ b₂ a b : ℝ} (hS : IsSeamBand A S.toSurface J a₁ b₁)
    (hT : IsSeamBand A T.toSurface J a₂ b₂) (hW : IsSeamBand A W.toSurface J a b)
    {x : ℝ × Ambient} (hx : ((0 : ℝ), x) ∈ A.carrier) (hxJ : x.1 ∈ J) :
    seamWinding A W.toSurface a b x =
      seamWinding A S.toSurface a₁ b₁ x + seamWinding A T.toSurface a₂ b₂ x := by
  obtain ⟨c, k₁, k₂, hk, hSN, hTN, hWS, hWT⟩ := h
  obtain ⟨m, hm₁, hm₂⟩ := exists_between hk
  set T' := T.toSurface.translate c 0
  have hT' : IsSeamBand A T' J (a₂ + c) (b₂ + c) := by
    refine ⟨hT.isHeightInvariant, hT.isOpen, fun q hq ↦ ?_, by linarith [hT.lt],
      fun q hqA hq hs ↦ ?_⟩
    · simp only [T', mem_translate, sub_zero]
      exact (hT.mem_iff ((q.1 - c, q.2) : SurfaceSpace) hq).trans
        (hT.isHeightInvariant.mem_iff (q.1 - c) q).symm
    · simp only [T', frame_translate, sub_zero]
      rw [hT.frame_eq ((q.1 - c, q.2) : SurfaceSpace)
        ((hT.isHeightInvariant.mem_iff (q.1 - c) q).1 hqA) hq fun hs' ↦ hs
          ⟨by linarith [hs'.1], by linarith [hs'.2]⟩]
      exact (hT.isHeightInvariant.frame_eq (q.1 - c) q).symm
  -- far enough out every band has the product framing
  set lo := min (min a a₁) (min (a₂ + c) m)
  set hi := max (max b b₁) (max (b₂ + c) m)
  have hlo : lo ≤ m := (min_le_right _ _).trans (min_le_right _ _)
  have hhi : m ≤ hi := (le_max_right _ _).trans (le_max_right _ _)
  have hla : lo ≤ a := (min_le_left _ _).trans (min_le_left _ _)
  have hla₁ : lo ≤ a₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hla₂ : lo ≤ a₂ + c := (min_le_right _ _).trans (min_le_left _ _)
  have hbh : b ≤ hi := (le_max_left _ _).trans (le_max_left _ _)
  have hbh₁ : b₁ ≤ hi := (le_max_right _ _).trans (le_max_left _ _)
  have hbh₂ : b₂ + c ≤ hi := (le_max_left _ _).trans (le_max_right _ _)
  have hN : ∀ r, N.toSurface.frame ((r, x) : SurfaceSpace) = A.frame (r, x) := fun r ↦ by
    rw [N.isHeightInvariant.frame_eq hi, hS.isHeightInvariant.frame_eq hi]
    exact (hSN ((hi, x) : SurfaceSpace) (show k₁ < hi by linarith)).2.symm.trans
      (hS.frame_eq _ (hS.mem_line hx hi) hxJ fun hs ↦ not_lt.2 hbh₁ hs.2)
  have h1 : seamWinding A W.toSurface lo m x = seamWinding A S.toSurface lo m x :=
    hW.seamWinding_congr_Icc hS hx hxJ hlo fun r hr ↦
      (hWS _ (show r < k₂ from hr.2.trans_lt hm₂)).2
  have h2 : seamWinding A W.toSurface m hi x = seamWinding A T' m hi x :=
    hW.seamWinding_congr_Icc hT' hx hxJ hhi fun r hr ↦
      (hWT _ (show k₁ < r from hm₁.trans_le hr.1)).2
  have h3 : seamWinding A S.toSurface m hi x = 0 :=
    hS.seamWinding_eq_zero_Icc hx hxJ hhi fun r hr ↦
      (hSN _ (show k₁ < r from hm₁.trans_le hr.1)).2.trans (hN r)
  have h4 : seamWinding A T' lo m x = 0 :=
    hT'.seamWinding_eq_zero_Icc hx hxJ hlo fun r hr ↦
      (hTN _ (show r < k₂ from hr.2.trans_lt hm₂)).2.trans (hN r)
  have e1 := seamWinding_add A W.toSurface lo m hi x
  have e2 := seamWinding_add A S.toSurface lo m hi x
  have e3 := seamWinding_add A T' lo m hi x
  rw [← hW.seamWinding_eq hla hbh hx hxJ, ← hS.seamWinding_eq hla₁ hbh₁ hx hxJ]
  have hTT' : seamWinding A T.toSurface a₂ b₂ x = seamWinding A T' lo hi x := by
    rw [← hT.seamWinding_eq (show lo - c ≤ a₂ by linarith) (show b₂ ≤ hi - c by linarith) hx hxJ]
    obtain ⟨L, hL, hLe⟩ := exists_continuous_lift (hT.continuous_seamRow hx hxJ)
      (hT.seamRow_ne_zero hx hxJ)
    have hrow : ∀ r, seamRow A T' x r = seamRow A T.toSurface x (r - c) := fun r ↦ by
      have hm : changeMatrix A T' ((r, x) : SurfaceSpace) =
          changeMatrix A T.toSurface (r - c, x) := changeMatrix_eq (hT.mem_line hx r) (by
        rw [hT.isHeightInvariant.frame_eq (r - c) ((r, x) : SurfaceSpace),
          hT.recombine_changeMatrix (hT.mem_line hx (r - c)) hxJ]
        simp [T', frame_translate])
      simp only [seamRow, hm]
    simp only [seamWinding]
    rw [winding_eq_of_lift hL hLe, winding_eq_of_lift (L := fun r ↦ L (r - c))
      (hL.comp (continuous_id.sub continuous_const)) fun r ↦ (hLe _).trans (hrow r).symm]
  linarith

end FramedTwoBordism

end CobordismLow
