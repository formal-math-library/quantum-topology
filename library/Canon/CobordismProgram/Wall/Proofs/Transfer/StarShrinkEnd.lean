import Canon.CobordismGeneral.Generation.Proofs.Legs.AxisMarking
import Canon.CobordismGeneral.Generation.Proofs.Legs.ShrinkEndData
import Canon.CobordismGeneral.Generation.Proofs.Legs.ShrinkEndNatural
import Canon.CobordismProgram.Wall.Proofs.Transfer.StarAxis
import Canon.CobordismProgram.Wall.Proofs.Transfer.StarShrink

/-!
# The end of the shrink across the wall

At scale zero the blown positions with the first one kept apart are linear across the axis.  So the
end of the shrink across the wall is the family of the model at the end of the plain shrink with
these positions.  It agrees on faces up to changes linear across the axis, and on the wall its first
position is read by the form at the velocity of the collar.

## Main definitions

* `CobordismProgram.Transfer.collarShrinkEnd`: the model.

## Main results

* `CobordismProgram.Transfer.isAxisBirth_collarShrinkEnd`: it is a model of births.
* `CobordismProgram.Transfer.collarShrinkFamily_eq_family`: its family is the end of the shrink.
* `CobordismProgram.Transfer.exists_isLinearChange_collarShrinkEnd`: faces.
* `CobordismProgram.Transfer.form_collarLift`: the form at the velocity.
* `CobordismProgram.Transfer.isWallAxis_collarShrinkEnd`: the model is across the wall.
-/

open CategoryTheory Set Filter Function Canon Canon.Bordism HigherCat CobordismLow
open CobordismGeneral (labelType CriticalData)
open CobordismGeneral.Generation (Coord BirthChart BlowStage AxisModel IsAxisModel IsAxisBirth
  IsLinearChange axisBlow axisCross axisPatches axisScale blowSpan blowParam blowCoords
  blowPosition lowerPart rowDir)
open CobordismGeneral.Sites (inclLinear_fst)
open CobordismProgram.Collar (HasCollar collarVec reposition)
open scoped ContDiff Topology

noncomputable section

-- The jets hold iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismProgram.Transfer

variable {j m : ℕ} {N N' : ℕ} {k : Fin (j + 2) → ℕ} {a b : SimplexCategory} {p : Fin (j + 2)}
  {Q : CriticalData (j + 2) → Prop}
  {σ : StructuredFamily (fieldStructure (labelType (j + 2))) m k a}

/-- **At the last stage they are read off the blown positions.** -/
theorem inclLinear_collarPosition_one_congr {D : (Fin N → ℝ) × Coord (j + 2)}
    {D' : (Fin N' → ℝ) × Coord (j + 2)} {x y : Fin N → ℝ} {x' y' : Fin N' → ℝ}
    {t : Coord (j + 2)} {c : ℝ}
    (h : ∀ i, (inclLinear (j + 2) (blowCoords j N') (blowPosition 1 D' x', t)).1 i =
      (inclLinear (j + 2) (blowCoords j N) (blowPosition 1 D x, t)).1 i) :
    inclLinear (j + 2) (blowCoords j N' + 1) (collarPosition 1 c D' y', t) =
      inclLinear (j + 2) (blowCoords j N + 1) (collarPosition 1 c D y, t) := by
  have h₁ : ∀ i, (inclLinear (j + 2) N' (D'.1, D'.2)).1 i =
      (inclLinear (j + 2) N (D.1, D.2)).1 i := fun i ↦ by
    have e := h (2 * i + 1)
    simp only [CobordismGeneral.Generation.inclLinear_blowPosition_fst] at e
    simpa [Nat.mul_add_mod, show (2 * i + 1) / 2 = i by omega] using e
  have h₂ : lowerPart j D'.2 = lowerPart j D.2 := funext fun r ↦ by
    have e := h (2 * r)
    simp only [CobordismGeneral.Generation.inclLinear_blowPosition_fst] at e
    simpa [show (2 * (r : ℕ)) / 2 = (r : ℕ) by omega] using e
  refine Prod.ext (funext fun i ↦ ?_) rfl
  rcases i with _ | i
  · rw [inclLinear_collarPosition_zero, inclLinear_collarPosition_zero,
      headCoord_eq D'.1 D'.2, headCoord_eq D.1 D.2, h₁]
  · rw [inclLinear_collarPosition_succ, inclLinear_collarPosition_succ,
      CobordismGeneral.Generation.inclLinear_blowPosition_fst,
      CobordismGeneral.Generation.inclLinear_blowPosition_fst]
    simp only [sub_self, zero_mul, one_mul, zero_add, add_zero, inclLinear_tailCoords, h₁, h₂]

variable (C : BirthChart p Q σ) (L : C(Canon.TopologicalSimplex a.len, ℝ))

/-- **The end of the shrink across the wall**: the model at the end of the shrink with the blown
first position kept apart. -/
def collarShrinkEnd : AxisModel (Canon.TopologicalSimplex a.len) k m :=
  (C.shrinkEnd L).withPlace (blowCoords j C.size + 1) fun q ↦
    collarPosition 1 (L q.2) (fibreDeriv C.map (C.foldAxis (q.1 p, q.2)) (axisCross p q.1)) 0

/-- The positions are smooth along fibres. -/
theorem isSmoothAlongFibres_place_collarShrinkEnd :
    IsSmoothAlongFibres (collarShrinkEnd C L).place univ := by
  have hA := C.isSmoothAlongFibres_foldAxis_apply (C.isPatch.smooth.fibreDeriv C.isPatch.isOpen)
  have hD : IsSmoothAlongFibres
      (fun q : Coord (j + 2) × Canon.TopologicalSimplex a.len ↦
        fibreDeriv C.map (C.foldAxis (q.1 p, q.2)) (axisCross p q.1)) univ :=
    IsSmoothAlongFibres.comp_contDiff
      (g := fun w : (Coord (j + 2) →L[ℝ] (Fin C.size → ℝ) × Coord (j + 2)) × Coord (j + 2) ↦
        w.1 w.2) (contDiff_fst.clm_apply contDiff_snd)
      (hA.prodMk (IsSmoothAlongFibres.of_contDiff (axisCross p).contDiff)) isOpen_univ
  exact (IsSmoothAlongFibres.comp_contDiff
    (g := fun z : (ℝ × ℝ) × ((Fin C.size → ℝ) × Coord (j + 2)) × (Fin C.size → ℝ) ↦
      (Fin.cons (z.1.2 * headCoord C.size z.2.1.1)
        (blowPosition z.1.1 (tailCoords C.size z.2.1.1, z.2.1.2) (tailCoords C.size z.2.2)) :
          Fin (blowCoords j C.size + 1) → ℝ)) contDiff_collarPosition
    ((IsSmoothAlongFibres.of_contDiff_param (g := fun w : Coord (j + 2) × ℝ ↦ ((1 : ℝ), w.2))
      (contDiff_const.prodMk contDiff_snd) (Real.continuous_sqrt.comp L.continuous) univ).prodMk
      (hD.prodMk (IsSmoothAlongFibres.of_contDiff
        (g := fun _ : Coord (j + 2) ↦ (0 : Fin C.size → ℝ)) contDiff_const)))
    isOpen_univ).congr isOpen_univ fun q _ ↦ rfl

/-- The positions and the time before the last determine the point. -/
theorem eq_of_place_collarShrinkEnd (hL : ∀ s, 0 < L s) {s : Canon.TopologicalSimplex a.len}
    {u u' : Coord (j + 2)}
    (ht : (C.shrinkEnd L).axisTime p (u, s) = (C.shrinkEnd L).axisTime p (u', s))
    (he : (collarShrinkEnd C L).place (u, s) = (collarShrinkEnd C L).place (u', s)) : u = u' :=
  C.eq_of_place_shrinkEnd L ht (blowPosition_eq_of_collarPosition_eq (hL s) he (Or.inl rfl))

/-- Across the axis their change is the position of the pushed vector. -/
theorem fibreDeriv_place_collarShrinkEnd
    (q : Coord (j + 2) × Canon.TopologicalSimplex a.len) {v : Coord (j + 2)} (hv : v p = 0) :
    fibreDeriv (collarShrinkEnd C L).place q v =
      collarPosition 1 (L q.2) (fibreDeriv C.map (C.foldAxis (q.1 p, q.2)) v) 0 := by
  obtain ⟨u, s⟩ := q
  obtain ⟨Φ, hΦ⟩ := BirthChart.exists_blowPosition_one_eq (j := j) (N := C.size)
  set A := fibreDeriv C.map (C.foldAxis (u p, s))
  let G : ((Fin C.size → ℝ) × Coord (j + 2)) →L[ℝ] (Fin (blowCoords j C.size + 1) → ℝ) :=
    ContinuousLinearMap.pi (Fin.cons
      (√(L s) • (headCoord C.size).comp (ContinuousLinearMap.fst ℝ _ _))
      fun i ↦ (ContinuousLinearMap.proj i).comp (Φ.comp
        (((tailCoords C.size).comp (ContinuousLinearMap.fst ℝ _ _)).prod
          (ContinuousLinearMap.snd ℝ _ _))))
  have hG : ∀ D, collarPosition 1 (L s) D 0 = G D := fun D ↦ funext fun i ↦ by
    refine Fin.cases ?_ (fun i ↦ ?_) i
    · simp [G, collarPosition]
    · simp [G, collarPosition, hΦ]
  have hline : HasDerivAt (fun t : ℝ ↦ u + t • v) v 0 :=
    CobordismGeneral.Sites.hasDerivAt_add_smul _ _ _
  have h₁ := ((isSmoothAlongFibres_place_collarShrinkEnd C L).hasFDerivAt (q := (u, s))
    trivial).comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
  have h₂ : HasDerivAt (fun t : ℝ ↦ G (A (axisCross p u)) + t • G (A v)) (G (A v)) 0 :=
    CobordismGeneral.Sites.hasDerivAt_add_smul _ _ _
  refine (h₁.unique (h₂.congr_of_eventuallyEq (.of_forall fun t ↦ ?_))).trans (hG (A v)).symm
  change collarPosition 1 (L s)
      (fibreDeriv C.map (C.foldAxis ((u + t • v) p, s)) (axisCross p (u + t • v))) 0 =
    G (A (axisCross p u)) + t • G (A v)
  rw [hG, show (u + t • v) p = u p by simp [hv], map_add, map_smul,
    CobordismGeneral.Generation.axisCross_eq_self p hv, map_add, map_smul, map_add, map_smul]

/-- A vector across the axis is seen by the positions. -/
theorem eq_zero_of_fibreDeriv_place_collarShrinkEnd (hL : ∀ s, 0 < L s)
    {q : Coord (j + 2) × Canon.TopologicalSimplex a.len} {v : Coord (j + 2)} (hv : v p = 0)
    (he : fibreDeriv (collarShrinkEnd C L).place q v = 0) : v = 0 := by
  obtain ⟨u, s⟩ := q
  rw [fibreDeriv_place_collarShrinkEnd C L (u, s) hv] at he
  have hb := blowPosition_eq_of_collarPosition_eq (hL s) (he.trans collarPosition_zero.symm)
    (Or.inl rfl)
  obtain ⟨h₁', h₂'⟩ := CobordismGeneral.Generation.blowPosition_one_injective hb
  exact CobordismGeneral.Generation.eq_zero_of_blow C.isAxisPatch C.isPatch.smooth
    C.isPatch.injective_fibreDeriv (u := Pi.single p (C.foldTime (u p, s))) (s := s)
    (by rw [Pi.single_eq_same]; exact C.foldAxis_mem (u p, s)) hv
    (by simpa [BirthChart.foldAxis] using h₁') (by simpa [BirthChart.foldAxis] using h₂')

variable {C L} (hL : C.IsEndFactor L)
include hL

/-- **It is a model.** -/
theorem isAxisModel_collarShrinkEnd : IsAxisModel p (collarShrinkEnd C L) :=
  (C.isAxisModel_shrinkEnd hL).withPlace (isSmoothAlongFibres_place_collarShrinkEnd C L)
    (fun _ _ _ ↦ eq_of_place_collarShrinkEnd C L fun s ↦ (hL s).1)
    fun _ v hv he ↦ eq_zero_of_fibreDeriv_place_collarShrinkEnd C L (fun s ↦ (hL s).1)
      (show v p = 0 from hv) he

/-- **It is a model of births** when the inverse factor is a margin of the condition. -/
theorem isAxisBirth_collarShrinkEnd
    (hQ : ∀ ⦃J J' : CriticalData (j + 1 + 1)⦄ ⦃c : ℝ⦄, 0 < c →
      (∀ u v, J'.hessian u v = c * J.hessian u v) → J'.label = J.label → J'.cubic = J.cubic →
        (∀ u (i : Fin ((p : ℕ) + 1)), J'.slope u (rowDir i) = J.slope u (rowDir i)) → Q J → Q J')
    (hm : ∀ s, C.IsAxisMargin C.axisStart C.axisEnd s (L s)⁻¹) :
    IsAxisBirth p Q (collarShrinkEnd C L) :=
  (C.isAxisBirth_shrinkEnd hL hQ hm).withPlace (isSmoothAlongFibres_place_collarShrinkEnd C L)
    (fun _ _ _ ↦ eq_of_place_collarShrinkEnd C L fun s ↦ (hL s).1)
    fun _ v hv he ↦ eq_zero_of_fibreDeriv_place_collarShrinkEnd C L (fun s ↦ (hL s).1)
      (show v p = 0 from hv) he

variable {R : Type} [TopologicalSpace R] [T2Space R]
  {S : BlowStage (Canon.TopologicalSimplex a.len) R}
  (hA : (C.shrinkPatches S C.starGrid).IsPlaced (C.starGrid.comap S.base))
  (hS : (collarShrinkPatches C S C.starGrid).IsPlaced (C.starGrid.comap S.base))
  (g : C(Canon.TopologicalSimplex b.len, R))

include hA in
/-- **Its family is the end of the shrink across the wall.** -/
theorem collarShrinkFamily_eq_family (h₀ : ∀ t, S.shift (g t) = 1) (h₁ : ∀ t, S.scale (g t) = 0)
    (h₂ : ∀ t, S.factor (g t) = L (S.base (g t))) :
    collarShrinkFamily hS g = (isAxisModel_collarShrinkEnd hL).family (S.base.comp g) := by
  refine labelled_reposition_eq (A' := axisPatches p (C.shrinkEnd L)) hA
    (C.isAxisModel_shrinkEnd hL).isPlaced hS (isAxisModel_collarShrinkEnd hL).isPlaced
    (C.continuousOn_shrinkTag S C.starGrid)
    (fun _ ↦ ((C.isAxisModel_shrinkEnd hL).continuous_label.comp
      ((continuousOn_univ.1 ((C.shrinkEnd L).isSmoothAlongFibres_axisTime p).continuousOn).prodMk
        continuous_snd)).continuousOn)
    (C.shrinkFamily_eq_family hL hA g h₀ h₁ h₂)
    (φ := blowParam p C.map C.func S) (fun _ ↦ rfl)
    (φ' := fun q ↦ ((C.shrinkEnd L).place q, (C.shrinkEnd L).axisTimes p q)) (fun _ ↦ rfl)
    (ψ := collarBlowPos p C.map S) (fun _ ↦ rfl)
    (ψ' := (collarShrinkEnd C L).place) (fun _ ↦ rfl) fun u u' s hu hu' he ↦ ?_
  simp only [collarBlowPos, h₀, h₂]
  refine inclLinear_collarPosition_one_congr (x := (C.map (Pi.single p (u p), S.base (g s))).1)
    (x' := 0) fun i ↦ ?_
  have e := congrArg (fun z : Ambient (j + 2) ↦ z.1 i) he
  simp only [inclLinear_fst, blowParam, h₀] at e ⊢
  exact e

omit hL in
/-- **On the wall the form at the velocity of the collar reads the first position.** -/
theorem form_collarLift (hcol : HasCollar σ) (hwall : FoldOnWall σ)
    (z : ℝ × Canon.TopologicalSimplex a.len) (u : Coord (j + 2)) :
    (C.shrinkEnd L).form z (collarLift C (C.foldAxis z)) u =
      L z.2 * headCoord C.size (fibreDeriv C.map (C.foldAxis z) (axisCross p u)).1 := by
  obtain ⟨X, s⟩ := z
  have hd : (Pi.single p (C.foldTime (X, s)), s) ∈ C.dom := C.foldAxis_mem (X, s)
  set v : Coord (j + 2) := Pi.single p (C.foldTime (X, s)) + axisCross p u
  have hvp : v p = C.foldTime (X, s) := by simp [v]
  have hv : axisCross p v = axisCross p u := by
    simp [v, CobordismGeneral.Generation.axisCross_eq_self]
  have hq : (axisScale p 0 v, s) ∈ collarRegion C := by
    rw [CobordismGeneral.Generation.axisScale_zero, hvp]
    exact mem_collarRegion hcol hd (chartHead_single hwall hd)
  have e := fibreDeriv_axisZoom_collarLift hwall (u := v) (r := 0) (s := s)
    ⟨by dsimp only; rw [hvp]; exact hd, collarRegion_subset hq⟩ hq
  rw [CobordismGeneral.Generation.fibreDeriv_axisZoom_zero p C.smooth v s (collarLift_self hq),
    CobordismGeneral.Generation.axisBlow_zero, CobordismGeneral.Generation.axisScale_zero,
    hvp, hv] at e
  have hw : collarLift C (C.foldAxis (X, s)) p = 0 := collarLift_self (by
    exact mem_collarRegion hcol hd (chartHead_single hwall hd))
  rw [C.form_shrinkEnd, C.fibreDeriv_fibreDeriv_symm,
    CobordismGeneral.Generation.axisCross_eq_self p hw, BirthChart.foldAxis, e]
  ring

omit hL in
/-- The first position of the model. -/
theorem headCoord_place_collarShrinkEnd (q : Coord (j + 2) × Canon.TopologicalSimplex a.len) :
    headCoord (collarShrinkEnd C L).size ((collarShrinkEnd C L).place q) =
      √(L q.2) * headCoord C.size
        (fibreDeriv C.map (C.foldAxis (q.1 p, q.2)) (axisCross p q.1)).1 := by
  simp [collarShrinkEnd, AxisModel.withPlace, collarPosition, headCoord]
  rfl

/-- **On the wall the model is across it.** -/
theorem isWallAxis_collarShrinkEnd (hcol : HasCollar σ) (hwall : FoldOnWall σ) :
    IsWallAxis p (collarShrinkEnd C L) := by
  set A := collarShrinkEnd C L
  have hq : ∀ z, C.foldAxis z ∈ collarRegion C ∧ chartHead C (C.foldAxis z) = 0 := fun z ↦
    ⟨mem_collarRegion hcol (C.foldAxis_mem z) (chartHead_single hwall (C.foldAxis_mem z)),
      chartHead_single hwall (C.foldAxis_mem z)⟩
  -- the last vector is a positive multiple of the velocity
  have hvec : ∀ z, ∃ κ : ℝ, 0 < κ ∧ wallVector A z = κ • collarLift C (C.foldAxis z) := fun z ↦ by
    obtain ⟨hz, h0⟩ := hq z
    obtain ⟨κ, hκ, hn⟩ := hcol.frame_normal ⟨_, (C.isPatch.mem_inter (collarRegion_subset hz)).2⟩
      (inclPoint_fst_zero.trans h0)
    refine ⟨κ, hκ, C.isPatch.injective_fibreDeriv _ (collarRegion_subset hz)
      (LeftInverse.injective projLinear_inclLinear ?_)⟩
    rw [map_smul, map_smul, fibreDeriv_collarLift hz, h0]
    refine (C.isPatch.fibreDeriv_frame (collarRegion_subset hz) (Fin.last (j + 1))).trans ?_
    rw [hn]
    simp [collarVec, ← Pi.single_smul']
  have hform : ∀ (z : ℝ × Canon.TopologicalSimplex a.len) (w : Coord (j + 2)),
      A.form z (collarLift C (C.foldAxis z)) w =
        L z.2 * headCoord C.size (fibreDeriv C.map (C.foldAxis z) (axisCross p w)).1 :=
    fun z w ↦ form_collarLift hcol hwall z w
  have hhead : ∀ z, headCoord C.size
      (fibreDeriv C.map (C.foldAxis z) (collarLift C (C.foldAxis z))).1 = 1 := fun z ↦ by
    rw [headCoord_eq _ (fibreDeriv C.map (C.foldAxis z) (collarLift C (C.foldAxis z))).2]
    simpa [collarVec] using congrArg (fun e : Ambient (j + 2) ↦ e.1 0)
      (fibreDeriv_collarLift (hq z).1)
  have hvv : ∀ z, A.form z (collarLift C (C.foldAxis z)) (collarLift C (C.foldAxis z)) = L z.2 :=
    fun z ↦ by
      rw [hform, CobordismGeneral.Generation.axisCross_eq_self p (collarLift_self (hq z).1), hhead,
        mul_one]
  have hsymm := (isAxisModel_collarShrinkEnd hL).symm
  have hnorm : ∀ z {κ : ℝ}, 0 < κ → wallVector A z = κ • collarLift C (C.foldAxis z) →
      wallNorm A z = κ * √(L z.2) := fun z κ hκ e ↦ by
    rw [wallNorm, e]
    simp only [map_smul, _root_.smul_apply, hvv, smul_eq_mul]
    rw [← mul_assoc, Real.sqrt_mul (mul_self_nonneg κ), Real.sqrt_mul_self hκ.le]
  refine ⟨fun z ↦ ?_, fun z ↦ ?_, fun z ↦ ?_, fun z i ↦ ?_, fun q ↦ ?_, fun q ↦ ?_, fun q h0 ↦ ?_⟩
  · obtain ⟨κ, -, e⟩ := hvec z
    rw [e, Pi.smul_apply, collarLift_self (hq z).1, smul_zero]
  · obtain ⟨κ, -, e⟩ := hvec z
    rw [e, map_smul]
    refine smul_eq_zero_of_right _ (funext fun r ↦ ?_)
    rcases eq_or_ne r (Fin.last j) with rfl | hr
    · simpa using collarLift_self (hq z).1
    · rw [CobordismGeneral.Generation.axisRows_eq_rowPart p _ (Fin.val_lt_last hr),
        rowPart_collarLift (hq z).1 (by simpa [BirthChart.foldAxis] using C.foldAxis_mem z)]
      rfl
  · obtain ⟨κ, hκ, e⟩ := hvec z
    rw [e]
    simp only [map_smul, _root_.smul_apply, hvv, smul_eq_mul]
    exact mul_pos hκ (mul_pos hκ (hL z.2).1)
  · obtain ⟨κ, -, e⟩ := hvec z
    rw [e, map_smul, _root_.smul_apply, hform]
    refine smul_eq_zero_of_right _ (mul_eq_zero_of_right _ ?_)
    obtain ⟨hz, h0⟩ := hq z
    set w := A.frame z i.castSucc
    rw [show axisCross p w = w - Pi.single p (w p) by
        simp [axisCross, CobordismGeneral.Generation.axisPart_apply], map_sub, Prod.fst_sub,
      map_sub, BirthChart.foldAxis, headCoord_fibreDeriv_axis hwall (C.foldAxis_mem z), sub_zero,
      headCoord_eq _ (fibreDeriv C.map (Pi.single p (C.foldTime z), z.2) w).2]
    exact (congrArg (fun e : Ambient (j + 2) ↦ e.1 0) (C.isPatch.fibreDeriv_frame
      (collarRegion_subset hz) i.castSucc)).trans
        (hcol.frame_tangent _ (inclPoint_fst_zero.trans h0) i)
  · obtain ⟨κ, hκ, e⟩ := hvec (q.1 p, q.2)
    rw [hnorm _ hκ e, e, map_smul, smul_eq_mul, hsymm, hform, headCoord_place_collarShrinkEnd]
    have hs := Real.sqrt_pos.2 (hL q.2).1
    field_simp
    rw [Real.sq_sqrt (hL q.2).1.le]
    ring
  · obtain ⟨κ, -, e⟩ := hvec (q.1 p, q.2)
    obtain ⟨hz, -⟩ := hq (q.1 p, q.2)
    have h0 : wallVector A (q.1 p, q.2) p = 0 := by
      rw [e, Pi.smul_apply, collarLift_self hz, smul_zero]
    set V := fibreDeriv C.map (C.foldAxis (q.1 p, q.2)) (collarLift C (C.foldAxis (q.1 p, q.2)))
    have hV : inclLinear (j + 2) C.size V = collarVec (j + 1) (chartHead C _) :=
      fibreDeriv_collarLift hz
    have ht : tailCoords C.size V.1 = 0 := funext fun i ↦ by
      have h := inclLinear_tailCoords (j := j) V.1 V.2 i
      rw [inclLinear_fst, dif_pos i.2] at h
      exact h.trans (by
        simpa [collarVec] using congrArg (fun e : Ambient (j + 2) ↦ e.1 (i + 1)) hV)
    have hV₂ : V.2 = Pi.single (Fin.last (j + 1))
        (2 * chartHead C (C.foldAxis (q.1 p, q.2))) := congrArg Prod.snd hV
    have hlow : lowerPart j V.2 = 0 := funext fun r ↦ by
      rw [CobordismGeneral.Generation.lowerPart_apply, hV₂]
      by_cases hr : (r : ℕ) < j
      · have hne : r ≠ Fin.last (j + 1) := fun e ↦ by simp [e] at hr
        simp [hr, hne]
      · simp [hr]
    rw [fibreDeriv_place_collarShrinkEnd C L q h0, e, map_smul]
    have hzero : blowPosition 1 (tailCoords C.size (κ • V).1, (κ • V).2)
        (tailCoords C.size (0 : Fin C.size → ℝ)) = 0 := by
      simp [blowPosition, ht, hlow, CobordismLow.DimensionOne.shiftCoords]
    refine funext fun i ↦ ?_
    change tailCoords (blowCoords j C.size + 1) (collarPosition 1 (L q.2) (κ • V) 0) i = 0
    simp only [tailCoords, ContinuousLinearMap.coe_pi']
    split_ifs with h
    · change collarPosition 1 (L q.2) (κ • V) 0 (Fin.succ ⟨i, Nat.lt_of_succ_lt_succ h⟩) = 0
      rw [collarPosition, Fin.cons_succ]
      exact congrFun hzero _
    · rfl
  · obtain ⟨u, s⟩ := q
    set x := C.foldAxis (u p, s)
    set T : Coord (j + 2) := Pi.single p (C.foldTime (u p, s)) + axisCross p u
    have hTp : T p = C.foldTime (u p, s) := by simp [T]
    have hTc : axisCross p T = axisCross p u := by
      simp [T, CobordismGeneral.Generation.axisCross_eq_self]
    have hmem : (Pi.single p (C.foldTime (u p, s)), s) ∈ C.dom := C.foldAxis_mem (u p, s)
    have hb : (T, s, (0 : ℝ)) ∈ CobordismGeneral.Generation.blowDom p C.dom :=
      ⟨by dsimp only; rwa [hTp],
        by dsimp only; rwa [CobordismGeneral.Generation.axisScale_zero, hTp]⟩
    have hD : headCoord C.size (axisBlow p C.map (T, s, 0)).1 = 0 := by
      rw [headCoord_place_collarShrinkEnd] at h0
      rw [CobordismGeneral.Generation.axisBlow_zero, hTp, hTc]
      exact (mul_eq_zero.1 h0).resolve_left (Real.sqrt_pos.2 (hL s).1).ne'
    have key := headCoord_fibreDeriv_axisBlow_blowFrame hwall hb (by
      rw [CobordismGeneral.Generation.axisScale_zero, hTp]
      exact (hq (u p, s)).1) hD (K := fun _ _ ↦ Pi.single p 1) continuousOn_const 0
    simp only [CobordismGeneral.Generation.blowFrame, sub_zero, Pi.single_eq_same, one_mul,
      one_smul, CobordismGeneral.Generation.axisScale_zero, hTp,
      CobordismGeneral.Generation.axisBlow_zero, hTc, headCoord_fibreDeriv_axis hwall hmem] at key
    -- the first position is the blown one at the moved point
    let M : Coord (j + 2) → Coord (j + 2) := fun y ↦
      Pi.single p (C.foldTime (y p, s)) + axisCross p y
    have hM : HasFDerivAt M ((((fibreDeriv C.foldTime (u p, s)).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (j + 2) ↦ ℝ) p))).smulRight
          (Pi.single p 1 : Coord (j + 2)) + axisCross p) u := by
      refine HasFDerivAt.add ?_ (axisCross p).hasFDerivAt
      have h := ((C.isSmoothAlongFibres_foldTime.hasFDerivAt (q := (u p, s)) trivial).comp u
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (j + 2) ↦ ℝ) p).hasFDerivAt
          ).smul_const (Pi.single p 1 : Coord (j + 2))
      refine h.congr_of_eventuallyEq (.of_forall fun y ↦ ?_)
      simp [← Pi.single_smul']
    have hB := ((headCoord C.size).comp (ContinuousLinearMap.fst ℝ (Fin C.size → ℝ)
      (Coord (j + 2)))).hasFDerivAt.comp u
        (((CobordismGeneral.Generation.isSmoothAlongFibres_axisBlow p C.isPatch.isOpen
          C.isPatch.smooth).hasFDerivAt (q := (T, s, (0 : ℝ))) hb).comp u hM)
    have hP := (headCoord (blowCoords j C.size + 1)).hasFDerivAt.comp u
      ((isSmoothAlongFibres_place_collarShrinkEnd C L).hasFDerivAt (q := (u, s)) trivial)
    have e := hP.unique ((hB.const_mul √(L s)).congr_of_eventuallyEq (.of_forall fun y ↦ by
      simp only [Function.comp_apply, ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_fst',
        CobordismGeneral.Generation.axisBlow_zero, M]
      refine (headCoord_place_collarShrinkEnd (C := C) (L := L) (y, s)).trans ?_
      simp [BirthChart.foldAxis, CobordismGeneral.Generation.axisCross_eq_self]))
    refine (DFunLike.congr_fun e _).trans ?_
    have htp : A.tilt (u, s) p = 0 := (isAxisModel_collarShrinkEnd hL).tilt_cross (u, s)
    have hv₁ : (Pi.single p 1 + A.tilt (u, s) : Coord (j + 2)) p = 1 := by simp [htp]
    have hv₂ : axisCross p (Pi.single p 1 + A.tilt (u, s) : Coord (j + 2)) = A.tilt (u, s) := by
      rw [map_add, CobordismGeneral.Generation.axisCross_single,
        CobordismGeneral.Generation.axisCross_eq_self p htp, zero_add]
    simp only [_root_.smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
      _root_.add_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
      hv₁, hv₂]
    refine smul_eq_zero_of_right _ ?_
    change headCoord C.size (fibreDeriv (axisBlow p C.map) (T, s, 0)
      (fibreDeriv C.foldTime (u p, s) 1 • Pi.single p 1 + A.tilt (u, s))).1 = 0
    rw [show A.tilt (u, s) = fibreDeriv C.foldTime (u p, s) 1 •
        fibreDeriv (CobordismGeneral.Generation.axisVector p (Fin.last j).castSucc C.map)
          (C.foldAxis (u p, s)) (axisCross p u) from rfl, ← smul_add, map_smul, Prod.smul_fst,
      map_smul]
    exact smul_eq_zero_of_right _ key

omit hL

/-- **The models agree on faces up to changes linear across the axis.** -/
theorem exists_isLinearChange_collarShrinkEnd
    {ρ : StructuredFamily (fieldStructure (labelType (j + 2))) m k b}
    (f : b ⟶ a) (hρ : ρ = σ.reindex some (fun _ ↦ OrderHom.id) f) (C' : BirthChart p Q ρ)
    {L' : C(Canon.TopologicalSimplex b.len, ℝ)}
    (hLL : ∀ s, L' s = L (Canon.TopologicalSimplex.map f s)) :
    ∃ Ψ, IsLinearChange p ((collarShrinkEnd C L).comap (Canon.TopologicalSimplex.map f))
      (collarShrinkEnd C' L') Ψ := by
  obtain ⟨Ψ, hΨ⟩ := C.exists_isLinearChange_shrinkEnd f hρ C' hLL
  refine ⟨Ψ, { hΨ with place_eq := fun q t ↦ ?_ }⟩
  change inclLinear (j + 2) (blowCoords j C'.size + 1) (collarPosition 1 (L' q.2) _ 0, t) =
    inclLinear (j + 2) (blowCoords j C.size + 1)
      (collarPosition 1 (L (Canon.TopologicalSimplex.map f q.2)) _ 0, t)
  rw [hLL]
  exact inclLinear_collarPosition_one_congr (x := 0) (x' := 0)
    fun i ↦ congrArg (fun z : Ambient (j + 2) ↦ z.1 i) (hΨ.place_eq q t)

end CobordismProgram.Transfer
