/-
The ball of vertical composition as a framed normal form.
-/
import Canon.Lemmas.DefectTQFT.Gray.Frame.HCompForm

/-!
# The ball of vertical composition as a framed normal form

Along cell coordinates and three rows of levels, the ball of vertical composition is in normal
form in two cells of spheres one above the other, and shows on the boundary the sphere of the
lowest and the highest sequence.

## Main results

* `DefectTQFT.vcompMark_cellScale`, `DefectTQFT.vcompMark_boxClamp`.
* `DefectTQFT.exists_flat_vcompCells`: the picture in two cells has the sphere outside.
* `DefectTQFT.exists_isFrameNormal_vcomp`.
-/

noncomputable section

open Set CategoryTheory

namespace DefectTQFT

universe u

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b : D.Label 3}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  (glyph : Glyph A G) {f g : SurfaceWord A.data a b} {X Y W : StepSequence G f g} {η : ℝ}

/-- The levels of three rows. -/
theorem isLineCoord_rows : IsLineCoord 3 fun z : ℝ => 4 * z - 1 / 2 where
  pa := (IsPiecewiseAffine.id.const_mul 4).sub (IsPiecewiseAffine.const _)
  mono _ _ h := by simp only; linarith
  surj y := ⟨(y + 1 / 2) / 4, by ring⟩
  zero_lt := by norm_num
  lt_one := by norm_num

/-- In cell coordinates the ball of vertical composition shows two cells one above the other. -/
theorem vcompMark_cellScale (X Y W : StepSequence G f g)
    {κ : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)} (hκ : ∀ r i, κ r i = (r i + 1 / 2) / 2) (r : Fin 3 → ℝ) :
    vcompMark glyph X Y W (κ r) =
      besideMark 2 0 (sphereCell glyph X Y) (sphereCell glyph Y W) r := by
  have h1 : κ r 2 ≤ 1 ↔ r 2 ≤ 3 / 2 := by
    rw [hκ]; constructor <;> intro <;> linarith
  have low : innerClamp (κ r) = cubeClamp r := funext fun i => by
    simp only [innerClamp, cubeClamp, innerCoord, hκ]
    ring_nf
  have high : innerClamp (κ r - Pi.single 2 1) = cubeClamp (r - Pi.single 2 2) := by
    funext i
    simp only [innerClamp, cubeClamp, Pi.sub_apply]
    congr 2
    fin_cases i <;> simp [innerCoord, hκ] <;> ring
  simp only [besideMark, Nat.cast_zero, mul_zero, zero_add, sphereCell]
  rcases lt_trichotomy (r 2) (3 / 2) with h | h | h
  · rw [vcompMark, if_pos (h1.2 h.le), if_neg (not_le.2 h), cellMark, low]
  · rw [vcompMark, if_pos (h1.2 h.le), if_pos h.ge, cellMark, low,
      sphereMark_above glyph X Y (by linarith), sphereMark_below glyph Y W (by simp; linarith)]
    simp
  · rw [vcompMark, if_neg (fun e => absurd (h1.1 e) (not_le.2 h)), if_pos h.le, cellMark, high]

/-- Two cells of spheres one above the other only see the nearest point of their box. -/
theorem besideMark_vcomp_boxClamp (X Y W : StepSequence G f g) (r : Fin 3 → ℝ) :
    besideMark 2 0 (sphereCell glyph X Y) (sphereCell glyph Y W) (boxClamp 0 ![1, 1, 3] r) =
      besideMark 2 0 (sphereCell glyph X Y) (sphereCell glyph Y W) r := by
  have h0 : (0 : Fin 3 → ℝ) ∈ cubeBoundary := ⟨fun i => by simp, 0, .inl rfl⟩
  exact ((isCellData_sphereCell glyph Y W (π := fun _ : (DefectObj.empty D).complex.Space => 0)
    fun _ => h0).beside (isCellData_sphereCell glyph X Y
      (π := fun _ : (DefectObj.empty D).complex.Space => 0) fun _ => h0)
    (i := 2) (n := 0) (m := 0) (hi := ![1, 1, 3]) (by simp) (by simp) (by simp; norm_num)
    (fun j hj => by fin_cases j <;> simp at hj ⊢)
    fun j hj => by fin_cases j <;> simp at hj ⊢).cell r

/-- The ball of vertical composition only sees the nearest point of its core. -/
theorem vcompMark_boxClamp (X Y W : StepSequence G f g) (r : Fin 3 → ℝ) :
    vcompMark glyph X Y W (boxClamp (fun _ => 1 / 4) ![3 / 4, 3 / 4, 7 / 4] r) =
      vcompMark glyph X Y W r := by
  obtain ⟨κ, -, hκ⟩ := exists_cellScale
  obtain ⟨s, rfl⟩ := κ.surjective r
  have : boxClamp (fun _ => 1 / 4) ![3 / 4, 3 / 4, 7 / 4] (κ s) =
      κ (boxClamp 0 ![1, 1, 3] s) := by
    funext i
    fin_cases i <;> simp [boxClamp, hκ] <;> grind
  rw [this, vcompMark_cellScale glyph X Y W hκ, vcompMark_cellScale glyph X Y W hκ,
    besideMark_vcomp_boxClamp]

/-- Along cell coordinates and three rows of levels, two cells one above the other show a flat
picture of the sphere of the lowest and the highest sequence. -/
theorem exists_flat_vcompCells (hη₀ : 0 < η) (hη : η ≤ 1 / 4) (hX : X.HasMargin glyph η)
    (hW : W.HasMargin glyph η) {F : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)}
    (hFq : ∀ q, F q =
      gridPoint (cellCoord η) (fun p => cellCoord η p.1) (fun z => 4 * z - 1 / 2) q) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 32 ∧
      IsFlat δ (fun q => besideMark 2 0 (sphereCell glyph X Y) (sphereCell glyph Y W) (F q)) ∧
      EqOn (fun q => besideMark 2 0 (sphereCell glyph X Y) (sphereCell glyph Y W) (F q))
        (sphereMark glyph X W) cubeBoundary := by
  have ha := isLineCoord_cellCoord hη₀ hη
  have e1 : (![1, 2 * ((0 : ℕ) : ℝ) + 1, 3] : Fin 3 → ℝ) = ![1, 1, 3] := by norm_num
  set Γ := besideMark 2 0 (sphereCell glyph X Y) (sphereCell glyph Y W) with hΓ
  have hcell : ∀ r, Γ (boxClamp 0 ![1, 1, 3] r) = Γ r := besideMark_vcomp_boxClamp glyph X Y W
  -- the picture in the cells
  have hΓ₁ : ∀ r : Fin 3 → ℝ, 3 / 2 ≤ r 2 →
      Γ r = sphereMark glyph Y W (cubeClamp (r - Pi.single 2 2)) := fun r hr => by
    simp [hΓ, besideMark, sphereCell, hr]
  have hΓ₀ : ∀ r : Fin 3 → ℝ, r 2 < 3 / 2 →
      Γ r = sphereMark glyph X Y (cubeClamp r) := fun r hr => by
    simp [hΓ, besideMark, sphereCell, not_le.2 hr]
  have hFc : ∀ q, F q 0 = cellCoord η (q 0) ∧ F q 1 = cellCoord η (q 1) ∧ F q 2 = 4 * q 2 - 1 / 2 :=
    fun q => by simp [hFq, gridPoint]
  have hbd : EqOn (fun q => Γ (F q)) (sphereMark glyph X W) cubeBoundary := by
    refine eqOn_sphereMark_of_faces glyph _ _ (fun q e => ?_) (fun q e => ?_) (fun q e => ?_)
      (fun q e => ?_) (fun q e => ?_) (fun q e => ?_)
    all_goals obtain ⟨e₀, e₁, e₂⟩ := hFc q
    · have hr : F q 0 ≤ 0 := by rw [e₀, e]; exact ha.zero_lt.le
      rcases le_or_gt (3 / 2) (F q 2) with h | h
      · exact (hΓ₁ _ h).trans (sphereMark_behind glyph Y W (by simpa using hr))
      · exact (hΓ₀ _ h).trans (sphereMark_behind glyph X Y hr)
    · have hr : 1 ≤ F q 0 := by rw [e₀, e]; exact ha.lt_one.le
      rcases le_or_gt (3 / 2) (F q 2) with h | h
      · exact (hΓ₁ _ h).trans (sphereMark_front glyph Y W (by simpa using hr))
      · exact (hΓ₀ _ h).trans (sphereMark_front glyph X Y hr)
    · have hr : F q 1 ≤ 0 := by rw [e₁, e]; exact ha.zero_lt.le
      rcases le_or_gt (3 / 2) (F q 2) with h | h
      · refine (hΓ₁ _ h).trans ?_
        rw [sphereMark_low glyph Y W (by simpa using hr)]
        simp [e₀, hX.last_cellCoord hη₀.le hη]
      · refine (hΓ₀ _ h).trans ?_
        rw [sphereMark_low glyph X Y hr, e₀, hX.last_cellCoord hη₀.le hη]
    · have hr : 1 ≤ F q 1 := by rw [e₁, e]; exact ha.lt_one.le
      rcases le_or_gt (3 / 2) (F q 2) with h | h
      · refine (hΓ₁ _ h).trans ?_
        rw [sphereMark_high glyph Y W (by simpa using hr)]
        simp [e₀, hX.first_cellCoord hη₀.le hη]
      · refine (hΓ₀ _ h).trans ?_
        rw [sphereMark_high glyph X Y hr, e₀, hX.first_cellCoord hη₀.le hη]
    · have hr : F q 2 ≤ 0 := by rw [e₂, e]; norm_num
      refine (hΓ₀ _ (by linarith)).trans ?_
      rw [sphereMark_below glyph X Y hr, e₀, e₁, hX.drawing_cellCoord hη₀.le hη,
        hX.drawing_cellCoord_right hη₀.le hη]
    · have hr : 3 ≤ F q 2 := by rw [e₂, e]; norm_num
      refine (hΓ₁ _ (by linarith)).trans ?_
      rw [sphereMark_above glyph Y W (by simp; linarith)]
      simp [e₀, e₁, hW.drawing_cellCoord hη₀.le hη, hW.drawing_cellCoord_right hη₀.le hη]
  set δ := min (η / 6) (1 / 32) with hδ
  have hδ₀ : 0 < δ := lt_min (by linarith) (by norm_num)
  have d₁ : δ ≤ η / 6 := min_le_left _ _
  have d₂ : δ ≤ 1 / 32 := min_le_right _ _
  have hflat : IsFlat δ fun q => Γ (F q) := by
    simp only [hFq]
    exact isFlat_gridPoint (A := 1) (C := 3) (n := 0) (by rw [e1]; exact hcell) (by linarith)
      ha.mono (cellCoord_nonpos hη (by linarith)) (one_le_cellCoord hη (by linarith))
      isLineCoord_rows.mono (by linarith) (by linarith)
      (fun _ => strictMono_cellCoord η) (fun _ => cellCoord_nonpos hη (by linarith))
      (fun _ => by simpa using one_le_cellCoord hη (x := 1 - 2 * δ) (by linarith))
      fun _ _ _ _ => rfl
  exact ⟨δ, hδ₀, d₂, hflat, hbd⟩

/-- A ball of vertical composition between any spheres with the pictures of its cubes is in
normal form in two cells of spheres one above the other. -/
theorem DefectBordism.IsBallWithHoles.exists_isFrameNormal_vcomp (hglyph : glyph.IsLineOrTurn)
    {S T N : DefectObj D}
    {ψS : S.complex.PictureIso cubeBoundary (sphereMark glyph X Y) fun q => [cubeOutward q]}
    {ψT : T.complex.PictureIso cubeBoundary (sphereMark glyph Y W) fun q => [cubeOutward q]}
    {ψ : N.complex.PictureIso cubeBoundary (sphereMark glyph X W) fun q => [cubeOutward q]}
    {V : DefectBordism (S.tensor T) N}
    (hV : V.IsBallWithHoles (vcompMark glyph X Y W) ![1, 1, 2] ψ ψS 0 ψT (Pi.single 2 1))
    (hη₀ : 0 < η) (hη : η ≤ 1 / 4) (hX : X.HasMargin glyph η) (hY : Y.HasMargin glyph η)
    (hW : W.HasMargin glyph η) :
    ∃ F : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ),
      (∀ q, F q = gridPoint (cellCoord η) (fun p => cellCoord η p.1) (fun z => 4 * z - 1 / 2) q) ∧
      IsFrameNormal V.toHom (fun x => (ψ.toHomeomorph x).1) (sphereMark glyph X W) F 0 ![1, 1, 3]
        (besideMark 2 0 (sphereCell glyph X Y) (sphereCell glyph Y W))
        (besidePart 2 0 offCube offCube)
        (tensorPlace (fun x => (ψS.toHomeomorph x).1)
          fun x => (ψT.toHomeomorph x).1 + Pi.single 2 2) := by
  have ha := isLineCoord_cellCoord hη₀ hη
  have hτ := isColumnTime_cellCoord hη₀ hη
  obtain ⟨F, hF, hFq⟩ := exists_gridFrame one_pos three_pos ha hτ isLineCoord_rows
  have e1 : (![1, 2 * ((0 : ℕ) : ℝ) + 1, 3] : Fin 3 → ℝ) = ![1, 1, 3] := by norm_num
  rw [e1] at hF
  refine ⟨F, hFq, ?_⟩
  set Γ := besideMark 2 0 (sphereCell glyph X Y) (sphereCell glyph Y W) with hΓ
  obtain ⟨δ, hδ₀, d₂, hflat, hbd⟩ := exists_flat_vcompCells (Y := Y) glyph hη₀ hη hX hW hFq
  -- the box of the ball
  obtain ⟨κ, hκA, hκ⟩ := exists_cellScale
  have hκi : ∀ r i, innerCoord (κ r i) = r i := fun r i => by
    simp only [hκ, innerCoord]; ring
  have elo : κ 0 = fun _ => 1 / 4 := funext fun i => by simp [hκ]; norm_num
  have ehi : κ ![1, 1, 3] = ![3 / 4, 3 / 4, 7 / 4] := funext fun i => by
    fin_cases i <;> simp [hκ] <;> norm_num
  have hmark : ∀ r, vcompMark glyph X Y W (κ r) = Γ r := vcompMark_cellScale glyph X Y W hκ
  have hball := hV.isFrameNormal
    (isRegularPicture_vcompMark glyph hglyph X Y W _) (hF.trans_axisBox hκA elo ehi)
    (fun i => by norm_num) (fun i => by fin_cases i <;> norm_num)
    (fun p hp i => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> fin_cases i <;> simp <;> norm_num)
    (vcompMark_boxClamp glyph X Y W) hδ₀ (by linarith) (isSphereDiagram_of_eqOn glyph hglyph
      (by simpa only [Homeomorph.trans_apply, hmark] using hflat)
      (by simpa only [Homeomorph.trans_apply, hmark] using hbd))
    (by simpa only [Homeomorph.trans_apply, hmark] using hbd)
  obtain ⟨ι, ι₁, ι₂, hι⟩ := exists_axisMap (g := fun _ => innerCoord)
    (fun _ => (IsPiecewiseAffine.id.const_mul (2 : ℝ)).sub (IsPiecewiseAffine.const (1 / 2 : ℝ)))
    (fun _ x y h => by simp only [innerCoord]; linarith)
    fun _ y => ⟨(y + 1 / 2) / 2, by simp only [innerCoord]; ring⟩
  have hικ : ∀ r, ι (κ r) = r := fun r => funext fun i => by rw [hι, hκi]
  have hιq : ∀ q, κ (ι q) = q := fun q => funext fun i => by
    simp only [hκ, hι, innerCoord]; ring
  have hplace : ∀ (o q : Fin 3 → ℝ), ι (holePlace o q) = fun i => 2 * o i + q i := fun o q =>
    funext fun i => by simp only [hι, holePlace, innerCoord]; ring
  have := hball.axis (G' := Γ) (R' := besidePart 2 0 offCube offCube)
    (lo' := 0) (hi' := ![1, 1, 3])
    (π' := tensorPlace (fun x => (ψS.toHomeomorph x).1)
      fun x => (ψT.toHomeomorph x).1 + Pi.single 2 2)
    ⟨ι₁, ι₂, fun _ => innerCoord, fun _ x y h => by simp only [innerCoord]; linarith, hι⟩
    (by rw [← elo, hικ]) (by rw [← ehi, hικ]) (fun r => by rw [← hmark, hιq]) (fun r => ?_)
    fun x => ?_
  · rwa [show (F.trans κ).trans ι = F from Homeomorph.ext fun q => hικ (F q)] at this
  · simp only [holesComplement, besidePart, mem_ofPred_eq, List.forall_mem_cons,
      List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, offCube, Pi.zero_apply,
      sub_zero, Pi.sub_apply, Nat.cast_zero, mul_zero, zero_add, hι, innerCoord]
    constructor
    · rintro (⟨h, i, hi⟩ | ⟨h, i, hi⟩)
      · refine ⟨⟨2, .inr (by linarith)⟩, ⟨i, ?_⟩⟩
        fin_cases i <;> simp at hi ⊢ <;> grind
      · refine ⟨⟨i, ?_⟩, ⟨2, .inl (by simp; linarith)⟩⟩
        rcases hi with hi | hi
        exacts [.inl (by linarith), .inr (by linarith)]
    · rintro ⟨⟨j, hj⟩, ⟨i, hi⟩⟩
      by_cases h : 3 / 2 ≤ 2 * r 2 - 1 / 2
      · refine .inl ⟨h, i, ?_⟩
        fin_cases i <;> simp at hi ⊢ <;> grind
      · refine .inr ⟨not_le.1 h, j, ?_⟩
        rcases hj with hj | hj
        exacts [.inl (by linarith), .inr (by linarith)]
  · rcases exists_tensor_point _ _ x with ⟨y, hy⟩ | ⟨y, hy⟩
    · rw [tensorPlace_left y x hy, tensorPlace_left y x hy, hplace]
      funext i
      simp
    · rw [tensorPlace_right y x hy, tensorPlace_right y x hy, hplace]
      funext i
      fin_cases i <;> simp; ring

/-- Along cell coordinates and three rows of levels the ball of vertical composition of a
presentation is in normal form in two cells of spheres one above the other. -/
theorem exists_isFrameNormal_vcomp (hglyph : glyph.IsLineOrTurn) (P : Presentation glyph)
    (hη₀ : 0 < η) (hη : η ≤ 1 / 4) (hX : X.HasMargin glyph η) (hY : Y.HasMargin glyph η)
    (hW : W.HasMargin glyph η) :
    ∃ F : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ),
      (∀ q, F q = gridPoint (cellCoord η) (fun p => cellCoord η p.1) (fun z => 4 * z - 1 / 2) q) ∧
      IsFrameNormal (P.vcomp X Y W).toHom
        (fun x => ((P.sphereChart X W).toHomeomorph x).1)
        (sphereMark glyph X W) F 0 ![1, 1, 3]
        (besideMark 2 0 (sphereCell glyph X Y) (sphereCell glyph Y W))
        (besidePart 2 0 offCube offCube)
        (tensorPlace (fun x => ((P.sphereChart X Y).toHomeomorph x).1)
          fun x => ((P.sphereChart Y W).toHomeomorph x).1 + Pi.single 2 2) :=
  (P.vcomp_isBall X Y W).exists_isFrameNormal_vcomp glyph hglyph hη₀ hη hX hY hW

end DefectTQFT

end
