/-
The units of horizontal composition.
-/
import Canon.Lemmas.DefectTQFT.Gray.Horizontal.IdBall
import Canon.Lemmas.DefectTQFT.Gray.Frame.Cast

/-!
# The units of horizontal composition

The identity ball of an identity 2-morphism put into either column of the ball of horizontal
composition leaves the cell of the sphere in the other column, with a column of straight surfaces
beside it, which a map along the middle coordinate removes.

## Main results

* `DefectTQFT.IsFramedNormal.comp_eqToHom`.
* `DefectTQFT.Presentation.id_hcomp`, `DefectTQFT.Presentation.hcomp_id`.
-/

noncomputable section

open Set CategoryTheory MonoidalCategory

namespace DefectTQFT

universe u

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b : D.Label 3}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  {glyph : Glyph A G} {f g : SurfaceWord A.data a b}

/-- A sphere of equal sequences is the same sphere, so framed normal forms move along. -/
theorem IsFramedNormal.comp_eqToHom {P : Presentation glyph} {M : DefectObj D}
    {Z Z' W W' : StepSequence G f g} (hZ : Z = W) (hZ' : Z' = W') {k : M ⟶ P.sphere Z Z'}
    {lo hi : Fin 3 → ℝ} {Γ : (Fin 3 → ℝ) → Mark D.Label} {R : Set (Fin 3 → ℝ)}
    {π : M.complex.Space → Fin 3 → ℝ}
    (h : IsFramedNormal k (fun x => ((P.sphereChart Z Z').toHomeomorph x).1)
      (sphereMark glyph Z Z') lo hi Γ R π) (e : P.sphere Z Z' = P.sphere W W') :
    IsFramedNormal (k ≫ eqToHom e) (fun x => ((P.sphereChart W W').toHomeomorph x).1)
      (sphereMark glyph W W') lo hi Γ R π :=
  let ⟨F, hF⟩ := h
  ⟨F, hF.comp_eqToHom P rfl rfl (heq_of_eq hZ) (heq_of_eq hZ') e⟩

variable (P : Presentation glyph) (hglyph : glyph.IsLineOrTurn)

include hglyph in
/-- The identity 2-morphism is a left unit of horizontal composition. -/
theorem Presentation.id_hcomp (X Y : StepSequence G f g)
    (e : P.sphere ((StepSequence.nil (G := G) (f := f)).comp X)
        ((StepSequence.nil (G := G) (f := f)).comp Y) = P.sphere X Y) :
    ((P.idBall (StepSequence.nil (f := f))).toHom ▷ P.sphere X Y) ≫
      (P.hcomp .nil .nil X Y).toHom ≫ eqToHom e = (λ_ _).hom := by
  obtain ⟨η₁, hη₁, hη₄, hm⟩ := exists_hasMargin (glyph := glyph) [X, Y]
  obtain ⟨η₂, hη₂, -, hm₂⟩ :=
    exists_hasMargin (glyph := glyph) [(StepSequence.nil : StepSequence G f f)]
  set η := min η₁ η₂
  have hη₀ : 0 < η := lt_min hη₁ hη₂
  have hη : η ≤ 1 / 4 := (min_le_left _ _).trans hη₄
  have hX := hm η (min_le_left _ _) X (by simp)
  have hY := hm η (min_le_left _ _) Y (by simp)
  have hN := hm₂ η (min_le_right _ _) .nil (by simp)
  have ha := isLineCoord_cellCoord hη₀ hη
  have ha' : cellCoord η (-1 / 2) < 0 :=
    (strictMono_cellCoord η (by norm_num : (-1 / 2 : ℝ) < 0)).trans ha.zero_lt
  obtain ⟨τ, F, hτ, -, -, -, hg⟩ :=
    exists_isFrameNormal_hcomp glyph hglyph P hη₀ hη hN hN hX hY
  obtain ⟨F₀, -, hF₀⟩ := exists_gridFrame one_pos one_pos ha (isColumnTime_cellCoord hη₀ hη) ha
  let p : (DefectObj.empty D).complex.Space → Fin 3 → ℝ := fun _ => 0
  let ψ := fun x => ((P.sphereChart X Y).toHomeomorph x).1
  have hid := isFrameNormal_id_grid hglyph hη₀ hη hX hY (P.sphereChart X Y) hF₀
  have dX := isCellData_sphereCell glyph X Y fun x => ((P.sphereChart X Y).toHomeomorph x).2
  have hL := IsFrameNormal.fill_columns
    (isTame_sphereMark glyph hglyph .nil .nil)
    (isRegularPicture_sphereMark glyph hglyph .nil .nil).steady
    (isTame_sphereMark glyph hglyph X Y) (isRegularPicture_sphereMark glyph hglyph X Y).steady
    one_pos one_pos ha ha ha' ha' (isColumnTime_cellCoord hη₀ hη) (isColumnTime_cellCoord hη₀ hη)
    hF₀ hF₀ hg (fun r _ => rfl)
    (isFrameNormal_idBall_grid hglyph hη₀ hη hN (P.idBall_isBall _) hF₀ p)
    (isCellData_diagramCell .nil p) hid dX
  have hL' := hL.comp_eqToHom (StepSequence.nil_comp X) (StepSequence.nil_comp Y) e
  -- the cell of the sphere with straight surfaces above
  set t : ℝ → ℝ := fun r => r + 4 * max 0 (r - 1) with ht
  have tm : StrictMono t := fun r s h => by simp only [ht]; grind
  obtain ⟨Ψ, Ψ₁, Ψ₂, hΨ⟩ := exists_axisMap (g := ![id, t, id])
    (fun i => by
      fin_cases i
      exacts [IsPiecewiseAffine.id, IsPiecewiseAffine.id.add (((IsPiecewiseAffine.const 0).max
        (IsPiecewiseAffine.id.sub (IsPiecewiseAffine.const 1))).const_mul 4), IsPiecewiseAffine.id])
    (fun i => by fin_cases i; exacts [strictMono_id, tm, strictMono_id])
    (fun i => by
      fin_cases i
      exacts [Function.surjective_id, fun u => by
        rcases le_total u 1 with h | h
        · exact ⟨u, by simp [ht, h]⟩
        · refine ⟨(u + 4) / 5, ?_⟩
          show (u + 4) / 5 + 4 * max 0 ((u + 4) / 5 - 1) = u
          rw [max_eq_right (by linarith)]
          ring, Function.surjective_id])
  have hΨA : IsAxisBox Ψ :=
    ⟨Ψ₁, Ψ₂, _, fun i => by fin_cases i; exacts [strictMono_id, tm, strictMono_id], hΨ⟩
  have hid' : IsFramedNormal (𝟙 (P.sphere X Y)) ψ (sphereMark glyph X Y) 0
      ![1, 2 * ((0 : ℕ) : ℝ) + 1, 1] (sphereCell glyph X Y) offCube ψ := ⟨F₀, hid⟩
  have hR := hid'.transport
    (G' := besideMark 1 0 (sphereCell glyph X Y) (diagramCell glyph (StepSequence.nil (f := f))))
    (R' := besidePart 1 0 offCube univ) (.of_axisBox hΨA) (lo' := 0)
    (hi' := ![1, 2 * (((0 : ℕ) : ℝ) + ((0 : ℕ) : ℝ) + 1) + 1, 1])
    (L := fun _ => -1 / 2) (U := fun _ => 3 / 2)
    (fun i => by fin_cases i <;> simp; positivity) (fun i => by norm_num)
    (fun i => by fin_cases i <;> norm_num)
    (fun r i e => by simp only [hΨ, e]) (fun r i e => by simp only [hΨ, e])
    (fun i => by fin_cases i <;> simp [hΨ, ht] <;> norm_num)
    (fun i => by fin_cases i <;> simp [hΨ, ht] <;> norm_num)
    dX.cell dX.part dX.place (fun r => ?_) (fun r => ?_)
  · have hR' := hR.leftUnitor fun x => p x + Pi.single 1 (2 * ((0 : ℕ) : ℝ) + 2)
    rw [Category.comp_id] at hR'
    have d := (isCellData_diagramCell (glyph := glyph) (StepSequence.nil (f := f)) p).beside dX
      (i := 1) (n := 0) (m := 0) (hi := ![1, 2 * (((0 : ℕ) : ℝ) + ((0 : ℕ) : ℝ) + 1) + 1, 1])
      (by simp) (by simp) (by simp) (fun j hj => by fin_cases j <;> simp at hj ⊢)
      (fun j hj => by fin_cases j <;> simp at hj ⊢)
    rw [← tensorHom_id, ← Category.assoc]
    have eψ : (fun x => Ψ (ψ x)) = ψ := funext fun x => funext fun i => by
      have := ((P.sphereChart X Y).toHomeomorph x).2.1 1
      fin_cases i <;> simp [hΨ, ht, ψ]
      linarith [this.2]
    rw [eψ] at hR'
    exact hL'.unique hR' d.cell d.part d.place
  · have e0 : Ψ r 0 = r 0 := by simp [hΨ]
    have e1 : Ψ r 1 = r 1 + 4 * max 0 (r 1 - 1) := by simp [hΨ, ht]
    by_cases h : 3 / 2 ≤ Ψ r 1
    · simp only [besideMark, Nat.cast_zero, mul_zero, zero_add, if_pos h]
      refine Eq.trans ?_ (sphereMark_high glyph X Y (by grind)).symm
      show StepSequence.drawing glyph StepSequence.nil
        ((Ψ r - Pi.single 1 (2 : ℝ) : Fin 3 → ℝ) 0) _ = _
      simp [e0]
      rfl
    · simp only [besideMark, Nat.cast_zero, mul_zero, zero_add, if_neg h, sphereCell]
      refine congrArg _ (funext fun i => ?_)
      fin_cases i <;> simp [cubeClamp, hΨ, ht] at h ⊢
      grind
  · simp only [besidePart, mem_univ, and_true, mem_ofPred_eq, offCube, Nat.cast_zero, mul_zero,
      zero_add]
    have e1 : Ψ r 1 = r 1 + 4 * max 0 (r 1 - 1) := by simp [hΨ, ht]
    constructor
    · rintro (h | ⟨-, i, hi⟩)
      · exact ⟨1, .inr (by grind)⟩
      · refine ⟨i, ?_⟩
        fin_cases i <;> simp [hΨ, ht] at hi ⊢ <;> grind
    · rintro ⟨i, hi⟩
      by_cases h : 3 / 2 ≤ Ψ r 1
      · exact .inl h
      · refine .inr ⟨not_le.1 h, i, ?_⟩
        fin_cases i <;> simp [hΨ, ht] at hi ⊢ <;> grind

include hglyph in
/-- The identity 2-morphism is a right unit of horizontal composition. -/
theorem Presentation.hcomp_id (X Y : StepSequence G f g)
    (e : P.sphere (X.comp (StepSequence.nil (f := g))) (Y.comp (StepSequence.nil (f := g))) =
      P.sphere X Y) :
    (P.sphere X Y ◁ (P.idBall (StepSequence.nil (f := g))).toHom) ≫
      (P.hcomp X Y .nil .nil).toHom ≫ eqToHom e = (ρ_ _).hom := by
  obtain ⟨η₁, hη₁, hη₄, hm⟩ := exists_hasMargin (glyph := glyph) [X, Y]
  obtain ⟨η₂, hη₂, -, hm₂⟩ :=
    exists_hasMargin (glyph := glyph) [(StepSequence.nil : StepSequence G g g)]
  set η := min η₁ η₂
  have hη₀ : 0 < η := lt_min hη₁ hη₂
  have hη : η ≤ 1 / 4 := (min_le_left _ _).trans hη₄
  have hX := hm η (min_le_left _ _) X (by simp)
  have hY := hm η (min_le_left _ _) Y (by simp)
  have hN := hm₂ η (min_le_right _ _) .nil (by simp)
  have ha := isLineCoord_cellCoord hη₀ hη
  have ha' : cellCoord η (-1 / 2) < 0 :=
    (strictMono_cellCoord η (by norm_num : (-1 / 2 : ℝ) < 0)).trans ha.zero_lt
  obtain ⟨τ, F, hτ, -, -, -, hg⟩ :=
    exists_isFrameNormal_hcomp glyph hglyph P hη₀ hη hX hY hN hN
  obtain ⟨F₀, -, hF₀⟩ := exists_gridFrame one_pos one_pos ha (isColumnTime_cellCoord hη₀ hη) ha
  let p : (DefectObj.empty D).complex.Space → Fin 3 → ℝ := fun _ => 0
  let ψ := fun x => ((P.sphereChart X Y).toHomeomorph x).1
  have hid := isFrameNormal_id_grid hglyph hη₀ hη hX hY (P.sphereChart X Y) hF₀
  have dX := isCellData_sphereCell glyph X Y fun x => ((P.sphereChart X Y).toHomeomorph x).2
  have hL := IsFrameNormal.fill_columns
    (isTame_sphereMark glyph hglyph X Y) (isRegularPicture_sphereMark glyph hglyph X Y).steady
    (isTame_sphereMark glyph hglyph .nil .nil)
    (isRegularPicture_sphereMark glyph hglyph .nil .nil).steady
    one_pos one_pos ha ha ha' ha' (isColumnTime_cellCoord hη₀ hη) (isColumnTime_cellCoord hη₀ hη)
    hF₀ hF₀ hg (fun r _ => rfl) hid dX
    (isFrameNormal_idBall_grid hglyph hη₀ hη hN (P.idBall_isBall _) hF₀ p)
    (isCellData_diagramCell .nil p)
  have hL' := hL.comp_eqToHom (StepSequence.comp_nil X) (StepSequence.comp_nil Y) e
  -- the cell of the sphere with straight surfaces below
  set t : ℝ → ℝ := fun r => r + 2 + 4 * min 0 r with ht
  have tm : StrictMono t := fun r s h => by simp only [ht]; grind
  obtain ⟨Ψ, Ψ₁, Ψ₂, hΨ⟩ := exists_axisMap (g := ![id, t, id])
    (fun i => by
      fin_cases i
      exacts [IsPiecewiseAffine.id, (IsPiecewiseAffine.id.add (IsPiecewiseAffine.const 2)).add
        (((IsPiecewiseAffine.const 0).min IsPiecewiseAffine.id).const_mul 4), IsPiecewiseAffine.id])
    (fun i => by fin_cases i; exacts [strictMono_id, tm, strictMono_id])
    (fun i => by
      fin_cases i
      exacts [Function.surjective_id, fun u => by
        rcases le_total 2 u with h | h
        · exact ⟨u - 2, by simp [ht, h]⟩
        · refine ⟨(u - 2) / 5, ?_⟩
          show (u - 2) / 5 + 2 + 4 * min 0 ((u - 2) / 5) = u
          rw [min_eq_right (by linarith)]
          ring, Function.surjective_id])
  have hΨA : IsAxisBox Ψ :=
    ⟨Ψ₁, Ψ₂, _, fun i => by fin_cases i; exacts [strictMono_id, tm, strictMono_id], hΨ⟩
  have hid' : IsFramedNormal (𝟙 (P.sphere X Y)) ψ (sphereMark glyph X Y) 0
      ![1, 2 * ((0 : ℕ) : ℝ) + 1, 1] (sphereCell glyph X Y) offCube ψ := ⟨F₀, hid⟩
  have hR := hid'.transport
    (G' := besideMark 1 0 (diagramCell glyph (StepSequence.nil (f := g))) (sphereCell glyph X Y))
    (R' := besidePart 1 0 univ offCube) (.of_axisBox hΨA) (lo' := 0)
    (hi' := ![1, 2 * (((0 : ℕ) : ℝ) + ((0 : ℕ) : ℝ) + 1) + 1, 1])
    (L := fun _ => -1 / 2) (U := fun _ => 3 / 2)
    (fun i => by fin_cases i <;> simp; positivity) (fun i => by norm_num)
    (fun i => by fin_cases i <;> norm_num)
    (fun r i e => by simp only [hΨ, e]) (fun r i e => by simp only [hΨ, e])
    (fun i => by fin_cases i <;> simp [hΨ, ht] <;> norm_num)
    (fun i => by fin_cases i <;> simp [hΨ, ht] <;> norm_num)
    dX.cell dX.part dX.place (fun r => ?_) (fun r => ?_)
  · have hR' := hR.rightUnitor p
    rw [Category.comp_id] at hR'
    have d := dX.beside (isCellData_diagramCell (glyph := glyph) (StepSequence.nil (f := g)) p)
      (i := 1) (n := 0) (m := 0) (hi := ![1, 2 * (((0 : ℕ) : ℝ) + ((0 : ℕ) : ℝ) + 1) + 1, 1])
      (by simp) (by simp) (by simp) (fun j hj => by fin_cases j <;> simp at hj ⊢)
      (fun j hj => by fin_cases j <;> simp at hj ⊢)
    rw [← id_tensorHom, ← Category.assoc]
    have eψ : (fun x => Ψ (ψ x)) = fun x => ψ x + Pi.single 1 (2 * ((0 : ℕ) : ℝ) + 2) :=
      funext fun x => funext fun i => by
        have := ((P.sphereChart X Y).toHomeomorph x).2.1 1
        fin_cases i <;> simp [hΨ, ht, ψ]
        linarith [this.1]
    rw [eψ] at hR'
    exact hL'.unique hR' d.cell d.part d.place
  · have e0 : Ψ r 0 = r 0 := by simp [hΨ]
    have e1 : Ψ r 1 = r 1 + 2 + 4 * min 0 (r 1) := by simp [hΨ, ht]
    by_cases h : 3 / 2 ≤ Ψ r 1
    · simp only [besideMark, Nat.cast_zero, mul_zero, zero_add, if_pos h, sphereCell]
      refine congrArg _ (funext fun i => ?_)
      fin_cases i <;> simp [cubeClamp, hΨ, ht] at h ⊢
      grind
    · simp only [besideMark, Nat.cast_zero, mul_zero, zero_add, if_neg h]
      refine Eq.trans ?_ (sphereMark_low glyph X Y (by grind)).symm
      show StepSequence.drawing glyph StepSequence.nil (Ψ r 0) _ = _
      rw [e0]
      rfl
  · simp only [besidePart, mem_univ, and_true, mem_ofPred_eq, offCube, Nat.cast_zero, mul_zero,
      zero_add]
    constructor
    · rintro (⟨-, i, hi⟩ | h)
      · refine ⟨i, ?_⟩
        fin_cases i <;> simp [hΨ, ht] at hi ⊢ <;> grind
      · exact ⟨1, .inl (by simp [hΨ, ht] at h; grind)⟩
    · rintro ⟨i, hi⟩
      by_cases h : 3 / 2 ≤ Ψ r 1
      · refine .inl ⟨h, i, ?_⟩
        fin_cases i <;> simp [hΨ, ht] at hi ⊢ <;> grind
      · exact .inr (not_le.1 h)

end DefectTQFT

end
