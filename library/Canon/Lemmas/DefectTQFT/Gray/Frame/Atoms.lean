/-
Identities as framed normal forms.
-/
import Canon.Lemmas.DefectTQFT.Gray.Frame.Stretch
import Canon.Lemmas.DefectTQFT.Gray.Vertical.Identity

/-!
# Identities as framed normal forms

Around the unit cube as core, stretching the margins is a frame. Along it the ball of an identity
is in normal form in the cell of its diagram, and the identity on a sphere, with its incoming end
the boundary of the core, in the switch at middle height between the cells of its two diagrams,
which is the cell of the sphere outside the open cube.

## Main results

* `DefectTQFT.heightSwitch_diagramCell_clamp`, `DefectTQFT.heightSwitch_diagramCell_outside`.
* `DefectTQFT.exists_isFrameNormal_id`, `DefectTQFT.exists_isFrameNormal_idBall`.
-/

noncomputable section

open Set CategoryTheory

namespace DefectTQFT

universe u

/-- Around the unit cube as core, a stretch is a frame. -/
theorem isCellFrame_stretch_cube {c : ℝ} (h0 : 0 < c) (hc : c ≤ 1 / 4)
    {σ : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)} (hσA : IsAxisBox σ)
    (hσ : ∀ q i, σ q i = stretchCoord c (q i)) : IsCellFrame σ 0 1 where
  toIsTriangular := .of_axisBox hσA
  apply_zero q i hq := by rw [hσ, hσ, hq, Pi.zero_apply]
  apply_one q i hq := by rw [hσ, hσ, hq, Pi.one_apply]
  zero_lt i := by
    simp only [hσ, Pi.zero_apply, stretchCoord_zero h0.le hc]
    linarith
  lt_one i := by
    simp only [hσ, Pi.one_apply, stretchCoord_one h0.le hc]
    linarith
  lo_lt i := zero_lt_one

/-- The part of the cube that a stretch carries out of the open cube is the margin. -/
theorem stretch_mem_outside_iff {c : ℝ} (h0 : 0 < c) (hc : c ≤ 1 / 4)
    {σ : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)} (hσ : ∀ q i, σ q i = stretchCoord c (q i))
    (q : Fin 3 → ℝ) :
    σ q ∈ {r : Fin 3 → ℝ | ∃ i, r i ≤ 0 ∨ 1 ≤ r i} ↔ cubeDepth q ≤ c := by
  have lo : ∀ i, σ q i ≤ 0 ↔ q i ≤ c := fun i => by
    rw [hσ]; simp only [stretchCoord]; grind
  have hi : ∀ i, 1 ≤ σ q i ↔ 1 - c ≤ q i := fun i => by
    rw [hσ]; simp only [stretchCoord]; grind
  simp only [mem_ofPred_eq, lo, hi, Fin.exists_fin_succ, cubeDepth, endDist, min_le_iff,
    IsEmpty.exists_iff, or_false]
  simp only [show ∀ x : ℝ, 1 - x ≤ c ↔ 1 - c ≤ x from fun x => by constructor <;>
    intro <;> linarith]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, or_assoc]

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b : D.Label 3}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  (glyph : Glyph A G) {f g : SurfaceWord A.data a b}

/-- The switch between two cells of diagrams only sees the nearest point of the cube. -/
theorem heightSwitch_diagramCell_clamp (X X' : StepSequence G f g) (r : Fin 3 → ℝ) :
    heightSwitch (1 / 2) (diagramCell glyph X) (diagramCell glyph X') (boxClamp 0 1 r) =
      heightSwitch (1 / 2) (diagramCell glyph X) (diagramCell glyph X') r := by
  have e : boxClamp 0 1 r = cubeClamp r := rfl
  have h : cubeClamp r 2 ≤ 1 / 2 ↔ r 2 ≤ 1 / 2 := by
    simp only [cubeClamp]
    grind
  simp only [e, heightSwitch, h, diagramCell_clamp]

/-- Outside the open cube the switch is the cell of the sphere. -/
theorem heightSwitch_diagramCell_outside (X X' : StepSequence G f g) {r : Fin 3 → ℝ}
    (h : ∃ i, r i ≤ 0 ∨ 1 ≤ r i) :
    heightSwitch (1 / 2) (diagramCell glyph X) (diagramCell glyph X') r =
      sphereCell glyph X X' r := by
  show _ = sphereMark glyph X X' (cubeClamp r)
  rcases le_or_gt (r 2) 0 with hz | hz
  · rw [sphereMark_below glyph _ _ hz, heightSwitch_of_le (by linarith)]
    rfl
  rcases le_or_gt 1 (r 2) with hz' | hz'
  · rw [sphereMark_above glyph _ _ hz', heightSwitch_of_lt (by linarith)]
    rfl
  obtain ⟨i, hi⟩ := h
  simp only [heightSwitch, diagramCell]
  fin_cases i
  · rcases hi with hi | hi
    · have hi : r 0 ≤ 0 := hi
      rw [sphereMark_behind glyph _ _ hi, StepSequence.drawing, StepSequence.drawing,
        (X.drawingAt_outside glyph _ _).2 hi, (X'.drawingAt_outside glyph _ _).2 hi, ite_self]
    · have hi : 1 ≤ r 0 := hi
      rw [sphereMark_front glyph _ _ hi, StepSequence.drawing, StepSequence.drawing,
        (X.drawingAt_outside glyph _ _).1 hi, (X'.drawingAt_outside glyph _ _).1 hi, ite_self]
  · rcases hi with (hi : r 1 ≤ 0) | (hi : 1 ≤ r 1)
    · rw [sphereMark_low glyph _ _ hi, X.drawing_of_nonpos glyph hi,
        X'.drawing_of_nonpos glyph hi, ite_self]
    · rw [sphereMark_high glyph _ _ hi, X.drawing_of_one_le glyph hi,
        X'.drawing_of_one_le glyph hi, ite_self]
  · exact absurd hi (not_or.2 ⟨not_le.2 hz, not_le.2 hz'⟩)

variable (hglyph : glyph.IsLineOrTurn)

include hglyph in
/-- After a small stretch the identity on a sphere is in normal form around the cube. -/
theorem exists_isFrameNormal_id (X X' : StepSequence G f g) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 / 8 ∧ ∀ c, 0 < c → c ≤ c₀ →
      ∀ σ : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ), IsAxisBox σ → (∀ q i, σ q i = stretchCoord c (q i)) →
        ∀ {S : DefectObj D} (ψ : S.complex.PictureIso cubeBoundary (sphereMark glyph X X')
          fun q => [cubeOutward q]),
          IsFrameNormal (𝟙 S) (fun x => (ψ.toHomeomorph x).1) (sphereMark glyph X X') σ 0 1
            (heightSwitch (1 / 2) (diagramCell glyph X) (diagramCell glyph X'))
            {r | ∃ i, r i ≤ 0 ∨ 1 ≤ r i} fun x => (ψ.toHomeomorph x).1 := by
  obtain ⟨η, hη, hη₄, hX⟩ := X.exists_margin glyph
  obtain ⟨η', hη', -, hX'⟩ := X'.exists_margin glyph
  obtain ⟨c₁, hc₁, -, hs⟩ := exists_diagramCell_stretch glyph X
  obtain ⟨c₂, hc₂, -, hs'⟩ := exists_diagramCell_stretch glyph X'
  set m := min η η'
  have hm : 0 < m := lt_min hη hη'
  have hm₄ : m ≤ 1 / 4 := (min_le_left _ _).trans hη₄
  refine ⟨min (min c₁ c₂) (m / 2), lt_min (lt_min hc₁ hc₂) (by linarith),
    (min_le_right _ _).trans (by linarith), fun c h0 hle σ hσA hσ S ψ => ?_⟩
  have hcm : 2 * c ≤ m := by linarith [hle.trans (min_le_right _ _)]
  set μ := heightSwitch (1 / 2) (diagramCell glyph X) (diagramCell glyph X') with hμ
  have hHX : X.HasMargin glyph m := hX m (min_le_left _ _)
  have hHY : X'.HasMargin glyph m := hX' m (min_le_right _ _)
  have hμσ : (fun q => μ (σ q)) = μ := funext fun q => by
    have hz : σ q 2 ≤ 1 / 2 ↔ q 2 ≤ 1 / 2 := by
      rw [hσ]; simp only [stretchCoord]; grind
    simp only [hμ, heightSwitch, hz]
    simp only [show σ q = fun i => stretchCoord c (q i) from funext (hσ q),
      hs c h0.le (hle.trans ((min_le_left _ _).trans (min_le_left _ _))),
      hs' c h0.le (hle.trans ((min_le_left _ _).trans (min_le_right _ _)))]
  have hb : EqOn μ (sphereMark glyph X X') cubeBoundary := fun q hq =>
    sphereMark_eq_heightSwitch hm.le (by linarith) hHX hHY hq rfl rfl
      (fun h => by rw [h]; norm_num) fun h => by rw [h]; norm_num
  have hflat : ∀ d, 2 * d ≤ m → IsFlat d μ := fun d hd =>
    (hHX.isFlat hd).heightSwitch (hHY.isFlat hd) (by linarith) (by linarith)
  have hshell : IsClosed
    {q : Fin 3 → ℝ | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ cubeDepth q ≤ 2 * (c / 2)} := by
    refine IsClosed.inter ?_ (isClosed_le isPiecewiseAffine_cubeDepth.continuous continuous_const)
    show IsClosed {q : Fin 3 → ℝ | ∀ i, q i ∈ Icc (0 : ℝ) 1}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_Icc.preimage (continuous_apply i)
  have hmargin : ∀ q : Fin 3 → ℝ, cubeDepth q ≤ 2 * (c / 2) → q 2 = 1 / 2 →
      q 0 ≤ m ∨ 1 - m ≤ q 0 ∨ q 1 ≤ m ∨ 1 - m ≤ q 1 := fun q hq e => by
    by_contra hn
    simp only [not_or, not_le] at hn
    have : 2 * (c / 2) < cubeDepth q := lt_min (lt_min (lt_min (by linarith) (by linarith))
      (lt_min (by linarith) (by linarith))) (lt_min (by linarith) (by linarith))
    linarith
  have hn := isNormal_id ψ (isTame_sphereMark glyph hglyph X X')
    (isRegularPicture_sphereMark glyph hglyph X X').steady (δ := c / 2) (μ := μ) (by linarith)
    (by linarith) (hflat _ (by linarith))
    (isSphereDiagram_of_eqOn glyph hglyph (hflat _ (by linarith)) hb) hb
    (((X.isRegularPicture glyph hglyph).mono (subset_univ _)).heightSwitch hshell
      ((X'.isRegularPicture glyph hglyph).mono (subset_univ _))
      (fun q hq e => productMark_eq_of_margin hm.le (by linarith) hHX hHY (hmargin q hq.2 e))
      fun q hq e => productMark_ne_crease_of_margin hm.le (by linarith) hHX
        (hmargin q hq.2 e)).isBent
  refine ⟨isCellFrame_stretch_cube h0 (by linarith) hσA hσ, ⟨c / 2, ?_⟩, hμσ.symm ▸ hb⟩
  have eX : {q : Fin 3 → ℝ | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧
      σ q ∈ {r : Fin 3 → ℝ | ∃ i, r i ≤ 0 ∨ 1 ≤ r i}} =
      {q | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ cubeDepth q ≤ 2 * (c / 2)} := Set.ext fun q =>
    and_congr_right' ((stretch_mem_outside_iff h0 (by linarith) hσ q).trans (by
      rw [show (2 : ℝ) * (c / 2) = c by ring]))
  have eρ : (fun x => σ.symm (ψ.toHomeomorph x).1) =
      fun x => shellMap (2 * (c / 2)) ((ψ.toHomeomorph x).1, 0) := funext fun x => by
    rw [Homeomorph.symm_apply_eq, show (2 : ℝ) * (c / 2) = c by ring]
    funext i
    rw [hσ, show shellMap c ((ψ.toHomeomorph x).1, 0) i =
      shellCoord (shellPush c 0) ((ψ.toHomeomorph x).1 i) from rfl,
      shellPush_of_mem ⟨le_rfl, zero_le_one⟩, sub_zero, mul_one,
      stretchCoord_shellCoord (by linarith)]
  rw [eX, eρ, hμσ]
  exact hn

include hglyph in
/-- After a small stretch the ball of an identity is in normal form in the cell of its diagram. -/
theorem exists_isFrameNormal_idBall (X : StepSequence G f g) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 / 8 ∧ ∀ c, 0 < c → c ≤ c₀ →
      ∀ σ : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ), IsAxisBox σ → (∀ q i, σ q i = stretchCoord c (q i)) →
        ∀ {M : DefectObj D} {V : DefectBordism (DefectObj.empty D) M}
          {ψ : M.complex.PictureIso cubeBoundary (sphereMark glyph X X) fun q => [cubeOutward q]},
          V.IsBall (productMark glyph X) ![1, 1, 1] ψ →
          ∀ π : (DefectObj.empty D).complex.Space → Fin 3 → ℝ,
            IsFrameNormal V.toHom (fun x => (ψ.toHomeomorph x).1) (sphereMark glyph X X) σ 0 1
              (diagramCell glyph X) univ π := by
  obtain ⟨η, hη, hη₄, hX⟩ := X.exists_margin glyph
  obtain ⟨c₁, hc₁, hc₈, hs⟩ := exists_diagramCell_stretch glyph X
  refine ⟨c₁, hc₁, hc₈, fun c h0 hle σ hσA hσ M V ψ hV π => ?_⟩
  have hμσ : (fun q => diagramCell glyph X (σ q)) = productMark glyph X := funext fun q => by
    rw [show σ q = fun i => stretchCoord c (q i) from funext (hσ q), hs c h0.le hle]
    rfl
  refine ⟨isCellFrame_stretch_cube h0 (by linarith) hσA hσ, ⟨η / 2, ?_⟩, fun q hq => ?_⟩
  · rw [hμσ, show {q : Fin 3 → ℝ | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ σ q ∈ univ} = piercedCube ∅ by
      simp [piercedCube_empty]]
    exact isNormal_of_idBall hglyph hV (hX η le_rfl) hη₄ (half_pos hη) (by linarith) _
  · show (fun q => diagramCell glyph X (σ q)) q = _
    rw [hμσ]
    have h := eqOn_heightSwitch (hX η le_rfl) (hX η le_rfl) hη.le (by linarith)
      (le_refl (0 : ℝ)) one_pos hq
    rwa [heightSwitch_self] at h

end DefectTQFT

end
