/-
The Gray product of identities.
-/
import Canon.Lemmas.DefectTQFT.Gray.Lanes.LaneStretch
import Canon.Lemmas.DefectTQFT.Gray.Frame.Rename
import Canon.Lemmas.DefectTQFT.Gray.Presented

/-!
# The Gray product of identities is an identity

Two product cells filled into the lanes of the Gray product are the cell of the diagram of the
product read along its chart.

## Main results

* `DefectTQFT.laneCells_chart`.
* `DefectTQFT.diagramCell_stretch_eq`.
* `DefectTQFT.Presentation.box_idBall`.
-/

noncomputable section

open Set CategoryTheory MonoidalCategory

namespace DefectTQFT

universe u

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b c : D.Label 3}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  (glyph : Glyph A G) {f f' : SurfaceWord A.data a b} {g g' : SurfaceWord A.data b c}
  {B : Bands} {X : StepSequence G f f'} {Y : StepSequence G g g'} {V : ℝ → ℝ}
  {S : ℝ × ℝ → ℝ}

/-- A chart presents the diagram of a Gray product in two lanes of cells. -/
theorem laneCells_chart (h : IsBoxChart glyph B X Y V S) {r q : Fin 3 → ℝ}
    (e₀ : r 0 = S (q 0, V (q 1))) (e₁ : r 1 = innerCoord (V (q 1))) :
    laneCells (diagramCell glyph Y) (diagramCell glyph X) r = diagramCell glyph (X.box Y) q := by
  show _ = (X.box Y).drawing glyph (q 0) (q 1)
  rw [h.drawing_eq (q 0) (q 1) (r 2)]
  simp only [laneCells, laneMark_succ, laneMark_zero, Nat.cast_zero, Nat.cast_one, mul_zero,
    zero_add, one_ne_zero, if_true, if_false, sub_zero, e₀, diagramCell, Pi.sub_apply, laneCorner,
    Matrix.cons_val]
  split_ifs
  · rw [show r 1 - 2 = innerCoord (V (q 1) - 1) by rw [e₁]; simp only [innerCoord]; ring]
  · rw [e₁]

/-- For small stretches the cell of a diagram seen through them is the cell of its sphere outside
the cube. -/
theorem diagramCell_stretch_eq {Z : StepSequence G f f'} {t : ℝ}
    (ht : ∀ p : Fin 3 → ℝ, diagramCell glyph Z (fun i => stretchCoord t (p i)) =
      diagramCell glyph Z p)
    {σ : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)} (hσ : ∀ q i, σ q i = stretchCoord t (q i))
    {p : Fin 3 → ℝ} (hp : p ∈ offCube) :
    diagramCell glyph Z (σ p) = sphereCell glyph Z Z p := by
  rw [show σ p = fun i => stretchCoord t (p i) from funext (hσ p), ht,
    ← heightSwitch_diagramCell_outside glyph Z Z hp, heightSwitch_self]

variable {glyph} (P : Presentation glyph) (hglyph : glyph.IsLineOrTurn)

include hglyph in
/-- The Gray product of two identities is the identity of the product. -/
theorem Presentation.box_idBall (X : StepSequence G f f') (Y : StepSequence G g g') :
    (λ_ _).inv ≫ ((P.idBall X).toHom ⊗ₘ (P.idBall Y).toHom) ≫ (P.box X X Y Y).toHom =
      (P.idBall (X.box Y)).toHom := by
  obtain ⟨B, hB⟩ := exists_isBlockBands
  obtain ⟨V, S, h⟩ := exists_isBoxChart glyph hB X Y
  obtain ⟨k₁, hk₁, hk₁', H₁⟩ := exists_isFrameNormal_idBall glyph hglyph X
  obtain ⟨k₂, hk₂, -, H₂⟩ := exists_isFrameNormal_idBall glyph hglyph Y
  obtain ⟨k₃, hk₃, -, H₃⟩ := exists_isFrameNormal_idBall glyph hglyph (X.box Y)
  obtain ⟨k₄, hk₄, -, H₄⟩ := h.exists_isFrameNormal_cells glyph hglyph hB h
  obtain ⟨k₅, hk₅, -, H₅⟩ := exists_diagramCell_stretch glyph X
  obtain ⟨k₆, hk₆, -, H₆⟩ := exists_diagramCell_stretch glyph Y
  set t := min k₁ (min k₂ (min k₃ (min k₄ (min k₅ k₆)))) with ht
  have ht0 : 0 < t := by simp [ht, hk₁, hk₂, hk₃, hk₄, hk₅, hk₆]
  obtain ⟨t₁, t₂, t₃, t₄, t₅, t₆⟩ :
      t ≤ k₁ ∧ t ≤ k₂ ∧ t ≤ k₃ ∧ t ≤ k₄ ∧ t ≤ k₅ ∧ t ≤ k₆ := by simp [ht]
  have ht8 : t ≤ 1 / 8 := t₁.trans hk₁'
  obtain ⟨σ, hσA, hσ⟩ := exists_stretch (c := t) (by linarith)
  obtain ⟨L, hLA, hL⟩ := exists_laneMap ht0.le ht8
  obtain ⟨F, f2, f1, f0, -, hW⟩ := H₄ t ht0 t₄ σ hσA hσ
  have tame := fun U : StepSequence G f f' => isTame_sphereMark glyph hglyph U U
  have hbox := hW _ _ _ _ (P.box_isBall X X Y Y)
  let o : (DefectObj.empty D).complex.Space → Fin 3 → ℝ := fun _ => 0
  have ho : ∀ x, o x ∈ Icc (0 : Fin 3 → ℝ) 1 := fun x => ⟨le_rfl, zero_le_one⟩
  obtain ⟨hfill, -⟩ := hbox.fill_atoms (tame X)
    (isRegularPicture_sphereMark glyph hglyph X X).steady
    (isTame_sphereMark glyph hglyph Y Y) (isRegularPicture_sphereMark glyph hglyph Y Y).steady
    ht0 ht8 hσ hLA hL (H₁ t ht0 t₁ σ hσA hσ (P.idBall_isBall X) o)
    (fun p hp => diagramCell_stretch_eq glyph (H₅ t ht0.le t₅) hσ hp)
    (diagramCell_clamp glyph X) (fun p hp => absurd (mem_univ p) hp) ho
    (H₂ t ht0 t₂ σ hσA hσ (P.idBall_isBall Y) o)
    (fun p hp => diagramCell_stretch_eq glyph (H₆ t ht0.le t₆) hσ hp)
    (diagramCell_clamp glyph Y) (fun p hp => absurd (mem_univ p) hp) ho
  have hL' := hfill.leftUnitor_inv
  have hR := (H₃ t ht0 t₃ σ hσA hσ (P.idBall_isBall (X.box Y)) o).map (Ψ := σ.symm.trans F)
    (lo' := 0) (hi' := ![3, 3, 1]) (G' := laneCells (diagramCell glyph Y) (diagramCell glyph X))
    (R' := lanePart univ univ)
    (by rw [show σ.trans (σ.symm.trans F) = F from Homeomorph.ext fun q =>
      congrArg F (σ.symm_apply_apply q)]; exact hbox.frame)
    (fun r => laneCells_chart glyph h
      (by simp [f0, blend_self])
      (by simp [f1, blend_self]))
    fun r => by
      simp only [lanePart, mem_univ, and_true, mem_ofPred_eq, iff_true]
      exact le_or_gt _ _
  have hπ : (fun x => (σ.symm.trans F) (o x)) = o := funext fun x => absurd
    x.2.2.2.1 (by simp [DefectObj.empty, StratifiedComplex.faces, StratifiedComplex.empty])
  rw [hπ] at hR
  exact IsFramedNormal.unique ⟨_, hL'⟩ ⟨_, hR⟩
    (laneCells_boxClamp (diagramCell_clamp glyph Y) (diagramCell_clamp glyph X))
    (fun r hr => mem_Icc_of_notMem_lanePart (fun p hp => absurd (mem_univ p) hp)
      (fun p hp => absurd (mem_univ p) hp) hr)
    fun x => ⟨le_rfl, fun i => by fin_cases i <;> norm_num [o]⟩

end DefectTQFT

end
