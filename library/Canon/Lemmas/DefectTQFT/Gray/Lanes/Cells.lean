/-
The ball of the Gray product in coordinates of cells.
-/
import Canon.Lemmas.DefectTQFT.Gray.Lanes.BoxNormal
import Canon.Lemmas.DefectTQFT.Gray.Frame.Map
import Canon.Lemmas.DefectTQFT.Gray.Frame.Halves

/-!
# Two lanes of cells

In coordinates of cells the ball of a Gray product shows two lanes: the cell of the first sphere
at the corner `(2, 2, 0)` and the cell of the second one at the origin, each seen from the whole
height of its lane. Normal forms put into the two lanes, along frames that show the spheres
outside the cube, again make two lanes of cells.

## Main definitions and results

* `DefectTQFT.laneCorner`, `DefectTQFT.laneCells`, `DefectTQFT.lanePart`.
* `DefectTQFT.laneCells_boxClamp`.
* `DefectTQFT.IsBoxChart.exists_isFrameNormal_cells`.
* `DefectTQFT.IsFrameNormal.fill_lanes`.
-/

noncomputable section

open Set CategoryTheory MonoidalCategory

namespace DefectTQFT

universe u

/-- The corner of the first lane. -/
def laneCorner : Fin 3 → ℝ := ![2, 2, 0]

/-- The picture `P₁` around the corner of the first lane in front, and `P₀` at the back. -/
def laneCells {α : Type*} (P₀ P₁ : (Fin 3 → ℝ) → α) (r : Fin 3 → ℝ) : α :=
  if 3 / 2 ≤ r 0 then P₁ (r - laneCorner) else P₀ r

/-- The part `Q₁` around the corner of the first lane in front, and `Q₀` at the back. -/
def lanePart (Q₀ Q₁ : Set (Fin 3 → ℝ)) : Set (Fin 3 → ℝ) :=
  {r | (3 / 2 ≤ r 0 ∧ r - laneCorner ∈ Q₁) ∨ (r 0 < 3 / 2 ∧ r ∈ Q₀)}

/-- Pictures that only see the nearest point of the cube make lanes that only see the nearest
point of their box. -/
theorem laneCells_boxClamp {α : Type*} {P₀ P₁ : (Fin 3 → ℝ) → α}
    (h₀ : ∀ p, P₀ (cubeClamp p) = P₀ p) (h₁ : ∀ p, P₁ (cubeClamp p) = P₁ p) (r : Fin 3 → ℝ) :
    laneCells P₀ P₁ (boxClamp 0 ![3, 3, 1] r) = laneCells P₀ P₁ r := by
  have hiff : 3 / 2 ≤ boxClamp 0 ![3, 3, 1] r 0 ↔ 3 / 2 ≤ r 0 := by
    simp only [boxClamp, Pi.zero_apply, Matrix.cons_val_zero]
    grind
  by_cases h : 3 / 2 ≤ r 0
  · simp only [laneCells, hiff, if_pos h]
    rw [← h₁, ← h₁ (r - _)]
    congr 1
    funext i
    fin_cases i <;> simp [cubeClamp, boxClamp, laneCorner] <;> grind
  · simp only [laneCells, hiff, if_neg h]
    rw [← h₀, ← h₀ r]
    congr 1
    funext i
    fin_cases i <;> simp [cubeClamp, boxClamp] <;> grind

/-- Parts that miss only points of the cube make a part that misses only points of the box. -/
theorem mem_Icc_of_notMem_lanePart {Q₀ Q₁ : Set (Fin 3 → ℝ)}
    (h₀ : ∀ p ∉ Q₀, p ∈ Icc (0 : Fin 3 → ℝ) 1) (h₁ : ∀ p ∉ Q₁, p ∈ Icc (0 : Fin 3 → ℝ) 1)
    {r : Fin 3 → ℝ} (hr : r ∉ lanePart Q₀ Q₁) : r ∈ Icc (0 : Fin 3 → ℝ) ![3, 3, 1] := by
  simp only [lanePart, mem_ofPred_eq, not_or, not_and] at hr
  by_cases h : 3 / 2 ≤ r 0
  · obtain ⟨hl, hu⟩ := h₁ _ (hr.1 h)
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have := hl i
      fin_cases i <;> simp [laneCorner] at this ⊢ <;> linarith
    · have := hu i
      fin_cases i <;> simp [laneCorner] at this ⊢ <;> linarith
  · have := h₀ _ (hr.2 (not_le.1 h))
    refine ⟨this.1, fun i => ?_⟩
    have := this.2 i
    fin_cases i <;> simp at * <;> linarith

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b c : D.Label 3}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  (glyph : Glyph A G) {f f' : SurfaceWord A.data a b} {g g' : SurfaceWord A.data b c}
  {B : Bands} {X X' : StepSequence G f f'} {Y Y' : StepSequence G g g'} {V V' : ℝ → ℝ}
  {S S' : ℝ × ℝ → ℝ}

/-- The picture of the ball of a Gray product in coordinates of cells. -/
theorem laneCells_innerCoord (X X' : StepSequence G f f') (Y Y' : StepSequence G g g')
    (r : Fin 3 → ℝ) :
    laneCells (sphereCell glyph Y Y') (sphereCell glyph X X') (fun i => innerCoord (r i)) =
      boxMark glyph X X' Y Y' r := by
  rw [boxMark_eq_lanes]
  simp only [laneCells, laneMark_succ, laneMark_zero, Nat.cast_zero, mul_zero, zero_add,
    one_ne_zero, if_true, if_false]
  split_ifs
  · congr 1
    funext i
    fin_cases i <;> simp [laneCorner, innerCoord]
    ring
  · congr 1
    funext i
    fin_cases i <;> rfl

/-- Along the frame of two charts the ball of the Gray product is in normal form in two lanes of
cells, and outside the open cube the frame shows the cell of the sphere of the products. -/
theorem IsBoxChart.exists_isFrameNormal_cells (hglyph : glyph.IsLineOrTurn)
    (hB : IsBlockBands B) (h : IsBoxChart glyph B X Y V S)
    (h' : IsBoxChart glyph B X' Y' V' S') :
    ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 / 8 ∧ ∀ c, 0 < c → c ≤ c₀ →
      ∀ σ : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ), IsAxisBox σ → (∀ q i, σ q i = stretchCoord c (q i)) →
        ∃ F : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ),
          (∀ r, F r 2 = σ r 2) ∧
          (∀ r, F r 1 = innerCoord (blend 2 (σ r 2) (V (σ r 1)) (V' (σ r 1)))) ∧
          (∀ r, F r 0 = blend 4 (σ r 2)
            (S (σ r 0, blend 2 (σ r 2) (V (σ r 1)) (V' (σ r 1))))
            (S' (σ r 0, blend 2 (σ r 2) (V (σ r 1)) (V' (σ r 1))))) ∧
          (∀ p : Fin 3 → ℝ, (∃ i, p i ≤ 0 ∨ 1 ≤ p i) →
            laneCells (sphereCell glyph Y Y') (sphereCell glyph X X') (F p) =
              sphereCell glyph (X.box Y) (X'.box Y') p) ∧
          ∀ {N M M' : DefectObj D} {νS νT : (Fin 3 → ℝ) → Mark D.Label}
            {nS nT : (Fin 3 → ℝ) → List (Fin 3 → ℝ)} (W : DefectBordism (M.tensor M') N)
            (ψ : N.complex.PictureIso cubeBoundary (sphereMark glyph (X.box Y) (X'.box Y'))
              fun q => [cubeOutward q])
            (ψS : M.complex.PictureIso cubeBoundary νS nS) (ψT : M'.complex.PictureIso cubeBoundary νT nT),
            W.IsBallWithHoles (boxMark glyph X X' Y Y') ![2, 2, 1] ψ ψS
              (Pi.single 0 1 + Pi.single 1 1) ψT 0 →
            IsFrameNormal W.toHom (fun x => (ψ.toHomeomorph x).1)
              (sphereMark glyph (X.box Y) (X'.box Y')) F 0 ![3, 3, 1]
              (laneCells (sphereCell glyph Y Y') (sphereCell glyph X X'))
              (lanePart offCube offCube)
              (tensorPlace (fun x => (ψS.toHomeomorph x).1 + laneCorner)
                fun x => (ψT.toHomeomorph x).1) := by
  obtain ⟨Φ, -, e2, e1, e0, c₀, hc₀, hc₈, H⟩ := h.exists_isFrameNormal glyph hglyph hB h'
  obtain ⟨I, I₁, I₂, hI⟩ := exists_axisMap (g := fun _ : Fin 3 => innerCoord)
    (fun _ => (IsPiecewiseAffine.id.const_mul 2).sub (IsPiecewiseAffine.const _))
    (fun _ x y hxy => by simp only [innerCoord]; linarith)
    fun _ y => ⟨(y + 1 / 2) / 2, by simp only [innerCoord]; ring⟩
  have hI' : ∀ r, I r = fun i => innerCoord (r i) := fun r => funext (hI r)
  refine ⟨c₀, hc₀, hc₈, fun t ht hle σ hσA hσ => ?_⟩
  obtain ⟨hext, hW⟩ := H t ht hle σ hσA hσ
  refine ⟨(σ.trans Φ).trans I, fun r => ?_, fun r => ?_, fun r => ?_, fun p hp => ?_,
    fun W ψ ψS ψT hWb => ?_⟩
  · show I (Φ (σ r)) 2 = _
    rw [hI, e2, innerCoord]
    ring
  · show I (Φ (σ r)) 1 = _
    rw [hI, e1]
  · show I (Φ (σ r)) 0 = _
    rw [hI, e0, e1, innerCoord]
    ring
  · show laneCells _ _ (I ((σ.trans Φ) p)) = _
    rw [hI', laneCells_innerCoord]
    exact hext p hp
  have hn := hW W ψ ψS ψT hWb
  have hF : IsCellFrame ((σ.trans Φ).trans I) 0 ![3, 3, 1] := hn.frame.trans_planes
    (.of_axisBox ⟨I₁, I₂, fun _ => innerCoord,
      fun _ x y hxy => by simp only [innerCoord]; linarith, hI⟩)
    (fun r i hr => ⟨by simp only [hI], by
      rw [hI, innerCoord]; fin_cases i <;> simp at hr ⊢ <;> linarith⟩)
    (fun r i hr => ⟨by simp only [hI], by
      rw [hI, innerCoord]; fin_cases i <;> simp at hr ⊢ <;> linarith⟩)
    fun i => by fin_cases i <;> norm_num
  convert hn.map hF (fun r => by rw [hI']; exact laneCells_innerCoord glyph X X' Y Y' r)
    (R' := lanePart offCube offCube) (fun r => ?_) using 1
  · funext z
    rcases exists_tensor_point _ _ z with ⟨x, hx⟩ | ⟨x, hx⟩
    · rw [tensorPlace_left x z hx, tensorPlace_left x z hx, hI']
      funext i
      fin_cases i <;> simp [holePlace, laneCorner, innerCoord] <;> ring
    · rw [tensorPlace_right x z hx, tensorPlace_right x z hx, hI']
      funext i
      fin_cases i <;> simp [holePlace, innerCoord] <;> ring
  · have e₀ : ∀ x : ℝ, (innerCoord x ≤ 0 ↔ x ≤ 1 / 4) ∧ (1 ≤ innerCoord x ↔ 3 / 4 ≤ x) :=
      fun x => by
        simp only [innerCoord]
        constructor <;> constructor <;> intro <;> linarith
    have e₁ : ∀ i : Fin 3, innerCoord (r i) - laneCorner i =
        innerCoord (r i - (Pi.single 0 1 + Pi.single 1 1 : Fin 3 → ℝ) i) := fun i => by
      fin_cases i <;> simp [laneCorner, innerCoord] <;> ring
    simp only [hI', lanePart, offCube, holesComplement, mem_ofPred_eq, List.forall_mem_cons,
      List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, Pi.sub_apply, e₁, e₀,
      Pi.zero_apply, sub_zero]
    constructor
    · rintro (⟨h, h₁⟩ | ⟨h, h₀⟩)
      · exact ⟨h₁, 0, .inr (by simp only [innerCoord] at h; linarith)⟩
      · exact ⟨⟨0, .inl (by simp [innerCoord] at h ⊢; linarith)⟩, h₀⟩
    · rintro ⟨h₁, h₀⟩
      by_cases h : 3 / 2 ≤ innerCoord (r 0)
      exacts [.inl ⟨h, h₁⟩, .inr ⟨not_le.1 h, h₀⟩]

variable {glyph} {M M' T T' N : DefectObj D} {f₁ : M ⟶ T} {f₂ : M' ⟶ T'} {w : T ⊗ T' ⟶ N}
  {ν ν₁ ν₂ : (Fin 3 → ℝ) → Mark D.Label} {F F₁ F₂ : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)}
  {lo₁ hi₁ lo₂ hi₂ : Fin 3 → ℝ} {P₁ P₂ G₁ G₂ : (Fin 3 → ℝ) → Mark D.Label}
  {R₁ R₂ : Set (Fin 3 → ℝ)} {π₁ : M.complex.Space → Fin 3 → ℝ}
  {π₂ : M'.complex.Space → Fin 3 → ℝ} {ψ : N.complex.Space → Fin 3 → ℝ}

/-- Normal forms put into two lanes make the lanes of their pictures, when their frames show
what the lanes show outside the open cube. -/
theorem IsFrameNormal.fill_lanes
    {ψ₁ : T.complex.PictureIso cubeBoundary ν₁ fun q => [cubeOutward q]}
    {ψ₂ : T'.complex.PictureIso cubeBoundary ν₂ fun q => [cubeOutward q]}
    (hν₁ : IsTame cubeBoundary ν₁ (fun q => [cubeOutward q]) 1)
    (hs₁ : IsSteady cubeBoundary ν₁)
    (hν₂ : IsTame cubeBoundary ν₂ (fun q => [cubeOutward q]) 1)
    (hs₂ : IsSteady cubeBoundary ν₂)
    (hw : IsFrameNormal w ψ ν F 0 ![3, 3, 1] (laneCells P₂ P₁) (lanePart offCube offCube)
      (tensorPlace (fun x => (ψ₁.toHomeomorph x).1 + laneCorner) fun x => (ψ₂.toHomeomorph x).1))
    (h₁ : IsFrameNormal f₁ (fun x => (ψ₁.toHomeomorph x).1) ν₁ F₁ lo₁ hi₁ G₁ R₁ π₁)
    (e₁ : ∀ p ∈ offCube, G₁ (F₁ p) = P₁ p) (hR₁ : ∀ r ∉ R₁, r ∈ Icc lo₁ hi₁)
    (h₂ : IsFrameNormal f₂ (fun x => (ψ₂.toHomeomorph x).1) ν₂ F₂ lo₂ hi₂ G₂ R₂ π₂)
    (e₂ : ∀ p ∈ offCube, G₂ (F₂ p) = P₂ p) (hR₂ : ∀ r ∉ R₂, r ∈ Icc lo₂ hi₂) :
    IsFrameNormal ((f₁ ⊗ₘ f₂) ≫ w) ψ ν F 0 ![3, 3, 1]
      (laneCells (fun p => G₂ (F₂ p)) fun p => G₁ (F₁ p)) (lanePart (F₂ ⁻¹' R₂) (F₁ ⁻¹' R₁))
      (tensorPlace (fun x => F₁.symm (π₁ x) + laneCorner) fun x => F₂.symm (π₂ x)) :=
  hw.fill_halves hν₁ hs₁ hν₂ hs₂ (k := 0) (o := laneCorner) (by simp [laneCorner])
    (fun i => by fin_cases i <;> simp [laneCorner])
    (fun i => by fin_cases i <;> simp [laneCorner] <;> norm_num) h₁ e₁ hR₁ h₂ e₂ hR₂

end DefectTQFT

end
