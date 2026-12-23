/-
Stretching two lanes.
-/
import Canon.Lemmas.DefectTQFT.Gray.Lanes.Cells
import Canon.Lemmas.DefectTQFT.Gray.Frame.Atoms

/-!
# Stretching two lanes

One increasing map of the line stretches both unit intervals of two lanes as the frame of a
single cell does. It turns two lanes filled along stretched frames of cells back into lanes of
plain cells, with the holes exactly at the two cells.

## Main definitions and results

* `DefectTQFT.laneStretch`, `DefectTQFT.exists_laneMap`.
* `DefectTQFT.laneCells_laneMap`.
* `DefectTQFT.IsFrameNormal.fill_atoms`.
-/

noncomputable section

open Set CategoryTheory MonoidalCategory

namespace DefectTQFT

universe u

/-- The stretch by `c` of both intervals `[0, 1]` and `[2, 3]`. -/
def laneStretch (c x : ℝ) : ℝ :=
  max (stretchCoord c (x - 2) + 2) (min (stretchCoord c x) (3 / 4 + x / 2))

variable {c : ℝ}

/-- Stretching two lanes increases. -/
theorem strictMono_laneStretch (c : ℝ) : StrictMono (laneStretch c) := fun x y h =>
  max_lt_max (by linarith [strictMono_stretchCoord c (by linarith : x - 2 < y - 2)])
    (min_lt_min (strictMono_stretchCoord c h) (by linarith))

/-- Stretching two lanes is piecewise affine. -/
theorem isPiecewiseAffine_laneStretch (c : ℝ) : IsPiecewiseAffine (laneStretch c) := by
  have h := isPiecewiseAffine_stretchCoord c
  refine ((h.comp (IsPiecewiseAffine.id.sub (IsPiecewiseAffine.const 2))).add
    (IsPiecewiseAffine.const 2)).max (h.min ((IsPiecewiseAffine.const (3 / 4)).add ?_))
  simpa [div_eq_inv_mul] using IsPiecewiseAffine.id.const_mul (1 / 2 : ℝ)

/-- Beside the two lanes they are stretched away from them. -/
theorem laneStretch_of_outside (h0 : 0 ≤ c) (hc : c ≤ 1 / 8) {x : ℝ} :
    (x ≤ 0 → laneStretch c x ≤ x) ∧ (3 ≤ x → x ≤ laneStretch c x) ∧
      (3 / 2 ≤ laneStretch c x ↔ 3 / 2 ≤ x) := by
  simp only [laneStretch, stretchCoord]
  refine ⟨fun h => ?_, fun h => ?_, ?_⟩ <;> grind

/-- In a cell the lanes are stretched as the cell. -/
theorem laneStretch_eq (h0 : 0 ≤ c) (hc : c ≤ 1 / 8) (x : ℝ) :
    (stretchCoord c x ∈ Icc (0 : ℝ) 1 ∨ laneStretch c x ∈ Icc (0 : ℝ) 1 →
        laneStretch c x = stretchCoord c x) ∧
      (stretchCoord c (x - 2) ∈ Icc (0 : ℝ) 1 ∨ laneStretch c x - 2 ∈ Icc (0 : ℝ) 1 →
        laneStretch c x - 2 = stretchCoord c (x - 2)) ∧
      max 0 (min 1 (laneStretch c x)) = max 0 (min 1 (stretchCoord c x)) ∧
      max 0 (min 1 (laneStretch c x - 2)) = max 0 (min 1 (stretchCoord c (x - 2))) := by
  simp only [laneStretch, stretchCoord, mem_Icc]
  refine ⟨fun h => ?_, fun h => ?_, ?_, ?_⟩ <;> grind

/-- The stretch of two lanes as a map of space. -/
theorem exists_laneMap (h0 : 0 ≤ c) (hc : c ≤ 1 / 8) :
    ∃ L : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ), IsAxisBox L ∧
      ∀ r, L r = ![laneStretch c (r 0), laneStretch c (r 1), stretchCoord c (r 2)] := by
  have hs : Function.Surjective (laneStretch c) := fun y =>
    mem_range_of_exists_le_of_exists_ge (isPiecewiseAffine_laneStretch c).continuous
      ⟨min 0 y, ((laneStretch_of_outside h0 hc).1 (min_le_left _ _)).trans (min_le_right _ _)⟩
      ⟨max 3 y, (le_max_right _ _).trans ((laneStretch_of_outside h0 hc).2.1 (le_max_left _ _))⟩
  have hm : ∀ i, StrictMono (![laneStretch c, laneStretch c, stretchCoord c] i) := fun i => by
    fin_cases i <;> simp [strictMono_laneStretch, strictMono_stretchCoord]
  obtain ⟨L, h₁, h₂, hL⟩ := exists_axisMap (g := ![laneStretch c, laneStretch c, stretchCoord c])
    (fun i => by
      fin_cases i <;> simp [isPiecewiseAffine_laneStretch, isPiecewiseAffine_stretchCoord]) hm
    fun i => by
      fin_cases i
      exacts [hs, hs, surjective_stretchCoord (by linarith)]
  exact ⟨L, ⟨h₁, h₂, _, hm, hL⟩, fun r => funext fun i => by rw [hL]; fin_cases i <;> rfl⟩

variable {α : Type*} {σ L : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)}

/-- Lanes of cells seen through the stretch of the lanes are the lanes of stretched cells. -/
theorem laneCells_laneMap (h0 : 0 ≤ c) (hc : c ≤ 1 / 8)
    (hσ : ∀ q i, σ q i = stretchCoord c (q i))
    (hL : ∀ r, L r = ![laneStretch c (r 0), laneStretch c (r 1), stretchCoord c (r 2)])
    {P₀ P₁ : (Fin 3 → ℝ) → α} (h₀ : ∀ p, P₀ (cubeClamp p) = P₀ p)
    (h₁ : ∀ p, P₁ (cubeClamp p) = P₁ p) (r : Fin 3 → ℝ) :
    laneCells P₀ P₁ (L r) = laneCells (fun p => P₀ (σ p)) (fun p => P₁ (σ p)) r := by
  have hiff : 3 / 2 ≤ L r 0 ↔ 3 / 2 ≤ r 0 := by
    rw [hL]; exact (laneStretch_of_outside h0 hc).2.2
  by_cases h : 3 / 2 ≤ r 0
  · simp only [laneCells, hiff, if_pos h]
    rw [← h₁, ← h₁ (σ _)]
    congr 1
    funext i
    simp only [cubeClamp, Pi.sub_apply, hL, hσ]
    fin_cases i <;> simp [laneCorner]
    exacts [(laneStretch_eq h0 hc _).2.2.2, (laneStretch_eq h0 hc _).2.2.2]
  · simp only [laneCells, hiff, if_neg h]
    rw [← h₀, ← h₀ (σ _)]
    congr 1
    funext i
    fin_cases i <;> simp [cubeClamp, hL, hσ]
    exacts [(laneStretch_eq h0 hc _).2.2.1, (laneStretch_eq h0 hc _).2.2.1]

/-- The stretch of the lanes carries stretched parts of cells to the parts of the cells. -/
theorem laneMap_mem_lanePart (h0 : 0 ≤ c) (hc : c ≤ 1 / 8)
    (hσ : ∀ q i, σ q i = stretchCoord c (q i))
    (hL : ∀ r, L r = ![laneStretch c (r 0), laneStretch c (r 1), stretchCoord c (r 2)])
    {Q₀ Q₁ : Set (Fin 3 → ℝ)} (h₀ : ∀ p ∉ Q₀, p ∈ Icc (0 : Fin 3 → ℝ) 1)
    (h₁ : ∀ p ∉ Q₁, p ∈ Icc (0 : Fin 3 → ℝ) 1) (r : Fin 3 → ℝ) :
    L r ∈ lanePart Q₀ Q₁ ↔ r ∈ lanePart (σ ⁻¹' Q₀) (σ ⁻¹' Q₁) := by
  have hiff : 3 / 2 ≤ L r 0 ↔ 3 / 2 ≤ r 0 := by
    rw [hL]; exact (laneStretch_of_outside h0 hc).2.2
  have cell : ∀ (P : Set (Fin 3 → ℝ)) (p q : Fin 3 → ℝ), (∀ s ∉ P, s ∈ Icc (0 : Fin 3 → ℝ) 1) →
      (∀ i, q i ∈ Icc (0 : ℝ) 1 ∨ p i ∈ Icc (0 : ℝ) 1 → p i = q i) → (p ∈ P ↔ q ∈ P) :=
    fun P p q hP he => by
      by_cases hp : p ∈ P <;> by_cases hq : q ∈ P <;> simp only [hp, hq]
      · exact absurd (funext (fun i => he i (.inl ⟨(hP q hq).1 i, (hP q hq).2 i⟩)) ▸ hp) hq
      · exact absurd ((funext fun i => he i (.inr ⟨(hP p hp).1 i, (hP p hp).2 i⟩)).symm ▸ hq) hp
  have e₁ : L r - laneCorner ∈ Q₁ ↔ σ (r - laneCorner) ∈ Q₁ := cell _ _ _ h₁ fun i => by
    simp only [Pi.sub_apply, hL, hσ]
    fin_cases i <;> simp only [laneCorner, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val, sub_zero]
    exacts [(laneStretch_eq h0 hc _).2.1, (laneStretch_eq h0 hc _).2.1, fun _ => trivial]
  have e₀ : L r ∈ Q₀ ↔ σ r ∈ Q₀ := cell _ _ _ h₀ fun i => by
    simp only [hL, hσ]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val]
    exacts [(laneStretch_eq h0 hc _).1, (laneStretch_eq h0 hc _).1, fun _ => trivial]
  simp only [lanePart, mem_ofPred_eq, mem_preimage, ← not_le, hiff, e₀, e₁]

variable {D : DefectData.{u} 3} {M M' T T' N : DefectObj D} {f₁ : M ⟶ T} {f₂ : M' ⟶ T'}
  {w : T ⊗ T' ⟶ N} {ν ν₁ ν₂ : (Fin 3 → ℝ) → Mark D.Label} {F : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)}
  {P₁ P₂ G₁ G₂ : (Fin 3 → ℝ) → Mark D.Label} {Q₁ Q₂ : Set (Fin 3 → ℝ)}
  {π₁ : M.complex.Space → Fin 3 → ℝ} {π₂ : M'.complex.Space → Fin 3 → ℝ}
  {ψ : N.complex.Space → Fin 3 → ℝ}

/-- Normal forms in single cells put into two lanes make, after stretching the lanes, lanes of
these cells, and the frame still shows outside the cube what it showed. -/
theorem IsFrameNormal.fill_atoms
    {ψ₁ : T.complex.PictureIso cubeBoundary ν₁ fun q => [cubeOutward q]}
    {ψ₂ : T'.complex.PictureIso cubeBoundary ν₂ fun q => [cubeOutward q]}
    (hν₁ : IsTame cubeBoundary ν₁ (fun q => [cubeOutward q]) 1)
    (hs₁ : IsSteady cubeBoundary ν₁)
    (hν₂ : IsTame cubeBoundary ν₂ (fun q => [cubeOutward q]) 1)
    (hs₂ : IsSteady cubeBoundary ν₂) (h0 : 0 < c) (hc : c ≤ 1 / 8)
    (hσ : ∀ q i, σ q i = stretchCoord c (q i)) (hLA : IsAxisBox L)
    (hL : ∀ r, L r = ![laneStretch c (r 0), laneStretch c (r 1), stretchCoord c (r 2)])
    (hw : IsFrameNormal w ψ ν F 0 ![3, 3, 1] (laneCells P₂ P₁) (lanePart offCube offCube)
      (tensorPlace (fun x => (ψ₁.toHomeomorph x).1 + laneCorner) fun x => (ψ₂.toHomeomorph x).1))
    (h₁ : IsFrameNormal f₁ (fun x => (ψ₁.toHomeomorph x).1) ν₁ σ 0 1 G₁ Q₁ π₁)
    (e₁ : ∀ p ∈ offCube, G₁ (σ p) = P₁ p) (g₁ : ∀ p, G₁ (cubeClamp p) = G₁ p)
    (hQ₁ : ∀ p ∉ Q₁, p ∈ Icc (0 : Fin 3 → ℝ) 1) (hπ₁ : ∀ x, π₁ x ∈ Icc (0 : Fin 3 → ℝ) 1)
    (h₂ : IsFrameNormal f₂ (fun x => (ψ₂.toHomeomorph x).1) ν₂ σ 0 1 G₂ Q₂ π₂)
    (e₂ : ∀ p ∈ offCube, G₂ (σ p) = P₂ p) (g₂ : ∀ p, G₂ (cubeClamp p) = G₂ p)
    (hQ₂ : ∀ p ∉ Q₂, p ∈ Icc (0 : Fin 3 → ℝ) 1) (hπ₂ : ∀ x, π₂ x ∈ Icc (0 : Fin 3 → ℝ) 1) :
    IsFrameNormal ((f₁ ⊗ₘ f₂) ≫ w) ψ ν (F.trans L) 0 ![3, 3, 1] (laneCells G₂ G₁)
        (lanePart Q₂ Q₁) (tensorPlace (fun x => π₁ x + laneCorner) π₂) ∧
      ∀ p, F p ∈ lanePart offCube offCube →
        laneCells G₂ G₁ ((F.trans L) p) = laneCells P₂ P₁ (F p) := by
  have hfill := hw.fill_lanes hν₁ hs₁ hν₂ hs₂ h₁ e₁ hQ₁ h₂ e₂ hQ₂
  have hcells : ∀ r, laneCells G₂ G₁ (L r) = laneCells (fun p => G₂ (σ p)) (fun p => G₁ (σ p)) r :=
    laneCells_laneMap h0.le hc hσ hL g₂ g₁
  have hF : IsCellFrame (F.trans L) 0 ![3, 3, 1] := hw.frame.trans_planes (.of_axisBox hLA)
    (fun r i hr => by
      have hout := fun x : ℝ => laneStretch_of_outside (x := x) h0.le hc
      fin_cases i <;> simp [hL] at hr ⊢
      · linarith [(hout _).1 hr.le]
      · linarith [(hout _).1 hr.le]
      · simp only [stretchCoord]; grind)
    (fun r i hr => by
      have hout := fun x : ℝ => laneStretch_of_outside (x := x) h0.le hc
      fin_cases i <;> simp [hL] at hr ⊢
      · linarith [(hout _).2.1 hr.le]
      · linarith [(hout _).2.1 hr.le]
      · simp only [stretchCoord]; grind)
    fun i => by fin_cases i <;> norm_num
  refine ⟨?_, fun p hp => ?_⟩
  · convert hfill.map hF hcells (laneMap_mem_lanePart h0.le hc hσ hL hQ₂ hQ₁) using 1
    funext z
    rcases exists_tensor_point M M' z with ⟨x, hx⟩ | ⟨x, hx⟩
    · rw [tensorPlace_left x z hx, tensorPlace_left x z hx]
      funext i
      have e := congrFun (σ.apply_symm_apply (π₁ x)) i
      have hm : π₁ x i ∈ Icc (0 : ℝ) 1 := ⟨(hπ₁ x).1 i, (hπ₁ x).2 i⟩
      rw [hσ] at e
      simp only [Pi.add_apply, hL]
      rw [← e] at hm ⊢
      fin_cases i <;> simp only [laneCorner, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val, add_zero] at hm ⊢
      · have := (laneStretch_eq h0.le hc (σ.symm (π₁ x) 0 + 2)).2.1
          (.inl (by simpa using hm))
        simp at this; linarith
      · have := (laneStretch_eq h0.le hc (σ.symm (π₁ x) 1 + 2)).2.1
          (.inl (by simpa using hm))
        simp at this; linarith
    · rw [tensorPlace_right x z hx, tensorPlace_right x z hx]
      funext i
      have e := congrFun (σ.apply_symm_apply (π₂ x)) i
      have hm : π₂ x i ∈ Icc (0 : ℝ) 1 := ⟨(hπ₂ x).1 i, (hπ₂ x).2 i⟩
      rw [hσ] at e
      rw [← e] at hm ⊢
      fin_cases i <;> simp [hL] at hm ⊢
      · exact ((laneStretch_eq h0.le hc _).1 (.inl hm)).symm
      · exact ((laneStretch_eq h0.le hc _).1 (.inl hm)).symm
  · show laneCells G₂ G₁ (L (F p)) = _
    rw [hcells]
    rcases hp with ⟨h, hp⟩ | ⟨h, hp⟩
    · simp only [laneCells, if_pos h, e₁ _ hp]
    · simp only [laneCells, if_neg (not_le.2 h), e₂ _ hp]

end DefectTQFT

end
