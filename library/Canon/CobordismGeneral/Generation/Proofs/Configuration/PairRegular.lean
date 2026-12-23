import Canon.CobordismGeneral.Generation.Proofs.Configuration.PairGrid

/-!
# The regular boxes of a pair configuration over the cube

The standard cubic is critical over `(1, -1)` and `(-1, 1)` only, which lie neither over the lower
left nor over the upper right box of the last two directions.

## Main results

* `CobordismGeneral.Generation.deriv_pairProfile_ne_zero_of_regularBox`, over the faces which are
  `IsRegularBoxFace`.
-/

open CategoryTheory Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow CobordismLow.Sites
open CobordismLow.Local (Face Index vertexMap pairIndex boxVertices)

noncomputable section

namespace CobordismGeneral.Generation

variable {P : Type} [TopologicalSpace P] {j : ℕ} {d : Index (j + 2)}

/-- The vertices of a face below a box are those of the box. -/
theorem mem_of_le_box {G : Face 1 pairIndex} {u u' : Fin 4} {w w' : Fin 3} {h : u < u'}
    {h' : w < w'}
    (hG : G ≤ Local.embFace (q := Local.unitIndex) (boxVertices u u' h w w' h')
      (Function.Embedding.refl (Fin 1)) (Local.topFace 1 Local.unitIndex)) :
    (∀ x ∈ G.1 0, x = u ∨ x = u') ∧ ∀ y ∈ G.1 1, y = w ∨ y = w' := by
  constructor
  · intro x hx
    obtain ⟨(i : Fin 2), -, rfl⟩ := Finset.mem_map.1 (hG.1 0 hx)
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  · intro y hy
    obtain ⟨(i : Fin 2), -, rfl⟩ := Finset.mem_map.1 (hG.1 1 hy)
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- A face of the plane of a pair lies in one of the two regular boxes, the lower left or the upper
right one. -/
abbrev IsRegularBoxFace (G : Face 1 pairIndex) : Prop :=
  G ≤ Local.embFace (q := Local.unitIndex) (boxVertices 0 1 (by decide) 0 1 (by decide))
      (Function.Embedding.refl (Fin 1)) (Local.topFace 1 Local.unitIndex) ∨
    G ≤ Local.embFace (q := Local.unitIndex) (boxVertices 2 3 (by decide) 1 2 (by decide))
      (Function.Embedding.refl (Fin 1)) (Local.topFace 1 Local.unitIndex)

/-- **Over the regular boxes the axis has no critical point.** -/
theorem deriv_pairProfile_ne_zero_of_regularBox (z : Index.mk 1 (cubePairIndex j) ⟶ d)
    (hz : IsRegularBoxFace (lastFace j (Local.face z)))
    {s : P} {X : ℝ}
    (hX : X ∈ Ioo ((faceGrid (pairCubeGrid P j) z).lo (Fin.last j).castSucc 0 s)
      ((faceGrid (pairCubeGrid P j) z).hi (Fin.last j).castSucc (Fin.last _) s))
    (hμ : pairProfile 0 X ∈ Ioo ((faceGrid (pairCubeGrid P j) z).lo (Fin.last (j + 1)) 0 s)
      ((faceGrid (pairCubeGrid P j) z).hi (Fin.last (j + 1)) (Fin.last _) s)) :
    deriv (pairProfile 0) X ≠ 0 := fun hd ↦ by
  have hmem : ∀ i x, vertexMap z i x ∈ (Local.face z).1 i := fun i x ↦
    Finset.mem_image_of_mem _ (Finset.mem_univ x)
  obtain ⟨φ₀, h₀, g₀⟩ := exists_lastVertices (l := 1) (pairGrid P) j (Fin.last j).castSucc 0 rfl
  obtain ⟨φ₁, h₁, g₁⟩ := exists_lastVertices (l := 1) (pairGrid P) j (Fin.last (j + 1)) 1 rfl
  simp only [MovingGrid.reindex, pairCubeGrid, (h₀ _).1, (h₀ _).2, (h₁ _).1, (h₁ _).2] at hX hμ
  have a₀ := g₀ _ _ (hmem (Fin.last j).castSucc 0)
  have a₁ := g₀ _ _ (hmem (Fin.last j).castSucc (Fin.last _))
  have b₀ := g₁ _ _ (hmem (Fin.last (j + 1)) 0)
  have b₁ := g₁ _ _ (hmem (Fin.last (j + 1)) (Fin.last _))
  generalize φ₀ (vertexMap z (Fin.last j).castSucc 0) = u at hX a₀
  generalize φ₀ (vertexMap z (Fin.last j).castSucc (Fin.last _)) = v at hX a₁
  generalize φ₁ (vertexMap z (Fin.last (j + 1)) 0) = a at hμ b₀
  generalize φ₁ (vertexMap z (Fin.last (j + 1)) (Fin.last _)) = b at hμ b₁
  change X ∈ Ioo ((![-4, -5 / 8, -1 / 32, 3] : Fin 4 → ℝ) u)
    ((![-3, -3 / 8, -1 / 64, 4] : Fin 4 → ℝ) v) at hX
  change pairProfile 0 X ∈ Ioo ((![-3, 1 / 16, 2] : Fin 3 → ℝ) a)
    ((![-2, 1 / 8, 3] : Fin 3 → ℝ) b) at hμ
  rcases pairProfile_zero_critical hd with ⟨rfl, e⟩ | ⟨rfl, e⟩ <;> rw [e] at hμ
  · rcases hz with h | h
    · rcases (mem_of_le_box h).1 v a₁ with rfl | rfl <;> simp at hX <;> linarith [hX.2]
    · rcases (mem_of_le_box h).2 a b₀ with rfl | rfl <;> simp at hμ <;> linarith [hμ.1]
  · rcases hz with h | h
    · rcases (mem_of_le_box h).2 b b₁ with rfl | rfl <;> simp at hμ <;> linarith [hμ.2]
    · rcases (mem_of_le_box h).1 u a₀ with rfl | rfl <;> simp at hX <;> linarith [hX.1]

end CobordismGeneral.Generation
