import Canon.CobordismGeneral.Generation.Proofs.Cap.CornerPath
import Canon.CobordismGeneral.Generation.Proofs.Models.Pair

/-!
# The boundary of the corner has no critical points

Over the faces of the boundary of the corner, with the ends of the cube, no critical point of the
standard cubic lies on the axis over the box, so the configuration of the indices zero and one
has no critical points there, at every framing.

## Main results

* `CobordismGeneral.Generation.deriv_pairProfile_ne_zero_of_mem_cubeCornerBoundary`.
* `CobordismGeneral.Generation.pairFamilies_mem_filtration_zero_of_corner`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow
open CobordismLow.Local (Index vertexMap part)
open CobordismLow.Sites (pairGrid pairProfile pairProfile_zero_critical singReading)

noncomputable section

namespace CobordismGeneral.Generation

variable {j : ℕ} {d : Index (j + 2)}

/-- **On the boundary of the corner no critical point of the axis lies over the box.** -/
theorem deriv_pairProfile_ne_zero_of_mem_cubeCornerBoundary {P : Type} [TopologicalSpace P]
    (z : Index.mk 1 (cubePairIndex j) ⟶ d) (hz : Local.face z ∈ cubeCornerBoundary j)
    (hl : (0 : Fin 1) ∈ (Local.face z).2) {s : P} {X : ℝ}
    (hlow : ∀ i : Fin (j + 2), (i : ℕ) < j →
      (0 : ℝ) ∈ Ioo ((faceGrid (pairCubeGrid P j) z).lo i 0 s)
        ((faceGrid (pairCubeGrid P j) z).hi i (Fin.last _) s))
    (hX : X ∈ Ioo ((faceGrid (pairCubeGrid P j) z).lo (Fin.last j).castSucc 0 s)
      ((faceGrid (pairCubeGrid P j) z).hi (Fin.last j).castSucc (Fin.last _) s))
    (hμ : pairProfile 0 X ∈ Ioo ((faceGrid (pairCubeGrid P j) z).lo (Fin.last (j + 1)) 0 s)
      ((faceGrid (pairCubeGrid P j) z).hi (Fin.last (j + 1)) (Fin.last _) s)) :
    deriv (pairProfile 0) X ≠ 0 := fun hd ↦ by
  rcases hz.2 with hG | hends
  swap
  · obtain ⟨i, hi, h⟩ := exists_zero_notMem_of_mem_cubeEnds (pairGrid P) z hends s
    exact h (hlow i hi)
  have hmem : ∀ i x, vertexMap z i x ∈ (Local.face z).1 i := fun i x ↦
    Finset.mem_image_of_mem _ (Finset.mem_univ x)
  obtain ⟨φ₀, h₀, g₀⟩ := exists_lastVertices (l := 1) (pairGrid P) j (Fin.last j).castSucc 0 rfl
  obtain ⟨φ₁, h₁, g₁⟩ := exists_lastVertices (l := 1) (pairGrid P) j (Fin.last (j + 1)) 1 rfl
  simp only [MovingGrid.reindex, pairCubeGrid, (h₀ _).1, (h₀ _).2, (h₁ _).1, (h₁ _).2] at hX hμ
  have ha₀ := g₀ _ _ (hmem (Fin.last j).castSucc 0)
  have hb₀ := g₀ _ _ (hmem (Fin.last j).castSucc (Fin.last _))
  have ha₁ := g₁ _ _ (hmem (Fin.last (j + 1)) 0)
  have hb₁ := g₁ _ _ (hmem (Fin.last (j + 1)) (Fin.last _))
  obtain ⟨⟨⟨hsub, hsub'⟩, hno⟩, hsq⟩ := hG
  have hl' : (0 : Fin 1) ∈ (lastFace j (Local.face z)).2 := by rwa [lastFace_snd]
  generalize φ₀ (vertexMap z (Fin.last j).castSucc 0) = a at hX ha₀
  generalize φ₀ (vertexMap z (Fin.last j).castSucc (Fin.last _)) = b at hX hb₀
  generalize φ₁ (vertexMap z (Fin.last (j + 1)) 0) = a' at hμ ha₁
  generalize φ₁ (vertexMap z (Fin.last (j + 1)) (Fin.last _)) = b' at hμ hb₁
  change Fin 4 at a b
  change Fin 3 at a' b'
  replace hX : X ∈ Ioo ((![-4, -5 / 8, -1 / 32, 3] : Fin 4 → ℝ) a)
    ((![-3, -3 / 8, -1 / 64, 4] : Fin 4 → ℝ) b) := hX
  replace hμ : pairProfile 0 X ∈ Ioo ((![-3, 1 / 16, 2] : Fin 3 → ℝ) a')
    ((![-2, 1 / 8, 3] : Fin 3 → ℝ) b') := hμ
  have ha : 1 ≤ a := (by decide : ∀ x ∈ ({1, 2, 3} : Finset (Fin 4)), 1 ≤ x) a (hsub ha₀)
  rcases pairProfile_zero_critical hd with ⟨rfl, e⟩ | ⟨rfl, -⟩
  · rw [e] at hμ
    obtain rfl : b = 3 := by
      fin_cases b <;> first | rfl | (simp at hX; linarith [hX.2])
    obtain rfl : a' = 0 := by
      fin_cases a' <;> first | rfl | (simp at hμ; linarith [hμ.1])
    obtain rfl : b' = 1 := by
      rcases (by decide : ∀ x ∈ ({0, 1} : Finset (Fin 3)), x = 0 ∨ x = 1) b' (hsub' hb₁)
        with rfl | rfl
      · simp at hμ
      · rfl
    rcases (by decide : ∀ x : Fin 4, 1 ≤ x → x = 1 ∨ x = 2 ∨ x = 3) a ha with rfl | rfl | rfl
    · exact hsq ⟨hl', Finset.insert_subset ha₀ (Finset.singleton_subset_iff.2 hb₀),
        Finset.insert_subset ha₁ (Finset.singleton_subset_iff.2 hb₁)⟩
    · exact hno ⟨hl', Finset.singleton_subset_iff.2 ha₀, Finset.singleton_subset_iff.2 ha₁⟩
    · simp at hX
  · fin_cases a <;> simp at hX ha <;> linarith [hX.1]

/-- **The configuration of indices zero and one has no critical points over the boundary of the
corner.** -/
theorem pairFamilies_mem_filtration_zero_of_corner {l : SimplexCategoryᵒᵖ}
    (y : (((part (cubeRegion j)).toDiagram ⋙
      tensorRight (framingSimplices 1 (j + 2))).obj d).obj l)
    (hy : Local.face (y.1.1 : Index.mk 1 (cubePairIndex j) ⟶ d) ∈ cubeCornerBoundary j) :
    (filtration (j + 1) 0).Mem (((pairFamilies j 0 (by omega)).app d).app l y) :=
  IsProfileModel.hasCriticalPointsIn_of_axis_zero (pairFraming j 0)
    ((isBirthModel_pairFamilies j 0 y.1).isProfileModel_standardFrame (pairFraming j 0)
      le_rfl (by omega))
    (IsSmoothAlongFibres.of_contDiff (by unfold pairProfile; fun_prop)) ((singReading _).read y.2)
    fun ho _ _ hlow hX hμ hd _ _ _ ↦ absurd hd
      (deriv_pairProfile_ne_zero_of_mem_cubeCornerBoundary y.1.1 hy ((isSome_colour_iff _).1 ho)
        hlow hX hμ)

end CobordismGeneral.Generation
