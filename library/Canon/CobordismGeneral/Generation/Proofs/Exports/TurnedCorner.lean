import Canon.CobordismGeneral.Generation.Proofs.Configuration.CubeCorner
import Canon.CobordismGeneral.Generation.Proofs.Configuration.PairGrid
import Canon.CobordismGeneral.Generation.Proofs.Exports.TurnedMap

/-!
# The corner of a pair of indices zero and one, turned round

The turning moves the intervals of the pair in the direction before the last, so that on all
faces of the corner over the cube they are those of turned corners.  This gives a map of the
corner into the bordisms of index zero for every turning.

## Main definitions

* `CobordismGeneral.Generation.turnedGrid`, `turnedCornerMap`.

## Main results

* `CobordismGeneral.Generation.isTurnedFace_cubeCorner`: the faces of the corner.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Canon Canon.Bordism CobordismLow
open CobordismLow.Local (Index part pairIndex pairCorner vertexMap)
open CobordismLow.Sites (pairGrid pairProfile)
open CobordismLow.Opens (fieldBord)
open scoped unitInterval

noncomputable section

namespace CobordismGeneral.Generation

variable {P : Type} [TopologicalSpace P] (c : C(P, ℝ)) (hc : ∀ s, c s ∈ Icc (-1 : ℝ) 1)

/-- The intervals of the pair with those of the direction before the last turned. -/
def turnedGrid : MovingGrid P fun r ↦ (pairIndex r).len where
  lo := Fin.cases (fun v : Fin 4 ↦ ⟨fun s ↦ turnedLo (c s) v, by
      fin_cases v <;> simp [turnedLo] <;> fun_prop⟩)
    fun r ↦ (pairGrid P).lo r.succ
  hi := Fin.cases (fun v : Fin 4 ↦ ⟨fun s ↦ turnedHi (c s) v, by
      fin_cases v <;> simp [turnedHi] <;> fun_prop⟩)
    fun r ↦ (pairGrid P).hi r.succ
  lo_lt_hi := Fin.cases (fun v s ↦ turnedLo_lt_turnedHi (hc s).1 (hc s).2 v)
    fun r ↦ (pairGrid P).lo_lt_hi r.succ
  monotone_lo := Fin.cases (fun s ↦ monotone_turnedLo (hc s).1 (hc s).2)
    fun r ↦ (pairGrid P).monotone_lo r.succ
  monotone_hi := Fin.cases (fun s ↦ monotone_turnedHi (hc s).1 (hc s).2)
    fun r ↦ (pairGrid P).monotone_hi r.succ

variable (j : ℕ)

/-- **The faces of the corner are those of turned corners.** -/
theorem isTurnedFace_cubeCorner {d : Index (j + 2)} (z : Index.mk 1 (cubePairIndex j) ⟶ d)
    (hz : Local.face z ∈ cubeCorner j) :
    IsTurnedFace (faceGrid (prefixGrid (turnedGrid c hc) j) z) c (colour z) where
  mem_turn := hc
  untimed _ r hr i s h := by
    obtain ⟨h₁, h₂⟩ := h
    simp only [MovingGrid.reindex] at h₁ h₂
    rcases prefixGrid_outside (turnedGrid c hc) j r hr (vertexMap z r i) s with h' | h' <;>
      linarith
  exists_vertices hs := by
    obtain ⟨φ₀, h₀, g₀⟩ :=
      exists_lastVertices (l := 1) (turnedGrid c hc) j (Fin.last j).castSucc 0 rfl
    obtain ⟨φ₁, h₁, g₁⟩ :=
      exists_lastVertices (l := 1) (turnedGrid c hc) j (Fin.last (j + 1)) 1 rfl
    have hmem : ∀ r x, vertexMap z r x ∈ (Local.face z).1 r := fun r x ↦
      Finset.mem_image_of_mem _ (Finset.mem_univ x)
    have hl : (0 : Fin 1) ∈ (lastFace j (Local.face z)).2 := by
      rw [lastFace_snd]
      exact (isSome_colour_iff z).1 hs
    obtain ⟨⟨hA, hB⟩, hav⟩ := (mem_cubeFaces.1 hz : lastFace j (Local.face z) ∈ pairCorner)
    refine ⟨fun i ↦ φ₀ (vertexMap z _ i), fun l ↦ φ₁ (vertexMap z _ l), fun i s ↦ ?_,
      fun l s ↦ ?_, fun i ↦ ?_, fun l ↦ ?_, fun i l h2 ↦ ?_⟩
    · exact ⟨congrArg (fun f : C(P, ℝ) ↦ f s) (h₀ _).1,
        congrArg (fun f : C(P, ℝ) ↦ f s) (h₀ _).2⟩
    · exact ⟨congrArg (fun f : C(P, ℝ) ↦ f s) (h₁ _).1,
        congrArg (fun f : C(P, ℝ) ↦ f s) (h₁ _).2⟩
    · exact (by decide : ∀ a : Fin 4, a ∈ ({1, 2, 3} : Finset (Fin 4)) → a ≠ 0) _
        (hA (g₀ _ _ (hmem _ i)))
    · exact (by decide : ∀ b : Fin 3, b ∈ ({0, 1} : Finset (Fin 3)) → b ≠ 2) _
        (hB (g₁ _ _ (hmem _ l)))
    · refine ((by decide : ∀ b : Fin 3, b ∈ ({0, 1} : Finset (Fin 3)) → b = 0 ∨ b = 1) _
        (hB (g₁ _ _ (hmem _ l)))).resolve_left fun h0 ↦ hav ⟨hl, ?_, ?_⟩
      · exact Finset.singleton_subset_iff.2 (h2 ▸ g₀ _ _ (hmem _ i))
      · exact Finset.singleton_subset_iff.2 (h0 ▸ g₁ _ _ (hmem _ l))

variable [T2Space P] (B : C(P, FramingSpace 1 (j + 2)))
  {S : SSet.{0}} (Rd : DimensionOne.SimplexReading S P)

/-- **The corner turned round**, in the bordisms of index zero. -/
def turnedCornerMap :
    (part (cubeCorner j)).toDiagram ⋙ tensorRight S ⟶ (filtration (j + 1) 1).toDiagram :=
  turnedMap (D := prefixGrid (turnedGrid c hc) j) B c (part (cubeCorner j)).ι
    (fun x ↦ isTurnedFace_cubeCorner c hc j x.1 x.2) Rd

end CobordismGeneral.Generation
