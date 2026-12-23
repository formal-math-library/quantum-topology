import Canon.CobordismGeneral.Generation.Proofs.Configuration.CubeCorner
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.CapSides

/-!
# The top of the corner of a pair in any dimension

The faces of the corner of a pair, times the cube, lie on top, at the level one of the last
direction, or below.  The vertices of those on top are read from a cut edge times the cube.  A
labelled face on top of a face of the boundary not on top is at an end: in some direction before
the last it has only an extreme vertex.

## Main definitions

* `CobordismGeneral.Values.cubeCutIndex`, `cubeClip`: the cut edge times the cube, and reading it.
* `CobordismGeneral.Values.unlabel`: forgetting the label.
* `CobordismGeneral.Values.IsTopFace`, `IsEndFace`: the two kinds of faces.

## Main results

* `CobordismGeneral.Values.isEndFace_of_not_isTopFace`: faces on top of lower ones are at an end.
-/

open CategoryTheory Opposite Set HigherCat
open CobordismLow (Local.Index Local.Face)
open CobordismLow.Local (pairIndex face pairCorner cornerBoundary)
open CobordismGeneral.Generation (prefixIndex lastFace cubePairIndex cubeEnds cubeCornerBoundary)

noncomputable section

namespace CobordismGeneral.Values

variable {j : ℕ}

/-- The index of a cut edge times the cube. -/
abbrev cubeCutIndex (j : ℕ) : Fin (j + 2) → SimplexCategory :=
  prefixIndex j CobordismLow.Slices.cutEdgeIndex

/-- A map in the last two directions, extended by identities along the cube. -/
def prefixMap {p q : Fin 2 → SimplexCategory} (f : ∀ i, p i ⟶ q i) :
    (j : ℕ) → ∀ i, prefixIndex j p i ⟶ prefixIndex j q i
  | 0 => f
  | j + 1 => Fin.cases (𝟙 _) (prefixMap f j)

/-- The vertices of the configuration sent to the nearest of those on top. -/
def cubeClip (j : ℕ) :
    Local.Index.mk 1 (cubeCutIndex j) ⟶ Local.Index.mk 1 (cubePairIndex j) :=
  (𝟙 _, Quiver.Hom.op fun i ↦ prefixMap (fun i ↦ CobordismLow.Slices.clipTop.2.unop i) j i)

/-- Forgetting the one label at an index. -/
def unlabel {N : ℕ} (k : Fin N → SimplexCategory) : Local.Index.mk 1 k ⟶ Local.Index.mk 1 k :=
  (CobordismLow.Semiadditive.zeroMap _ _, 𝟙 _)

/-- Forgetting the label changes nothing without the label. -/
theorem unlabel_comp {N : ℕ} {k : Fin N → SimplexCategory} {d : Local.Index N}
    {y : Local.Index.mk 1 k ⟶ d} (h : (0 : Fin 1) ∉ (face y).2) : unlabel k ≫ y = y :=
  Prod.ext ((CobordismLow.Semiadditive.zeroMap_comp _).trans
    ((CobordismLow.Semiadditive.valuesEquiv _ _).injective (funext fun β ↦ by
      obtain rfl : β = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact (not_not.1 (mt CobordismLow.Local.mem_labels.2 h)).symm))) (Category.id_comp _)

/-- A face on top: at the level one of the last direction. -/
def IsTopFace (j : ℕ) (G : Local.Face 1 (cubePairIndex j)) : Prop :=
  ∀ w ∈ (lastFace j G).1 1, (w : Fin 3) = 1

/-- A face at an end: in some direction before the last it has one extreme vertex alone. -/
def IsEndFace : (j : ℕ) → Local.Face 1 (cubePairIndex j) → Prop
  | 0, G => G.1 0 ⊆ ({1} : Finset (Fin 4)) ∨ G.1 0 ⊆ ({3} : Finset (Fin 4))
  | j + 1, G => G.1 0 ⊆ ({0} : Finset (Fin 2)) ∨ G.1 0 ⊆ ({1} : Finset (Fin 2)) ∨
      IsEndFace j (fun i ↦ G.1 i.succ, G.2)

/-- Faces of faces at an end are at an end. -/
theorem IsEndFace.mono : ∀ {j : ℕ} {G H : Local.Face 1 (cubePairIndex j)}, G ≤ H →
    IsEndFace j H → IsEndFace j G
  | 0, _, _, hle, h => h.imp (hle.1 0).trans (hle.1 0).trans
  | _ + 1, _, _, hle, h => h.imp (hle.1 0).trans (Or.imp (hle.1 0).trans
      (IsEndFace.mono (Prod.le_def.2 ⟨fun i ↦ hle.1 i.succ, hle.2⟩)))

/-- A face with one outer vertex in the direction of the cut is at an end. -/
theorem isEndFace_of_lastFace : ∀ {j : ℕ} {G : Local.Face 1 (cubePairIndex j)},
    (lastFace j G).1 0 ⊆ ({1} : Finset (Fin 4)) ∨ (lastFace j G).1 0 ⊆ ({3} : Finset (Fin 4)) →
    IsEndFace j G
  | 0, _, h => h
  | _ + 1, _, h => Or.inr (Or.inr (isEndFace_of_lastFace h))

/-- A face which misses an end of the cube is at an end. -/
theorem isEndFace_of_mem_cubeEnds : ∀ {j : ℕ} {G : Local.Face 1 (cubePairIndex j)},
    G ∈ cubeEnds j pairIndex → IsEndFace j G
  | 0, _, h => h.elim
  | j + 1, G, h => by
    rcases h with h | h
    · rw [not_and_or] at h
      rcases h with h | h
      · refine Or.inr (Or.inl fun x hx ↦ ?_)
        exact Finset.mem_singleton.2 ((by decide : ∀ x : Fin 2, x ≠ 0 → x = 1) x
          fun e ↦ h (e ▸ hx))
      · refine Or.inl fun x hx ↦ ?_
        exact Finset.mem_singleton.2 ((by decide : ∀ x : Fin 2, x ≠ 1 → x = 0) x
          fun e ↦ h (e ▸ hx))
    · exact Or.inr (Or.inr (isEndFace_of_mem_cubeEnds h))

/-- A face with a vertex in every direction has one in the last two. -/
theorem lastFace_nonempty {p : Fin 2 → SimplexCategory} : ∀ {j : ℕ}
    {G : Local.Face 1 (prefixIndex j p)}, (∀ i, (G.1 i).Nonempty) →
    ∀ i, ((lastFace j G).1 i).Nonempty
  | 0, _, h => h
  | j + 1, G, h => lastFace_nonempty (j := j) (G := (fun i ↦ G.1 i.succ, G.2)) fun i ↦ h i.succ

variable {d d' : Local.Index (j + 2)} {z : Local.Index.mk 1 (cubePairIndex j) ⟶ d}

/-- Faces of faces on top are on top. -/
theorem IsTopFace.comp (h : IsTopFace j (face z)) (g : d ⟶ d') : IsTopFace j (face (z ≫ g)) :=
  fun w hw ↦ h w ((Generation.lastFace_mono j (CobordismLow.Local.face_comp_le z g)).1 1 hw)

/-- **Labelled faces on top of faces of the boundary below are at an end.** -/
theorem isEndFace_of_not_isTopFace (hz : face z ∈ cubeCornerBoundary j)
    (hnot : ¬ IsTopFace j (face z)) (g : d ⟶ d') (h : IsTopFace j (face (z ≫ g)))
    (hl : (0 : Fin 1) ∈ (face (z ≫ g)).2) : IsEndFace j (face (z ≫ g)) := by
  refine IsEndFace.mono (CobordismLow.Local.face_comp_le z g) ?_
  have hl' : (0 : Fin 1) ∈ (lastFace j (face z)).2 := by
    rw [Generation.lastFace_snd]
    exact (CobordismLow.Local.face_comp_le z g).2 hl
  obtain ⟨⟨⟨hrow, hlev⟩, ha⟩, hb⟩ := hz
  rcases hb with hb | hb
  · simp only [IsTopFace, not_forall] at hnot
    obtain ⟨w, hw, hne⟩ := hnot
    have hzero : (0 : Fin 3) ∈ (lastFace j (face z)).1 1 := by
      rcases Finset.mem_insert.1 (hlev hw) with e | e
      · exact e ▸ hw
      · exact absurd (Finset.mem_singleton.1 e) hne
    have hone : (1 : Fin 3) ∈ (lastFace j (face z)).1 1 := by
      obtain ⟨v, hv⟩ := lastFace_nonempty (CobordismLow.Local.face_nonempty (z ≫ g)) 1
      exact h v hv ▸ (Generation.lastFace_mono j (CobordismLow.Local.face_comp_le z g)).1 1 hv
    have h2 : (2 : Fin 4) ∉ (lastFace j (face z)).1 0 := fun hc ↦
      ha ⟨hl', Finset.singleton_subset_iff.2 hc, Finset.singleton_subset_iff.2 hzero⟩
    have three : ∀ x : Fin 4, x ∈ ({1, 2, 3} : Finset (Fin 4)) → x = 1 ∨ x = 2 ∨ x = 3 := by decide
    refine isEndFace_of_lastFace ?_
    by_cases h3 : (3 : Fin 4) ∈ (lastFace j (face z)).1 0
    · refine Or.inr fun x hx ↦ Finset.mem_singleton.2 ?_
      rcases three x (hrow hx) with rfl | rfl | rfl
      · exact absurd ⟨hl', Finset.insert_subset hx (Finset.singleton_subset_iff.2 h3),
          Finset.insert_subset hzero (Finset.singleton_subset_iff.2 hone)⟩ hb.2
      exacts [absurd hx h2, rfl]
    · refine Or.inl fun x hx ↦ Finset.mem_singleton.2 ?_
      rcases three x (hrow hx) with rfl | rfl | rfl
      exacts [rfl, absurd hx h2, absurd hx h3]
  · exact isEndFace_of_mem_cubeEnds hb

end CobordismGeneral.Values
