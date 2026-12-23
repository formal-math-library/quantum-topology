import Canon.CobordismProgram.Wall.Proofs.Values.CapAttach
import Canon.CobordismProgram.Wall.Proofs.Values.Cones
import Canon.CobordismProgram.Wall.Proofs.Values.OuterFaces

/-!
# Extending over an outer cell

The faces of an outer cell other than the two that contain all the upper levels over a long
interval, with a universal cap in the corner and invertible regular boxes, extend uniquely to
the cell.  One upper level is removed by the extension of a pair from its long box, several by
the Segal condition, and the cones over the first one assemble these steps.

## Main definitions

* `CobordismProgram.Walls.pairInner`, `innerClasses`: the data of a pair below the upper level
  and its chosen components.
* `CobordismProgram.Walls.levelVertices`, `outerClasses`: the pairs in an outer cell and the
  components where all are chosen.

## Main results

* `CobordismProgram.Walls.extendsOver_outerRegion`: the step that removes a turn, for any number
  of levels.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge CobordismLow
open CobordismLow.DimensionTwo.DualPart
open Canon (mapSpace)

noncomputable section

namespace CobordismProgram.Walls

/-! ### The pair -/

/-- The data of a pair below the upper level: no long interval at the top. -/
def pairInner : LowerSet (Local.Face 1 Local.pairIndex) :=
  Local.pairRegion ⊓
    Local.avoiding (k := Local.pairIndex) ({0, 2} : Finset (Fin 4)) ({2} : Finset (Fin 3)) ⊓
    Local.avoiding (k := Local.pairIndex) ({0, 3} : Finset (Fin 4)) ({2} : Finset (Fin 3))

/-- The faces of a pair, by their cuts and levels. -/
theorem mem_pairRegion_iff {G : Local.Face 1 Local.pairIndex} :
    G ∈ Local.pairRegion ↔ (0 ∈ G.2 →
      ((2 : Fin 4) ∈ G.1 0 → (0 : Fin 3) ∈ G.1 1 → ∀ x ∈ (G.1 1 : Finset (Fin 3)), x = 0) ∧
      ((1 : Fin 4) ∈ G.1 0 → ∀ x ∈ (G.1 1 : Finset (Fin 3)), 2 ≤ x.val →
        ∀ y ∈ (G.1 1 : Finset (Fin 3)), y = x)) := by
  have key₂ : ∀ b : Finset (Fin 3),
      (¬({0, 1} : Finset (Fin 3)) ⊆ b ∧ ¬({0, 2} : Finset (Fin 3)) ⊆ b) ↔
        ((0 : Fin 3) ∈ b → ∀ x ∈ b, x = 0) := by decide
  have key₁ : ∀ b : Finset (Fin 3),
      (¬({1, 2} : Finset (Fin 3)) ⊆ b ∧ ¬({0, 2} : Finset (Fin 3)) ⊆ b) ↔
        ∀ x ∈ b, 2 ≤ x.val → ∀ y ∈ b, y = x := by decide
  refine ⟨fun ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ hl ↦
      ⟨fun e2 ↦ (key₂ _).1 ⟨fun e ↦ h₁ ⟨hl, Finset.singleton_subset_iff.2 e2, e⟩,
          fun e ↦ h₂ ⟨hl, Finset.singleton_subset_iff.2 e2, e⟩⟩,
        fun e1 ↦ (key₁ _).1 ⟨fun e ↦ h₃ ⟨hl, Finset.singleton_subset_iff.2 e1, e⟩,
          fun e ↦ h₄ ⟨hl, Finset.singleton_subset_iff.2 e1, e⟩⟩⟩, fun h ↦ ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩⟩
  · exact fun e ↦ ((key₂ _).2 ((h e.1).1 (Finset.singleton_subset_iff.1 e.2.1))).1 e.2.2
  · exact fun e ↦ ((key₂ _).2 ((h e.1).1 (Finset.singleton_subset_iff.1 e.2.1))).2 e.2.2
  · exact fun e ↦ ((key₁ _).2 ((h e.1).2 (Finset.singleton_subset_iff.1 e.2.1))).1 e.2.2
  · exact fun e ↦ ((key₁ _).2 ((h e.1).2 (Finset.singleton_subset_iff.1 e.2.1))).2 e.2.2

/-- The faces below the upper level. -/
theorem mem_pairInner_iff {G : Local.Face 1 Local.pairIndex} :
    G ∈ pairInner ↔ G ∈ Local.pairRegion ∧ (0 ∈ G.2 → (0 : Fin 4) ∈ G.1 0 →
      ((2 : Fin 4) ∈ G.1 0 ∨ (3 : Fin 4) ∈ G.1 0) → (2 : Fin 3) ∉ G.1 1) := by
  have key : ∀ (a : Finset (Fin 4)) (b : Finset (Fin 3)),
      (¬(({0, 2} : Finset (Fin 4)) ⊆ a ∧ ({2} : Finset (Fin 3)) ⊆ b) ∧
        ¬(({0, 3} : Finset (Fin 4)) ⊆ a ∧ ({2} : Finset (Fin 3)) ⊆ b)) ↔
      ((0 : Fin 4) ∈ a → ((2 : Fin 4) ∈ a ∨ (3 : Fin 4) ∈ a) → (2 : Fin 3) ∉ b) := by decide
  exact ⟨fun ⟨⟨h, h₁⟩, h₂⟩ ↦ ⟨h, fun hl ↦ (key _ _).1 ⟨fun e ↦ h₁ ⟨hl, e⟩, fun e ↦ h₂ ⟨hl, e⟩⟩⟩,
    fun ⟨h, h'⟩ ↦ ⟨⟨h, fun e ↦ ((key _ _).2 (h' e.1)).1 e.2⟩,
      fun e ↦ ((key _ _).2 (h' e.1)).2 e.2⟩⟩

/-- The faces of the long box and the old data. -/
theorem mem_pairLong_iff {G : Local.Face 1 Local.pairIndex} :
    G ∈ Local.pairLong ↔ G ∈ Local.pairRegion ∧ (0 ∈ G.2 → (0 : Fin 4) ∈ G.1 0 →
      ((2 : Fin 4) ∈ G.1 0 ∨ (3 : Fin 4) ∈ G.1 0) →
        ¬((1 : Fin 3) ∈ G.1 1 ∧ (2 : Fin 3) ∈ G.1 1)) := by
  have key : ∀ (a : Finset (Fin 4)) (b : Finset (Fin 3)),
      (¬(({0, 3} : Finset (Fin 4)) ⊆ a ∧ ({1, 2} : Finset (Fin 3)) ⊆ b) ∧
        ¬(({0, 2} : Finset (Fin 4)) ⊆ a ∧ ({1, 2} : Finset (Fin 3)) ⊆ b)) ↔
      ((0 : Fin 4) ∈ a → ((2 : Fin 4) ∈ a ∨ (3 : Fin 4) ∈ a) →
        ¬((1 : Fin 3) ∈ b ∧ (2 : Fin 3) ∈ b)) := by decide
  exact ⟨fun ⟨⟨h, h₁⟩, h₂⟩ ↦ ⟨h, fun hl ↦ (key _ _).1 ⟨fun e ↦ h₁ ⟨hl, e⟩, fun e ↦ h₂ ⟨hl, e⟩⟩⟩,
    fun ⟨h, h'⟩ ↦ ⟨⟨h, fun e ↦ ((key _ _).2 (h' e.1)).1 e.2⟩,
      fun e ↦ ((key _ _).2 (h' e.1)).2 e.2⟩⟩

/-- The data below the upper level are old. -/
theorem pairInner_le_old : pairInner ≤ Local.pairOld := fun _ ⟨⟨h, h₁⟩, h₂⟩ ↦ by
  refine ⟨⟨⟨h, fun e ↦ h₂ ⟨e.1, e.2.1, ?_⟩⟩, fun e ↦ h₂ ⟨e.1, e.2.1, ?_⟩⟩,
    fun e ↦ h₁ ⟨e.1, e.2.1, ?_⟩⟩ <;>
  exact Finset.singleton_subset_iff.2
    (e.2.2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self (2 : Fin 3))))

/-- The corner is below the upper level. -/
theorem pairCorner_le_inner : Local.pairCorner ≤ pairInner := fun _ hG ↦ by
  refine ⟨⟨(Local.pairCorner_le_old.trans (Local.pairOld_le.trans Local.pairCell_le)) hG,
    fun e ↦ ?_⟩, fun e ↦ ?_⟩ <;>
  exact absurd (hG.1.2 (e.2.2 (Finset.mem_singleton_self (2 : Fin 3))))
    (by decide : (2 : Fin 3) ∉ ({0, 1} : Finset (Fin 3)))

/-- A box of a pair with two cuts away from the first is below the upper level. -/
theorem pairFace_mem_inner {α : ⦋1⦌ ⟶ ⦋3⦌} {β : ⦋1⦌ ⟶ ⦋2⦌}
    (h : Local.face (d := Local.Index.mk 1 (cellIndex 1 1)) (pairFace α β) ∈ Local.pairRegion)
    (h' : (∀ q, α.toOrderHom q ≠ 0) ∨ ∀ q, β.toOrderHom q ≠ 2) :
    Local.face (d := Local.Index.mk 1 (cellIndex 1 1)) (pairFace α β) ∈ pairInner :=
  mem_pairInner_iff.2 ⟨h, fun _ h0 _ h2 ↦ by
    obtain ⟨q, -, hq⟩ := Finset.mem_image.1 h0
    obtain ⟨q', -, hq'⟩ := Finset.mem_image.1 h2
    rcases h' with h' | h'
    exacts [h' q hq, h' q' hq']⟩

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- The components below the upper level with a universal cap in the corner and invertible
regular boxes. -/
def innerClasses (hC : IsSymmetricMonoidalComplete C) :
    Set (SSet.π₀ (mapSpace (Local.part pairInner).toDiagram (Local.model C))) :=
  Local.classesOver (Local.Sub.homOfLE (Local.part_mono pairCorner_le_inner))
      (Local.capClasses hC) ∩
    {z | ∀ o, SSet.π₀.mk o = z →
      (HoArrow.ofEdge (cellValue o (SimplexCategory.mkOfLe (n := 3) 0 1 (by decide))
        (SimplexCategory.δ (2 : Fin 3)) (pairFace_mem_inner (pairFace_mem (by decide) (by decide))
          (Or.inr (by decide))))).IsIso ∧
      (HoArrow.ofEdge (cellValue o (SimplexCategory.mkOfLe (n := 3) 2 3 (by decide))
        (SimplexCategory.δ (0 : Fin 3)) (pairFace_mem_inner (pairFace_mem (by decide) (by decide))
          (Or.inl (by decide))))).IsIso}

/-- Old data chosen below the upper level are chosen. -/
theorem classesOver_inner_subset (hC : IsSymmetricMonoidalComplete C) :
    Local.classesOver (Local.Sub.homOfLE (Local.part_mono pairInner_le_old)) (innerClasses hC) ⊆
      Local.classesOver (Local.Sub.homOfLE (Local.part_mono Local.pairCorner_le_old))
        (Local.capClasses hC) ∩ Local.regularClasses C := by
  intro z hz
  refine ⟨?_, fun o ho ↦ ?_⟩
  · have h := hz.1
    rwa [← Set.mem_preimage, ← Local.classesOver, ← Local.classesOver_comp,
      Local.Sub.homOfLE_comp] at h
  · exact hz.2 ((mapSpace.precomp (Local.Sub.homOfLE (Local.part_mono pairInner_le_old))
      (Local.model C)).app _ o) (by rw [← ho, SSet.mapπ₀_mk])

/-! ### The pairs in a cell -/

variable {c : ℕ}

/-- The levels of the pair at an upper level. -/
def levelVertices (j : Fin c) (i : Fin 2) :
    Fin ((Local.pairIndex i).len + 1) ↪o Fin ((outerIndex c i).len + 1) :=
  match i with
  | 0 => (OrderIso.refl (Fin 4)).toOrderEmbedding
  | 1 => OrderEmbedding.ofStrictMono (β := Fin (c + 2))
      (![0, 1, j.succ.succ] : Fin 3 → Fin (c + 2)) fun a b h ↦ by
        fin_cases a <;> fin_cases b <;>
          first
            | exact absurd h (by decide)
            | simp [Fin.lt_def]

/-- A face of the pair at an upper level, in the cell. -/
abbrev levelFace (j : Fin c) (G : Local.Face 1 Local.pairIndex) : Local.Face 1 (outerIndex c) :=
  Local.embFace (levelVertices j) (Function.Embedding.refl (Fin 1)) G

variable {j : Fin c} {G : Local.Face 1 Local.pairIndex}

/-- The label of a face of the pair. -/
theorem mem_levelFace_label : 0 ∈ (levelFace j G).2 ↔ 0 ∈ G.2 :=
  Finset.mem_map' (Function.Embedding.refl (Fin 1))

/-- The cuts of a face of the pair. -/
theorem mem_levelFace_cuts {x : Fin 4} :
    x ∈ ((levelFace j G).1 0 : Finset (Fin 4)) ↔ x ∈ (G.1 0 : Finset (Fin 4)) :=
  Finset.mem_map' (levelVertices j 0).toEmbedding

/-- The levels of a face of the pair. -/
theorem mem_levelFace_levels {x : Fin (c + 2)} :
    x ∈ ((levelFace j G).1 1 : Finset (Fin (c + 2))) ↔
      (x = 0 ∧ (0 : Fin 3) ∈ G.1 1) ∨ (x = 1 ∧ (1 : Fin 3) ∈ G.1 1) ∨
        (x = j.succ.succ ∧ (2 : Fin 3) ∈ G.1 1) := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hx
    match (y : Fin 3), hy with
    | 0, hy => exact Or.inl ⟨rfl, hy⟩
    | 1, hy => exact Or.inr (Or.inl ⟨rfl, hy⟩)
    | 2, hy => exact Or.inr (Or.inr ⟨rfl, hy⟩)
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩) <;> exact Finset.mem_map.2 ⟨_, h, rfl⟩

/-- The upper levels of a face of the pair. -/
theorem mem_upperLevels_levelFace {i : Fin (c + 1)} :
    i ∈ upperLevels ((levelFace j G).1 1) ↔
      (i = 0 ∧ (1 : Fin 3) ∈ G.1 1) ∨ (i = j.succ ∧ (2 : Fin 3) ∈ G.1 1) := by
  refine mem_upperLevels.trans (mem_levelFace_levels.trans ?_)
  rw [show (1 : Fin (c + 2)) = (0 : Fin (c + 1)).succ from rfl]
  simp only [Fin.succ_inj, Fin.succ_ne_zero, false_and, false_or]

/-- The cell at an upper level is a pair. -/
theorem levelFace_mem_outerRegion : levelFace j G ∈ outerRegion c ↔ G ∈ Local.pairRegion := by
  have hlate : ∀ {y : Fin 3},
      2 ≤ ((levelVertices j 1 y : Fin (c + 2)) : ℕ) ↔ 2 ≤ (y : ℕ) := fun {y} ↦ by
    change 2 ≤ ((![0, 1, j.succ.succ] : Fin 3 → Fin (c + 2)) y).val ↔ _
    fin_cases y <;> simp
  have hzero : levelVertices j 1 (0 : Fin 3) = (0 : Fin (c + 2)) := rfl
  rw [mem_pairRegion_iff]
  refine ⟨fun h hl ↦ ?_, fun h hl ↦ ?_⟩
  · obtain ⟨h₂, h₁⟩ := h (mem_levelFace_label.2 hl)
    refine ⟨fun e2 e0 x hx ↦ ?_, fun e1 x hx hx2 y hy ↦ ?_⟩
    · exact (levelVertices j 1).injective ((h₂ (mem_levelFace_cuts.2 e2)
        (Finset.mem_map.2 ⟨_, e0, hzero⟩) _ (Finset.mem_map_of_mem _ hx)).trans hzero.symm)
    · exact (levelVertices j 1).injective (h₁ (mem_levelFace_cuts.2 e1) _
        (Finset.mem_map_of_mem _ hx) (hlate.2 hx2) _ (Finset.mem_map_of_mem _ hy))
  · obtain ⟨h₂, h₁⟩ := h (mem_levelFace_label.1 hl)
    refine ⟨fun e2 e0 x hx ↦ ?_, fun e1 x hx hx2 y hy ↦ ?_⟩
    · obtain ⟨x, hx', rfl⟩ := Finset.mem_map.1 hx
      obtain ⟨z, hz, e⟩ := Finset.mem_map.1 e0
      obtain rfl : z = (0 : Fin 3) := (levelVertices j 1).injective (e.trans hzero.symm)
      exact (congrArg (levelVertices j 1) (h₂ (mem_levelFace_cuts.1 e2) hz x hx')).trans hzero
    · obtain ⟨x, hx', rfl⟩ := Finset.mem_map.1 hx
      obtain ⟨y, hy', rfl⟩ := Finset.mem_map.1 hy
      exact congrArg (levelVertices j 1)
        (h₁ (mem_levelFace_cuts.1 e1) x hx' (hlate.1 hx2) y hy')

/-- The long faces of the pair. -/
theorem isLong_levelFace :
    IsLong (levelFace j G) ↔ 0 ∈ G.2 ∧ (0 : Fin 4) ∈ G.1 0 ∧
      ((2 : Fin 4) ∈ G.1 0 ∨ (3 : Fin 4) ∈ G.1 0) :=
  and_congr mem_levelFace_label (and_congr mem_levelFace_cuts
    (or_congr mem_levelFace_cuts mem_levelFace_cuts))

/-- The data below the upper level, in the first grade. -/
theorem levelFace_mem_core :
    levelFace j G ∈ outerFaces c (LowerSet.Iic {0}) ↔ G ∈ pairInner := by
  rw [mem_outerFaces, mem_pairInner_iff, levelFace_mem_outerRegion, isLong_levelFace]
  refine and_congr Iff.rfl ⟨fun h hl h0 h2 e ↦ ?_, fun h ⟨hl, h0, h2⟩ i hi ↦ ?_⟩
  · exact absurd (Finset.mem_singleton.1
      (h ⟨hl, h0, h2⟩ (mem_upperLevels_levelFace.2 (Or.inr ⟨rfl, e⟩)))) (Fin.succ_ne_zero j)
  · rcases mem_upperLevels_levelFace.1 hi with ⟨rfl, -⟩ | ⟨-, e⟩
    exacts [Finset.mem_singleton_self _, absurd e (h hl h0 h2)]

/-- The old data of the pair with its long box. -/
theorem levelFace_mem_long :
    levelFace j G ∈ outerFaces c (LowerSet.Iic {j.succ} ⊔ LowerSet.Iic {0}) ↔
      G ∈ Local.pairLong := by
  rw [mem_outerFaces, mem_pairLong_iff, levelFace_mem_outerRegion, isLong_levelFace]
  refine and_congr Iff.rfl ⟨fun h hl h0 h2 ⟨e₁, e₂⟩ ↦ ?_, fun h ⟨hl, h0, h2⟩ ↦ ?_⟩
  · have m₁ := mem_upperLevels_levelFace (j := j).2 (Or.inl ⟨rfl, e₁⟩)
    have m₂ := mem_upperLevels_levelFace (j := j).2 (Or.inr ⟨rfl, e₂⟩)
    rcases h ⟨hl, h0, h2⟩ with hu | hu
    · exact Fin.succ_ne_zero j (Finset.mem_singleton.1 (hu m₁)).symm
    · exact Fin.succ_ne_zero j (Finset.mem_singleton.1 (hu m₂))
  · by_cases e : (2 : Fin 3) ∈ G.1 1
    · refine Or.inl fun i hi ↦ ?_
      rcases mem_upperLevels_levelFace.1 hi with ⟨-, e'⟩ | ⟨rfl, -⟩
      exacts [absurd ⟨e', e⟩ (h hl h0 h2), Finset.mem_singleton_self _]
    · refine Or.inr fun i hi ↦ ?_
      rcases mem_upperLevels_levelFace.1 hi with ⟨rfl, -⟩ | ⟨-, e'⟩
      exacts [Finset.mem_singleton_self _, absurd e' e]

/-- The pair at an upper level, in its grade. -/
theorem levelFace_mem_pair :
    levelFace j G ∈ outerFaces c (LowerSet.Iic {0, j.succ}) ↔ G ∈ Local.pairRegion := by
  rw [mem_outerFaces, levelFace_mem_outerRegion]
  refine and_iff_left_of_imp fun _ _ i hi ↦ ?_
  rcases mem_upperLevels_levelFace.1 hi with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp

/-- The data below the upper level, in the cell. -/
def innerFaceMap (j : Fin c) :
    (Local.part pairInner).toDiagram ⟶ (outerSub c (LowerSet.Iic {0})).toDiagram :=
  partFaceMap (levelVertices j) (Function.Embedding.refl (Fin 1))
    (s := outerFaces c (LowerSet.Iic {0})) fun _ ↦ levelFace_mem_core.2

/-- The components of the first grade chosen at each upper level. -/
def outerClasses (hC : IsSymmetricMonoidalComplete C) (c : ℕ) :
    Set (SSet.π₀ (mapSpace (outerSub c (LowerSet.Iic {0})).toDiagram (Local.model C))) :=
  {z | ∀ j : Fin c, z ∈ Local.classesOver (innerFaceMap j) (innerClasses hC)}

/-- Chosen components along a composite restrict to chosen ones along its first map. -/
theorem classesOver_of_comp {X X' Y : Local.Diagram 2} {f : X ⟶ Y} {g : X ⟶ X'} {g' : X' ⟶ Y}
    {T : Set (SSet.π₀ (mapSpace X (Local.model C)))}
    {z : SSet.π₀ (mapSpace Y (Local.model C))} (e : g ≫ g' = f)
    (h : z ∈ Local.classesOver f T) :
    SSet.mapπ₀ (mapSpace.precomp g' (Local.model C)) z ∈ Local.classesOver g T := by
  rw [← e, Local.classesOver_comp] at h
  exact h

/-- One upper level is removed. -/
theorem extendsFrom_pair (hC : IsSymmetricMonoidalComplete C) (j : Fin c) :
    ExtendsFrom (outerSub c) 0 C (outerClasses hC c)
      (LowerSet.Iic {j.succ} ⊔ LowerSet.Iic {0}) (LowerSet.Iic {0, j.succ}) := by
  have h : LowerSet.Iic {j.succ} ⊔ LowerSet.Iic {0} ≤
      LowerSet.Iic ({0, j.succ} : Finset (Fin (c + 1))) :=
    sup_le (LowerSet.Iic_le.2 (by simp)) (LowerSet.Iic_le.2 (by simp))
  have hcover : ∀ H ∈ outerFaces c (LowerSet.Iic {0, j.succ}),
      H ∉ outerFaces c (LowerSet.Iic {j.succ} ⊔ LowerSet.Iic {0}) →
        ∃ G ∈ Local.pairRegion, levelFace j G = H := by
    intro H hH hn
    obtain ⟨hl, hu⟩ := Classical.not_imp.1 fun e ↦ hn ⟨hH.1, e⟩
    have hsub : ∀ i, H.1 i ⊆ Finset.univ.map (levelVertices j i).toEmbedding := fun i x hx ↦
      match i, x, hx with
      | 0, x, _ => Finset.mem_map.2 ⟨x, Finset.mem_univ _, rfl⟩
      | 1, x, hx => by
        obtain rfl | ⟨x, rfl⟩ := Fin.eq_zero_or_eq_succ (x : Fin (c + 2))
        · exact Finset.mem_map.2 ⟨(0 : Fin 3), Finset.mem_univ _, rfl⟩
        · rcases Finset.mem_insert.1 (hH.2 hl (mem_upperLevels.2 hx)) with rfl | e
          · exact Finset.mem_map.2 ⟨(1 : Fin 3), Finset.mem_univ _, rfl⟩
          · exact Finset.mem_map.2 ⟨(2 : Fin 3), Finset.mem_univ _,
              congrArg Fin.succ (Finset.mem_singleton.1 e).symm⟩
    choose u hu' using fun i ↦ Finset.subset_map_iff.1 (hsub i)
    have e : levelFace j (u, H.2) = H := Prod.ext (funext fun i ↦ ((hu' i).2).symm)
      Finset.map_refl
    exact ⟨(u, H.2), levelFace_mem_pair.1 (e.symm ▸ hH), e⟩
  have sq := isPushout_partFaceMap (levelVertices j) (Function.Embedding.refl (Fin 1))
    (outerFaces_mono h) Local.pairLong_le (fun _ ↦ levelFace_mem_long.2)
    (fun _ ↦ levelFace_mem_pair.2) (fun _ _ ↦ levelFace_mem_long.1) hcover
  refine ⟨le_sup_right, h, Local.ExtendsOver.of_isPushout sq (extendsOver_pairLong_of_cap hC)
    fun z hz ↦ ?_⟩
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective z
  refine Set.mem_preimage.2 (Set.mem_preimage.2 (classesOver_inner_subset hC ?_))
  have h' := hz j
  rw [← Set.mem_preimage, ← Local.classesOver, ← Local.classesOver_comp] at h' ⊢
  refine classesOver_of_comp ?_ h'
  exact NatTrans.ext (funext fun _ ↦ SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun ⟨_, _⟩ ↦
    Subtype.ext rfl)

variable (hC : IsSymmetricMonoidalComplete C)

/-- A face through the apex is determined by the opposite one. -/
theorem extendsFrom_outerFace (T : Finset (Fin (c + 1))) (hT : (0 : Fin (c + 1)) ∉ T)
    (hne : T.Nonempty) :
    ExtendsFrom (outerSub c) 0 C (outerClasses hC c) (LowerSet.Iic T ⊔ LowerSet.Iic {0})
      (LowerSet.Iic (insert 0 T)) := by
  obtain ⟨j, hj⟩ := Fin.exists_succ_eq.2 fun e ↦ hT (e ▸ T.min'_mem hne)
  have hjT : j.succ ∈ T := hj ▸ T.min'_mem hne
  have hmin : ∀ i ∈ T, j.succ ≤ i := fun i hi ↦ hj ▸ T.min'_le i hi
  have e₁ : (LowerSet.Iic T ⊔ LowerSet.Iic {0}) ⊓ LowerSet.Iic {0, j.succ} =
      LowerSet.Iic {j.succ} ⊔ LowerSet.Iic {0} := by
    refine le_antisymm ?_ (sup_le
      (le_inf (le_sup_of_le_left (LowerSet.Iic_le.2 (by simpa using hjT)))
        (LowerSet.Iic_le.2 (by simp))) (le_inf le_sup_right (LowerSet.Iic_le.2 (by simp))))
    rintro U ⟨hU | hU, hU'⟩
    · refine Or.inl fun x hx ↦ ?_
      rcases Finset.mem_insert.1 (hU' hx) with rfl | h
      exacts [absurd (hU hx) hT, h]
    · exact Or.inr hU
  have h₁ := (e₁.symm ▸ extendsFrom_pair hC j).sup outerSub_inf outerSub_sup
    (A := LowerSet.Iic T ⊔ LowerSet.Iic {0}) le_sup_right
  have e₂ : (LowerSet.Iic T ⊔ LowerSet.Iic {0}) ⊔ LowerSet.Iic {0, j.succ} = stepBase T j.succ := by
    rw [sup_assoc, sup_eq_right.2 (LowerSet.Iic_le.2 (by simp :
      ({0} : Finset (Fin (c + 1))) ∈ LowerSet.Iic {0, j.succ}))]
    rfl
  rw [e₂] at h₁
  refine h₁.trans ⟨?_, stepBase_le hjT, Local.ExtendsOver.of_isLocal
    (Local.isTarget_of_isSymmetricMonoidalComplete hC)
      (isLocal_outerFaces_insert hT hjT hmin (stepBase_le hjT))⟩
  exact le_sup_of_le_right (LowerSet.Iic_le.2 (by simp))

variable (c) in
/-- The faces of the cell before the step: all but the two over all upper levels. -/
abbrev outerOld : LowerSet (Local.Face 1 (outerIndex c)) :=
  outerFaces c (LowerSet.Iio Finset.univ)

/-- The first grade is old. -/
theorem Iic_apex_le (hc : 1 ≤ c) :
    LowerSet.Iic ({0} : Finset (Fin (c + 1))) ≤ LowerSet.Iio Finset.univ :=
  LowerSet.Iic_le.2 (lt_of_le_of_ne (Finset.subset_univ _) fun e ↦ by
    have := congrArg Finset.card e
    simp at this
    omega)

/-- The old faces are faces of the cell. -/
theorem outerOld_le : outerOld c ≤ outerRegion c :=
  fun _ h ↦ h.1

/-- **A turn next to universal caps is removed uniquely, at any number of levels.** -/
theorem extendsOver_outerRegion (hc : 1 ≤ c) :
    Local.ExtendsOver C
      (Local.classesOver
        (Local.Sub.homOfLE (Local.part_mono (outerFaces_mono (Iic_apex_le hc))))
        (outerClasses hC c))
      (Local.Sub.homOfLE (Local.part_mono (outerOld_le (c := c)))) := by
  have hne : ((Finset.univ : Finset (Fin (c + 1))).erase 0).Nonempty :=
    ⟨⟨1, by omega⟩, by simp [Fin.ext_iff]⟩
  have h := extendsFrom_boundary (Local.isTarget_of_isSymmetricMonoidalComplete hC) outerSub_inf
    outerSub_sup (fun T hT hT' ↦ extendsFrom_outerFace hC T hT hT') _ (Finset.notMem_erase _ _) hne
  rw [Finset.insert_erase (Finset.mem_univ _)] at h
  obtain ⟨hA, hB, hh⟩ := h
  have key : ∀ (s : LowerSet (Local.Face 1 (outerIndex c))) (hs : outerOld c ≤ s),
      outerFaces c (LowerSet.Iic Finset.univ) = s → Local.ExtendsOver C
        (Local.classesOver
          (Local.Sub.homOfLE (Local.part_mono (outerFaces_mono (Iic_apex_le hc))))
          (outerClasses hC c)) (Local.Sub.homOfLE (Local.part_mono hs)) := by
    rintro s hs rfl
    exact hh
  exact key _ outerOld_le outerFaces_Iic_univ

end CobordismProgram.Walls

end
