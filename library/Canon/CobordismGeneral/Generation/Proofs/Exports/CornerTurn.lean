import Canon.CobordismGeneral.Generation.Proofs.Configuration.CubeCorner
import Canon.CobordismGeneral.Generation.Proofs.Configuration.PairGrid
import Canon.CobordismGeneral.Values.Proofs.Reverse.Index

/-!
# The corner of a pair listed backwards

In the direction before the last the vertices of the corner are the last three, and listing them
backwards carries it to itself: composing with the map which moves each vertex one up, the last
fixed, and reversing that direction is a map from the corner to the corner read backwards.

## Main definitions

* `CobordismGeneral.Generation.cutVertex`: the vertex in the direction before the last.
* `CobordismGeneral.Generation.turnCorner`: the corner to the corner listed backwards.

## Main results

* `cutVertex_turn`, `vertexMap_turn_of_ne`: its vertices.
-/

open CategoryTheory Opposite CobordismLow
open CobordismLow.Local (Face Index part pairIndex pairCorner vertexMap)

noncomputable section

namespace CobordismGeneral.Generation

variable (j : ℕ)

/-- The direction before the last. -/
abbrev cutDir : Fin (j + 2) := (Fin.last j).castSucc

/-- Each of four vertices one up, the last fixed. -/
def shiftUp : Fin 4 →o Fin 4 :=
  ⟨![1, 2, 3, 3], fun a b h ↦ by fin_cases a <;> fin_cases b <;> first | decide | simp at h⟩

/-- The shift in the direction before the last, the identity in the others. -/
def turnVertices : ∀ (j : ℕ) (r : Fin (j + 2)),
    Fin ((cubePairIndex j r).len + 1) →o Fin ((cubePairIndex j r).len + 1)
  | 0 => Fin.cases shiftUp fun _ ↦ OrderHom.id
  | j + 1 => Fin.cases OrderHom.id (turnVertices j)

/-- The vertices of the pair in the direction before the last. -/
def cutVertex : ∀ j : ℕ, Fin ((cubePairIndex j (cutDir j)).len + 1) → Fin 4
  | 0 => id
  | j + 1 => cutVertex j

/-- Away from that direction nothing moves. -/
theorem turnVertices_of_ne : ∀ {j : ℕ} {r : Fin (j + 2)}, r ≠ cutDir j →
    turnVertices j r = OrderHom.id
  | 0, r, h => by
    induction r using Fin.cases with
    | zero => exact absurd rfl h
    | succ r => rfl
  | j + 1, r, h => by
    induction r using Fin.cases with
    | zero => rfl
    | succ r => exact turnVertices_of_ne (r := r) fun e ↦ h (e ▸ rfl)

/-- Listed backwards and moved up, the last three vertices change places. -/
theorem cutVertex_turnVertices : ∀ (j : ℕ) (x : Fin ((cubePairIndex j (cutDir j)).len + 1)),
    cutVertex j (turnVertices j (cutDir j) x.rev) = (![3, 3, 2, 1] : Fin 4 → Fin 4) (cutVertex j x)
  | 0, x => (by decide : ∀ x : Fin 4, shiftUp x.rev = (![3, 3, 2, 1] : Fin 4 → Fin 4) x) x
  | j + 1, x => cutVertex_turnVertices j x

/-- Intervals in the direction before the last are those of the planar grid. -/
theorem prefixGrid_cutVertex {P : Type} [TopologicalSpace P]
    (D : MovingGrid P fun r ↦ (pairIndex r).len) :
    ∀ (j : ℕ) (x : Fin ((cubePairIndex j (cutDir j)).len + 1)),
      (prefixGrid D j).lo (cutDir j) x = D.lo 0 (cutVertex j x) ∧
        (prefixGrid D j).hi (cutDir j) x = D.hi 0 (cutVertex j x)
  | 0, _ => ⟨rfl, rfl⟩
  | j + 1, x => prefixGrid_cutVertex D j x

/-- In that direction the part of a face in the last two is the image of its vertices. -/
theorem lastFace_fst_zero : ∀ (j : ℕ) (G : Face 1 (cubePairIndex j)),
    (lastFace j G).1 0 = (G.1 (cutDir j)).image (cutVertex j)
  | 0, _ => Finset.image_id.symm
  | j + 1, G => lastFace_fst_zero j (fun r ↦ G.1 r.succ, G.2)

/-- In the last direction it depends on the vertices there only. -/
theorem lastFace_fst_one : ∀ (j : ℕ) (G G' : Face 1 (cubePairIndex j)),
    G.1 (Fin.last (j + 1)) = G'.1 (Fin.last (j + 1)) → (lastFace j G).1 1 = (lastFace j G').1 1
  | 0, _, _, h => h
  | j + 1, G, G', h => lastFace_fst_one j (fun r ↦ G.1 r.succ, G.2) (fun r ↦ G'.1 r.succ, G'.2) h

/-- The endomorphism of the index moving the vertices up. -/
def turnShift : Index.mk 1 (cubePairIndex j) ⟶ Index.mk 1 (cubePairIndex j) :=
  (𝟙 _, Quiver.Hom.op fun r ↦ SimplexCategory.Hom.mk (turnVertices j r))

/-- A map out of the configuration listed backwards. -/
abbrev turnPair {d : Index (j + 2)} (z : Index.mk 1 (cubePairIndex j) ⟶ d) :
    Index.mk 1 (cubePairIndex j) ⟶ d :=
  turnShift j ≫ (Values.revIndex (cutDir j)).map z

variable {j} {d : Index (j + 2)} (z : Index.mk 1 (cubePairIndex j) ⟶ d)

/-- Its vertices in the direction before the last. -/
theorem cutVertex_turn (x : Fin ((d.2.unop (cutDir j)).len + 1)) :
    cutVertex j (vertexMap (turnPair j z) (cutDir j) x) =
      (![3, 3, 2, 1] : Fin 4 → Fin 4) (cutVertex j (vertexMap z (cutDir j) x.rev)) := by
  rw [← cutVertex_turnVertices]
  refine congrArg (fun w ↦ cutVertex j (turnVertices j (cutDir j) w)) ?_
  change (Values.revMap (cutDir j) z.2.unop (cutDir j)).toOrderHom x = _
  rw [Values.revMap_self]
  rfl

/-- In the other directions the vertices are kept. -/
theorem vertexMap_turn_of_ne {r : Fin (j + 2)} (h : r ≠ cutDir j)
    (x : Fin ((d.2.unop r).len + 1)) :
    vertexMap (turnPair j z) r x = vertexMap z r x := by
  change turnVertices j r ((Values.revMap (cutDir j) z.2.unop r).toOrderHom x) = _
  rw [turnVertices_of_ne h, Values.revMap_of_ne _ _ h]
  rfl

/-- Listed backwards a face of the corner is one of the corner. -/
theorem face_turn_mem_cubeCorner (hz : Local.face z ∈ cubeCorner j) :
    Local.face (turnPair j z) ∈ cubeCorner j := by
  have h₀ : (lastFace j (Local.face (turnPair j z))).1 0 =
      ((lastFace j (Local.face z)).1 0).image (![3, 3, 2, 1] : Fin 4 → Fin 4) := by
    rw [lastFace_fst_zero, lastFace_fst_zero]
    ext v
    simp only [Local.face, Finset.mem_image, Finset.mem_univ, true_and, exists_exists_eq_and,
      cutVertex_turn]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨x.rev, hx⟩, fun ⟨x, hx⟩ ↦ ⟨x.rev, by rwa [Fin.rev_rev]⟩⟩
  have h₁ : (lastFace j (Local.face (turnPair j z))).1 1 = (lastFace j (Local.face z)).1 1 :=
    lastFace_fst_one j _ _ (Finset.ext fun v ↦ by
      simp only [Local.face, Finset.mem_image,
        vertexMap_turn_of_ne z (r := Fin.last (j + 1)) (fun e ↦ by simp [Fin.ext_iff] at e)])
  have h₂ : (lastFace j (Local.face (turnPair j z))).2 = (lastFace j (Local.face z)).2 := by
    rw [lastFace_snd, lastFace_snd]
    rfl
  obtain ⟨⟨hA, hB⟩, hav⟩ := (mem_cubeFaces.1 hz : lastFace j (Local.face z) ∈ pairCorner)
  refine ⟨⟨?_, h₁ ▸ hB⟩, fun h ↦ hav ?_⟩
  · intro v hv
    rw [h₀] at hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hv
    exact (by decide : ∀ w : Fin 4, w ∈ ({1, 2, 3} : Finset (Fin 4)) →
      (![3, 3, 2, 1] : Fin 4 → Fin 4) w ∈ ({1, 2, 3} : Finset (Fin 4))) w (hA hw)
  · obtain ⟨hl, h2, h0⟩ := h
    refine ⟨h₂ ▸ hl, Finset.singleton_subset_iff.2 ?_, h₁ ▸ h0⟩
    obtain ⟨w, hw, e⟩ := Finset.mem_image.1 (h₀ ▸ Finset.singleton_subset_iff.1 h2)
    exact (by decide : ∀ w : Fin 4, (![3, 3, 2, 1] : Fin 4 → Fin 4) w = 2 → w = 2) w e ▸ hw

variable (j) in
/-- **The corner to the corner listed backwards.** -/
def turnCorner : (part (cubeCorner j)).toDiagram ⟶
    Values.revIndex (cutDir j) ⋙ (part (cubeCorner j)).toDiagram where
  app d :=
    { app := fun L ↦ ↾fun z ↦ ⟨turnPair j z.1, face_turn_mem_cubeCorner z.1 z.2⟩
      naturality := fun L L' f ↦ by
        ext z
        rfl }
  naturality d d' g := by
    ext L z
    refine Subtype.ext ?_
    exact (congrArg (turnShift j ≫ ·) ((Values.revIndex (cutDir j)).map_comp z.1 g)).trans
      (Category.assoc _ _ _).symm

end CobordismGeneral.Generation
