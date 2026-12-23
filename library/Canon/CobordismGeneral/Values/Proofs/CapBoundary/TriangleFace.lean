import Canon.CobordismGeneral.Generation.Proofs.Configuration.CubeCorner
import Canon.CobordismGeneral.Generation.Proofs.Models.Pair
import Canon.CobordismGeneral.Values.Proofs.CapBoundary.Triangle

/-!
# The top triangle of the configuration of a pair

Over all of the cube, the triangle on the top edge of the lower right box lies in the boundary of
the corner of a pair, and its grid is that of the moving triangle.

## Main definitions

* `CobordismGeneral.Values.topTriangleCube`: the triangle over all of the cube.

## Main results

* `CobordismGeneral.Values.face_topTriangleCube_mem`: it is in the boundary of the corner.
* `CobordismGeneral.Values.faceGrid_topTriangleCube`: its grid.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow (MovingGrid)
open CobordismLow.Local (Index part pairIndex vertexMap Face)
open CobordismLow.Slices (topTriangle cutEdgeIndex triangleGrid triangleProfile firstShare
  secondShare pairGrid_topTriangle face_topTriangle_mem)
open CobordismLow.Opens (fieldBord)
open CobordismGeneral.Generation (prefixIndex cubePairIndex lastFace lastFace_snd cubeRegion
  cubeCornerBoundary cubeCornerBoundary_le cubeCorner_le_old cubeOld_le cubeCell_le pairFamilies
  pairFraming prefixGrid pairCubeGrid faceGrid colour framingSimplices filtration
  isBirthModel_pairFamilies FramingSpace)

noncomputable section

namespace CobordismGeneral.Values

variable {p : Fin 2 → SimplexCategory}

/-- The directions of the cube have one interval. -/
theorem prefixIndex_len_of_lt : ∀ (j : ℕ) (i : Fin (j + 2)), (i : ℕ) < j →
    (prefixIndex j p i).len = 1 := by
  intro j
  induction j with
  | zero =>
    exact fun _ h ↦ absurd h (Nat.not_lt_zero _)
  | succ j ih =>
    intro i h
    induction i using Fin.cases with
    | zero => rfl
    | succ i => exact ih i (by simp at h; omega)

/-- The last two directions have the lengths of the given index. -/
theorem prefixIndex_len_of_eq : ∀ (j : ℕ) (i : Fin (j + 2)) (r : Fin 2), (i : ℕ) = j + r →
    (prefixIndex j p i).len = (p r).len := by
  intro j
  induction j with
  | zero =>
    intro i r h
    obtain rfl : i = r := Fin.ext (h.trans (Nat.zero_add _))
    rfl
  | succ j ih =>
    intro i r h
    induction i using Fin.cases with
    | zero => exact absurd h (by simp; omega)
    | succ i => exact ih i r (by simp at h; omega)

/-- The intervals of a direction of the cube. -/
theorem prefixGrid_of_lt {P : Type} [TopologicalSpace P] (D : MovingGrid P fun r ↦ (p r).len) :
    ∀ (j : ℕ) (i : Fin (j + 2)), (i : ℕ) < j → ∀ (x : Fin ((prefixIndex j p i).len + 1)) s,
      (prefixGrid D j).lo i x s = 17 * (x : ℕ) - 9 ∧
        (prefixGrid D j).hi i x s = 17 * (x : ℕ) - 8 := by
  intro j
  induction j with
  | zero =>
    exact fun _ h ↦ absurd h (Nat.not_lt_zero _)
  | succ j ih =>
    intro i h x s
    induction i using Fin.cases with
    | zero =>
      change Fin 2 at x
      change (![-9, 8] : Fin 2 → ℝ) x = _ ∧ (![-8, 9] : Fin 2 → ℝ) x = _
      fin_cases x <;> norm_num
    | succ i => exact ih i (by simp at h; omega) x s

/-- The intervals of the last two directions are the given ones. -/
theorem prefixGrid_of_eq {P : Type} [TopologicalSpace P] (D : MovingGrid P fun r ↦ (p r).len) :
    ∀ (j : ℕ) (i : Fin (j + 2)) (r : Fin 2), (i : ℕ) = j + r →
      ∀ (x : Fin ((prefixIndex j p i).len + 1)) s (y : Fin ((p r).len + 1)),
      (y : ℕ) = x → (prefixGrid D j).lo i x s = D.lo r y s ∧
        (prefixGrid D j).hi i x s = D.hi r y s := by
  intro j
  induction j with
  | zero =>
    intro i r h x s y hy
    obtain rfl : i = r := Fin.ext (h.trans (Nat.zero_add _))
    obtain rfl : y = x := Fin.ext hy
    exact ⟨rfl, rfl⟩
  | succ j ih =>
    intro i r h x s y hy
    induction i using Fin.cases with
    | zero => exact absurd h (by simp; omega)
    | succ i => exact ih i r (by simp at h; omega) x s y hy

/-- A vertex of the last two directions of a face is a vertex of the face. -/
theorem exists_mem_of_mem_lastFace {l : ℕ} : ∀ (j : ℕ) (G : Face l (prefixIndex j p)) (r : Fin 2)
    {x : Fin ((p r).len + 1)}, x ∈ (lastFace j G).1 r →
      ∃ y : Fin ((prefixIndex j p ⟨j + r, by omega⟩).len + 1),
        y ∈ G.1 _ ∧ (y : ℕ) = x := by
  intro j
  induction j with
  | zero =>
    intro G r x hx
    have e : r = (⟨0 + (r : ℕ), by omega⟩ : Fin (0 + 2)) := Fin.ext (Nat.zero_add _).symm
    exact (show ∀ (i : Fin (0 + 2)) (_ : r = i), ∃ y : Fin ((prefixIndex 0 p i).len + 1),
        y ∈ G.1 i ∧ (y : ℕ) = x from
      fun i hi ↦ by subst hi; exact ⟨x, hx, rfl⟩) _ e
  | succ j ih =>
    intro G r x hx
    obtain ⟨y, hy, e⟩ := ih (fun i ↦ G.1 i.succ, G.2) r hx
    have hi : (⟨j + r, by omega⟩ : Fin (j + 2)).succ =
        (⟨j + 1 + (r : ℕ), by omega⟩ : Fin (j + 1 + 2)) := Fin.ext (Nat.add_right_comm j r 1)
    exact (show ∀ (i : Fin (j + 1 + 2))
        (_ : (⟨j + r, by omega⟩ : Fin (j + 2)).succ = i),
        ∃ y : Fin ((prefixIndex (j + 1) p i).len + 1), y ∈ G.1 i ∧ (y : ℕ) = x from
      fun i hi ↦ by subst hi; exact ⟨y, hy, e⟩) _ hi

variable {n : ℕ}

/-- The vertices of the triangle: all of the cube, the last three and the middle one. -/
def topVertex (n : ℕ) : Fin (n + 1 + 1) → ℕ → ℕ :=
  Fin.lastCases (fun _ ↦ 1) (Fin.lastCases (fun i ↦ i + 1) fun _ i ↦ i)

/-- They are vertices of the configuration. -/
theorem topVertex_lt (r : Fin (n + 1 + 1)) (i : Fin (collarLen n r + 1)) :
    topVertex n r i < (cubePairIndex n r).len + 1 := by
  induction r using Fin.lastCases with
  | last =>
    rw [prefixIndex_len_of_eq n (Fin.last (n + 1)) (1 : Fin 2) (by simp)]
    simp [topVertex, pairIndex]
  | cast r =>
    induction r using Fin.lastCases with
    | last =>
      rw [prefixIndex_len_of_eq n (Fin.last n).castSucc (0 : Fin 2) (by simp)]
      have := i.2
      simp [collarLen] at this
      simp [topVertex, pairIndex]
      omega
    | cast r =>
      rw [prefixIndex_len_of_lt n r.castSucc.castSucc (by simp)]
      have := i.2
      simp [collarLen] at this
      simp [topVertex]
      omega

variable (n) in
/-- **The triangle on the top edge of the lower right box, over all of the cube.** -/
def topTriangleCube : Index.mk 1 (cubePairIndex n) ⟶ collarIndex n :=
  (𝟙 _, Quiver.Hom.op fun r ↦ SimplexCategory.Hom.mk
    ⟨fun i ↦ ⟨topVertex n r i, topVertex_lt r i⟩, fun i i' h ↦ Fin.mk_le_mk.2 (by
      have h' : (i : ℕ) ≤ (i' : ℕ) := h
      induction r using Fin.lastCases with
      | last => simp [topVertex]
      | cast r =>
        induction r using Fin.lastCases with
        | last => simpa [topVertex] using h'
        | cast r => simpa [topVertex] using h')⟩)

/-- Its last two directions lie in the triangle of dimension two. -/
theorem lastFace_topTriangleCube_le :
    lastFace n (CobordismLow.Local.face (topTriangleCube n)) ≤
      CobordismLow.Local.face topTriangle := by
  refine Prod.le_def.2 ⟨fun r x hx ↦ ?_, ?_⟩
  · obtain ⟨y, hy, e⟩ := exists_mem_of_mem_lastFace n _ r hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
    change topVertex n ⟨n + r, _⟩ i = (x : ℕ) at e
    have key : ∀ (m : Fin (n + 1 + 1)) (i : Fin (collarLen n m + 1)),
        ((m : ℕ) = n → topVertex n m i = i + 1 ∧ (i : ℕ) < 3) ∧
          ((m : ℕ) = n + 1 → topVertex n m i = 1) := fun m i ↦ by
      constructor
      · intro hm
        obtain rfl : m = (Fin.last n).castSucc := Fin.ext hm
        have := i.2
        simp [collarLen] at this
        exact ⟨by simp [topVertex], by omega⟩
      · intro hm
        obtain rfl : m = Fin.last (n + 1) := Fin.ext hm
        simp [topVertex]
    obtain ⟨k₀, k₁⟩ := key _ i
    fin_cases r
    · obtain ⟨k, hi⟩ := k₀ (Nat.add_zero n)
      refine Finset.mem_image.2 ⟨⟨i, hi⟩, Finset.mem_univ _, Fin.ext ?_⟩
      change min ((i : ℕ) + 1) (3 - 2 * 0) = _
      have := e.symm.trans k
      omega
    · have := e.symm.trans (k₁ rfl)
      refine Finset.mem_image.2 ⟨0, Finset.mem_univ _, Fin.ext ?_⟩
      change min (0 + 1) (3 - 2 * 1) = _
      omega
  · rw [lastFace_snd]
    exact le_rfl

/-- **The triangle lies in the boundary of the corner.** -/
theorem face_topTriangleCube_mem :
    CobordismLow.Local.face (topTriangleCube n) ∈ cubeCornerBoundary n :=
  have h := CobordismLow.Local.cornerBoundary.lower lastFace_topTriangleCube_le
    face_topTriangle_mem
  ⟨CobordismLow.Local.cornerBoundary_le h, Or.inl h⟩

/-- It lies in the configuration. -/
theorem face_topTriangleCube_mem_region :
    CobordismLow.Local.face (topTriangleCube n) ∈ cubeRegion n :=
  cubeCell_le n (cubeOld_le n (cubeCorner_le_old n (cubeCornerBoundary_le n
    face_topTriangleCube_mem)))

/-- Its intervals are those of the moving triangle at the start. -/
theorem faceGrid_topTriangleCube {P : Type} [TopologicalSpace P] (r : Fin (n + 1 + 1))
    (i : Fin (collarLen n r + 1)) (s : P) :
    (faceGrid (k := cubePairIndex n) (pairCubeGrid P n) (topTriangleCube n)).lo r i s =
        (triangleCubeGrid n).lo r i 0 ∧
      (faceGrid (k := cubePairIndex n) (pairCubeGrid P n) (topTriangleCube n)).hi r i s =
        (triangleCubeGrid n).hi r i 0 := by
  let x := vertexMap (topTriangleCube n) r i
  have hx : (x : ℕ) = topVertex n r i := rfl
  change (pairCubeGrid P n).lo r x s = _ ∧ (pairCubeGrid P n).hi r x s = _
  clear_value x
  induction r using Fin.lastCases with
  | last =>
    obtain ⟨h₁, h₂⟩ := prefixGrid_of_eq (CobordismLow.Sites.pairGrid P) n (Fin.last (n + 1))
      (1 : Fin 2) (by simp) x s (vertexMap topTriangle 1 (0 : Fin 1)) (by
        rw [hx]
        simp [topVertex]
        rfl)
    obtain ⟨h₁', h₂'⟩ := pairGrid_topTriangle (P := P) 1 (0 : Fin 1) s
    rw [pairCubeGrid, h₁, h₂, h₁', h₂']
    exact ⟨by simp [triangleCubeGrid], by simp [triangleCubeGrid]⟩
  | cast r =>
    induction r using Fin.lastCases with
    | last =>
      have hi : (i : ℕ) < 3 := by
        have := i.2
        simpa [collarLen] using this
      obtain ⟨h₁, h₂⟩ := prefixGrid_of_eq (CobordismLow.Sites.pairGrid P) n (Fin.last n).castSucc
        (0 : Fin 2) (by simp) x s (vertexMap topTriangle 0 (⟨i, hi⟩ : Fin 3)) (by
          rw [hx]
          change min ((i : ℕ) + 1) (3 - 2 * 0) = _
          simp [topVertex]
          omega)
      obtain ⟨h₁', h₂'⟩ := pairGrid_topTriangle (P := P) 0 (⟨i, hi⟩ : Fin 3) s
      rw [pairCubeGrid, h₁, h₂, h₁', h₂']
      exact ⟨by simp [triangleCubeGrid], by simp [triangleCubeGrid]⟩
    | cast r =>
      obtain ⟨h₁, h₂⟩ := prefixGrid_of_lt (CobordismLow.Sites.pairGrid P) n r.castSucc.castSucc
        (by simp) x s
      rw [pairCubeGrid, h₁, h₂, hx]
      simp [topVertex, triangleCubeGrid, secondShare]

end CobordismGeneral.Values
