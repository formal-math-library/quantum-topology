import Canon.CobordismGeneral.Generation.Proofs.Configuration.CubePair
import Canon.CobordismGeneral.Generation.Proofs.Models.BirthModel
import Canon.CobordismGeneral.Generation.Proofs.Models.ProfileMap
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.Configuration

/-!
# The intervals of a pair configuration over the cube

In front of the intervals of a pair configuration each direction has the two intervals `[-9, -8]`
and `[8, 9]`.  On a face of the configuration, or of the long box along its path through a birth,
the standard cubic then meets the conditions of a birth model of every index: over the outer
intervals of a row it is far below the square of the row, and in the last two directions it is
the configuration of dimension two.  On the old faces the axis has no critical point left but the
lower one, and on the boundary of the long box none.

## Main definitions

* `CobordismGeneral.Generation.pairCubeGrid`, `longCubeGrid`: the intervals.

## Main results

* `CobordismGeneral.Generation.isBirthModel_pairCubeGrid`, `isBirthModel_longCubeGrid`.
* `CobordismGeneral.Generation.eq_one_of_mem_cubeOld`: the critical points of the old faces.
* `CobordismGeneral.Generation.deriv_pairProfile_ne_zero_of_mem_boundary`: none on the boundary.
-/

open CategoryTheory Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow CobordismLow.Sites
open CobordismLow.Local (Face Index vertexMap pairIndex pairRegion pairOld longVertices)

noncomputable section

namespace CobordismGeneral.Generation

variable {P : Type} [TopologicalSpace P] {p : Fin 2 → SimplexCategory}

/-- Intervals of the last two directions, with `[-9, -8]` and `[8, 9]` in each one before. -/
def prefixGrid (D : MovingGrid P fun r ↦ (p r).len) :
    ∀ j, MovingGrid P fun r ↦ (prefixIndex j p r).len
  | 0 => D
  | j + 1 =>
    { lo := Fin.cases (fun x ↦ ContinuousMap.const P ((![-9, 8] : Fin 2 → ℝ) x))
        (prefixGrid D j).lo
      hi := Fin.cases (fun x ↦ ContinuousMap.const P ((![-8, 9] : Fin 2 → ℝ) x))
        (prefixGrid D j).hi
      lo_lt_hi := Fin.cases (fun x s ↦ by
          change (![-9, 8] : Fin 2 → ℝ) x < (![-8, 9] : Fin 2 → ℝ) x
          change Fin 2 at x
          fin_cases x <;> norm_num)
        (prefixGrid D j).lo_lt_hi
      monotone_lo := Fin.cases (fun _ ↦ Sites.Exchange.monotone_pair (by norm_num))
        (prefixGrid D j).monotone_lo
      monotone_hi := Fin.cases (fun _ ↦ Sites.Exchange.monotone_pair (by norm_num))
        (prefixGrid D j).monotone_hi }

/-- Intervals of the last two directions agreeing at two parameters agree over the cube. -/
theorem prefixGrid_congr {P' : Type} [TopologicalSpace P'] {k : Fin 2 → SimplexCategory}
    {D : MovingGrid P fun r ↦ (k r).len} {D' : MovingGrid P' fun r ↦ (k r).len} {p : P} {p' : P'}
    (h : ∀ r x, D.lo r x p = D'.lo r x p' ∧ D.hi r x p = D'.hi r x p') :
    ∀ (j : ℕ) (r : Fin (j + 2)) (x : Fin ((prefixIndex j k r).len + 1)),
      (prefixGrid D j).lo r x p = (prefixGrid D' j).lo r x p' ∧
        (prefixGrid D j).hi r x p = (prefixGrid D' j).hi r x p' := by
  intro j
  induction j with
  | zero => exact fun r x ↦ h r x
  | succ j ih =>
    intro r x
    induction r using Fin.cases with
    | zero => exact ⟨rfl, rfl⟩
    | succ r => exact ih r x

variable (D : MovingGrid P fun r ↦ (p r).len) {l : ℕ} {j : ℕ}

/-- The intervals of a direction of the last two are those of the given ones, at the vertices of
the part of a face in these directions. -/
theorem exists_lastVertices : ∀ (j : ℕ) (i : Fin (j + 2)) (r : Fin 2), (i : ℕ) = j + r →
    ∃ φ : Fin ((prefixIndex j p i).len + 1) →o Fin ((p r).len + 1),
      (∀ x, (prefixGrid D j).lo i x = D.lo r (φ x) ∧ (prefixGrid D j).hi i x = D.hi r (φ x)) ∧
        ∀ (G : Face l (prefixIndex j p)) (x), x ∈ G.1 i → φ x ∈ (lastFace j G).1 r
  | 0, i, r, h => by
    obtain rfl : i = r := Fin.ext (h.trans (Nat.zero_add _))
    exact ⟨OrderHom.id, fun _ ↦ ⟨rfl, rfl⟩, fun _ _ hx ↦ hx⟩
  | j + 1, i, r, h => by
    induction i using Fin.cases with
    | zero => exact absurd h (by simp; omega)
    | succ i =>
      obtain ⟨φ, hφ, hG⟩ := exists_lastVertices j i r (by simp at h; omega)
      exact ⟨φ, hφ, fun G x hx ↦ hG (fun i' ↦ G.1 i'.succ, G.2) x hx⟩

/-- A box of the last two directions extended by the cube has the intervals of the box. -/
theorem prefixGrid_cubeBox_last (v : ∀ r, Fin 2 ↪o Fin ((p r).len + 1)) :
    ∀ (j : ℕ) (i : Fin (j + 2)) (r : Fin 2), (i : ℕ) = j + r → ∀ x,
      (prefixGrid D j).lo i (cubeBox j v i x) = D.lo r (v r x) ∧
        (prefixGrid D j).hi i (cubeBox j v i x) = D.hi r (v r x)
  | 0, i, r, h, x => by
    obtain rfl : i = r := Fin.ext (h.trans (Nat.zero_add _))
    exact ⟨rfl, rfl⟩
  | j + 1, i, r, h, x => by
    induction i using Fin.cases with
    | zero => exact absurd h (by simp; omega)
    | succ i => exact prefixGrid_cubeBox_last v j i r (by simp at h; omega) x

/-- Of two different elements of two, each is one. -/
theorem eq_or_eq_of_ne_fin_two {x y : Fin 2} (h : x ≠ y) (w : Fin 2) : w = x ∨ w = y := by
  omega

/-- An interval of a direction of the cube is left of `-8` or right of `8`. -/
theorem prefixGrid_outside : ∀ (j : ℕ) (i : Fin (j + 2)), (i : ℕ) < j → ∀ x s,
    (prefixGrid D j).hi i x s ≤ -8 ∨ 8 ≤ (prefixGrid D j).lo i x s
  | 0, i, h, _, _ => absurd h (Nat.not_lt_zero _)
  | j + 1, i, h, x, s => by
    induction i using Fin.cases with
    | zero =>
      change Fin 2 at x
      change (![-8, 9] : Fin 2 → ℝ) x ≤ -8 ∨ 8 ≤ (![-9, 8] : Fin 2 → ℝ) x
      fin_cases x <;> norm_num
    | succ i => exact prefixGrid_outside j i (by simp at h; omega) x s

/-- A face missing an end of the cube stays on one side in that direction. -/
theorem exists_side_of_mem_cubeEnds : ∀ (j : ℕ) {G : Face l (prefixIndex j p)},
    G ∈ cubeEnds j p → ∃ i : Fin (j + 2), (i : ℕ) < j ∧ ∀ x ∈ G.1 i, ∀ y ∈ G.1 i, x = y
  | 0, _, h => absurd h id
  | j + 1, G, h => by
    rcases h with h | h
    · refine ⟨0, Nat.succ_pos j, fun x hx y hy ↦ ?_⟩
      by_contra hne
      change Fin 2 at x y
      have key : ∀ w : Fin 2, w ∈ G.1 0 := fun w ↦ by
        rcases eq_or_eq_of_ne_fin_two hne w with e | e <;> rw [e] <;> assumption
      exact h ⟨key 0, key 1⟩
    · obtain ⟨i, hi, he⟩ := exists_side_of_mem_cubeEnds j h
      exact ⟨i.succ, by simpa using hi, he⟩

/-- The last vertices of a face missing an end of the cube do not surround zero. -/
theorem exists_zero_notMem_of_mem_cubeEnds {d : Index (j + 2)}
    (z : Index.mk l (prefixIndex j p) ⟶ d) (hz : Local.face z ∈ cubeEnds j p) (s : P) :
    ∃ i : Fin (j + 2), (i : ℕ) < j ∧
      (0 : ℝ) ∉ Ioo (((prefixGrid D j).reindex fun r ↦ vertexMap z r).lo i 0 s)
        (((prefixGrid D j).reindex fun r ↦ vertexMap z r).hi i (Fin.last _) s) := by
  obtain ⟨i, hi, he⟩ := exists_side_of_mem_cubeEnds j hz
  refine ⟨i, hi, fun h ↦ ?_⟩
  have e : vertexMap z i 0 = vertexMap z i (Fin.last _) :=
    he _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)) _
      (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  obtain ⟨h₁, h₂⟩ := h
  change (prefixGrid D j).lo i (vertexMap z i 0) s < 0 at h₁
  change (0 : ℝ) < (prefixGrid D j).hi i (vertexMap z i (Fin.last _)) s at h₂
  rw [← e] at h₂
  rcases prefixGrid_outside D j i hi (vertexMap z i 0) s with h' | h' <;> linarith

variable (j P) in
/-- The intervals of the configuration of a pair over the cube. -/
def pairCubeGrid : MovingGrid P fun r ↦ (cubePairIndex j r).len :=
  prefixGrid (pairGrid P) j

variable (j P) in
/-- The intervals of the cube times the long box. -/
def longCubeGrid : MovingGrid P fun r ↦ (cubeIndex (j + 2) r).len :=
  (pairCubeGrid P j).reindex fun r ↦ (cubeBox j longVertices r).toOrderHom

/-- The standard cubics are small over the intervals of the axis. -/
theorem pairProfile_le {t X : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (hX : X ∈ Icc (-4 : ℝ) 4) :
    pairProfile t X ≤ 61 := by
  rw [pairProfile]
  nlinarith [mul_nonneg (sub_nonneg.2 hX.2) (sq_nonneg X),
    mul_le_mul hX.2 hX.2, abs_le.2 ⟨hX.1, hX.2⟩, mul_nonneg (sub_nonneg.2 hX.2) h0,
    mul_nonneg (sub_nonneg.2 hX.1) h0, mul_nonneg (sub_nonneg.2 hX.1) (sub_nonneg.2 h1),
    mul_nonneg (sub_nonneg.2 hX.2) (sub_nonneg.2 h1)]

/-- The outer ends of the intervals of a pair configuration. -/
theorem pairGrid_bounds (x : Fin 4) (y : Fin 3) (s : P) :
    (-4 ≤ (pairGrid P).lo 0 x s ∧ (pairGrid P).hi 0 x s ≤ 4) ∧
      (-3 ≤ (pairGrid P).lo 1 y s ∧ (pairGrid P).hi 1 y s ≤ 3) := by
  change ((-4 : ℝ) ≤ (![-4, -5 / 8, -1 / 32, 3] : Fin 4 → ℝ) x ∧
      (![-3, -3 / 8, -1 / 64, 4] : Fin 4 → ℝ) x ≤ (4 : ℝ)) ∧
    ((-3 : ℝ) ≤ (![-3, 1 / 16, 2] : Fin 3 → ℝ) y ∧ (![-2, 1 / 8, 3] : Fin 3 → ℝ) y ≤ (3 : ℝ))
  fin_cases x <;> fin_cases y <;> norm_num

/-- Zero lies in no interval of the time before the last. -/
theorem pairGrid_zero_notMem (x : Fin 4) (s : P) :
    (0 : ℝ) ∉ Icc ((pairGrid P).lo 0 x s) ((pairGrid P).hi 0 x s) := by
  change ¬((![-4, -5 / 8, -1 / 32, 3] : Fin 4 → ℝ) x ≤ 0 ∧
    (0 : ℝ) ≤ (![-3, -3 / 8, -1 / 64, 4] : Fin 4 → ℝ) x)
  fin_cases x <;> norm_num

/-- Time squares over the intervals of the cube exceed the cubic less the window. -/
theorem pairProfile_le_add_sq {i : Fin (j + 2)} (hi : (i : ℕ) < j)
    {x : Fin ((prefixIndex j p i).len + 1)} {s : P} {t τ X a : ℝ}
    (ht : t ∈ Icc ((prefixGrid D j).lo i x s) ((prefixGrid D j).hi i x s)) (hτ : τ ∈ Icc (0 : ℝ) 1)
    (hX : X ∈ Icc (-4 : ℝ) 4) (ha : -3 ≤ a) : pairProfile τ X ≤ a + t ^ 2 := by
  have := pairProfile_le hτ.1 hτ.2 hX
  rcases prefixGrid_outside D j i hi x s with h | h <;> nlinarith [ht.1, ht.2]

/-! ### The last two directions -/

/-- Three elements in increasing order are monotone. -/
theorem monotone_three {α : Type} [Preorder α] {x y z : α} (h : x ≤ y) (h' : y ≤ z) :
    Monotone ![x, y, z] :=
  monotone_vecCons.2 ⟨h, monotone_vecCons.2 ⟨h', monotone_vecEmpty⟩⟩

/-- The map out of an index in two directions with given vertices and the label. -/
def planarMap {k k' : Fin 2 → SimplexCategory}
    (v : ∀ r, Fin ((k' r).len + 1) →o Fin ((k r).len + 1)) : Index.mk 1 k ⟶ Index.mk 1 k' :=
  (𝟙 _, Quiver.Hom.op fun r ↦ SimplexCategory.Hom.mk (v r))

/-- It keeps the label. -/
theorem mem_face_planarMap {k k' : Fin 2 → SimplexCategory}
    (v : ∀ r, Fin ((k' r).len + 1) →o Fin ((k r).len + 1)) :
    (0 : Fin 1) ∈ (Local.face (planarMap v)).2 := by
  refine Local.mem_labels.2 ?_
  exact Fin.succ_ne_zero (0 : Fin 1)

/-- On a face of the configuration the axis over the box misses the intervals of the first time,
and its critical values those of the last. -/
theorem pairRegion_first_last {G : Face 1 pairIndex} (hG : G ∈ pairRegion)
    (hl : (0 : Fin 1) ∈ G.2) {u c v : Fin 4} {a e b : Fin 3} (huc : u ≤ c) (hcv : c ≤ v)
    (hae : a ≤ e) (heb : e ≤ b) (hu : u ∈ G.1 0) (hc : c ∈ G.1 0) (hv : v ∈ G.1 0)
    (ha : a ∈ G.1 1) (he : e ∈ G.1 1) (hb : b ∈ G.1 1) {X : ℝ} {s : P}
    (hX : X ∈ Ioo ((pairGrid P).lo 0 u s) ((pairGrid P).hi 0 v s))
    (hμ : pairProfile 0 X ∈ Ioo ((pairGrid P).lo 1 a s) ((pairGrid P).hi 1 b s)) :
    X ∉ Icc ((pairGrid P).lo 0 c s) ((pairGrid P).hi 0 c s) ∧
      (deriv (pairProfile 0) X = 0 →
        pairProfile 0 X ∉ Icc ((pairGrid P).lo 1 e s) ((pairGrid P).hi 1 e s)) := by
  let z := planarMap (k := pairIndex) (k' := fun _ ↦ SimplexCategory.mk 2) fun r ↦ match r with
    | 0 => ⟨(![u, c, v] : Fin 3 → Fin 4), monotone_three huc hcv⟩
    | 1 => ⟨(![a, e, b] : Fin 3 → Fin 3), monotone_three hae heb⟩
  have hle : Local.face z ≤ G := Prod.le_def.2 ⟨fun r x hx ↦ by
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hx
      match r with
      | 0 => change Fin 3 at y; fin_cases y <;> assumption
      | 1 => change Fin 3 at y; fin_cases y <;> assumption,
    fun β _ ↦ Subsingleton.elim 0 β ▸ hl⟩
  have M := signFrames.isFoldModel_pair z (pairRegion.lower hle hG)
  have hs : (Sites.colour z).isSome := (Sites.isSome_colour_iff z).2 (mem_face_planarMap _)
  have hs₀ : ![X, pairProfile 0 X] ∈
      (Sites.faceGrid (pairGrid (Bool × Bool)) z).span (true, true) := fun r ↦ by
    match r with
    | 0 => exact hX
    | 1 => exact hμ
  exact ⟨fun h ↦ M.first hs (true, true) X (1 : Fin 3) hs₀ h,
    fun hd h ↦ M.last hs (true, true) X (1 : Fin 3) hs₀ hd h⟩

/-- The long box along the path misses the axis and the critical values. -/
theorem long_first_last {u c v a e b : Fin 2} (huc : u ≤ c) (hcv : c ≤ v) (hae : a ≤ e)
    (heb : e ≤ b) {X : ℝ} {τ : unitInterval} {s : P}
    (hX : X ∈ Ioo ((pairGrid P).lo 0 (longVertices 0 u) s) ((pairGrid P).hi 0 (longVertices 0 v) s))
    (hμ : pairProfile τ X ∈
      Ioo ((pairGrid P).lo 1 (longVertices 1 a) s) ((pairGrid P).hi 1 (longVertices 1 b) s)) :
    X ∉ Icc ((pairGrid P).lo 0 (longVertices 0 c) s) ((pairGrid P).hi 0 (longVertices 0 c) s) ∧
      (deriv (pairProfile τ) X = 0 → pairProfile τ X ∉
        Icc ((pairGrid P).lo 1 (longVertices 1 e) s) ((pairGrid P).hi 1 (longVertices 1 e) s)) := by
  let z := planarMap (k := Local.unitIndex) (k' := fun _ ↦ SimplexCategory.mk 2)
    fun r ↦ match r with
    | 0 => ⟨(![u, c, v] : Fin 3 → Fin 2), monotone_three huc hcv⟩
    | 1 => ⟨(![a, e, b] : Fin 3 → Fin 2), monotone_three hae heb⟩
  have hs : (Sites.colour z).isSome := (Sites.isSome_colour_iff z).2 (mem_face_planarMap _)
  have M := signFrames.isFoldModel_bend z
  have hs₀ : ![X, pairProfile τ X] ∈
      (Sites.faceGrid (longGrid ((Bool × Bool) × unitInterval)) z).span ((true, true), τ) :=
    fun r ↦ by
    match r with
    | 0 => exact hX
    | 1 => exact hμ
  exact ⟨fun h ↦ M.first hs ((true, true), τ) X (1 : Fin 3) hs₀ h,
    fun hd h ↦ M.last hs ((true, true), τ) X (1 : Fin 3) hs₀ hd h⟩

/-! ### The birth models -/

variable {d : Index (j + 2)}

/-- **The configuration meets the conditions of a birth model.** -/
theorem isBirthModel_pairCubeGrid (kk : ℕ) (z : Index.mk 1 (cubePairIndex j) ⟶ d)
    (hz : Local.face z ∈ cubeRegion j) :
    IsBirthModel kk (faceGrid (pairCubeGrid P j) z) (fun q ↦ pairProfile 0 q.1) (colour z) := by
  have hmem : ∀ i x, vertexMap z i x ∈ (Local.face z).1 i := fun i x ↦
    Finset.mem_image_of_mem _ (Finset.mem_univ x)
  obtain ⟨φ₀, h₀, g₀⟩ := exists_lastVertices (l := 1) (pairGrid P) j (Fin.last j).castSucc 0 rfl
  obtain ⟨φ₁, h₁, g₁⟩ := exists_lastVertices (l := 1) (pairGrid P) j (Fin.last (j + 1)) 1 rfl
  have hG : lastFace j (Local.face z) ∈ pairRegion := hz
  have hl : (colour z).isSome → (0 : Fin 1) ∈ (lastFace j (Local.face z)).2 := fun h ↦ by
    rw [lastFace_snd]
    exact (isSome_colour_iff z).1 h
  refine ⟨IsSmoothAlongFibres.of_contDiff (by unfold pairProfile; fun_prop), ?_, ?_, ?_, ?_⟩
  · intro _ r hr i s h
    obtain ⟨h₁', h₂'⟩ := h
    simp only [MovingGrid.reindex, pairCubeGrid] at h₁' h₂'
    rcases lt_or_eq_of_le (show (r : ℕ) ≤ j by omega) with hrj | hrj
    · rcases prefixGrid_outside (pairGrid P) j r hrj (vertexMap z r i) s with h' | h' <;> linarith
    · obtain rfl : r = (Fin.last j).castSucc := Fin.ext hrj
      rw [(h₀ _).1] at h₁'
      rw [(h₀ _).2] at h₂'
      exact pairGrid_zero_notMem _ s ⟨h₁', h₂'⟩
  · intro _ r hr _ i s t ht X hX
    refine pairProfile_le_add_sq (pairGrid P) hr ht (by simp) ?_ ?_
    · simp only [MovingGrid.reindex, pairCubeGrid, (h₀ _).1, (h₀ _).2] at hX
      exact ⟨(pairGrid_bounds _ 0 s).1.1.trans hX.1.le, hX.2.le.trans (pairGrid_bounds _ 0 s).1.2⟩
    · simp only [MovingGrid.reindex, pairCubeGrid, (h₁ _).1]
      exact (pairGrid_bounds 0 _ s).2.1
  · intro hs s X hX hT i
    simp only [MovingGrid.reindex, pairCubeGrid, (h₀ _).1, (h₀ _).2, (h₁ _).1, (h₁ _).2] at hX hT ⊢
    exact (pairRegion_first_last hG (hl hs) (φ₀.monotone ((vertexMap z _).monotone (Fin.zero_le i)))
      (φ₀.monotone ((vertexMap z _).monotone (Fin.le_last i))) le_rfl
      (φ₁.monotone ((vertexMap z _).monotone (Fin.zero_le (Fin.last _))))
      (g₀ _ _ (hmem _ _)) (g₀ _ _ (hmem _ _)) (g₀ _ _ (hmem _ _)) (g₁ _ _ (hmem _ _))
      (g₁ _ _ (hmem _ _)) (g₁ _ _ (hmem _ _)) hX hT).1
  · intro hs s X hX hT hd i
    simp only [MovingGrid.reindex, pairCubeGrid, (h₀ _).1, (h₀ _).2, (h₁ _).1, (h₁ _).2] at hX hT ⊢
    exact (pairRegion_first_last hG (hl hs) le_rfl
      (φ₀.monotone ((vertexMap z _).monotone (Fin.zero_le (Fin.last _))))
      (φ₁.monotone ((vertexMap z _).monotone (Fin.zero_le i)))
      (φ₁.monotone ((vertexMap z _).monotone (Fin.le_last i)))
      (g₀ _ _ (hmem _ _)) (g₀ _ _ (hmem _ _)) (g₀ _ _ (hmem _ _)) (g₁ _ _ (hmem _ _))
      (g₁ _ _ (hmem _ _)) (g₁ _ _ (hmem _ _)) hX hT).2 hd

/-- **The path of long boxes meets the conditions of a birth model.** -/
theorem isBirthModel_longCubeGrid (kk : ℕ) (z : Index.mk 1 (cubeIndex (j + 2)) ⟶ d) :
    IsBirthModel kk (faceGrid (longCubeGrid (P × unitInterval) j) z)
      (fun q : ℝ × (P × unitInterval) ↦ pairProfile q.2.2 q.1) (colour z) := by
  have h₀ := prefixGrid_cubeBox_last (pairGrid (P × unitInterval)) longVertices j
    (Fin.last j).castSucc 0 rfl
  have h₁ := prefixGrid_cubeBox_last (pairGrid (P × unitInterval)) longVertices j
    (Fin.last (j + 1)) 1 rfl
  refine ⟨IsSmoothAlongFibres.of_contDiff_param (g := fun z : ℝ × ℝ ↦ pairProfile z.2 z.1)
    (by unfold pairProfile; fun_prop) (φ := fun p : P × unitInterval ↦ (p.2 : ℝ))
    (continuous_subtype_val.comp continuous_snd) univ, ?_, ?_, ?_, ?_⟩
  · intro _ r hr i s h
    obtain ⟨h₁', h₂'⟩ := h
    simp only [MovingGrid.reindex, longCubeGrid, pairCubeGrid,
      OrderEmbedding.toOrderHom_coe] at h₁' h₂'
    rcases lt_or_eq_of_le (show (r : ℕ) ≤ j by omega) with hrj | hrj
    · rcases prefixGrid_outside (pairGrid _) j r hrj (cubeBox j longVertices r
        (vertexMap z r i)) s with h' | h' <;> linarith
    · obtain rfl : r = (Fin.last j).castSucc := Fin.ext hrj
      rw [(h₀ _).1] at h₁'
      rw [(h₀ _).2] at h₂'
      exact pairGrid_zero_notMem _ s ⟨h₁', h₂'⟩
  · intro _ r hr _ i s t ht X hX
    refine pairProfile_le_add_sq (pairGrid _) hr ht s.2.2 ?_ ?_
    · simp only [MovingGrid.reindex, longCubeGrid, pairCubeGrid, OrderEmbedding.toOrderHom_coe,
        (h₀ _).1, (h₀ _).2] at hX
      exact ⟨(pairGrid_bounds _ 0 s).1.1.trans hX.1.le, hX.2.le.trans (pairGrid_bounds _ 0 s).1.2⟩
    · simp only [MovingGrid.reindex, longCubeGrid, pairCubeGrid, OrderEmbedding.toOrderHom_coe,
        (h₁ _).1]
      exact (pairGrid_bounds 0 _ s).2.1
  · intro _ s X hX hT i
    simp only [MovingGrid.reindex, longCubeGrid, pairCubeGrid, OrderEmbedding.toOrderHom_coe,
      (h₀ _).1, (h₀ _).2, (h₁ _).1, (h₁ _).2] at hX hT ⊢
    exact (long_first_last ((vertexMap z _).monotone (Fin.zero_le i))
      ((vertexMap z _).monotone (Fin.le_last i)) le_rfl
      ((vertexMap z _).monotone (Fin.zero_le (Fin.last _))) hX hT).1
  · intro _ s X hX hT hd i
    simp only [MovingGrid.reindex, longCubeGrid, pairCubeGrid, OrderEmbedding.toOrderHom_coe,
      (h₀ _).1, (h₀ _).2, (h₁ _).1, (h₁ _).2] at hX hT ⊢
    exact (long_first_last le_rfl ((vertexMap z _).monotone (Fin.zero_le (Fin.last _)))
      ((vertexMap z _).monotone (Fin.zero_le i)) ((vertexMap z _).monotone (Fin.le_last i))
      hX hT).2 hd

/-! ### Critical points -/

/-- A critical point of the standard cubic above its old data is the lower one. -/
theorem eq_one_of_mem_pairOld {G : Face 1 pairIndex} (hG : G ∈ pairOld) (hl : (0 : Fin 1) ∈ G.2)
    {u v : Fin 4} {a b : Fin 3} (hu : u ∈ G.1 0) (hv : v ∈ G.1 0) (ha : a ∈ G.1 1)
    (hb : b ∈ G.1 1) {X : ℝ} {s : P}
    (hX : X ∈ Ioo ((pairGrid P).lo 0 u s) ((pairGrid P).hi 0 v s))
    (hμ : pairProfile 0 X ∈ Ioo ((pairGrid P).lo 1 a s) ((pairGrid P).hi 1 b s))
    (hd : deriv (pairProfile 0) X = 0) : X = 1 := by
  rcases pairProfile_zero_critical hd with ⟨rfl, -⟩ | ⟨rfl, e⟩
  · rfl
  exfalso
  rw [e] at hμ
  obtain ⟨⟨⟨⟨⟨⟨-, g₂⟩, g₃⟩, g₄⟩, g₅⟩, g₆⟩, g₇⟩ := hG
  change (-1 : ℝ) ∈ Ioo ((![-4, -5 / 8, -1 / 32, 3] : Fin 4 → ℝ) u)
    ((![-3, -3 / 8, -1 / 64, 4] : Fin 4 → ℝ) v) at hX
  change (1 : ℝ) ∈ Ioo ((![-3, 1 / 16, 2] : Fin 3 → ℝ) a)
    ((![-2, 1 / 8, 3] : Fin 3 → ℝ) b) at hμ
  obtain rfl : u = 0 := by
    fin_cases u <;> first | rfl | (simp at hX; linarith [hX.1])
  obtain rfl : b = 2 := by
    fin_cases b <;> first | rfl | (simp at hμ; linarith [hμ.2])
  have one : ∀ {x : Fin 4} {y : Fin 3}, v = x → a = y →
      G ∈ Local.avoiding (k := pairIndex) ({x} : Finset (Fin 4)) ({y, 2} : Finset (Fin 3)) →
      False := by
    rintro x y rfl rfl g
    exact g ⟨hl, Finset.singleton_subset_iff.2 hv,
      Finset.insert_subset ha (Finset.singleton_subset_iff.2 hb)⟩
  have two : ∀ {x : Fin 4} {y : Fin 3}, v = x → a = y →
      G ∈ Local.avoiding (k := pairIndex) ({0, x} : Finset (Fin 4)) ({y, 2} : Finset (Fin 3)) →
      False := by
    rintro x y rfl rfl g
    exact g ⟨hl, Finset.insert_subset hu (Finset.singleton_subset_iff.2 hv),
      Finset.insert_subset ha (Finset.singleton_subset_iff.2 hb)⟩
  fin_cases v <;> fin_cases a <;> first
    | exact one rfl rfl g₄
    | exact one rfl rfl g₃
    | exact one rfl rfl g₂
    | exact two rfl rfl g₇
    | exact two rfl rfl g₅
    | exact two rfl rfl g₆
    | (simp at hX hμ)

/-- **On the old faces a critical point of the axis over the box is the lower one.** -/
theorem eq_one_of_mem_cubeOld (z : Index.mk 1 (cubePairIndex j) ⟶ d)
    (hz : Local.face z ∈ cubeOld j) (hl : (0 : Fin 1) ∈ (Local.face z).2) {s : P} {X : ℝ}
    (hlow : ∀ i : Fin (j + 2), (i : ℕ) < j →
      (0 : ℝ) ∈ Ioo ((faceGrid (pairCubeGrid P j) z).lo i 0 s)
        ((faceGrid (pairCubeGrid P j) z).hi i (Fin.last _) s))
    (hX : X ∈ Ioo ((faceGrid (pairCubeGrid P j) z).lo (Fin.last j).castSucc 0 s)
      ((faceGrid (pairCubeGrid P j) z).hi (Fin.last j).castSucc (Fin.last _) s))
    (hμ : pairProfile 0 X ∈
      Ioo ((faceGrid (pairCubeGrid P j) z).lo (Fin.last (j + 1)) 0 s)
        ((faceGrid (pairCubeGrid P j) z).hi (Fin.last (j + 1)) (Fin.last _) s))
    (hd : deriv (pairProfile 0) X = 0) : X = 1 := by
  rcases hz.2 with hG | hends
  · have hmem : ∀ i x, vertexMap z i x ∈ (Local.face z).1 i := fun i x ↦
      Finset.mem_image_of_mem _ (Finset.mem_univ x)
    obtain ⟨φ₀, h₀, g₀⟩ :=
      exists_lastVertices (l := 1) (pairGrid P) j (Fin.last j).castSucc 0 rfl
    obtain ⟨φ₁, h₁, g₁⟩ := exists_lastVertices (l := 1) (pairGrid P) j (Fin.last (j + 1)) 1 rfl
    simp only [MovingGrid.reindex, pairCubeGrid, (h₀ _).1, (h₀ _).2, (h₁ _).1, (h₁ _).2] at hX hμ
    exact eq_one_of_mem_pairOld hG (by rw [lastFace_snd]; exact hl) (g₀ _ _ (hmem _ _))
      (g₀ _ _ (hmem _ _)) (g₁ _ _ (hmem _ _)) (g₁ _ _ (hmem _ _)) hX hμ hd
  · obtain ⟨i, hi, h⟩ := exists_zero_notMem_of_mem_cubeEnds (pairGrid P) z hends s
    exact absurd (hlow i hi) h

/-- The intervals of the long box are left of `-2` or right of `2`. -/
theorem pairGrid_long_outside (a : Fin 2) (s : P) :
    ((pairGrid P).hi 0 (longVertices 0 a) s ≤ -3 ∨ 3 ≤ (pairGrid P).lo 0 (longVertices 0 a) s) ∧
      ((pairGrid P).hi 1 (longVertices 1 a) s ≤ -2 ∨
        2 ≤ (pairGrid P).lo 1 (longVertices 1 a) s) := by
  change ((![-3, -3 / 8, -1 / 64, 4] : Fin 4 → ℝ) ((![0, 3] : Fin 2 → Fin 4) a) ≤ -3 ∨
      (3 : ℝ) ≤ (![-4, -5 / 8, -1 / 32, 3] : Fin 4 → ℝ) ((![0, 3] : Fin 2 → Fin 4) a)) ∧
    ((![-2, 1 / 8, 3] : Fin 3 → ℝ) ((![0, 2] : Fin 2 → Fin 3) a) ≤ -2 ∨
      (2 : ℝ) ≤ (![-3, 1 / 16, 2] : Fin 3 → ℝ) ((![0, 2] : Fin 2 → Fin 3) a))
  fin_cases a <;> simp

/-- **On the boundary of the long box no critical point of the axis lies over the box.** -/
theorem deriv_pairProfile_ne_zero_of_mem_boundary (z : Index.mk 1 (cubeIndex (j + 2)) ⟶ d)
    (hz : Local.face z ∈ Local.boundary 1 (cubeIndex (j + 2)))
    (hl : (0 : Fin 1) ∈ (Local.face z).2) {s : P × unitInterval} {X : ℝ}
    (hlow : ∀ i : Fin (j + 2), (i : ℕ) < j → (0 : ℝ) ∈
      Ioo ((faceGrid (longCubeGrid (P × unitInterval) j) z).lo i 0 s)
        ((faceGrid (longCubeGrid (P × unitInterval) j) z).hi i (Fin.last _) s))
    (hX : X ∈ Ioo
      ((faceGrid (longCubeGrid (P × unitInterval) j) z).lo
        (Fin.last j).castSucc 0 s)
      ((faceGrid (longCubeGrid (P × unitInterval) j) z).hi
        (Fin.last j).castSucc (Fin.last _) s))
    (hμ : pairProfile s.2 X ∈ Ioo
      ((faceGrid (longCubeGrid (P × unitInterval) j) z).lo (Fin.last (j + 1)) 0 s)
      ((faceGrid (longCubeGrid (P × unitInterval) j) z).hi (Fin.last (j + 1))
        (Fin.last _) s)) :
    deriv (pairProfile s.2) X ≠ 0 := fun hd ↦ by
  obtain ⟨hμ₁, hX₁⟩ := pairProfile_critical s.2.2.1 hd
  obtain ⟨r, hr⟩ : ∃ r, ∀ x y, vertexMap z r x = vertexMap z r y := by
    rw [boundary_cubeIndex] at hz
    by_contra hne
    simp only [not_exists, not_forall] at hne
    refine hz ⟨fun r ↦ ?_, Finset.eq_univ_of_forall fun β ↦ Subsingleton.elim 0 β ▸ hl⟩
    obtain ⟨x, y, hxy⟩ := hne r
    have hall : ∀ w : Fin 2, w ∈ (Local.face z).1 r := fun w ↦ by
      rcases eq_or_eq_of_ne_fin_two (x := vertexMap z r x) (y := vertexMap z r y) hxy w with
        h | h <;>
        exact h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
    exact ⟨hall 0, hall 1⟩
  obtain ⟨hX', hX''⟩ := abs_le.1 hX₁
  obtain ⟨hμ', hμ''⟩ := abs_le.1 hμ₁
  rcases lt_trichotomy (r : ℕ) j with hr' | hr' | hr'
  · obtain ⟨h, h'⟩ := hlow r hr'
    simp only [MovingGrid.reindex, longCubeGrid, pairCubeGrid, hr (Fin.last _) 0] at h h'
    rcases prefixGrid_outside (pairGrid (P × unitInterval)) j r hr'
      (cubeBox j longVertices r (vertexMap z r 0)) s with e | e <;>
      simp only [OrderEmbedding.toOrderHom_coe] at h h' <;> linarith
  · obtain rfl : r = (Fin.last j).castSucc := Fin.ext hr'
    have h₀ := prefixGrid_cubeBox_last (pairGrid (P × unitInterval)) longVertices j
      (Fin.last j).castSucc 0 rfl
    simp only [MovingGrid.reindex, longCubeGrid, pairCubeGrid, hr (Fin.last _) 0,
      OrderEmbedding.toOrderHom_coe, (h₀ _).1, (h₀ _).2] at hX
    rcases (pairGrid_long_outside (vertexMap z (Fin.last j).castSucc 0) s).1 with e | e <;>
      linarith [hX.1, hX.2]
  · obtain rfl : r = Fin.last (j + 1) := Fin.ext (by simp; omega)
    have h₁ := prefixGrid_cubeBox_last (pairGrid (P × unitInterval)) longVertices j
      (Fin.last (j + 1)) 1 rfl
    simp only [MovingGrid.reindex, longCubeGrid, pairCubeGrid, hr (Fin.last _) 0,
      OrderEmbedding.toOrderHom_coe, (h₁ _).1, (h₁ _).2] at hμ
    rcases (pairGrid_long_outside (vertexMap z (Fin.last (j + 1)) 0) s).2 with e | e <;>
      linarith [hμ.1, hμ.2]

/-- At the end of the path the cubic has no critical points. -/
theorem deriv_pairProfile_one_ne_zero (X : ℝ) : deriv (pairProfile 1) X ≠ 0 := by
  rw [(iteratedDeriv_pairProfile 1 X).1]
  nlinarith [sq_nonneg X]

end CobordismGeneral.Generation
