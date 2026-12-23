import Canon.AlgebraicTopology.Operad.LittleCubeMap
import Canon.AlgebraicTopology.Operad.LittleCubes
import Canon.Lemmas.FoundationalLemmas.RectilinearCubes.Bounds
import Canon.Lemmas.FoundationalLemmas.RectilinearCubes.LittleCubeMaps
import Mathlib.Tactic

/-!
# Tests for `Operad.IsLittleCube`

Examples (every admissible pair of corners, the inclusion, a quarter-size interval), maps that are
not little cubes (a constant, the swap of the two coordinates, the flip of the interval), first
properties (an embedding, image an open box, corners determined by the map, closed under
composition) and the agreement with the little cubes `Operad.LittleCube` given by their corners
and with the rectilinear embeddings of `(-1, 1)ⁿ`.
-/

namespace Operad

namespace LittleCubeMapSanity

/-- The open unit cube. -/
abbrev openCube (n : ℕ) : Set (Fin n → ℝ) := Set.univ.pi fun _ => Set.Ioo (0 : ℝ) 1

/-- The closed unit cube. -/
abbrev closedCube (n : ℕ) : Set (Fin n → ℝ) := Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1

/-- The map `t ↦ ((yᵢ - xᵢ) tᵢ + xᵢ)ᵢ` of the open cube to the closed cube, for `0 ≤ x < y ≤ 1`. -/
def boxMap {n : ℕ} (x y : Fin n → ℝ) (h : ∀ i, 0 ≤ x i ∧ x i < y i ∧ y i ≤ 1) :
    openCube n → closedCube n := fun t =>
  ⟨fun i => (y i - x i) * t.1 i + x i, fun i _ => by
    obtain ⟨h0, h1, h2⟩ := h i
    obtain ⟨t0, t1⟩ := t.2 i (Set.mem_univ i)
    constructor <;> nlinarith⟩

/-- The inclusion of the open unit cube into the closed unit cube. -/
def inclusion (n : ℕ) : openCube n → closedCube n := fun t =>
  ⟨t.1, fun i hi => Set.Ioo_subset_Icc_self (t.2 i hi)⟩

/-- A constant map of the open interval to the point `1 / 2`. -/
noncomputable def constHalf : openCube 1 → closedCube 1 := fun _ =>
  ⟨fun _ => 1 / 2, fun _ _ => by constructor <;> norm_num⟩

/-- The interval `(0, 1)` mapped onto `(1 / 4, 1 / 2)` by `t ↦ t / 4 + 1 / 4`. -/
noncomputable def quarter : openCube 1 → closedCube 1 := fun t =>
  ⟨fun i => (1 / 2 - 1 / 4) * t.1 i + 1 / 4, fun i _ => by
    obtain ⟨t0, t1⟩ := t.2 i (Set.mem_univ i)
    constructor <;> nlinarith⟩

/-- The flip `t ↦ 1 - t` of the interval. -/
def flip : openCube 1 → closedCube 1 := fun t =>
  ⟨fun i => 1 - t.1 i, fun i _ => by
    obtain ⟨t0, t1⟩ := t.2 i (Set.mem_univ i)
    constructor <;> linarith⟩

/-- The swap `(t₀, t₁) ↦ (t₁, t₀)` of the two coordinates of the square. -/
def swap : openCube 2 → closedCube 2 := fun t =>
  ⟨fun i => t.1 (Equiv.swap 0 1 i), fun i _ =>
    Set.Ioo_subset_Icc_self (t.2 (Equiv.swap 0 1 i) (Set.mem_univ _))⟩

/-- The point of the open cube with all coordinates `a`, for `0 < a < 1`. -/
def diag (n : ℕ) (a : ℝ) (h0 : 0 < a) (h1 : a < 1) : openCube n := ⟨fun _ => a, fun _ _ => ⟨h0, h1⟩⟩

end LittleCubeMapSanity

open LittleCubeMapSanity

section Examples

/-- Every choice of corners `0 ≤ xᵢ < yᵢ ≤ 1` gives a little cube. -/
theorem isLittleCube_boxMap {n : ℕ} (x y : Fin n → ℝ) (h : ∀ i, 0 ≤ x i ∧ x i < y i ∧ y i ≤ 1) :
    IsLittleCube (boxMap x y h) :=
  ⟨x, y, h, fun _ _ => rfl⟩

/-- The inclusion of the open cube into the closed cube is a little cube, with corners `0`
and `1`. -/
theorem isLittleCube_inclusion (n : ℕ) : IsLittleCube (inclusion n) :=
  ⟨fun _ => 0, fun _ => 1, fun _ => ⟨le_rfl, zero_lt_one, le_rfl⟩, fun t i => by
    show t.1 i = (1 - 0) * t.1 i + 0
    ring⟩

/-- The inclusion of the open interval into the closed interval is a little `1`-cube. -/
theorem isLittleCube_inclusion_one : IsLittleCube (inclusion 1) :=
  isLittleCube_inclusion 1

/-- The map `t ↦ t / 4 + 1 / 4` is a little `1`-cube, with corners `1 / 4` and `1 / 2`. -/
theorem isLittleCube_quarter : IsLittleCube quarter :=
  ⟨fun _ => 1 / 4, fun _ => 1 / 2, fun _ => by norm_num, fun _ _ => rfl⟩

/-- Value: the little cube with corners `(1 / 4, 0)` and `(1 / 2, 1)` sends the centre of the
square to `(3 / 8, 1 / 2)`. -/
theorem boxMap_centre :
    (boxMap ![1 / 4, 0] ![1 / 2, 1] (by intro i; fin_cases i <;> norm_num)
      (diag 2 (1 / 2) (by norm_num) (by norm_num))).1 = ![3 / 8, 1 / 2] := by
  funext i
  fin_cases i <;> norm_num [boxMap, diag]

end Examples

section NonExamples

/-- A constant map is not a little cube: the corners must differ. -/
theorem not_isLittleCube_constHalf : ¬ IsLittleCube constHalf := by
  rintro ⟨x, y, h, hf⟩
  have a := hf (diag 1 (1 / 4) (by norm_num) (by norm_num)) 0
  have b := hf (diag 1 (1 / 2) (by norm_num) (by norm_num)) 0
  change (1 / 2 : ℝ) = (y 0 - x 0) * (1 / 4) + x 0 at a
  change (1 / 2 : ℝ) = (y 0 - x 0) * (1 / 2) + x 0 at b
  linarith [(h 0).2.1]

/-- The flip `t ↦ 1 - t` of the interval is not a little cube: the factors are increasing. -/
theorem not_isLittleCube_flip : ¬ IsLittleCube flip := by
  rintro ⟨x, y, h, hf⟩
  have a := hf (diag 1 (1 / 4) (by norm_num) (by norm_num)) 0
  have b := hf (diag 1 (1 / 2) (by norm_num) (by norm_num)) 0
  change (1 - 1 / 4 : ℝ) = (y 0 - x 0) * (1 / 4) + x 0 at a
  change (1 - 1 / 2 : ℝ) = (y 0 - x 0) * (1 / 2) + x 0 at b
  linarith [(h 0).2.1]

/-- The swap of the two coordinates of the square is not a little cube: the `i`-th coordinate of
the image depends on the `i`-th coordinate only. -/
theorem not_isLittleCube_swap : ¬ IsLittleCube swap := by
  rintro ⟨x, y, h, hf⟩
  have a := hf ⟨![1 / 4, 1 / 4], by intro i _; fin_cases i <;> constructor <;> norm_num⟩ 0
  have b := hf ⟨![1 / 2, 1 / 4], by intro i _; fin_cases i <;> constructor <;> norm_num⟩ 0
  change (1 / 4 : ℝ) = (y 0 - x 0) * (1 / 4) + x 0 at a
  change (1 / 4 : ℝ) = (y 0 - x 0) * (1 / 2) + x 0 at b
  linarith [(h 0).2.1]

end NonExamples

section Properties

/-- The corners of a little cube are determined by the map. -/
theorem corners_unique {n : ℕ} (f : LittleCubeMapSanity.openCube n → closedCube n) (x y x' y' :
    Fin n → ℝ)
    (hf : ∀ t i, (f t).1 i = (y i - x i) * t.1 i + x i)
    (hf' : ∀ t i, (f t).1 i = (y' i - x' i) * t.1 i + x' i) : x = x' ∧ y = y' := by
  have key : ∀ i, x i = x' i ∧ y i = y' i := fun i => by
    have a := (hf (diag n (1 / 4) (by norm_num) (by norm_num)) i).symm.trans
      (hf' (diag n (1 / 4) (by norm_num) (by norm_num)) i)
    have b := (hf (diag n (1 / 2) (by norm_num) (by norm_num)) i).symm.trans
      (hf' (diag n (1 / 2) (by norm_num) (by norm_num)) i)
    change (y i - x i) * (1 / 4) + x i = (y' i - x' i) * (1 / 4) + x' i at a
    change (y i - x i) * (1 / 2) + x i = (y' i - x' i) * (1 / 2) + x' i at b
    constructor <;> linarith
  exact ⟨funext fun i => (key i).1, funext fun i => (key i).2⟩

/-- A little cube determines, and is determined by, its `2n` numbers: exactly one pair of corners
gives it. -/
theorem IsLittleCube.existsUnique_corners {n : ℕ}
    {f : LittleCubeMapSanity.openCube n → closedCube n} (hf : IsLittleCube f) :
    ∃! p : (Fin n → ℝ) × (Fin n → ℝ), (∀ i, 0 ≤ p.1 i ∧ p.1 i < p.2 i ∧ p.2 i ≤ 1) ∧
      ∀ t i, (f t).1 i = (p.2 i - p.1 i) * t.1 i + p.1 i := by
  obtain ⟨x, y, h, hf⟩ := hf
  refine ⟨(x, y), ⟨h, hf⟩, fun p hp => ?_⟩
  obtain ⟨h1, h2⟩ := corners_unique f p.1 p.2 x y hp.2 hf
  exact Prod.ext h1 h2

/-- A little cube is injective. -/
theorem IsLittleCube.injective {n : ℕ} {f : LittleCubeMapSanity.openCube n → closedCube n} (hf :
    IsLittleCube f) :
    Function.Injective f := by
  obtain ⟨x, y, h, hf⟩ := hf
  intro s t hst
  apply Subtype.ext
  funext i
  have e : (f s).1 i = (f t).1 i := by rw [hst]
  rw [hf, hf] at e
  have hpos : 0 < y i - x i := sub_pos.2 (h i).2.1
  nlinarith

/-- The image of a little cube with corners `x` and `y` is the open box `∏ᵢ (xᵢ, yᵢ)`. -/
theorem IsLittleCube.range_eq {n : ℕ} {f : LittleCubeMapSanity.openCube n → closedCube n} (hf :
    IsLittleCube f) :
    ∃ x y : Fin n → ℝ, (∀ i, 0 ≤ x i ∧ x i < y i ∧ y i ≤ 1) ∧
      Set.range (fun t => (f t).1) = Set.univ.pi fun i => Set.Ioo (x i) (y i) := by
  obtain ⟨x, y, h, hf⟩ := hf
  refine ⟨x, y, h, Set.eq_of_subset_of_subset ?_ ?_⟩
  · rintro _ ⟨t, rfl⟩ i -
    obtain ⟨t0, t1⟩ := t.2 i (Set.mem_univ i)
    have hpos : 0 < y i - x i := sub_pos.2 (h i).2.1
    show x i < (f t).1 i ∧ (f t).1 i < y i
    rw [hf]
    constructor <;> nlinarith
  · intro p hp
    have hpos : ∀ i, 0 < y i - x i := fun i => sub_pos.2 (h i).2.1
    refine ⟨⟨fun i => (p i - x i) / (y i - x i), fun i _ => ?_⟩, funext fun i => ?_⟩
    · obtain ⟨p0, p1⟩ := hp i (Set.mem_univ i)
      exact ⟨div_pos (sub_pos.2 p0) (hpos i), (div_lt_one (hpos i)).2 (by linarith)⟩
    · show (f _).1 i = p i
      rw [hf]
      show (y i - x i) * ((p i - x i) / (y i - x i)) + x i = p i
      rw [mul_div_cancel₀ _ (hpos i).ne']
      ring

/-- A little cube is an embedding of the open cube: the topology of the open cube is the one
that its image inherits from the closed cube. -/
theorem IsLittleCube.isEmbedding {n : ℕ} {f : LittleCubeMapSanity.openCube n → closedCube n}
    (hf : IsLittleCube f) : Topology.IsEmbedding f := by
  obtain ⟨x, y, h, hf⟩ := hf
  let e : (Fin n → ℝ) ≃ₜ (Fin n → ℝ) := Homeomorph.piCongrRight fun i =>
    (Homeomorph.mulLeft₀ (y i - x i) (sub_pos.2 (h i).2.1).ne').trans (Homeomorph.addRight (x i))
  have he : Subtype.val ∘ f = e ∘ Subtype.val := funext fun t => funext fun i => hf t i
  exact (Topology.IsEmbedding.of_comp_iff Topology.IsEmbedding.subtypeVal).1
    (he ▸ e.isEmbedding.comp Topology.IsEmbedding.subtypeVal)

/-- A composite of two little cubes is a little cube. -/
theorem IsLittleCube.comp {n : ℕ} {f g : LittleCubeMapSanity.openCube n → closedCube n}
    (hf : IsLittleCube f) (hg : IsLittleCube g) :
    ∃ h : LittleCubeMapSanity.openCube n → LittleCubeMapSanity.openCube n,
      (∀ t, (h t).1 = (g t).1) ∧ IsLittleCube (f ∘ h) :=
  ⟨fun t => ⟨(g t).1, FoundationalLemmas.RectilinearCubes.isLittleCube_apply_mem_Ioo hg t⟩,
    fun _ => rfl, FoundationalLemmas.RectilinearCubes.isLittleCube_comp hf hg⟩

/-- As the values lie in the closed cube, the bounds `0 ≤ xᵢ` and `yᵢ ≤ 1` on the corners follow
from the formula: only `xᵢ < yᵢ` has to be asked. -/
theorem isLittleCube_iff_lt {n : ℕ} (f : LittleCubeMapSanity.openCube n → closedCube n) :
    IsLittleCube f ↔ ∃ x y : Fin n → ℝ, (∀ i, x i < y i) ∧
      ∀ t i, (f t).1 i = (y i - x i) * t.1 i + x i :=
  FoundationalLemmas.RectilinearCubes.isLittleCube_iff_lt f

end Properties

section Link

/-- Agreement with the little cubes `Operad.LittleCube` given by their corners: a map of the
open cube to the closed cube is a little cube exactly when it is the embedding of some
`LittleCube`. -/
theorem isLittleCube_iff_exists_littleCube {n : ℕ} (f :
    LittleCubeMapSanity.openCube n → closedCube n) :
    IsLittleCube f ↔ ∃ c : LittleCube n, ∀ t, (f t).1 = c.toFun t.1 := by
  constructor
  · rintro ⟨x, y, h, hf⟩
    exact ⟨⟨x, y, fun i => (h i).1, fun i => (h i).2.1, fun i => (h i).2.2⟩, fun t =>
      funext fun i => hf t i⟩
  · rintro ⟨c, hc⟩
    exact ⟨c.lo, c.hi, fun i => ⟨c.zero_le_lo i, c.lo_lt_hi i, c.hi_le_one i⟩, fun t i =>
      congrFun (hc t) i⟩

/-- In the coordinates `x = 2 t - 1` the little cubes are the rectilinear embeddings of one copy
of `(-1, 1)ⁿ` in itself. -/
theorem isLittleCube_iff_exists_isRectEmbedding {n : ℕ}
    (f : LittleCubeMapSanity.openCube n → closedCube n) :
    IsLittleCube f ↔ ∃ c : Fin 1 → (Fin n → ℝ) × (Fin n → ℝ), IsRectEmbedding c ∧
      ∀ t i, 2 * (f t).1 i - 1 = rectilinearMap (c 0) (fun j => 2 * t.1 j - 1) i :=
  FoundationalLemmas.RectilinearCubes.isLittleCube_iff_exists_isRectEmbedding f

end Link

end Operad
