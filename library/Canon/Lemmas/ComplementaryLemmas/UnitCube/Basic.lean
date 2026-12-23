import Canon.Lemmas.Manifold.CornerWall
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# The unit cube as a manifold with corners

The cube `[0,1]^k` is a compact smooth manifold with corners modelled on the quadrant `ℝᵏ₊`, with
one chart at each vertex. Its connected faces are the `2k` sides `xᵢ = 0` and `xᵢ = 1`, and with
the pairs of opposite sides as faces, in the order of the coordinates, it is a `⟨k⟩`-manifold.

## Main definitions

* `ComplementaryLemmas.UnitCube`: the unit cube.
* `ComplementaryLemmas.UnitCube.side`: the side `xᵢ = a` of the cube.
* `ComplementaryLemmas.UnitCube.janich`: the cube as a `⟨k⟩`-manifold.

## Main results

* `ComplementaryLemmas.UnitCube.cornerIndex_eq`: the depth of a point is the number of its coordinates
  that are `0` or `1`.
* `ComplementaryLemmas.UnitCube.connectedFaces_eq`: the connected faces are the sides.
-/

open Set Topology Manifold ChartedSpace
open scoped ContDiff

noncomputable section

namespace ComplementaryLemmas

/-- The unit cube `[0,1]^k`. -/
def UnitCube (k : ℕ) : Type := Fin k → unitInterval

namespace UnitCube

variable {k : ℕ}

/-- The product topology on the cube. -/
instance : TopologicalSpace (UnitCube k) :=
  inferInstanceAs (TopologicalSpace (Fin k → unitInterval))

/-- The cube is compact. -/
instance : CompactSpace (UnitCube k) := inferInstanceAs (CompactSpace (Fin k → unitInterval))

/-- The cube is a Hausdorff space. -/
instance : T2Space (UnitCube k) := inferInstanceAs (T2Space (Fin k → unitInterval))

/-- The `i`-th coordinate of a point of the cube, a point of the interval. -/
def entry (x : UnitCube k) (i : Fin k) : unitInterval := (show Fin k → unitInterval from x) i

/-- The `i`-th coordinate of a point of the cube, a real number. -/
def coord (x : UnitCube k) (i : Fin k) : ℝ := x.entry i

/-- A coordinate is at least `0`. -/
theorem coord_nonneg (x : UnitCube k) (i : Fin k) : 0 ≤ x.coord i := (x.entry i).2.1

/-- A coordinate is at most `1`. -/
theorem coord_le_one (x : UnitCube k) (i : Fin k) : x.coord i ≤ 1 := (x.entry i).2.2

/-- Two points with the same coordinates are equal. -/
theorem ext_coord {x y : UnitCube k} (h : ∀ i, x.coord i = y.coord i) : x = y :=
  funext fun i => Subtype.ext (h i)

/-- The coordinates are continuous functions on the cube. -/
theorem continuous_coord (i : Fin k) : Continuous fun x : UnitCube k => x.coord i :=
  continuous_subtype_val.comp (continuous_apply (A := fun _ : Fin k => unitInterval) i)

/-- `t` or `1 - t`: a coordinate counted from one of the two ends of the interval. -/
def flip (s : Bool) (t : ℝ) : ℝ := bif s then 1 - t else t

/-- Counting from the same end twice gives the coordinate back. -/
@[simp] theorem flip_flip (s : Bool) (t : ℝ) : flip s (flip s t) = t := by
  cases s <;> simp [flip]

/-- The number counted from an end is again in `[0,1]`. -/
theorem flip_mem {s : Bool} {t : ℝ} (h : t ∈ Icc (0 : ℝ) 1) : flip s t ∈ Icc (0 : ℝ) 1 := by
  cases s
  · exact h
  · exact ⟨by simp [flip, h.2], by simp [flip, h.1]⟩

/-- Counting from an end is a smooth function. -/
theorem contDiff_flip (s : Bool) {n : WithTop ℕ∞} : ContDiff ℝ n (flip s) := by
  cases s
  · exact contDiff_id
  · exact contDiff_const.sub contDiff_id

/-- The chart of the cube at the vertex `s`: each coordinate is counted from the end of the
interval at which the vertex lies. -/
def vertexChart (s : Fin k → Bool) : OpenPartialHomeomorph (UnitCube k) (EuclideanQuadrant k) where
  toFun x := ⟨WithLp.toLp 2 fun i => flip (s i) (x.coord i), fun i => (flip_mem (x.entry i).2).1⟩
  invFun y i := projIcc 0 1 zero_le_one (flip (s i) (y.1 i))
  source := {x | ∀ i, flip (s i) (x.coord i) < 1}
  target := {y | ∀ i, y.1 i < 1}
  map_source' _ hx := hx
  map_target' y hy i := by
    show flip (s i) (projIcc 0 1 zero_le_one (flip (s i) (y.1 i)) : unitInterval) < 1
    rw [projIcc_of_mem zero_le_one (flip_mem ⟨y.2 i, (hy i).le⟩), flip_flip]
    exact hy i
  left_inv' x _ := ext_coord fun i => by
    show ((projIcc 0 1 zero_le_one (flip (s i) (flip (s i) (x.coord i))) : unitInterval) : ℝ) = _
    rw [flip_flip, projIcc_of_mem zero_le_one ⟨x.coord_nonneg i, x.coord_le_one i⟩]
  right_inv' y hy := by
    refine EuclideanQuadrant.ext _ _ ?_
    ext i
    show flip (s i) (projIcc 0 1 zero_le_one (flip (s i) (y.1 i)) : unitInterval) = y.1 i
    rw [projIcc_of_mem zero_le_one (flip_mem ⟨y.2 i, (hy i).le⟩), flip_flip]
  open_source := by
    have : {x : UnitCube k | ∀ i, flip (s i) (x.coord i) < 1} =
        ⋂ i, {x | flip (s i) (x.coord i) < 1} := by ext; simp
    rw [this]
    exact isOpen_iInter_of_finite fun i => isOpen_lt
      ((contDiff_flip (s i) (n := 0)).continuous.comp (continuous_coord i)) continuous_const
  open_target := by
    have : {y : EuclideanQuadrant k | ∀ i, y.1 i < 1} = ⋂ i, {y | y.1 i < 1} := by ext; simp
    rw [this]
    exact isOpen_iInter_of_finite fun i => isOpen_lt
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_subtype_val) continuous_const
  continuousOn_toFun := by
    refine Continuous.continuousOn (Continuous.subtype_mk ?_ _)
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
      (contDiff_flip (s i) (n := 0)).continuous.comp (continuous_coord i))
  continuousOn_invFun := by
    refine Continuous.continuousOn (continuous_pi fun i => continuous_projIcc.comp ?_)
    exact (contDiff_flip (s i) (n := 0)).continuous.comp
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_subtype_val)

/-- The coordinates in the chart at a vertex. -/
theorem vertexChart_apply (s : Fin k → Bool) (x : UnitCube k) (i : Fin k) :
    (vertexChart s x).1 i = flip (s i) (x.coord i) := rfl

/-- The vertex whose chart is used at the point `x`: it has the coordinate `1` where `x` has the
coordinate `1`, and otherwise the coordinate `0`. -/
def vertex (x : UnitCube k) (i : Fin k) : Bool := decide (x.coord i = 1)

/-- A point lies in the domain of its chart. -/
theorem mem_source_vertexChart (x : UnitCube k) : x ∈ (vertexChart x.vertex).source := fun i => by
  by_cases h : x.coord i = 1
  · simp [flip, vertex, h]
  · simpa [flip, vertex, h] using lt_of_le_of_ne (x.coord_le_one i) h

/-- The cube is charted on the quadrant by its vertices. -/
instance : ChartedSpace (EuclideanQuadrant k) (UnitCube k) where
  atlas := range vertexChart
  chartAt x := vertexChart x.vertex
  mem_chart_source := mem_source_vertexChart
  chart_mem_atlas _ := mem_range_self _

/-- The cube is a smooth manifold with corners. -/
instance isManifold (n : WithTop ℕ∞) :
    IsManifold (modelWithCornersEuclideanQuadrant k) n (UnitCube k) := by
  refine isManifold_of_contDiffOn _ _ _ ?_
  rintro _ _ ⟨s, rfl⟩ ⟨t, rfl⟩
  have h : ContDiff ℝ n fun y : EuclideanSpace ℝ (Fin k) =>
      (WithLp.toLp 2 fun i => flip (t i) (flip (s i) (y i)) : EuclideanSpace ℝ (Fin k)) := by
    refine contDiff_piLp' 2 fun i => ?_
    exact (contDiff_flip _).comp ((contDiff_flip _).comp (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff)
  refine h.contDiffOn.congr ?_
  rintro _ ⟨hy, z, rfl⟩
  have hz : ∀ i, z.1 i < 1 := by
    have := hy.1
    rw [ModelWithCorners.left_inv] at this
    exact this
  ext i
  simp only [Function.comp_apply, ModelWithCorners.left_inv]
  show flip (t i) (projIcc 0 1 zero_le_one (flip (s i) (z.1 i)) : unitInterval) =
    flip (t i) (flip (s i) (z.1 i))
  rw [projIcc_of_mem zero_le_one (flip_mem ⟨z.2 i, (hz i).le⟩)]

/-! ### The faces -/

/-- The coordinates of `x` that are `0` or `1`. -/
def ends (x : UnitCube k) : Finset (Fin k) :=
  Finset.univ.filter fun i => x.coord i = 0 ∨ x.coord i = 1

/-- Membership in the set of coordinates that are `0` or `1`. -/
@[simp] theorem mem_ends {x : UnitCube k} {i : Fin k} :
    i ∈ x.ends ↔ x.coord i = 0 ∨ x.coord i = 1 := by simp [ends]

/-- A coordinate that is neither `0` nor `1` lies strictly between them. -/
theorem notMem_ends {x : UnitCube k} {i : Fin k} :
    i ∉ x.ends ↔ 0 < x.coord i ∧ x.coord i < 1 := by
  have h0 := x.coord_nonneg i
  have h1 := x.coord_le_one i
  rw [mem_ends, not_or]
  exact ⟨fun h => ⟨lt_of_le_of_ne h0 (Ne.symm h.1), lt_of_le_of_ne h1 h.2⟩,
    fun h => ⟨h.1.ne', h.2.ne⟩⟩

/-- A coordinate of `x` vanishes in the chart at `x` exactly if it is `0` or `1`. -/
theorem vertexChart_self_eq_zero (x : UnitCube k) (i : Fin k) :
    (vertexChart x.vertex x).1 i = 0 ↔ i ∈ x.ends := by
  rw [vertexChart_apply, mem_ends]
  by_cases h : x.coord i = 1
  · simp [flip, vertex, h]
  · simp [flip, vertex, h]

/-- The depth of a point of the cube is the number of its coordinates that are `0` or `1`. -/
theorem cornerIndex_eq (x : UnitCube k) : cornerIndex (m := k) x = x.ends.card := by
  show (Finset.univ.filter fun i => (vertexChart x.vertex x).1 i = 0).card = _
  congr 1
  ext i
  simp [vertexChart_self_eq_zero]

/-- The side `xᵢ = a` of the cube. -/
def side (i : Fin k) (a : ℝ) : Set (UnitCube k) := {x | x.coord i = a}

/-- The sides are closed. -/
theorem isClosed_side (i : Fin k) (a : ℝ) : IsClosed (side i a : Set (UnitCube k)) :=
  isClosed_eq (continuous_coord i) continuous_const

/-- The open cell of `x`: the points with the same coordinates as `x` where `x` has the coordinate
`0` or `1`, and whose other coordinates lie strictly between `0` and `1`. -/
def cell (x : UnitCube k) : Set (UnitCube k) :=
  {y | (∀ i ∈ x.ends, y.coord i = x.coord i) ∧ ∀ i ∉ x.ends, 0 < y.coord i ∧ y.coord i < 1}

/-- A point lies in its open cell. -/
theorem self_mem_cell (x : UnitCube k) : x ∈ x.cell := ⟨fun _ _ => rfl, fun _ => notMem_ends.1⟩

/-- The open interval inside `[0,1]`. -/
def openInterval : Set unitInterval := {t | 0 < (t : ℝ) ∧ (t : ℝ) < 1}

/-- The open interval is the image of the open interval of the real line. -/
theorem openInterval_eq : openInterval = projIcc (0 : ℝ) 1 zero_le_one '' Ioo 0 1 := by
  ext t
  constructor
  · exact fun h => ⟨t, h, projIcc_val zero_le_one t⟩
  · rintro ⟨r, hr, rfl⟩
    show 0 < ((projIcc 0 1 zero_le_one r : unitInterval) : ℝ) ∧ _
    rw [projIcc_of_mem zero_le_one ⟨hr.1.le, hr.2.le⟩]
    exact hr

/-- The open interval is preconnected. -/
theorem isPreconnected_openInterval : IsPreconnected openInterval := by
  rw [openInterval_eq]
  exact isPreconnected_Ioo.image _ continuous_projIcc.continuousOn

/-- The open interval is dense in `[0,1]`. -/
theorem closure_openInterval : closure openInterval = univ := by
  refine eq_univ_of_forall fun t => ?_
  rw [openInterval_eq]
  refine image_closure_subset_closure_image continuous_projIcc ⟨t, ?_, projIcc_val zero_le_one t⟩
  rw [closure_Ioo zero_ne_one]
  exact t.2

/-- The `i`-th factor of the open cell of `x`: a point or the open interval. -/
def cellFactor (x : UnitCube k) (i : Fin k) : Set unitInterval :=
  if i ∈ x.ends then {x.entry i} else openInterval

/-- The open cell of `x` is a product of points and open intervals. -/
theorem cell_eq_pi (x : UnitCube k) :
    x.cell = (univ.pi x.cellFactor : Set (Fin k → unitInterval)) := by
  refine Set.ext fun y => Iff.trans ?_ (mem_univ_pi (t := x.cellFactor)).symm
  constructor
  · intro h i
    by_cases hi : i ∈ x.ends
    · rw [cellFactor, if_pos hi]
      exact Subtype.ext (h.1 i hi)
    · rw [cellFactor, if_neg hi]
      exact h.2 i hi
  · intro h
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have := h i
      rw [cellFactor, if_pos hi] at this
      exact congrArg Subtype.val this
    · have := h i
      rw [cellFactor, if_neg hi] at this
      exact this

/-- The open cells are preconnected. -/
theorem isPreconnected_cell (x : UnitCube k) : IsPreconnected x.cell := by
  rw [cell_eq_pi]
  refine isPreconnected_univ_pi fun i => ?_
  rw [cellFactor]
  split_ifs
  · exact isPreconnected_singleton
  · exact isPreconnected_openInterval

/-- The closure of an open cell: the coordinates that are strictly between `0` and `1` in the cell
may be arbitrary in its closure. -/
theorem closure_cell (x : UnitCube k) :
    closure x.cell = {y | ∀ i ∈ x.ends, y.coord i = x.coord i} := by
  rw [cell_eq_pi]
  refine (closure_pi_set (univ : Set (Fin k)) x.cellFactor).trans ?_
  refine Set.ext fun y => (mem_univ_pi (t := fun i => closure (x.cellFactor i))).trans ?_
  constructor
  · intro hy i hi
    have := hy i
    rw [cellFactor, if_pos hi, closure_singleton] at this
    exact congrArg Subtype.val this
  · intro hy i
    by_cases hi : i ∈ x.ends
    · rw [cellFactor, if_pos hi, closure_singleton]
      exact Subtype.ext (hy i hi)
    · rw [cellFactor, if_neg hi, closure_openInterval]
      exact mem_univ _

/-- In a set of points of equal depth that contains the open cell of `x`, this cell is the connected
component of `x`. -/
theorem connectedComponentIn_eq_cell {F : Set (UnitCube k)} {x : UnitCube k}
    (hF : ∀ y ∈ F, y.ends.card = x.ends.card) (hx : x.cell ⊆ F) :
    connectedComponentIn F x = x.cell := by
  have hxF : x ∈ F := hx x.self_mem_cell
  refine Subset.antisymm ?_ (x.isPreconnected_cell.subset_connectedComponentIn x.self_mem_cell hx)
  set U : Set (UnitCube k) := {y | (∀ i, i ∈ x.ends → |y.coord i - x.coord i| < 1 / 2) ∧
    ∀ i, i ∉ x.ends → 0 < y.coord i ∧ y.coord i < 1} with hU
  set V : Set (UnitCube k) := {y | ∃ i, i ∈ x.ends ∧
    (1 / 2 < |y.coord i - x.coord i| ∨ 0 < y.coord i ∧ y.coord i < 1)} with hV
  have hUo : IsOpen U := by
    have : U = (⋂ i, ⋂ (_ : i ∈ x.ends), {y | |y.coord i - x.coord i| < 1 / 2}) ∩
        ⋂ i, ⋂ (_ : i ∉ x.ends), {y | 0 < y.coord i ∧ y.coord i < 1} := by
      ext y
      simp only [hU, mem_ofPred_eq, mem_inter_iff, mem_iInter]
    rw [this]
    exact (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun _ =>
      isOpen_lt ((continuous_coord i).sub continuous_const).abs continuous_const).inter
      (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun _ =>
        (isOpen_lt continuous_const (continuous_coord i)).inter
          (isOpen_lt (continuous_coord i) continuous_const))
  have hVo : IsOpen V := by
    have : V = ⋃ i, ⋃ (_ : i ∈ x.ends), ({y | 1 / 2 < |y.coord i - x.coord i|} ∪
        {y | 0 < y.coord i ∧ y.coord i < 1}) := by
      ext y
      simp only [hV, mem_ofPred_eq, mem_iUnion, mem_union, exists_prop]
    rw [this]
    exact isOpen_iUnion fun i => isOpen_iUnion fun _ =>
      (isOpen_lt continuous_const ((continuous_coord i).sub continuous_const).abs).union
        ((isOpen_lt continuous_const (continuous_coord i)).inter
          (isOpen_lt (continuous_coord i) continuous_const))
  have hends : ∀ y : UnitCube k, ∀ i ∈ x.ends, i ∈ y.ends → y.coord i ≠ x.coord i →
      1 / 2 < |y.coord i - x.coord i| := fun y i hi hi' hne => by
    rcases mem_ends.1 hi with h | h <;> rcases mem_ends.1 hi' with h' | h'
    · exact absurd (h'.trans h.symm) hne
    · rw [h, h']; norm_num
    · rw [h, h']; norm_num
    · exact absurd (h'.trans h.symm) hne
  have hsame : ∀ y ∈ F, y ∈ U → y ∈ x.cell := fun y hy hyU => by
    have hsub : y.ends ⊆ x.ends := fun i hi => by
      by_contra h
      exact notMem_ends.2 (hyU.2 i h) hi
    have heq : y.ends = x.ends := Finset.eq_of_subset_of_card_le hsub (hF y hy).ge
    refine ⟨fun i hi => ?_, fun i hi => hyU.2 i hi⟩
    by_contra hne
    exact absurd (hends y i hi (heq ▸ hi) hne) (not_lt.2 (hyU.1 i hi).le)
  have hcov : F ⊆ U ∪ V := fun y hy => by
    by_contra h
    rw [mem_union, not_or] at h
    have h2 : ∀ i ∈ x.ends, i ∈ y.ends ∧ y.coord i = x.coord i := fun i hi => by
      have h' : i ∈ y.ends := by
        by_contra hn
        exact h.2 ⟨i, hi, Or.inr (notMem_ends.1 hn)⟩
      refine ⟨h', ?_⟩
      by_contra hne
      exact h.2 ⟨i, hi, Or.inl (hends y i hi h' hne)⟩
    have heq : x.ends = y.ends :=
      Finset.eq_of_subset_of_card_le (fun i hi => (h2 i hi).1) (hF y hy).le
    refine h.1 ⟨fun i hi => ?_, fun i hi => notMem_ends.1 (heq ▸ hi)⟩
    rw [(h2 i hi).2, sub_self, abs_zero]
    norm_num
  have hdisj : F ∩ (U ∩ V) = ∅ := by
    refine eq_empty_of_forall_notMem fun y ⟨hy, hyU, i, hi, hyV⟩ => ?_
    have hc := (hsame y hy hyU).1 i hi
    rcases hyV with h | h
    · exact absurd h (not_lt.2 (hyU.1 i hi).le)
    · rw [hc] at h
      exact notMem_ends.2 h hi
  have hsub := connectedComponentIn_subset F x
  rcases isPreconnected_iff_subset_of_disjoint.1 (isPreconnected_connectedComponentIn
      (F := F) (x := x)) U V hUo hVo (hsub.trans hcov) (by
        refine eq_empty_of_forall_notMem fun y hy => ?_
        have : y ∈ F ∩ (U ∩ V) := ⟨hsub hy.1, hy.2⟩
        rw [hdisj] at this
        exact this) with hu | hv
  · exact fun y hy => hsame y (hsub hy) (hu hy)
  · have : x ∈ F ∩ (U ∩ V) := ⟨hxF, ⟨fun i _ => by rw [sub_self, abs_zero]; norm_num,
      fun i => notMem_ends.1⟩, hv (mem_connectedComponentIn hxF)⟩
    rw [hdisj] at this
    exact absurd this (notMem_empty x)

/-- The midpoint of the side `xᵢ = a`. -/
def sideMidpoint (i : Fin k) (a : unitInterval) : UnitCube k :=
  Function.update (fun _ => ⟨1 / 2, by norm_num, by norm_num⟩ : Fin k → unitInterval) i a

/-- The distinguished coordinate of the midpoint of a side. -/
theorem coord_sideMidpoint_self (i : Fin k) (a : unitInterval) :
    (sideMidpoint i a).coord i = a := by
  simp [coord, entry, sideMidpoint]

/-- The other coordinates of the midpoint of a side. -/
theorem coord_sideMidpoint_of_ne {i j : Fin k} (a : unitInterval) (h : j ≠ i) :
    (sideMidpoint i a).coord j = 1 / 2 := by
  simp [coord, entry, sideMidpoint, h]

/-- The midpoint of a side lies on no other side. -/
theorem ends_sideMidpoint {i : Fin k} {a : unitInterval} (ha : (a : ℝ) = 0 ∨ (a : ℝ) = 1) :
    (sideMidpoint i a).ends = {i} := by
  ext j
  rw [mem_ends, Finset.mem_singleton]
  by_cases h : j = i
  · subst h
    simp only [coord_sideMidpoint_self, ha]
  · rw [coord_sideMidpoint_of_ne a h]
    norm_num [h]

/-- The connected faces of the cube are its sides. -/
theorem connectedFaces_eq : connectedFaces (m := k) (UnitCube k) =
    {F | ∃ i, F = side i 0 ∨ F = side i 1} := by
  have key : ∀ (x : UnitCube k) (i : Fin k), x.ends = {i} →
      closure (connectedComponentIn {y : UnitCube k | cornerIndex (m := k) y = 1} x) =
        side i (x.coord i) := fun x i hi => by
    rw [connectedComponentIn_eq_cell, closure_cell, hi]
    · ext y
      simp [side]
    · intro y hy
      rw [hi, Finset.card_singleton, ← cornerIndex_eq]
      exact hy
    · intro y hy
      show cornerIndex (m := k) y = 1
      have : y.ends = x.ends := by
        ext j
        by_cases hj : j ∈ x.ends
        · refine iff_of_true ?_ hj
          rw [mem_ends, hy.1 j hj]
          exact mem_ends.1 hj
        · exact iff_of_false (notMem_ends.2 (hy.2 j hj)) hj
      rw [cornerIndex_eq, this, hi, Finset.card_singleton]
  ext F
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [cornerIndex_eq, Finset.card_eq_one] at hx
    obtain ⟨i, hi⟩ := hx
    refine ⟨i, ?_⟩
    rw [key x i hi]
    rcases mem_ends.1 (hi ▸ Finset.mem_singleton_self i : i ∈ x.ends) with h | h
    · exact Or.inl (by rw [h])
    · exact Or.inr (by rw [h])
  · have h : ∀ (i : Fin k) (a : unitInterval), (a : ℝ) = 0 ∨ (a : ℝ) = 1 →
        side i (a : ℝ) ∈ connectedFaces (m := k) (UnitCube k) := fun i a ha => by
      refine ⟨sideMidpoint i a, ?_, ?_⟩
      · rw [cornerIndex_eq, ends_sideMidpoint ha, Finset.card_singleton]
      · rw [key _ i (ends_sideMidpoint ha), coord_sideMidpoint_self]
    rintro ⟨i, rfl | rfl⟩
    · exact h i 0 (Or.inl rfl)
    · exact h i 1 (Or.inr rfl)

/-- Each point of the cube lies in as many connected faces as its depth. -/
theorem encard_connectedFaces (x : UnitCube k) :
    {F ∈ connectedFaces (m := k) (UnitCube k) | x ∈ F}.encard = cornerIndex (m := k) x := by
  have h : {F ∈ connectedFaces (m := k) (UnitCube k) | x ∈ F} =
      (fun i => side i (x.coord i)) '' (x.ends : Set (Fin k)) := by
    ext F
    rw [connectedFaces_eq]
    constructor
    · rintro ⟨⟨i, rfl | rfl⟩, hx⟩
      · exact ⟨i, mem_ends.2 (Or.inl hx), congrArg (side i) hx⟩
      · exact ⟨i, mem_ends.2 (Or.inr hx), congrArg (side i) hx⟩
    · rintro ⟨i, hi, rfl⟩
      refine ⟨⟨i, ?_⟩, rfl⟩
      rcases mem_ends.1 hi with h | h
      · exact Or.inl (by simp only [h])
      · exact Or.inr (by simp only [h])
  rw [h, InjOn.encard_image, Set.encard_coe_eq_coe_finsetCard, cornerIndex_eq]
  intro i hi j hj hij
  by_contra hne
  have hm : sideMidpoint i (x.entry i) ∈ side i (x.coord i) := coord_sideMidpoint_self i _
  have hij : side i (x.coord i) = side j (x.coord j) := hij
  rw [hij] at hm
  have hm' : (sideMidpoint i (x.entry i)).coord j = x.coord j := hm
  rw [coord_sideMidpoint_of_ne _ (Ne.symm hne)] at hm'
  rcases mem_ends.1 hj with h | h <;> rw [h] at hm' <;> norm_num at hm'

/-- The `i`-th face of the cube: the union of the two sides `xᵢ = 0` and `xᵢ = 1`. -/
def face (i : Fin k) : Set (UnitCube k) := side i 0 ∪ side i 1

/-- Opposite sides are disjoint. -/
theorem disjoint_side (i : Fin k) : Disjoint (side i 0 : Set (UnitCube k)) (side i 1) :=
  disjoint_left.2 fun _ h h' => zero_ne_one ((show _ = _ from h).symm.trans h')

/-- The boundary of the cube is the union of its sides. -/
theorem iUnion_face :
    ⋃ i, face i = (modelWithCornersEuclideanQuadrant k).boundary (UnitCube k) := by
  ext x
  have hI : (modelWithCornersEuclideanQuadrant k).IsInteriorPoint x ↔
      ∀ i, 0 < (vertexChart x.vertex x).1 i := by
    rw [ModelWithCorners.IsInteriorPoint]
    change (vertexChart x.vertex x).1 ∈
      interior (range (Subtype.val : EuclideanQuadrant k → _)) ↔ _
    rw [range_euclideanQuadrant, interior_euclideanQuadrant]
    exact Iff.rfl
  change _ ↔ (modelWithCornersEuclideanQuadrant k).IsBoundaryPoint x
  rw [← not_iff_not, ← ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint, hI, mem_iUnion,
    not_exists]
  refine forall_congr' fun i => ?_
  rw [((vertexChart x.vertex x).2 i).lt_iff_ne, ne_comm, ne_eq, vertexChart_self_eq_zero, mem_ends]
  rfl

/-- The cube as a `⟨k⟩`-manifold: its `i`-th face is the union of the sides `xᵢ = 0` and
`xᵢ = 1`. -/
def janich (k : ℕ) : JanichStructure (m := k) (UnitCube k) k :=
  JanichStructure.ofNotSubsetInter face encard_connectedFaces
    (fun i => by
      refine ⟨{side i 0, side i 1}, ?_, ?_, (sUnion_pair _ _).symm⟩
      · rw [connectedFaces_eq]
        rintro F (rfl | rfl)
        · exact ⟨i, Or.inl rfl⟩
        · exact ⟨i, Or.inr rfl⟩
      · exact pairwise_pair.2 fun _ => ⟨disjoint_side i, (disjoint_side i).symm⟩)
    iUnion_face
    (fun i j hij F hF hsub => by
      have key : ∀ (l : Fin k) (a : unitInterval), side l (a : ℝ) ⊆ face i ∩ face j → False :=
        fun l a h => by
          have hm := h (coord_sideMidpoint_self l a)
          have hend : ∀ l', l' ≠ l → sideMidpoint l a ∈ face l' → False := fun l' hl hl' => by
            rcases hl' with h' | h'
            · have := (coord_sideMidpoint_of_ne a hl).symm.trans h'
              norm_num at this
            · have := (coord_sideMidpoint_of_ne a hl).symm.trans h'
              norm_num at this
          by_cases hl : i = l
          · exact hend j (fun h' => hij (hl.trans h'.symm)) hm.2
          · exact hend i hl hm.1
      rw [connectedFaces_eq] at hF
      obtain ⟨l, rfl | rfl⟩ := hF
      · exact key l 0 hsub
      · exact key l 1 hsub)

/-- The faces of the cube. -/
@[simp] theorem janich_face (i : Fin k) : (janich k).face i = side i 0 ∪ side i 1 := rfl

end UnitCube

end ComplementaryLemmas
