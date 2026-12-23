import Canon.Geometry.Hyperbolic.CirclePacking

namespace CirclePackingWidening.HeightLine

/-- The points `0, 1, 2` of the line. -/
def pts : Fin 3 → ℝ
  | 0 => 0 | 1 => 1 | 2 => 2

/-- Height `1` at the middle point, `0` at the two ends. -/
def tent : Fin 3 → ℝ
  | 0 => 0 | 1 => 1 | 2 => 0

/-- The affine function `x ↦ x`, the face over `[0, 1]`. -/
def up : ℝ →ᵃ[ℝ] ℝ where
  toFun x := x
  linear := LinearMap.id
  map_vadd' _ _ := rfl

/-- The affine function `x ↦ 2 - x`, the face over `[1, 2]`. -/
def down : ℝ →ᵃ[ℝ] ℝ where
  toFun x := 2 - x
  linear := -LinearMap.id
  map_vadd' p v := by
    show 2 - (v + p) = -v + (2 - p)
    ring

/-- The value of `up`. -/
theorem up_apply (x : ℝ) : up x = x := rfl

/-- The value of `down`. -/
theorem down_apply (x : ℝ) : down x = 2 - x := rfl

/-- The linear part of an affine function of the line is multiplication by its slope. -/
theorem linear_line (a : ℝ →ᵃ[ℝ] ℝ) (x : ℝ) : a.linear x = x * (a 1 - a 0) := by
  have h := a.linearMap_vsub 1 0
  simp only [vsub_eq_sub, sub_zero] at h
  rw [← h, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]

/-- An affine function of the line is determined by its values at `0` and `1`. -/
theorem apply_line (a : ℝ →ᵃ[ℝ] ℝ) (x : ℝ) : a x = a 0 + x * (a 1 - a 0) := by
  have h := a.linearMap_vsub x 0
  simp only [vsub_eq_sub, sub_zero] at h
  rw [← linear_line a x, h]
  ring

/-- The weight of a crease between two faces of the line: the jump of the slope. -/
theorem norm_sub_linear_line (a₁ a₂ : ℝ →ᵃ[ℝ] ℝ) :
    ‖LinearMap.toContinuousLinearMap (a₁ - a₂).linear‖ = |a₁ 1 - a₁ 0 - (a₂ 1 - a₂ 0)| := by
  have h : LinearMap.toContinuousLinearMap (a₁ - a₂).linear =
      (a₁ 1 - a₁ 0 - (a₂ 1 - a₂ 0)) • ContinuousLinearMap.id ℝ ℝ := by
    refine ContinuousLinearMap.ext fun x => ?_
    rw [LinearMap.coe_toContinuousLinearMap', AffineMap.sub_linear, LinearMap.sub_apply,
      linear_line, linear_line, FunLike.coe_smul,Pi.smul_apply,ContinuousLinearMap.id_apply,
      smul_eq_mul]
    ring
  rw [h, norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs]

/-- A set of the line holding two distinct points spans the line. -/
theorem vectorSpan_eq_top_of_ne {s : Set ℝ} {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≠ y) :
    vectorSpan ℝ s = ⊤ := by
  refine eq_top_iff.2 fun z _ => ?_
  have hm : x -ᵥ y ∈ vectorSpan ℝ s := vsub_mem_vectorSpan ℝ hx hy
  have hz : z = (z / (x - y)) • (x -ᵥ y) := by
    rw [vsub_eq_sub, smul_eq_mul, div_mul_cancel₀ z (sub_ne_zero.2 hxy)]
  rw [hz]
  exact Submodule.smul_mem _ _ hm

/-- A majorant of the tent whose contact set spans the line is one of the two faces: it takes the
values `0, 1` (the face `x`) or `2, 1` (the face `2 - x`) at `0` and `1`. -/
theorem contact_cases (a : ℝ →ᵃ[ℝ] ℝ) (ha : ∀ v, tent v ≤ a (pts v))
    (hs : vectorSpan ℝ (pts '' {v | a (pts v) = tent v}) = ⊤) :
    (a 0 = 0 ∧ a 1 = 1) ∨ (a 0 = 2 ∧ a 1 = 1) := by
  have hns : ¬ {v | a (pts v) = tent v}.Subsingleton := fun h => by
    have h' := vectorSpan_of_subsingleton ℝ (h.image pts)
    rw [hs] at h'
    exact bot_ne_top h'.symm
  obtain ⟨u, hu, w, hw, huw⟩ : ∃ u ∈ {v | a (pts v) = tent v},
      ∃ w ∈ {v | a (pts v) = tent v}, u ≠ w := by
    by_contra h
    push Not at h
    exact hns fun u hu w hw => h u hu w hw
  have h0 := ha 0
  have h1 := ha 1
  have h2 := ha 2
  have e2 := apply_line a 2
  simp only [pts, tent] at h0 h1 h2
  simp only [Set.mem_ofPred_eq] at hu hw
  fin_cases u <;> fin_cases w <;> simp [pts, tent] at hu hw huw
  all_goals first
    | (left; constructor <;> linarith)
    | (right; constructor <;> linarith)

/-- The contact sets of two affine functions of the line agreeing at `0` and `1` are equal. -/
theorem contact_eq (b₁ b₂ : ℝ →ᵃ[ℝ] ℝ) (e0 : b₁ 0 = b₂ 0) (e1 : b₁ 1 = b₂ 1) :
    {v | b₁ (pts v) = tent v} = {v | b₂ (pts v) = tent v} := by
  ext v
  simp only [Set.mem_ofPred_eq]
  rw [apply_line b₁ (pts v), apply_line b₂ (pts v), e0, e1]

/-- The contact set of the face `x` is `{0, 1}`. -/
theorem contact_up : {v | up (pts v) = tent v} = ({0, 1} : Set (Fin 3)) := by
  ext v
  fin_cases v <;> norm_num [up_apply, pts, tent]

/-- The contact set of the face `2 - x` is `{1, 2}`. -/
theorem contact_down : {v | down (pts v) = tent v} = ({1, 2} : Set (Fin 3)) := by
  ext v
  fin_cases v <;> norm_num [down_apply, pts, tent] <;> decide

/-- The lifted middle point `(1, 1)` lies in `C_f`, and so does `(1/2, 1/2)`, on the segment from
`(0, 0)` to `(1, 1)`. -/
theorem mem_heightHull :
    ((1 : ℝ), (1 : ℝ)) ∈ heightHull pts tent ∧
      ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ heightHull pts tent := by
  refine ⟨subset_convexHull ℝ _ ⟨1, by simp [pts, tent]⟩, ?_⟩
  refine segment_subset_convexHull (s := Set.range fun v => (pts v, tent v))
    (x := (pts 0, tent 0)) (y := (pts 1, tent 1)) ⟨0, rfl⟩ ⟨1, rfl⟩
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
  norm_num [pts, tent]

/-- Two cells of the top of `C_f` over the three points of the line: `{0, 1}` and
`{1, 2}`. -/
theorem cells_mem_heightSubdivision :
    ({0, 1} : Set (Fin 3)) ∈ heightSubdivision pts tent ∧
      ({1, 2} : Set (Fin 3)) ∈ heightSubdivision pts tent := by
  refine ⟨⟨⟨0, by simp⟩, up, fun v => ?_, contact_up.symm⟩,
    ⟨⟨1, by simp⟩, down, fun v => ?_, contact_down.symm⟩⟩
  · fin_cases v <;> norm_num [up_apply, pts, tent]
  · fin_cases v <;> norm_num [down_apply, pts, tent]

/-- The top of `C_f` over the line is bent at the vertex `1` (a crease of dimension `0`,
codimension one in the line), between the faces `x` and `2 - x`, with weight `2`, the jump of
the slope from `1` to `-1`. -/
theorem heightBending_tent : heightBending pts tent {1} = 2 := by
  unfold heightBending
  refine Eq.trans (congrArg sSup (Set.ext fun w => ?_)) (csSup_singleton (2 : ℝ))
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨a₁, a₂, h₁, h₂, hs₁, hs₂, hne, -, -, rfl⟩
    rw [norm_sub_linear_line]
    rcases contact_cases a₁ h₁ hs₁ with ⟨e0, e1⟩ | ⟨e0, e1⟩ <;>
      rcases contact_cases a₂ h₂ hs₂ with ⟨f0, f1⟩ | ⟨f0, f1⟩
    · exact absurd (contact_eq a₁ a₂ (by rw [e0, f0]) (by rw [e1, f1])) hne
    · rw [e0, e1, f0, f1]
      norm_num
    · rw [e0, e1, f0, f1]
      norm_num
    · exact absurd (contact_eq a₁ a₂ (by rw [e0, f0]) (by rw [e1, f1])) hne
  · rintro rfl
    have hsU : vectorSpan ℝ (pts '' {v | up (pts v) = tent v}) = ⊤ := by
      rw [contact_up]
      exact vectorSpan_eq_top_of_ne (Set.mem_image_of_mem pts (by simp : (0 : Fin 3) ∈ _))
        (Set.mem_image_of_mem pts (by simp : (1 : Fin 3) ∈ _)) (by simp [pts])
    have hsD : vectorSpan ℝ (pts '' {v | down (pts v) = tent v}) = ⊤ := by
      rw [contact_down]
      exact vectorSpan_eq_top_of_ne (Set.mem_image_of_mem pts (by simp : (1 : Fin 3) ∈ _))
        (Set.mem_image_of_mem pts (by simp : (2 : Fin 3) ∈ _)) (by simp [pts])
    refine ⟨up, down, fun v => ?_, fun v => ?_, hsU, hsD, ?_, ?_, ?_, ?_⟩
    · fin_cases v <;> norm_num [up_apply, pts, tent]
    · fin_cases v <;> norm_num [down_apply, pts, tent]
    · rw [contact_up, contact_down]
      intro h
      have h0 : (0 : Fin 3) ∈ ({1, 2} : Set (Fin 3)) := h ▸ by simp
      simp at h0
    · rw [contact_up, contact_down]
      ext v
      fin_cases v <;> simp
    · rw [Set.image_singleton, vectorSpan_singleton, finrank_bot, Module.finrank_self]
    · rw [norm_sub_linear_line, up_apply, up_apply, down_apply, down_apply]
      norm_num

/-- The source's standing assumption fails here: the line `ℝ` is a real inner product space of
dimension `1`, not the plane `ℝ²` of the polygon. -/
theorem line_not_plane : Module.finrank ℝ ℝ ≠ 2 := by
  rw [Module.finrank_self]
  norm_num

end CirclePackingWidening.HeightLine
