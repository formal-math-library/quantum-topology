import Canon.Geometry.Manifold.Bordism.FramedTwo

noncomputable section

namespace Bordism.FramedTwoWideningConstancy

open unitInterval

/-- The two chosen corner points `(0, 0)` and `(1, 0)` of the plane. -/
def planeCorners : Set (ℝ × ℝ) := {(0, 0), (1, 0)}

/-- The open segment between the two corners. -/
def planeEdges : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.1 < 1 ∧ p.2 = 0}

/-- Arrows of time by height, the codimension-zero arrow `e₁` followed by `(0, y)`. -/
def planeArrows (p : ℝ × ℝ) : List (Fin 2 → ℝ) := [![1, 0], ![0, p.2]]

/-- Membership in `planeCorners`. -/
theorem mem_planeCorners {p : ℝ × ℝ} : p ∈ planeCorners ↔ (p.1 = 0 ∨ p.1 = 1) ∧ p.2 = 0 := by
  rcases p with ⟨a, b⟩
  simp only [planeCorners, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  tauto

/-- The involution `(x, y) ↦ (1 - x, y)` of the corners. -/
def planeSwap (c : planeCorners) : planeCorners :=
  ⟨(1 - c.1.1, c.1.2), by
    obtain ⟨h1 | h1, h2⟩ := mem_planeCorners.1 c.2
    · exact mem_planeCorners.2 ⟨Or.inr (by rw [h1]; norm_num), h2⟩
    · exact mem_planeCorners.2 ⟨Or.inl (by rw [h1]; norm_num), h2⟩⟩

/-- The straight path from a corner to its partner. -/
def planePath (c : planeCorners) : C(I, ℝ × ℝ) :=
  ⟨fun t => (c.1.1 + (t : ℝ) * (1 - 2 * c.1.1), c.1.2), by fun_prop⟩

/-- The path lies in the edges and the corners. -/
theorem planePath_mem (c : planeCorners) (t : I) : planePath c t ∈ planeEdges ∪ planeCorners := by
  obtain ⟨ha, hb⟩ := mem_planeCorners.1 c.2
  have h0 := nonneg t
  have h1 := le_one t
  show (c.1.1 + (t : ℝ) * (1 - 2 * c.1.1), c.1.2) ∈ planeEdges ∪ planeCorners
  rcases eq_or_lt_of_le h0 with h0 | h0
  · refine Or.inr (mem_planeCorners.2 ⟨?_, hb⟩)
    rcases ha with ha | ha
    · left; rw [ha, ← h0]; ring
    · right; rw [ha, ← h0]; ring
  rcases eq_or_lt_of_le h1 with h1 | h1
  · refine Or.inr (mem_planeCorners.2 ⟨?_, hb⟩)
    rcases ha with ha | ha
    · right; rw [ha, h1]; ring
    · left; rw [ha, h1]; ring
  · refine Or.inl ⟨?_, ?_, hb⟩ <;> rcases ha with ha | ha <;> rw [ha] <;> linarith

/-- The paths are injective and disjoint up to the involution. -/
theorem planePath_injective (c c' : planeCorners) (t t' : I)
    (h : planePath c t = planePath c' t') :
    (c' = c ∧ t' = t) ∨ (c' = planeSwap c ∧ t' = σ t) := by
  obtain ⟨ha, hb⟩ := mem_planeCorners.1 c.2
  obtain ⟨ha', hb'⟩ := mem_planeCorners.1 c'.2
  have h1 : c.1.1 + (t : ℝ) * (1 - 2 * c.1.1) = c'.1.1 + (t' : ℝ) * (1 - 2 * c'.1.1) :=
    congrArg Prod.fst h
  have e : ∀ x y : planeCorners, x.1.1 = y.1.1 → x.1.2 = y.1.2 → x = y :=
    fun x y h1 h2 => Subtype.ext (Prod.ext h1 h2)
  rcases ha with ha | ha <;> rcases ha' with ha' | ha' <;> rw [ha, ha'] at h1
  · exact Or.inl ⟨e _ _ (ha'.trans ha.symm) (hb'.trans hb.symm), Subtype.ext (by linarith)⟩
  · refine Or.inr ⟨e _ _ ?_ (hb'.trans hb.symm), Subtype.ext ?_⟩
    · show c'.1.1 = 1 - c.1.1
      rw [ha, ha']; norm_num
    · rw [coe_symm_eq]; linarith
  · refine Or.inr ⟨e _ _ ?_ (hb'.trans hb.symm), Subtype.ext ?_⟩
    · show c'.1.1 = 1 - c.1.1
      rw [ha, ha']; norm_num
    · rw [coe_symm_eq]; linarith
  · exact Or.inl ⟨e _ _ (ha'.trans ha.symm) (hb'.trans hb.symm), Subtype.ext (by linarith)⟩

/-- Constancy data on the plane `ℝ × ℝ`, which is not compact: the involution exchanges `(0, 0)`
and `(1, 0)`, the path of `(0, 0)` runs along the segment to `(1, 0)`, and the arrows of time,
given by height, are constant along it. The source asks `Y` to be a compact 2-manifold with
corners; the declaration takes any topological space. -/
def planeConstancyData : ConstancyData planeCorners planeEdges planeArrows where
  swap := planeSwap
  swap_swap c := Subtype.ext (Prod.ext (show 1 - (1 - c.1.1) = c.1.1 by ring) rfl)
  swap_ne c h := by
    have h' : 1 - c.1.1 = c.1.1 := congrArg (fun x : planeCorners => x.1.1) h
    rcases (mem_planeCorners.1 c.2).1 with ha | ha <;> rw [ha] at h' <;> norm_num at h'
  path := planePath
  path_zero c := Prod.ext (show c.1.1 + ((0 : I) : ℝ) * (1 - 2 * c.1.1) = c.1.1 by
    rw [Set.Icc.coe_zero, zero_mul, add_zero]) rfl
  path_swap c t := Prod.ext (show (1 - c.1.1) + (t : ℝ) * (1 - 2 * (1 - c.1.1)) =
    c.1.1 + ((σ t : I) : ℝ) * (1 - 2 * c.1.1) by rw [coe_symm_eq]; ring) rfl
  path_mem := planePath_mem
  path_injective := planePath_injective
  arrows_path _ _ := rfl

/-- Two facts. (1) `ConstancyData` holds of the named instance `planeConstancyData`
on the plane, whose involution sends the corner `(0, 0)` to `(1, 0)`. (2) At that same instance the
source's standing assumption fails: the space `ℝ × ℝ` is not compact. -/
theorem constancyData_plane_not_compact :
    Nonempty (ConstancyData planeCorners planeEdges planeArrows) ∧
      (planeConstancyData.swap ⟨(0, 0), mem_planeCorners.2 ⟨Or.inl rfl, rfl⟩⟩ : ℝ × ℝ) = (1, 0) ∧
      ¬ CompactSpace (ℝ × ℝ) :=
  ⟨⟨planeConstancyData⟩, Prod.ext (show (1 : ℝ) - 0 = 1 by norm_num) rfl,
    not_compactSpace_iff.2 inferInstance⟩

end Bordism.FramedTwoWideningConstancy
