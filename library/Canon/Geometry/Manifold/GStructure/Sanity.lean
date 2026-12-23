import Canon.Geometry.Manifold.GStructure

open scoped ContDiff

noncomputable section

namespace Manifold

variable {n : ℕ}

/-- The chart `x ↦ -x` of `ℝⁿ`. -/
def GStructure.negChart (n : ℕ) :
    OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
  (Homeomorph.neg _).toOpenPartialHomeomorph

/-- The chart `x ↦ -x` of `ℝⁿ` is smooth. -/
theorem GStructure.negChart_mem_maximalAtlas :
    negChart n ∈ IsManifold.maximalAtlas 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
      (EuclideanSpace ℝ (Fin n)) := by
  apply StructureGroupoid.mem_maximalAtlas_of_mem_groupoid
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
  simp [contDiffPregroupoid, negChart]
  exact contDiff_neg.contDiffOn

/-- The orthogonal group `O(n)` as a subgroup of `GL(ℝⁿ)`. -/
def GStructure.orthogonalGroup (n : ℕ) :
    Subgroup ((EuclideanSpace ℝ (Fin n)) →L[ℝ] EuclideanSpace ℝ (Fin n))ˣ where
  carrier := {u | ∀ v, ‖(u : (EuclideanSpace ℝ (Fin n)) →L[ℝ] EuclideanSpace ℝ (Fin n)) v‖ = ‖v‖}
  mul_mem' {a b} ha hb v := by
    rw [Units.val_mul, mul_apply_eq_comp, ha, hb]
  one_mem' _ := rfl
  inv_mem' {a} ha v := by
    rw [← ha, ← mul_apply_eq_comp, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      one_apply_eq_self]

/-- `ℝⁿ` with its one-chart atlas has a `GL(n)`-structure (`ρ = id`). -/
theorem GStructure.nonempty_generalLinear_euclidean :
    Nonempty (GStructure (MonoidHom.id ((EuclideanSpace ℝ (Fin n)) →L[ℝ]
      EuclideanSpace ℝ (Fin n))ˣ) (EuclideanSpace ℝ (Fin n))) :=
  ⟨{ charts := atlas (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
     subset_maximalAtlas := IsManifold.subset_maximalAtlas
     covers := fun _ ↦ ⟨_, chartedSpaceSelf_atlas.2 rfl, trivial⟩
     frame := fun _ _ ↦ 1
     continuousOn_frame := fun _ ↦ continuousOn_const
     lift := fun _ _ _ ↦ 1
     continuousOn_lift := fun _ _ ↦ continuousOn_const
     lift_spec := by
       rintro ⟨e, he⟩ ⟨e', he'⟩ x -
       rw [chartedSpaceSelf_atlas] at he he'
       subst he he'
       simp only [MonoidHom.id_apply, Units.val_one, inv_one, mul_one, one_mul]
       show (1 : (EuclideanSpace ℝ (Fin n)) →L[ℝ] EuclideanSpace ℝ (Fin n)) = fderiv ℝ (id ∘ id) x
       rw [Function.comp_id, fderiv_id]
       rfl
     cocycle := fun _ _ _ _ _ ↦ (mul_one 1).symm }⟩

/-- For the trivial homomorphism the local frames glue, `frame e' * D(e' ∘ e⁻¹) = frame e`: a
`{1}`-structure is a framing of `TM`. -/
theorem GStructure.frame_mul_fderiv_of_trivial {G M : Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (s : GStructure (1 : G →* ((EuclideanSpace ℝ (Fin n)) →L[ℝ] EuclideanSpace ℝ (Fin n))ˣ) M)
    (e e' : s.charts) (x : M) (hx : x ∈ e.1.source ∩ e'.1.source) :
    (s.frame e' x : (EuclideanSpace ℝ (Fin n)) →L[ℝ] EuclideanSpace ℝ (Fin n)) *
      fderiv ℝ (e'.1 ∘ e.1.symm) (e.1 x) = s.frame e x := by
  have h := s.lift_spec e e' x hx
  rw [MonoidHom.one_apply, Units.val_one] at h
  rw [← one_mul (s.frame e x : (EuclideanSpace ℝ (Fin n)) →L[ℝ] EuclideanSpace ℝ (Fin n)), h,
    mul_assoc _ _ (s.frame e x : (EuclideanSpace ℝ (Fin n)) →L[ℝ] EuclideanSpace ℝ (Fin n)),
    Units.inv_mul, mul_one]

/-- `ℝⁿ` with the charts `id` and `x ↦ -x` has a `{1}`-structure (frames `1` and `-1`), though the
transition derivative is `-1`: a `{1}`-structure is a framing, not a translation atlas. -/
theorem GStructure.exists_trivial_refl_negChart :
    ∃ s : GStructure (1 : Unit →* ((EuclideanSpace ℝ (Fin n)) →L[ℝ]
      EuclideanSpace ℝ (Fin n))ˣ) (EuclideanSpace ℝ (Fin n)),
      OpenPartialHomeomorph.refl _ ∈ s.charts ∧ negChart n ∈ s.charts := by
  classical
  have hneg (y : EuclideanSpace ℝ (Fin n)) :
      fderiv ℝ (Neg.neg : EuclideanSpace ℝ (Fin n) → _) y = -1 :=
    (hasFDerivAt_id y).neg.fderiv
  have hu : ((((-1 : ((EuclideanSpace ℝ (Fin n)) →L[ℝ] EuclideanSpace ℝ (Fin n))ˣ))⁻¹ :
      ((EuclideanSpace ℝ (Fin n)) →L[ℝ] EuclideanSpace ℝ (Fin n))ˣ) :
      (EuclideanSpace ℝ (Fin n)) →L[ℝ] EuclideanSpace ℝ (Fin n)) = -1 := rfl
  have hid : ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) = 1 := rfl
  refine ⟨{ charts := {OpenPartialHomeomorph.refl _, negChart n}
            subset_maximalAtlas := ?_
            covers := fun x ↦ ⟨_, Set.mem_insert _ _, trivial⟩
            frame := fun e _ ↦ if e.1 = OpenPartialHomeomorph.refl _ then 1 else -1
            continuousOn_frame := fun _ ↦ continuousOn_const
            lift := fun _ _ _ ↦ ()
            continuousOn_lift := fun _ _ ↦ continuousOn_const
            lift_spec := ?_
            cocycle := fun _ _ _ _ _ ↦ rfl }, Set.mem_insert _ _, by simp⟩
  · rintro e (rfl | rfl)
    · exact IsManifold.subset_maximalAtlas (chartedSpaceSelf_atlas.2 rfl)
    · exact negChart_mem_maximalAtlas
  · rintro ⟨e, he⟩ ⟨e', he'⟩ x -
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he he'
    rcases he with rfl | rfl <;> rcases he' with rfl | rfl <;> split_ifs <;>
      simp_all [negChart]
    ext
    simp

/-- The lift of the change of frame from a chart to itself is the identity of `G`. -/
theorem GStructure.lift_self {G M : Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    {ρ : G →* ((EuclideanSpace ℝ (Fin n)) →L[ℝ] EuclideanSpace ℝ (Fin n))ˣ}
    (s : GStructure ρ M) (e : s.charts) (x : M) (hx : x ∈ e.1.source) :
    s.lift e e x = 1 :=
  mul_left_cancel ((s.cocycle e e e x ⟨⟨hx, hx⟩, hx⟩).symm.trans (mul_one _).symm)

/-- The empty manifold has a `G`-structure (with no charts) for every `ρ`. -/
theorem GStructure.nonempty_of_isEmpty {G M : Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsEmpty M]
    (ρ : G →* ((EuclideanSpace ℝ (Fin n)) →L[ℝ] EuclideanSpace ℝ (Fin n))ˣ) :
    Nonempty (GStructure ρ M) :=
  ⟨{ charts := ∅
     subset_maximalAtlas := Set.empty_subset _
     covers := fun x ↦ isEmptyElim x
     frame := fun e ↦ (Set.notMem_empty _ e.2).elim
     continuousOn_frame := fun e ↦ (Set.notMem_empty _ e.2).elim
     lift := fun e ↦ (Set.notMem_empty _ e.2).elim
     continuousOn_lift := fun e ↦ (Set.notMem_empty _ e.2).elim
     lift_spec := fun e ↦ (Set.notMem_empty _ e.2).elim
     cocycle := fun e ↦ (Set.notMem_empty _ e.2).elim }⟩

/-- The empty manifold has at most one `G`-structure (it has no charts). -/
theorem GStructure.subsingleton_of_isEmpty {G M : Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsEmpty M]
    (ρ : G →* ((EuclideanSpace ℝ (Fin n)) →L[ℝ] EuclideanSpace ℝ (Fin n))ˣ) :
    Subsingleton (GStructure ρ M) := by
  have : IsEmpty (OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) :=
    ⟨fun e ↦ isEmptyElim (e.symm 0)⟩
  refine ⟨fun s t ↦ ?_⟩
  obtain ⟨c, _, _, f, _, l, _, _, _⟩ := s
  obtain ⟨c', _, _, f', _, l', _, _, _⟩ := t
  obtain rfl : c = c' := Set.ext fun e ↦ isEmptyElim e
  obtain rfl : f = f' := funext fun e ↦ isEmptyElim e.1
  obtain rfl : l = l' := funext fun e ↦ isEmptyElim e.1
  rfl

end Manifold
