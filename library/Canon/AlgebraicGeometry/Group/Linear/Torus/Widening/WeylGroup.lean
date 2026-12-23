import Canon.AlgebraicGeometry.Group.Linear.Torus

open Module

noncomputable section

namespace Module.WeylGroupWidening

/-- The linear form `f = 2 · id` on `ℝ`, with `f 1 = 2`.
See more: getz-hahn, Definition 2.38 (continued).
Catalogue: nt-def-weyl-group-of-a-root-system. -/
def twoId : Dual ℝ ℝ :=
  (2 : ℝ) • LinearMap.id

/-- `f 1 = 2` for `f = 2 · id`.
See more: getz-hahn, Definition 2.38 (continued).
Catalogue: nt-def-weyl-group-of-a-root-system. -/
theorem twoId_one : twoId (1 : ℝ) = 2 := by
  simp [twoId]

/-- The reflection of `ℝ` attached to `α = 1` and `f = 2 · id` is `x ↦ -x`.
See more: getz-hahn, Definition 2.38 (continued).
Catalogue: nt-def-weyl-group-of-a-root-system. -/
theorem reflection_twoId_apply (x : ℝ) : reflection twoId_one x = -x := by
  rw [reflection_apply]
  simp [twoId]
  ring

/-- The reflection `x ↦ -x` maps `{0, 1, -1}` onto itself.
See more: getz-hahn, Definition 2.38 (continued).
Catalogue: nt-def-weyl-group-of-a-root-system. -/
theorem reflection_twoId_image :
    reflection twoId_one '' ({0, 1, -1} : Set ℝ) = {0, 1, -1} := by
  ext y
  simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff, reflection_twoId_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases hx with rfl | rfl | rfl <;> norm_num
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, Or.inl rfl, neg_zero⟩
    · exact ⟨-1, Or.inr (Or.inr rfl), neg_neg 1⟩
    · exact ⟨1, Or.inr (Or.inl rfl), rfl⟩

/-- For `Φ = {0, 1, -1} ⊆ ℝ`, which is not a root system, `weylGroupOfRoots Φ` contains the
reflection `x ↦ -x`, and that element is not the identity: the group is not trivial.
See more: getz-hahn, Definition 2.38 (continued).
Catalogue: nt-def-weyl-group-of-a-root-system. -/
theorem reflection_mem_weylGroupOfRoots_zero_one_neg_one :
    reflection twoId_one ∈ weylGroupOfRoots ({0, 1, -1} : Set ℝ) ∧ reflection twoId_one ≠ 1 := by
  refine ⟨Subgroup.subset_closure ⟨1, by simp, twoId, twoId_one, reflection_twoId_image, rfl⟩,
    fun h => ?_⟩
  have h1 := LinearEquiv.congr_fun h (1 : ℝ)
  rw [reflection_twoId_apply] at h1
  norm_num at h1

/-- The assumption that is dropped fails at this instance: `{0, 1, -1}` is not a root system,
since it contains `0`.
See more: getz-hahn, Definition 2.38.
Catalogue: nt-def-weyl-group-of-a-root-system. -/
theorem not_isRootSystem_zero_one_neg_one : ¬ IsRootSystem ({0, 1, -1} : Set ℝ) :=
  fun h => h.2.1 (by simp)

/-- The printed case given back: `{1, -1} ⊆ ℝ` (type `A_1`) is a root system, and its Weyl group
contains the reflection `x ↦ -x`.
See more: getz-hahn, Definition 2.38 (continued).
Catalogue: nt-def-weyl-group-of-a-root-system. -/
theorem reflection_mem_weylGroupOfRoots_A1 :
    IsRootSystem ({1, -1} : Set ℝ) ∧
      reflection twoId_one ∈ weylGroupOfRoots ({1, -1} : Set ℝ) := by
  have himg : reflection twoId_one '' ({1, -1} : Set ℝ) = {1, -1} := by
    ext y
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff, reflection_twoId_apply]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rcases hx with rfl | rfl <;> norm_num
    · rintro (rfl | rfl)
      · exact ⟨-1, Or.inr rfl, neg_neg 1⟩
      · exact ⟨1, Or.inl rfl, rfl⟩
  refine ⟨⟨Set.toFinite _, by norm_num, ?_, ?_⟩,
    Subgroup.subset_closure ⟨1, by simp, twoId, twoId_one, himg, rfl⟩⟩
  · refine eq_top_iff.mpr fun v _ => ?_
    have hv : v = v • (1 : ℝ) := (mul_one v).symm
    rw [hv]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert 1 _))
  · rintro α (rfl | rfl)
    · refine ⟨twoId, twoId_one, himg, ?_⟩
      rintro β (rfl | rfl)
      · exact ⟨-2, by rw [reflection_twoId_apply]; norm_num⟩
      · exact ⟨2, by rw [reflection_twoId_apply]; norm_num⟩
    · have hf : twoId (-1 : ℝ) = -2 := by simp [twoId]
      refine ⟨-twoId, by rw [LinearMap.neg_apply, hf, neg_neg], ?_, ?_⟩
      · ext y
        simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff, reflection_apply,
          LinearMap.neg_apply]
        simp only [twoId, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
        constructor
        · rintro ⟨x, hx, rfl⟩
          rcases hx with rfl | rfl <;> norm_num
        · rintro (rfl | rfl)
          · exact ⟨-1, Or.inr rfl, by norm_num⟩
          · exact ⟨1, Or.inl rfl, by norm_num⟩
      · rintro β (rfl | rfl)
        · exact ⟨2, by rw [reflection_apply]; simp [twoId]⟩
        · exact ⟨-2, by rw [reflection_apply]; simp [twoId]⟩

end Module.WeylGroupWidening
