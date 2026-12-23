import Canon.Lemmas.ComplementaryLemmas.GeometricBimodule.Bimodule

/-!
# The homogeneous parts of an element of a bimodule

The part of degree `j` of an element of a graded bimodule is linear in the element and is respected
by the maps of bimodules.  So a bijective map is an isomorphism.
-/

open CategoryTheory Khovanov DirectSum

noncomputable section

namespace ComplementaryLemmas.GeometricBimodule

variable {m n : ℕ}

/-- The part of degree `j` of an element. -/
def part (M : ArcBimodule m n) (j : ℤ) : M.carrier →ₗ[ℤ] M.carrier :=
  (M.grading j).subtype ∘ₗ component ℤ ℤ (fun i => M.grading i) j ∘ₗ
    (LinearEquiv.ofBijective (coeLinearMap M.grading) M.isInternal).symm.toLinearMap

variable {M N : ArcBimodule m n}

/-- The part of degree `j` has degree `j`. -/
theorem part_mem (j : ℤ) (v : M.carrier) : part M j v ∈ M.grading j :=
  Subtype.property _

/-- An element of degree `i` is its part of degree `i`, and has no other. -/
theorem part_apply {i : ℤ} {v : M.carrier} (hv : v ∈ M.grading i) (j : ℤ) :
    part M j v = if i = j then v else 0 := by
  have h : (LinearEquiv.ofBijective (coeLinearMap M.grading) M.isInternal).symm v =
      lof ℤ ℤ (fun i => M.grading i) i ⟨v, hv⟩ := by
    rw [LinearEquiv.symm_apply_eq]
    exact (coeLinearMap_lof M.grading i ⟨v, hv⟩).symm
  show ((component ℤ ℤ (fun i => M.grading i) j
    ((LinearEquiv.ofBijective (coeLinearMap M.grading) M.isInternal).symm v) : M.grading j) :
      M.carrier) = _
  rw [h, component.of]
  split_ifs with hij
  · subst hij
    rfl
  · rfl

/-- A part of an element of degree `j`. -/
theorem part_self {j : ℤ} {v : M.carrier} (hv : v ∈ M.grading j) : part M j v = v :=
  (part_apply hv j).trans (if_pos rfl)

/-- Additive maps that agree on homogeneous elements are equal. -/
theorem hom_ext_of_grading {X : Type*} [AddCommGroup X] {f g : M.carrier →ₗ[ℤ] X}
    (h : ∀ j, ∀ v ∈ M.grading j, f v = g v) : f = g := by
  have h1 : ⨆ j, M.grading j ≤ LinearMap.eqLocus f g := iSup_le fun j v hv => h j v hv
  rw [M.isInternal.submodule_iSup_eq_top] at h1
  exact LinearMap.ext fun v => h1 Submodule.mem_top

/-- The parts of the image are the images of the parts, for a map that respects degrees up to a
shift. -/
theorem map_part_of {M' : ArcBimodule m n} {f : M.carrier →ₗ[ℤ] M'.carrier} {c : ℤ}
    (hf : ∀ j, ∀ v ∈ M.grading j, f v ∈ M'.grading (j + c)) (j : ℤ) (v : M.carrier) :
    part M' (j + c) (f v) = f (part M j v) := by
  refine LinearMap.congr_fun (f := (part M' (j + c)).comp f) (g := f.comp (part M j))
    (hom_ext_of_grading fun i v hv => ?_) v
  rw [LinearMap.comp_apply, LinearMap.comp_apply, part_apply (hf i v hv), part_apply hv]
  by_cases hij : i = j
  · rw [if_pos hij, if_pos (by rw [hij])]
  · rw [if_neg hij, if_neg fun h => hij (by omega), map_zero]

/-- A map of bimodules respects the parts. -/
theorem map_part (f : M ⟶ N) (j : ℤ) (v : M.carrier) : part N j (f.1 v) = f.1 (part M j v) := by
  have h := map_part_of (f := f.1) (c := 0) (fun j v hv => by
    rw [add_zero]
    exact f.2.2.2 j v hv) j v
  rwa [add_zero] at h

/-- An injective map of bimodules reflects the degrees. -/
theorem mem_grading_of_map_mem (f : M ⟶ N) (hf : Function.Injective f.1) {j : ℤ} {v : M.carrier}
    (h : f.1 v ∈ N.grading j) : v ∈ M.grading j := by
  have h1 := map_part f j v
  rw [part_self h] at h1
  rw [hf h1]
  exact part_mem j v

/-- A bijective map of bimodules is an isomorphism. -/
def isoOfBijective (f : M ⟶ N) (hf : Function.Bijective f.1) : M ≅ N :=
  isoOfEquiv (LinearEquiv.ofBijective f.1 hf) f.2.1 f.2.2.1 fun j v =>
    ⟨mem_grading_of_map_mem f hf.1, f.2.2.2 j v⟩

end ComplementaryLemmas.GeometricBimodule
