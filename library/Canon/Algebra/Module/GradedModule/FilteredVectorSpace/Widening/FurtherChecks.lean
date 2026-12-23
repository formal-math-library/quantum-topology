import Canon.Algebra.Module.GradedModule.FilteredVectorSpace

namespace FilteredVectorSpaceAgreement

open DirectSum

variable {K A : Type*} [Field K] [AddCommGroup A] [Module K A]
  (𝒜 : ℕ → Submodule K A) [Decomposition 𝒜]

/-- In the module `Canon.Algebra.Module.GradedModule.FilteredVectorSpace`, the `i`-th coordinate
of the inclusion `of a ∈ Â` is the `i`-th homogeneous component of `a`, i.e. the `i`-th
component of `decompose 𝒜 a`.
Catalogue: qt-def-graded-completion-of-a-graded-vector-space. -/
theorem gradedCompletion_of_apply (a : A) (i : ℕ) :
    GradedCompletion.of 𝒜 a i = decompose 𝒜 a i :=
  rfl

/-- In the module `Canon.Algebra.Module.GradedModule.FilteredVectorSpace`, a homogeneous element
`x` of degree `i` has `i`-th coordinate `x` in the graded completion, and every other coordinate
is zero.
Catalogue: qt-def-graded-completion-of-a-graded-vector-space. -/
theorem gradedCompletion_of_homogeneous (i : ℕ) (x : 𝒜 i) :
    GradedCompletion.of 𝒜 (x : A) i = x ∧ ∀ j, j ≠ i → GradedCompletion.of 𝒜 (x : A) j = 0 := by
  refine ⟨?_, fun j hj => ?_⟩
  · rw [gradedCompletion_of_apply, decompose_coe, of_eq_same]
  · rw [gradedCompletion_of_apply, decompose_coe, of_eq_of_ne _ _ _ hj]

/-- In the module `Canon.Algebra.Module.GradedModule.FilteredVectorSpace`, the inclusion of a
homogeneous element `x` of degree `i` is the family `Pi.single i x`: `x` in degree `i`, zero
elsewhere.
Catalogue: qt-def-graded-completion-of-a-graded-vector-space. -/
theorem gradedCompletion_of_homogeneous_eq_single (i : ℕ) (x : 𝒜 i) :
    GradedCompletion.of 𝒜 (x : A) = Pi.single i x := by
  funext j
  by_cases hj : j = i
  · subst hj
    rw [Pi.single_eq_same]
    exact (gradedCompletion_of_homogeneous 𝒜 j x).1
  · rw [Pi.single_eq_of_ne hj]
    exact (gradedCompletion_of_homogeneous 𝒜 i x).2 j hj

/-- In the module `Canon.Algebra.Module.GradedModule.FilteredVectorSpace`, the image of the
inclusion `of : A → Â` is the set of families `(fᵢ)` of finite support: only finitely many
`fᵢ` are nonzero.
Catalogue: qt-def-graded-completion-of-a-graded-vector-space. -/
theorem gradedCompletion_of_range :
    Set.range (GradedCompletion.of 𝒜) = {f | {i | f i ≠ 0}.Finite} := by
  classical
  ext f
  constructor
  · rintro ⟨a, rfl⟩
    refine (decompose 𝒜 a).support.finite_toSet.subset fun i hi => ?_
    rw [Finset.mem_coe, DFinsupp.mem_support_iff]
    exact hi
  · intro hs
    refine ⟨(decompose 𝒜).symm (DFinsupp.mk hs.toFinset fun i => f i), funext fun i => ?_⟩
    rw [gradedCompletion_of_apply, Equiv.apply_symm_apply, DFinsupp.mk_apply]
    split_ifs with h
    · rfl
    · rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at h
      exact h.symm

/-- In the module `Canon.Algebra.Module.GradedModule.FilteredVectorSpace`, the inclusion
`of : A → Â` of a graded space into its graded completion is injective, with image the families
of finite support.
Catalogue: qt-def-graded-completion-of-a-graded-vector-space. -/
theorem gradedCompletion_of_injective_range :
    Function.Injective (GradedCompletion.of 𝒜) ∧
      Set.range (GradedCompletion.of 𝒜) = {f | {i | f i ≠ 0}.Finite} :=
  ⟨fun _ _ h => (decompose 𝒜).injective (DFinsupp.ext fun i => congrFun h i),
    gradedCompletion_of_range 𝒜⟩

end FilteredVectorSpaceAgreement
