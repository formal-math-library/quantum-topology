/-
Filtered modules over Mathlib alone: classes of cycles, gradings, degree filtrations and three
explicit models.
-/
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Algebra.Field.Defs
import Mathlib.Tactic.Linarith
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

section

/-!
# Classes of cycles in `ker d ⧸ im d`

Lemmas over Mathlib alone about a module `M` with an endomorphism `d` (a *differential module*
when `d ∘ d = 0`) and its homology `ker d ⧸ im d`, written with Mathlib's
`LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)`.

They serve computations of induced filtrations on small explicit complexes:

* `Homology d` abbreviates the quotient and `cycleClass d z hz` is the class of the cycle `z`;
* `classesIn d N` is the submodule of the classes that have a representative in the
  submodule `N` of `M`;
* `cycleClass_mem_classesIn_iff`: the class of `z` has a representative in `N` iff
  `z + d y ∈ N` for some `y`;
* `cycleClass_notMem_classesIn_of_functional`: a linear map that kills the boundaries and `N`
  but not `z` certifies that the class of `z` has no representative in `N`;
* `cycleClass_mem_classesIn_iff_of_retraction`: if a linear map kills the boundaries,
  preserves `N` and fixes `z`, the class of `z` has a representative in `N` iff `z ∈ N`;
* `cycleClass_zero_mem_classesIn_iff`: the case `d = 0`.
-/

namespace FilteredModule

variable {R : Type*} {M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- The quotient `ker d ⧸ im d` of the kernel of an endomorphism `d` by the part of its range
that lies in the kernel; this is the homology when `d ∘ d = 0`. -/
abbrev Homology (d : M →ₗ[R] M) : Type _ :=
  LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)

/-- The class of a cycle `z` (an element with `d z = 0`) in the quotient `ker d ⧸ im d`. -/
def cycleClass (d : M →ₗ[R] M) (z : M) (hz : d z = 0) : Homology d :=
  Submodule.Quotient.mk ⟨z, LinearMap.mem_ker.mpr hz⟩

/-- The submodule of `ker d ⧸ im d` formed by the classes that have a representative in the
submodule `N`: the image of `N ∩ ker d`. -/
def classesIn (d : M →ₗ[R] M) (N : Submodule R M) : Submodule R (Homology d) :=
  (N.submoduleOf (LinearMap.ker d)).map ((LinearMap.range d).submoduleOf (LinearMap.ker d)).mkQ

/-- Every element of `ker d ⧸ im d` is the class of a cycle. -/
theorem exists_cycleClass_eq (d : M →ₗ[R] M) (x : Homology d) :
    ∃ (z : M) (hz : d z = 0), cycleClass d z hz = x := by
  obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact ⟨z, LinearMap.mem_ker.mp hz, rfl⟩

/-- Two cycles have the same class iff they differ by a boundary. -/
theorem cycleClass_eq_iff (d : M →ₗ[R] M) {z z' : M} (hz : d z = 0) (hz' : d z' = 0) :
    cycleClass d z hz = cycleClass d z' hz' ↔ ∃ y, d y = z - z' := by
  unfold cycleClass
  rw [Submodule.Quotient.eq]
  change ((⟨z, _⟩ - ⟨z', _⟩ : LinearMap.ker d) : M) ∈ LinearMap.range d ↔ _
  simp [LinearMap.mem_range]

/-- A cycle has class zero iff it is a boundary. -/
theorem cycleClass_eq_zero_iff (d : M →ₗ[R] M) {z : M} (hz : d z = 0) :
    cycleClass d z hz = 0 ↔ ∃ y, d y = z := by
  unfold cycleClass
  rw [Submodule.Quotient.mk_eq_zero]
  change z ∈ LinearMap.range d ↔ _
  simp [LinearMap.mem_range]

/-- The class of a sum of cycles is the sum of the classes. -/
theorem cycleClass_add (d : M →ₗ[R] M) {z z' : M} (hz : d z = 0) (hz' : d z' = 0)
    (h : d (z + z') = 0) :
    cycleClass d (z + z') h = cycleClass d z hz + cycleClass d z' hz' :=
  rfl

/-- The class of a scalar multiple of a cycle is the multiple of the class. -/
theorem cycleClass_smul (d : M →ₗ[R] M) (c : R) {z : M} (hz : d z = 0) (h : d (c • z) = 0) :
    cycleClass d (c • z) h = c • cycleClass d z hz :=
  rfl

/-- A class has a representative in `N` iff it is the class of a cycle lying in `N`. -/
theorem mem_classesIn_iff (d : M →ₗ[R] M) (N : Submodule R M) (x : Homology d) :
    x ∈ classesIn d N ↔ ∃ (z : M) (hz : d z = 0), z ∈ N ∧ cycleClass d z hz = x := by
  constructor
  · rintro ⟨⟨z, hz⟩, hzN, rfl⟩
    exact ⟨z, LinearMap.mem_ker.mp hz, hzN, rfl⟩
  · rintro ⟨z, hz, hzN, rfl⟩
    exact ⟨⟨z, LinearMap.mem_ker.mpr hz⟩, hzN, rfl⟩

/-- The classes with a representative in `N` grow with `N`. -/
theorem classesIn_mono (d : M →ₗ[R] M) {N N' : Submodule R M} (h : N ≤ N') :
    classesIn d N ≤ classesIn d N' := by
  intro x hx
  rw [mem_classesIn_iff] at hx ⊢
  obtain ⟨z, hz, hN, rfl⟩ := hx
  exact ⟨z, hz, h hN, rfl⟩

/-- For a differential (`d ∘ d = 0`), the class of the cycle `z` has a representative in `N`
iff `z + d y ∈ N` for some `y`. -/
theorem cycleClass_mem_classesIn_iff {d : M →ₗ[R] M} (hd : d ∘ₗ d = 0) (N : Submodule R M)
    {z : M} (hz : d z = 0) :
    cycleClass d z hz ∈ classesIn d N ↔ ∃ y, z + d y ∈ N := by
  rw [mem_classesIn_iff]
  constructor
  · rintro ⟨z', hz', hN, h⟩
    obtain ⟨y, hy⟩ := (cycleClass_eq_iff d hz' hz).mp h
    exact ⟨y, by rwa [hy, add_sub_cancel]⟩
  · rintro ⟨y, hy⟩
    have hdd : d (d y) = 0 := by
      have := LinearMap.congr_fun hd y
      simpa using this
    refine ⟨z + d y, by rw [map_add, hz, hdd, add_zero], hy, ?_⟩
    exact (cycleClass_eq_iff d _ hz).mpr ⟨y, by abel⟩

/-- A cycle that lies in `N` has its class among the classes with a representative in `N`. -/
theorem cycleClass_mem_classesIn_of_mem (d : M →ₗ[R] M) (N : Submodule R M) {z : M}
    (hz : d z = 0) (hN : z ∈ N) : cycleClass d z hz ∈ classesIn d N :=
  (mem_classesIn_iff d N _).mpr ⟨z, hz, hN, rfl⟩

/-- A certificate that a class has no representative in `N`: a linear map `φ` that vanishes on
all boundaries and on `N`, but not on the cycle `z`. -/
theorem cycleClass_notMem_classesIn_of_functional {W : Type*} [AddCommGroup W] [Module R W]
    (d : M →ₗ[R] M) (N : Submodule R M) (φ : M →ₗ[R] W) (hφd : φ ∘ₗ d = 0)
    (hφN : ∀ x ∈ N, φ x = 0) {z : M} (hz : d z = 0) (hφz : φ z ≠ 0) :
    cycleClass d z hz ∉ classesIn d N := by
  rw [mem_classesIn_iff]
  rintro ⟨z', hz', hN, h⟩
  obtain ⟨y, hy⟩ := (cycleClass_eq_iff d hz' hz).mp h
  apply hφz
  have h1 : φ (d y) = 0 := by
    have := LinearMap.congr_fun hφd y
    simpa using this
  have h2 : φ z' = 0 := hφN z' hN
  have h3 : z = z' - d y := by rw [hy]; abel
  rw [h3, map_sub, h1, h2, sub_zero]

/-- If a linear map `π` kills the boundaries, maps `N` into itself and fixes the cycle `z`, then
the class of `z` has a representative in `N` iff `z` itself lies in `N`. This applies to cycles
in the lowest degree of a complex, with `π` the projection onto that degree. -/
theorem cycleClass_mem_classesIn_iff_of_retraction (d : M →ₗ[R] M) (N : Submodule R M)
    (π : M →ₗ[R] M) (hπd : π ∘ₗ d = 0) (hπN : ∀ x ∈ N, π x ∈ N) {z : M} (hz : d z = 0)
    (hπz : π z = z) : cycleClass d z hz ∈ classesIn d N ↔ z ∈ N := by
  refine ⟨fun h => ?_, cycleClass_mem_classesIn_of_mem d N hz⟩
  rw [mem_classesIn_iff] at h
  obtain ⟨z', hz', hN, h⟩ := h
  obtain ⟨y, hy⟩ := (cycleClass_eq_iff d hz' hz).mp h
  have h1 : π (d y) = 0 := by
    have := LinearMap.congr_fun hπd y
    simpa using this
  have h3 : z' = z + d y := by rw [hy]; abel
  have h4 : π z' = z := by rw [h3, map_add, h1, hπz, add_zero]
  rw [← h4]
  exact hπN z' hN

/-- For the zero differential, the class of `z` has a representative in `N` iff `z ∈ N`. -/
theorem cycleClass_zero_mem_classesIn_iff (N : Submodule R M) (z : M) :
    cycleClass (0 : M →ₗ[R] M) z rfl ∈ classesIn 0 N ↔ z ∈ N :=
  cycleClass_mem_classesIn_iff_of_retraction 0 N LinearMap.id (by simp) (fun _ h => h) rfl rfl

/-- A chain map `f` (one with `f ∘ d = d' ∘ f`) that carries `N` into `N'` carries a cycle whose
class has a representative in `N` to a cycle whose class has a representative in `N'`: the map
induced on homology respects the induced submodules. -/
theorem cycleClass_map_mem_classesIn {M' : Type*} [AddCommGroup M'] [Module R M']
    (d : M →ₗ[R] M) (d' : M' →ₗ[R] M') (f : M →ₗ[R] M') (hf : f ∘ₗ d = d' ∘ₗ f)
    (N : Submodule R M) (N' : Submodule R M') (hN : ∀ x ∈ N, f x ∈ N') {z : M} (hz : d z = 0)
    (hfz : d' (f z) = 0) (h : cycleClass d z hz ∈ classesIn d N) :
    cycleClass d' (f z) hfz ∈ classesIn d' N' := by
  rw [mem_classesIn_iff] at h ⊢
  obtain ⟨z', hz', hzN, h⟩ := h
  obtain ⟨y, hy⟩ := (cycleClass_eq_iff d hz' hz).mp h
  have hcomm : ∀ x, f (d x) = d' (f x) := fun x => LinearMap.congr_fun hf x
  refine ⟨f z', by rw [← hcomm, hz', map_zero], hN z' hzN, ?_⟩
  exact (cycleClass_eq_iff d' _ hfz).mpr ⟨f y, by rw [← hcomm, hy, map_sub]⟩

end FilteredModule


end

section

/-!
# Gradings for a decreasing filtration of a vector space

Lemmas over Mathlib alone about a decreasing family `S : ℤ → Submodule K H`. An element `x` *has
grading* `i` when `x ∈ S i` and `x ∉ S (i + 1)`; the statements below spell this out, so that they
apply to any definition that unfolds to it.

* `grading_unique`: an element has at most one grading.
* `gradings_eq_singleton`: if `H` is spanned by one element of grading `g`, the gradings of the
  nonzero elements form the set `{g}`.
* `gradings_eq_pair`: if `H` is spanned by two elements of gradings `g₁ < g₂`, the gradings of
  the nonzero elements form the set `{g₁, g₂}`.
-/

namespace FilteredModule

section Ring

variable {R : Type*} {H : Type*} [Ring R] [AddCommGroup H] [Module R H]

/-- For a decreasing family of submodules, an element has at most one grading. -/
theorem grading_unique {S : ℤ → Submodule R H} (hS : Antitone S) {x : H} {i j : ℤ}
    (hi : x ∈ S i ∧ x ∉ S (i + 1)) (hj : x ∈ S j ∧ x ∉ S (j + 1)) : i = j := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact hi.2 (hS (by omega : i + 1 ≤ j) hj.1)
  · exact hj.2 (hS (by omega : j + 1 ≤ i) hi.1)

/-- An element that has a grading is not zero. -/
theorem ne_zero_of_grading {S : ℤ → Submodule R H} {x : H} {i : ℤ}
    (hi : x ∈ S i ∧ x ∉ S (i + 1)) : x ≠ 0 := by
  rintro rfl
  exact hi.2 (Submodule.zero_mem _)

end Ring

section Field

variable {K : Type*} {H : Type*} [DivisionRing K] [AddCommGroup H] [Module K H]

/-- A nonzero multiple of an element has the same grading. -/
theorem grading_smul {S : ℤ → Submodule K H} {x : H} {i : ℤ} {a : K} (ha : a ≠ 0)
    (hi : x ∈ S i ∧ x ∉ S (i + 1)) : a • x ∈ S i ∧ a • x ∉ S (i + 1) := by
  refine ⟨Submodule.smul_mem _ _ hi.1, fun h => hi.2 ?_⟩
  have := Submodule.smul_mem (S (i + 1)) a⁻¹ h
  rwa [smul_smul, inv_mul_cancel₀ ha, one_smul] at this

/-- If the space is spanned by one element of grading `g`, then `g` is the only grading of a
nonzero element. -/
theorem gradings_eq_singleton {S : ℤ → Submodule K H} (hS : Antitone S) {x₁ : H} {g : ℤ}
    (hspan : ∀ x : H, ∃ a : K, x = a • x₁) (h₁ : x₁ ∈ S g ∧ x₁ ∉ S (g + 1)) :
    {i : ℤ | ∃ x : H, x ≠ 0 ∧ x ∈ S i ∧ x ∉ S (i + 1)} = {g} := by
  ext i
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, hx, hi⟩
    obtain ⟨a, rfl⟩ := hspan x
    have ha : a ≠ 0 := by
      rintro rfl
      exact hx (zero_smul _ _)
    exact grading_unique hS hi (grading_smul ha h₁)
  · rintro rfl
    exact ⟨x₁, ne_zero_of_grading h₁, h₁⟩

/-- If the space is spanned by two elements of gradings `g₁ < g₂`, a combination
`a • x₁ + b • x₂` with `a ≠ 0` has grading `g₁`. -/
theorem grading_combination_left {S : ℤ → Submodule K H} (hS : Antitone S) {x₁ x₂ : H}
    {g₁ g₂ : ℤ} (h₁ : x₁ ∈ S g₁ ∧ x₁ ∉ S (g₁ + 1)) (h₂ : x₂ ∈ S g₂) (hlt : g₁ < g₂) {a : K}
    (ha : a ≠ 0) (b : K) :
    a • x₁ + b • x₂ ∈ S g₁ ∧ a • x₁ + b • x₂ ∉ S (g₁ + 1) := by
  have h2 : x₂ ∈ S (g₁ + 1) := hS (by omega : g₁ + 1 ≤ g₂) h₂
  refine ⟨Submodule.add_mem _ (Submodule.smul_mem _ _ h₁.1)
    (Submodule.smul_mem _ _ (hS (by omega : g₁ ≤ g₁ + 1) h2)), fun h => ?_⟩
  have h3 : a • x₁ ∈ S (g₁ + 1) := by
    have := Submodule.sub_mem _ h (Submodule.smul_mem (S (g₁ + 1)) b h2)
    rwa [add_sub_cancel_right] at this
  exact (grading_smul ha h₁).2 h3

/-- If the space is spanned by two elements of gradings `g₁ < g₂`, then `g₁` and `g₂` are the
gradings of the nonzero elements. -/
theorem gradings_eq_pair {S : ℤ → Submodule K H} (hS : Antitone S) {x₁ x₂ : H} {g₁ g₂ : ℤ}
    (hspan : ∀ x : H, ∃ a b : K, x = a • x₁ + b • x₂) (h₁ : x₁ ∈ S g₁ ∧ x₁ ∉ S (g₁ + 1))
    (h₂ : x₂ ∈ S g₂ ∧ x₂ ∉ S (g₂ + 1)) (hlt : g₁ < g₂) :
    {i : ℤ | ∃ x : H, x ≠ 0 ∧ x ∈ S i ∧ x ∉ S (i + 1)} = {g₁, g₂} := by
  ext i
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, hx, hi⟩
    obtain ⟨a, b, rfl⟩ := hspan x
    by_cases ha : a = 0
    · right
      subst ha
      rw [zero_smul, zero_add] at hi hx
      have hb : b ≠ 0 := by
        rintro rfl
        exact hx (zero_smul _ _)
      exact grading_unique hS hi (grading_smul hb h₂)
    · left
      exact grading_unique hS hi (grading_combination_left hS h₁ h₂.1 hlt ha b)
  · rintro (rfl | rfl)
    · exact ⟨x₁, ne_zero_of_grading h₁, h₁⟩
    · exact ⟨x₂, ne_zero_of_grading h₂, h₂⟩

end Field

end FilteredModule


end

section

/-!
# The filtration of a free module by the degree of its basis

For a function `deg : ι → ℤ` on a basis, the finitely supported functions `ι →₀ R` that vanish
wherever `deg i < n` form a decreasing family of submodules, written with Mathlib's
`Finsupp.supported R R {i | n ≤ deg i}`. The lemmas below compute with it, over Mathlib alone:

* `mem_supported_degree_iff`: membership, coordinate by coordinate;
* `supported_degree_antitone`: the family is decreasing;
* `gradings_zero_differential`: for the zero differential on `ι →₀ K`, the gradings of the
  nonzero classes in `ker 0 ⧸ im 0` for the induced family are the values of `deg`.
-/

namespace FilteredModule

variable {R : Type*} {ι : Type*} [Ring R]

/-- A finitely supported function lies in `Finsupp.supported R R {i | n ≤ deg i}` iff it vanishes
at every `i` with `deg i < n`. -/
theorem mem_supported_degree_iff (deg : ι → ℤ) (n : ℤ) (x : ι →₀ R) :
    x ∈ Finsupp.supported R R {i | n ≤ deg i} ↔ ∀ i, deg i < n → x i = 0 := by
  rw [Finsupp.mem_supported']
  constructor
  · intro h i hi
    exact h i (by simpa using hi)
  · intro h i hi
    exact h i (by simpa using hi)

/-- The family `n ↦ Finsupp.supported R R {i | n ≤ deg i}` is decreasing. -/
theorem supported_degree_antitone (deg : ι → ℤ) :
    Antitone fun n : ℤ => Finsupp.supported R R {i | n ≤ deg i} := by
  intro m n hmn x hx
  rw [mem_supported_degree_iff] at hx ⊢
  exact fun i hi => hx i (lt_of_lt_of_le hi hmn)

/-- A basis vector `Finsupp.single j 1` lies in `Finsupp.supported R R {i | n ≤ deg i}` iff
`n ≤ deg j`, over a nontrivial ring. -/
theorem single_mem_supported_degree_iff [Nontrivial R] (deg : ι → ℤ) (n : ℤ) (j : ι) :
    (Finsupp.single j (1 : R)) ∈ Finsupp.supported R R {i | n ≤ deg i} ↔ n ≤ deg j := by
  classical
  rw [mem_supported_degree_iff]
  constructor
  · intro h
    by_contra hlt
    have := h j (not_le.mp hlt)
    simp at this
  · intro h i hi
    have hne : j ≠ i := by
      rintro rfl
      omega
    simp [hne]

/-- The family of submodules of `ker d ⧸ im d` induced by a decreasing family is decreasing. -/
theorem classesIn_antitone {M : Type*} [AddCommGroup M] [Module R M] (d : M →ₗ[R] M)
    {F : ℤ → Submodule R M} (hF : Antitone F) : Antitone fun n : ℤ => classesIn d (F n) :=
  fun _ _ hmn => classesIn_mono d (hF hmn)

/-- For the zero differential on `ι →₀ K` and the filtration by the degree of the basis, the
gradings of the nonzero classes are exactly the values of the degree. -/
theorem gradings_zero_differential {K : Type*} [DivisionRing K] (deg : ι → ℤ) :
    {n : ℤ | ∃ x : Homology (0 : (ι →₀ K) →ₗ[K] (ι →₀ K)), x ≠ 0 ∧
        x ∈ classesIn 0 (Finsupp.supported K K {i | n ≤ deg i}) ∧
        x ∉ classesIn 0 (Finsupp.supported K K {i | n + 1 ≤ deg i})} = Set.range deg := by
  classical
  ext n
  simp only [Set.mem_ofPred_eq, Set.mem_range]
  constructor
  · rintro ⟨x, -, hx, hx'⟩
    obtain ⟨z, hz, rfl⟩ := exists_cycleClass_eq _ x
    rw [cycleClass_zero_mem_classesIn_iff, mem_supported_degree_iff] at hx hx'
    rw [not_forall] at hx'
    obtain ⟨j, hj'⟩ := hx'
    rw [Classical.not_imp] at hj'
    obtain ⟨hj, hzj⟩ := hj'
    refine ⟨j, ?_⟩
    have : ¬ deg j < n := fun h => hzj (hx j h)
    omega
  · rintro ⟨j, rfl⟩
    refine ⟨cycleClass 0 (Finsupp.single j 1) rfl, ?_, ?_, ?_⟩
    · rw [Ne, cycleClass_eq_zero_iff]
      simp only [LinearMap.zero_apply, exists_const]
      intro h
      have := congrArg (fun f : ι →₀ K => f j) h
      simp at this
    · rw [cycleClass_zero_mem_classesIn_iff, single_mem_supported_degree_iff]
    · rw [cycleClass_zero_mem_classesIn_iff, single_mem_supported_degree_iff]
      omega

end FilteredModule


end

section

/-!
# Small explicit filtered differential modules over `ℚ`

Three models over Mathlib alone on which induced filtrations and gradings are computed by hand;
they also serve as counterexamples to other index conventions. Each is a free module `ι →₀ ℚ`
with a differential and the filtration `n ↦ Finsupp.supported ℚ ℚ {i | n ≤ deg i}` by a degree
on the basis.

* `twoDegrees`: the basis `Bool` with zero differential, `true` in degree `1` and `false` in
  degree `-1`: the Lee complex of the crossingless diagram of the unknot.
* `shift`: the basis `Fin 3` with `d e₀ = e₁`, `d e₁ = d e₂ = 0`, in degrees `0, 0, 2`. Its
  homology is spanned by the class of `e₂`, which is also the class of `e₂ + e₁`: a class of
  grading `2` with a representative of degree `0`.
* `kink`: the Lee complex of a diagram of the unknot with one positive crossing whose
  `0`-smoothing has two circles. The basis is `(Bool × Bool) ⊕ Bool` (labels of the two circles,
  or of the one circle of the `1`-smoothing, `true` standing for `v₊`), the differential is
  Lee's multiplication `m'`, and the degree is the `q`-grading. The homology is spanned by the
  classes of `v₊ ⊗ v₊ - v₋ ⊗ v₋` (grading `-1`) and `v₊ ⊗ v₋ - v₋ ⊗ v₊` (grading `1`).
-/

namespace FilteredModule

/-! ### The model `twoDegrees` -/

/-- The degree function of the model `twoDegrees`: `1` on `true`, `-1` on `false`. -/
def twoDegrees (b : Bool) : ℤ := if b then 1 else -1

/-- The values of `twoDegrees` are `-1` and `1`. -/
theorem range_twoDegrees : Set.range twoDegrees = {-1, 1} := by
  ext n
  simp only [Set.mem_range, Bool.exists_bool, twoDegrees, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro (h | h)
    · left; simpa using h.symm
    · right; simpa using h.symm
  · rintro (h | h)
    · left; simpa using h.symm
    · right; simpa using h.symm

/-! ### The model `shift` -/

/-- The degree function of the model `shift`: the basis of `Fin 3 →₀ ℚ` in degrees `0, 0, 2`. -/
def shiftDegree (i : Fin 3) : ℤ := if i = 2 then 2 else 0

/-- The differential of the model `shift`: it sends `e₀` to `e₁` and kills `e₁` and `e₂`. -/
noncomputable def shift : (Fin 3 →₀ ℚ) →ₗ[ℚ] (Fin 3 →₀ ℚ) :=
  (Finsupp.lsingle (1 : Fin 3)).comp (Finsupp.lapply (0 : Fin 3))

/-- The value of the differential `shift`. -/
theorem shift_apply (v : Fin 3 →₀ ℚ) : shift v = Finsupp.single 1 (v 0) := rfl

/-- The vector `e₂` is a cycle of `shift`. -/
theorem shift_single_two : shift (Finsupp.single 2 1) = 0 := by
  simp [shift_apply]

/-- The vector `e₂ + e₁` is a cycle of `shift`. -/
theorem shift_single_two_add_single_one :
    shift (Finsupp.single 2 1 + Finsupp.single 1 1) = 0 := by
  simp [shift_apply]

/-- In the model `shift`, the cycles `e₂ + e₁` and `e₂` have the same class. -/
theorem shift_class_eq :
    cycleClass shift (Finsupp.single 2 1 + Finsupp.single 1 1) shift_single_two_add_single_one =
      cycleClass shift (Finsupp.single 2 1) shift_single_two := by
  rw [cycleClass_eq_iff]
  exact ⟨Finsupp.single 0 1, by simp [shift_apply]⟩

/-- In the model `shift`, every class is a multiple of the class of `e₂`. -/
theorem shift_span (x : Homology shift) :
    ∃ a : ℚ, x = a • cycleClass shift (Finsupp.single 2 1) shift_single_two := by
  obtain ⟨z, hz, rfl⟩ := exists_cycleClass_eq shift x
  refine ⟨z 2, ?_⟩
  rw [← cycleClass_smul shift (z 2) shift_single_two
    (by rw [map_smul, shift_single_two, smul_zero]), cycleClass_eq_iff]
  have hz0 : z 0 = 0 := by
    have := congrArg (fun f : Fin 3 →₀ ℚ => f 1) hz
    simpa [shift_apply] using this
  refine ⟨Finsupp.single 0 (z 1), ?_⟩
  ext i
  fin_cases i <;> simp [shift_apply, hz0]

/-- In the model `shift`, the class of `e₂` has a representative of degree at least `n` exactly
when `n ≤ 2`. -/
theorem shift_class_mem_iff (n : ℤ) :
    cycleClass shift (Finsupp.single 2 1) shift_single_two ∈
        classesIn shift (Finsupp.supported ℚ ℚ {i | n ≤ shiftDegree i}) ↔ n ≤ 2 := by
  constructor
  · intro h
    by_contra hn
    refine cycleClass_notMem_classesIn_of_functional shift _ (Finsupp.lapply (2 : Fin 3)) ?_ ?_
      shift_single_two ?_ h
    · ext i : 2
      simp [shift_apply]
    · intro x hx
      rw [mem_supported_degree_iff] at hx
      exact hx 2 (by simp only [shiftDegree, if_true]; omega)
    · simp
  · intro h
    apply cycleClass_mem_classesIn_of_mem
    rw [single_mem_supported_degree_iff]
    simpa [shiftDegree] using h

/-- In the model `shift`, the class of the cycle `e₂ + e₁` has a representative of degree at
least `n` exactly when `n ≤ 2`, although the cycle itself has degree `0`. -/
theorem shift_sum_class_mem_iff (n : ℤ) :
    cycleClass shift (Finsupp.single 2 1 + Finsupp.single 1 1) shift_single_two_add_single_one ∈
        classesIn shift (Finsupp.supported ℚ ℚ {i | n ≤ shiftDegree i}) ↔ n ≤ 2 := by
  rw [shift_class_eq]
  exact shift_class_mem_iff n

/-- In the model `shift`, the chain `e₂ + e₁` lies in the step `n` of the filtration by degree
exactly when `n ≤ 0`. -/
theorem shift_chain_mem_iff (n : ℤ) :
    (Finsupp.single 2 1 + Finsupp.single 1 1 : Fin 3 →₀ ℚ) ∈
        Finsupp.supported ℚ ℚ {i | n ≤ shiftDegree i} ↔ n ≤ 0 := by
  rw [mem_supported_degree_iff]
  constructor
  · intro h
    by_contra hn
    have := h 1 (by
      have h12 : (1 : Fin 3) ≠ 2 := by decide
      simp only [shiftDegree, if_neg h12]
      omega)
    simp at this
  · intro h i hi
    exfalso
    fin_cases i <;> simp [shiftDegree] at hi <;> omega

/-- In the model `shift`, the chain `e₂` lies in the step `n` of the filtration by degree
exactly when `n ≤ 2`. -/
theorem shift_single_two_mem_iff (n : ℤ) :
    (Finsupp.single 2 1 : Fin 3 →₀ ℚ) ∈ Finsupp.supported ℚ ℚ {i | n ≤ shiftDegree i} ↔
      n ≤ 2 := by
  rw [single_mem_supported_degree_iff]
  simp [shiftDegree]

/-! ### The model `kink` -/

/-- The degree function of the model `kink`, the `q`-grading `p + gr + n₊ - n₋` of the states
of a one-crossing diagram with `n₊ = 1`: a label `true` (`v₊`) counts `1`, a label `false`
(`v₋`) counts `-1`, the states of the `0`-smoothing get `+ 1` and those of the `1`-smoothing
`+ 2`. -/
def kinkDegree : (Bool × Bool) ⊕ Bool → ℤ :=
  Sum.elim (fun ab => (if ab.1 then 1 else -1) + (if ab.2 then 1 else -1) + 1)
    (fun c => (if c then 1 else -1) + 2)

/-- The differential of the model `kink`: Lee's multiplication
`m'(v₊ ⊗ v₊) = m'(v₋ ⊗ v₋) = v₊`, `m'(v₊ ⊗ v₋) = m'(v₋ ⊗ v₊) = v₋` from the states of the
`0`-smoothing (two circles) to those of the `1`-smoothing (one circle), and zero on the
latter. -/
noncomputable def kink :
    ((Bool × Bool) ⊕ Bool →₀ ℚ) →ₗ[ℚ] ((Bool × Bool) ⊕ Bool →₀ ℚ) :=
  (Finsupp.lsingle (Sum.inr true)).comp
      (Finsupp.lapply (Sum.inl (true, true)) + Finsupp.lapply (Sum.inl (false, false))) +
    (Finsupp.lsingle (Sum.inr false)).comp
      (Finsupp.lapply (Sum.inl (true, false)) + Finsupp.lapply (Sum.inl (false, true)))

/-- The value of the differential `kink`. -/
theorem kink_apply (v : (Bool × Bool) ⊕ Bool →₀ ℚ) :
    kink v = Finsupp.single (Sum.inr true) (v (Sum.inl (true, true)) + v (Sum.inl (false, false)))
      + Finsupp.single (Sum.inr false) (v (Sum.inl (true, false)) + v (Sum.inl (false, true))) :=
  rfl

/-- The differential `kink` squares to zero. -/
theorem kink_comp_kink : kink ∘ₗ kink = 0 := by
  ext i : 2
  simp [kink_apply]

/-- The cycle `v₊ ⊗ v₊ - v₋ ⊗ v₋` of the model `kink`. -/
theorem kink_low :
    kink (Finsupp.single (Sum.inl (true, true)) 1 - Finsupp.single (Sum.inl (false, false)) 1)
      = 0 := by
  simp [kink_apply]

/-- The cycle `v₊ ⊗ v₋ - v₋ ⊗ v₊` of the model `kink`. -/
theorem kink_high :
    kink (Finsupp.single (Sum.inl (true, false)) 1 - Finsupp.single (Sum.inl (false, true)) 1)
      = 0 := by
  simp [kink_apply]

/-- In the model `kink`, the class of `v₊ ⊗ v₊ - v₋ ⊗ v₋` has a representative of degree at
least `n` exactly when `n ≤ -1`. -/
theorem kink_low_class_mem_iff (n : ℤ) :
    cycleClass kink
        (Finsupp.single (Sum.inl (true, true)) 1 - Finsupp.single (Sum.inl (false, false)) 1)
        kink_low ∈ classesIn kink (Finsupp.supported ℚ ℚ {i | n ≤ kinkDegree i}) ↔ n ≤ -1 := by
  constructor
  · intro h
    by_contra hn
    refine cycleClass_notMem_classesIn_of_functional kink _
      (Finsupp.lapply (Sum.inl (false, false))) ?_ ?_ kink_low ?_ h
    · ext i : 2
      simp [kink_apply]
    · intro x hx
      rw [mem_supported_degree_iff] at hx
      exact hx _ (by simp only [kinkDegree, Sum.elim_inl]; norm_num; omega)
    · simp
  · intro h
    apply cycleClass_mem_classesIn_of_mem
    rw [mem_supported_degree_iff]
    intro i hi
    exfalso
    rcases i with ⟨a, b⟩ | c
    · cases a <;> cases b <;> simp [kinkDegree] at hi <;> omega
    · cases c <;> simp [kinkDegree] at hi <;> omega

/-- In the model `kink`, the class of `v₊ ⊗ v₋ - v₋ ⊗ v₊` has a representative of degree at
least `n` exactly when `n ≤ 1`. -/
theorem kink_high_class_mem_iff (n : ℤ) :
    cycleClass kink
        (Finsupp.single (Sum.inl (true, false)) 1 - Finsupp.single (Sum.inl (false, true)) 1)
        kink_high ∈ classesIn kink (Finsupp.supported ℚ ℚ {i | n ≤ kinkDegree i}) ↔ n ≤ 1 := by
  constructor
  · intro h
    by_contra hn
    refine cycleClass_notMem_classesIn_of_functional kink _
      (Finsupp.lapply (Sum.inl (true, false))) ?_ ?_ kink_high ?_ h
    · ext i : 2
      simp [kink_apply]
    · intro x hx
      rw [mem_supported_degree_iff] at hx
      exact hx _ (by simp only [kinkDegree, Sum.elim_inl]; norm_num; omega)
    · simp
  · intro h
    apply cycleClass_mem_classesIn_of_mem
    rw [mem_supported_degree_iff]
    intro i hi
    rcases i with ⟨a, b⟩ | c
    · cases a <;> cases b <;> simp [kinkDegree] at hi ⊢ <;> omega
    · cases c <;> simp [kinkDegree] at hi ⊢

/-- In the model `kink`, every class is a combination of the classes of `v₊ ⊗ v₊ - v₋ ⊗ v₋` and
`v₊ ⊗ v₋ - v₋ ⊗ v₊`. -/
theorem kink_span (x : Homology kink) :
    ∃ a b : ℚ, x =
      a • cycleClass kink
        (Finsupp.single (Sum.inl (true, true)) 1 - Finsupp.single (Sum.inl (false, false)) 1)
        kink_low +
      b • cycleClass kink
        (Finsupp.single (Sum.inl (true, false)) 1 - Finsupp.single (Sum.inl (false, true)) 1)
        kink_high := by
  obtain ⟨z, hz, rfl⟩ := exists_cycleClass_eq kink x
  refine ⟨z (Sum.inl (true, true)), z (Sum.inl (true, false)), ?_⟩
  have h1 : z (Sum.inl (true, true)) + z (Sum.inl (false, false)) = 0 := by
    have := congrArg (fun f : (Bool × Bool) ⊕ Bool →₀ ℚ => f (Sum.inr true)) hz
    simpa [kink_apply] using this
  have h2 : z (Sum.inl (true, false)) + z (Sum.inl (false, true)) = 0 := by
    have := congrArg (fun f : (Bool × Bool) ⊕ Bool →₀ ℚ => f (Sum.inr false)) hz
    simpa [kink_apply] using this
  rw [← cycleClass_smul kink _ kink_low (by rw [map_smul, kink_low, smul_zero]),
    ← cycleClass_smul kink _ kink_high (by rw [map_smul, kink_high, smul_zero]),
    ← cycleClass_add kink _ _
      (by rw [map_add, map_smul, map_smul, kink_low, kink_high, smul_zero, smul_zero, add_zero]),
    cycleClass_eq_iff]
  refine ⟨Finsupp.single (Sum.inl (true, true)) (z (Sum.inr true)) +
    Finsupp.single (Sum.inl (true, false)) (z (Sum.inr false)), ?_⟩
  ext i
  rcases i with ⟨a, b⟩ | c
  · cases a <;> cases b <;> simp [kink_apply] <;> linarith
  · cases c <;> simp [kink_apply]

end FilteredModule


end
