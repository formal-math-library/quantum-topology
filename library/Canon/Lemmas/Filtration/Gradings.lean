/-
The set of gradings of the nonzero elements of a filtered vector space, and how to compute it.
-/
import Canon.Lemmas.Filtration.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

section

/-!
# Computing the gradings of a filtered homology

Tools for finding the set `{n | ∃ x, x ≠ 0 ∧ HasGrading S x n}` of a decreasing family `S` of
subspaces, in particular for the filtration induced on a homology `ker d / im d`.

* `gradings_eq_pair`: a space spanned by two elements of gradings `g₁ < g₂` has exactly the
  gradings `g₁` and `g₂`;
* `exists_combination_of_finrank_eq_two`: in dimension two, two independent elements span;
* `mk_notMem_inducedFiltration_of_functional`: a linear functional that kills the boundaries and
  the cycles of `F n`, and not the cycle `z`, shows that the class of `z` is not in the `n`-th
  term of the induced filtration;
* `hasGrading_mk_iff_of_eq_zero`, `gradings_eq_range_of_eq_zero`: for the zero differential the
  classes are the chains, and for a degree filtration of functions on a finite type the gradings
  are the degrees;
* `gradings_eq_empty_of_le_succ`: a family that grows with the index gives no grading at all.
-/

namespace FilteredComplex

section Pair

variable {k H : Type*} [Field k] [AddCommGroup H] [Module k H]

/-- In a vector space of dimension two, two elements of which no nontrivial combination vanishes
span the space. -/
theorem exists_combination_of_finrank_eq_two (hrank : Module.finrank k H = 2) {x₁ x₂ : H}
    (hli : ∀ a b : k, a • x₁ + b • x₂ = 0 → a = 0 ∧ b = 0) (x : H) :
    ∃ a b : k, x = a • x₁ + b • x₂ := by
  have : Module.Finite k H := Module.finite_of_finrank_pos (by omega)
  have hind : LinearIndependent k ![x₁, x₂] := by
    rw [LinearIndependent.pair_iff]
    exact hli
  have hspan : Submodule.span k (Set.range ![x₁, x₂]) = ⊤ :=
    hind.span_eq_top_of_card_eq_finrank' (by simp [hrank])
  have hx : x ∈ Submodule.span k (Set.range ![x₁, x₂]) := by rw [hspan]; trivial
  have hrange : Set.range ![x₁, x₂] = {x₁, x₂} := by
    ext y
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  rw [hrange, Submodule.mem_span_pair] at hx
  obtain ⟨a, b, h⟩ := hx
  exact ⟨a, b, h.symm⟩

/-- For a decreasing family, a combination `a • x₁ + b • x₂` with `a ≠ 0` of an element of
grading `g₁` and an element of grading `g₂ > g₁` has grading `g₁`. -/
theorem HasGrading.combination {S : ℤ → Submodule k H} (hS : Antitone S) {x₁ x₂ : H}
    {g₁ g₂ : ℤ} (h₁ : HasGrading S x₁ g₁) (h₂ : HasGrading S x₂ g₂) (hlt : g₁ < g₂) {a : k}
    (ha : a ≠ 0) (b : k) : HasGrading S (a • x₁ + b • x₂) g₁ := by
  have h2 : x₂ ∈ S (g₁ + 1) := hS (by omega : g₁ + 1 ≤ g₂) h₂.1
  refine ⟨Submodule.add_mem _ (Submodule.smul_mem _ _ h₁.1)
    (Submodule.smul_mem _ _ (hS (by omega : g₁ ≤ g₁ + 1) h2)), fun h => h₁.2 ?_⟩
  have h3 := Submodule.sub_mem _ h (Submodule.smul_mem (S (g₁ + 1)) b h2)
  rw [add_sub_cancel_right] at h3
  have h4 := Submodule.smul_mem (S (g₁ + 1)) a⁻¹ h3
  rwa [smul_smul, inv_mul_cancel₀ ha, one_smul] at h4

/-- If a vector space with a decreasing family of subspaces is spanned by two elements of
gradings `g₁ < g₂`, then `g₁` and `g₂` are exactly the gradings of its nonzero elements. -/
theorem gradings_eq_pair {S : ℤ → Submodule k H} (hS : Antitone S) {x₁ x₂ : H} {g₁ g₂ : ℤ}
    (hspan : ∀ x : H, ∃ a b : k, x = a • x₁ + b • x₂) (h₁ : HasGrading S x₁ g₁)
    (h₂ : HasGrading S x₂ g₂) (hlt : g₁ < g₂) :
    {n | ∃ x : H, x ≠ 0 ∧ HasGrading S x n} = {g₁, g₂} := by
  ext n
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, hx, hn⟩
    obtain ⟨a, b, rfl⟩ := hspan x
    by_cases ha : a = 0
    · right
      subst ha
      rw [zero_smul, zero_add] at hn hx
      have hb : b ≠ 0 := by
        rintro rfl
        exact hx (zero_smul _ _)
      exact hn.unique hS ((hasGrading_smul_iff (IsUnit.mk0 b hb)).2 h₂)
    · left
      exact hn.unique hS (h₁.combination hS h₂ hlt ha b)
  · rintro (rfl | rfl)
    · exact ⟨x₁, h₁.ne_zero, h₁⟩
    · exact ⟨x₂, h₂.ne_zero, h₂⟩

/-- Two elements of different gradings for a decreasing family are linearly independent. -/
theorem HasGrading.combination_eq_zero {S : ℤ → Submodule k H} (hS : Antitone S) {x₁ x₂ : H}
    {g₁ g₂ : ℤ} (h₁ : HasGrading S x₁ g₁) (h₂ : HasGrading S x₂ g₂) (hlt : g₁ < g₂) (a b : k)
    (hab : a • x₁ + b • x₂ = 0) : a = 0 ∧ b = 0 := by
  by_cases ha : a = 0
  · refine ⟨ha, ?_⟩
    by_contra hb
    rw [ha, zero_smul, zero_add] at hab
    exact ((hasGrading_smul_iff (IsUnit.mk0 b hb)).2 h₂).ne_zero hab
  · exact absurd hab (h₁.combination hS h₂ hlt ha b).ne_zero

end Pair

section Functional

variable {R M W : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup W] [Module R W]
  (d : M →ₗ[R] M) (F : ℤ → Submodule R M)

/-- A linear map `φ` that vanishes on the boundaries and on the cycles lying in `F n`, and not
on the cycle `z`, witnesses that the class of `z` has no representative in `F n`. -/
theorem mk_notMem_inducedFiltration_of_functional (φ : M →ₗ[R] W) (hφd : ∀ y, φ (d y) = 0)
    {n : ℤ} (hφF : ∀ x ∈ F n, d x = 0 → φ x = 0) (z : LinearMap.ker d) (hz : φ (z : M) ≠ 0) :
    (Submodule.Quotient.mk z :
      LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) ∉
      inducedFiltration d F n := by
  intro h
  obtain ⟨z', hz', h⟩ := (mem_inducedFiltration_iff d F).1 h
  have hsub : (z' : M) - (z : M) ∈ LinearMap.range d := by
    have := (Submodule.Quotient.eq _).1 h
    simpa [Submodule.submoduleOf] using this
  obtain ⟨y, hy⟩ := hsub
  apply hz
  have h3 : (z : M) = z' - d y := by rw [hy]; abel
  rw [h3, map_sub, hφd, hφF _ hz' (LinearMap.mem_ker.1 z'.2), sub_zero]

/-- A linear map that vanishes on the boundaries and not on the cycle `z` witnesses that the
class of `z` is not zero. -/
theorem mk_ne_zero_of_functional (φ : M →ₗ[R] W) (hφd : ∀ y, φ (d y) = 0)
    (z : LinearMap.ker d) (hz : φ (z : M) ≠ 0) :
    (Submodule.Quotient.mk z :
      LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) ≠ 0 := by
  intro h
  have hmem : (z : M) ∈ LinearMap.range d := by
    have := (Submodule.Quotient.mk_eq_zero _).1 h
    simpa [Submodule.submoduleOf] using this
  obtain ⟨y, hy⟩ := hmem
  exact hz (by rw [← hy, hφd])

end Functional

section Zero

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- For the zero differential, the class of a chain lies in the `n`-th term of the induced
filtration exactly when the chain lies in `F n`. -/
theorem mk_mem_inducedFiltration_iff_of_eq_zero {d : M →ₗ[R] M} (hd : d = 0)
    (F : ℤ → Submodule R M) (z : LinearMap.ker d) {n : ℤ} :
    (Submodule.Quotient.mk z :
      LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) ∈
      inducedFiltration d F n ↔ (z : M) ∈ F n := by
  refine ⟨fun h => ?_, mk_mem_inducedFiltration d F z⟩
  obtain ⟨z', hz', h⟩ := (mem_inducedFiltration_iff d F).1 h
  have hsub : (z' : M) - (z : M) ∈ LinearMap.range d := by
    have := (Submodule.Quotient.eq _).1 h
    simpa [Submodule.submoduleOf] using this
  obtain ⟨y, hy⟩ := hsub
  have hdy : d y = 0 := by rw [hd, LinearMap.zero_apply]
  have h3 : (z : M) = z' := (sub_eq_zero.1 (hy.symm.trans hdy)).symm
  rw [h3]
  exact hz'

/-- For the zero differential, the class of a chain has the grading of the chain. -/
theorem hasGrading_mk_iff_of_eq_zero {d : M →ₗ[R] M} (hd : d = 0) (F : ℤ → Submodule R M)
    (z : LinearMap.ker d) {n : ℤ} :
    HasGrading (inducedFiltration d F)
      (Submodule.Quotient.mk z :
        LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) n ↔
      HasGrading F (z : M) n := by
  rw [HasGrading, HasGrading, mk_mem_inducedFiltration_iff_of_eq_zero hd,
    mk_mem_inducedFiltration_iff_of_eq_zero hd]

/-- For the zero differential, the gradings of the nonzero homology classes are the gradings of
the nonzero chains. -/
theorem gradings_eq_of_eq_zero {d : M →ₗ[R] M} (hd : d = 0) (F : ℤ → Submodule R M) :
    {n | ∃ x : LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d),
      x ≠ 0 ∧ HasGrading (inducedFiltration d F) x n} = {n | ∃ z : M, HasGrading F z n} := by
  ext n
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, -, hn⟩
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact ⟨z, (hasGrading_mk_iff_of_eq_zero hd F z).1 hn⟩
  · rintro ⟨z, hn⟩
    have hz : z ∈ LinearMap.ker d := by rw [LinearMap.mem_ker, hd, LinearMap.zero_apply]
    have h := (hasGrading_mk_iff_of_eq_zero hd F ⟨z, hz⟩).2 hn
    exact ⟨_, h.ne_zero, h⟩

/-- For the zero differential on the functions on a finite type, filtered by a degree, the
gradings of the nonzero homology classes are exactly the degrees. -/
theorem gradings_eq_range_of_eq_zero [Nontrivial R] {ι : Type*} [Finite ι]
    {d : (ι → R) →ₗ[R] (ι → R)} (hd : d = 0) (q : ι → ℤ) :
    {n | ∃ x : LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d),
      x ≠ 0 ∧ HasGrading (inducedFiltration d (degreeFiltration (Pi.basisFun R ι) q)) x n} =
      Set.range q := by
  rw [gradings_eq_of_eq_zero hd]
  ext n
  simp only [Set.mem_ofPred_eq, Set.mem_range]
  constructor
  · rintro ⟨z, hn⟩
    obtain ⟨-, i, -, hi⟩ := (hasGrading_degreeFiltration_iff _ q).1 hn
    exact ⟨i, hi⟩
  · rintro ⟨i, rfl⟩
    exact ⟨Pi.basisFun R ι i, hasGrading_basis _ q i⟩

end Zero

section Increasing

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- For a family that grows with the index no element has a grading: the grading is a notion
for decreasing families only. -/
theorem not_hasGrading_of_le_succ {S : ℤ → Submodule R M} (hS : ∀ i, S i ≤ S (i + 1)) (x : M)
    (i : ℤ) : ¬ HasGrading S x i :=
  fun h => h.2 (hS i h.1)

/-- For a family that grows with the index the set of gradings is empty. -/
theorem gradings_eq_empty_of_le_succ {S : ℤ → Submodule R M} (hS : ∀ i, S i ≤ S (i + 1)) :
    {n | ∃ x : M, x ≠ 0 ∧ HasGrading S x n} = ∅ := by
  ext n
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨x, -, h⟩
  exact not_hasGrading_of_le_succ hS x n h

/-- A family that grows with the index induces a family on homology that grows with the
index. -/
theorem inducedFiltration_le_succ (d : M →ₗ[R] M) {F : ℤ → Submodule R M}
    (hF : ∀ i, F i ≤ F (i + 1)) (i : ℤ) :
    inducedFiltration d F i ≤ inducedFiltration d F (i + 1) := by
  intro x hx
  obtain ⟨z, hz, rfl⟩ := (mem_inducedFiltration_iff d F).1 hx
  exact mk_mem_inducedFiltration d F z (hF i hz)

end Increasing

end FilteredComplex


end

section

/-
Gradings of homology classes represented by cycles that no boundary can reach.
-/

/-!
# Cycles in a part of the module that boundaries do not reach

Let `d` be an endomorphism of a module `M` with a family `F` of submodules, and let `π` be an
endomorphism of `M` that kills every boundary (`π ∘ d = 0`) and maps each `F n` into itself. For
the Lee complex of a diagram all of whose crossings are positive, `π` is the projection onto the
chains of the all-zero smoothing: nothing maps into that corner of the cube.

A cycle `z` with `π z = z` is then the only representative of its class that `π` fixes, so

* `mk_mem_inducedFiltration_iff_of_retraction`: its class lies in the `n`-th term of the induced
  filtration exactly when `z ∈ F n`;
* `hasGrading_mk_iff_of_retraction`: its class has the grading of `z`.

Over a field, when the homology has dimension two:

* `gradings_eq_pair_of_retraction`: if two such cycles have gradings `g₁ < g₂`, the gradings of
  the nonzero homology classes are exactly `g₁` and `g₂`;
* `hasGrading_mk_iff_of_boundaryFree`, `gradings_eq_pair_of_boundaryFree`: the same for functions
  on a finite type filtered by a degree, the cycles being supported on a set of points at which
  every boundary vanishes.
-/

namespace FilteredComplex

section Retraction

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
  (d : M →ₗ[R] M) (F : ℤ → Submodule R M) (π : M →ₗ[R] M)

/-- If `π` kills the boundaries and preserves `F n`, the class of a cycle fixed by `π` lies in
the `n`-th term of the induced filtration exactly when the cycle lies in `F n`. -/
theorem mk_mem_inducedFiltration_iff_of_retraction (hπd : π ∘ₗ d = 0) {n : ℤ}
    (hπF : ∀ x ∈ F n, π x ∈ F n) (z : LinearMap.ker d) (hz : π (z : M) = z) :
    (Submodule.Quotient.mk z :
      LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) ∈
      inducedFiltration d F n ↔ (z : M) ∈ F n := by
  refine ⟨fun h => ?_, mk_mem_inducedFiltration d F z⟩
  obtain ⟨z', hz', h⟩ := (mem_inducedFiltration_iff d F).1 h
  have hsub : (z' : M) - (z : M) ∈ LinearMap.range d := by
    have := (Submodule.Quotient.eq _).1 h
    simpa [Submodule.submoduleOf] using this
  obtain ⟨y, hy⟩ := hsub
  have h1 : π (d y) = 0 := by simpa using LinearMap.congr_fun hπd y
  have h2 : π (z' : M) = z := by
    have h3 : (z' : M) = z + d y := by rw [hy]; abel
    rw [h3, map_add, h1, hz, add_zero]
  rw [← h2]
  exact hπF _ hz'

/-- If `π` kills the boundaries and preserves every `F n`, the class of a cycle fixed by `π` has
grading `n` for the induced filtration exactly when the cycle has grading `n` for `F`. -/
theorem hasGrading_mk_iff_of_retraction (hπd : π ∘ₗ d = 0)
    (hπF : ∀ n, ∀ x ∈ F n, π x ∈ F n) (z : LinearMap.ker d) (hz : π (z : M) = z) {n : ℤ} :
    HasGrading (inducedFiltration d F)
      (Submodule.Quotient.mk z :
        LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) n ↔
      HasGrading F (z : M) n := by
  rw [HasGrading, HasGrading, mk_mem_inducedFiltration_iff_of_retraction d F π hπd (hπF n) z hz,
    mk_mem_inducedFiltration_iff_of_retraction d F π hπd (hπF (n + 1)) z hz]

end Retraction

section Field

variable {k M : Type*} [Field k] [AddCommGroup M] [Module k M]
  (d : M →ₗ[k] M) (F : ℤ → Submodule k M) (π : M →ₗ[k] M)

/-- Let the homology of `d` have dimension two, and let `π` kill the boundaries and preserve a
decreasing family `F`. If two cycles fixed by `π` have gradings `g₁ < g₂` for `F`, then `g₁` and
`g₂` are exactly the gradings, for the induced filtration, of the nonzero homology classes. -/
theorem gradings_eq_pair_of_retraction (hF : Antitone F) (hπd : π ∘ₗ d = 0)
    (hπF : ∀ n, ∀ x ∈ F n, π x ∈ F n)
    (hrank : Module.finrank k
      (LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) = 2)
    (w₁ w₂ : LinearMap.ker d) (hw₁ : π (w₁ : M) = w₁) (hw₂ : π (w₂ : M) = w₂) {g₁ g₂ : ℤ}
    (h₁ : HasGrading F (w₁ : M) g₁) (h₂ : HasGrading F (w₂ : M) g₂) (hlt : g₁ < g₂) :
    {n | ∃ x : LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d),
      x ≠ 0 ∧ HasGrading (inducedFiltration d F) x n} = {g₁, g₂} := by
  have hS : Antitone (inducedFiltration d F) := inducedFiltration_antitone d F hF
  have hc₁ := (hasGrading_mk_iff_of_retraction d F π hπd hπF w₁ hw₁).2 h₁
  have hc₂ := (hasGrading_mk_iff_of_retraction d F π hπd hπF w₂ hw₂).2 h₂
  exact gradings_eq_pair hS
    (exists_combination_of_finrank_eq_two hrank (hc₁.combination_eq_zero hS hc₂ hlt)) hc₁ hc₂ hlt

end Field

section Pi

variable {k ι : Type*} [Field k] [Fintype ι]

/-- A function has grading `n` for the filtration by a degree `q` exactly when `n` is the least
degree of a point at which it does not vanish. -/
theorem hasGrading_degreeFiltration_basisFun_iff (q : ι → ℤ) {n : ℤ} {f : ι → k} :
    HasGrading (degreeFiltration (Pi.basisFun k ι) q) f n ↔
      (∀ i, f i ≠ 0 → n ≤ q i) ∧ ∃ i, f i ≠ 0 ∧ q i = n := by
  rw [HasGrading, mem_degreeFiltration_basisFun_iff, mem_degreeFiltration_basisFun_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    push Not at h2
    obtain ⟨i, hi, hlt⟩ := h2
    exact ⟨i, hi, le_antisymm (by omega) (h1 i hi)⟩
  · rintro ⟨h1, i, hi, rfl⟩
    refine ⟨h1, fun h => ?_⟩
    have := h i hi
    omega

/-- Restriction of functions to a set of points, as a linear map that kills the boundaries of
`d` when every boundary vanishes on the set, preserves the filtration by a degree, and fixes the
functions that vanish outside the set. -/
theorem exists_restriction (d : (ι → k) →ₗ[k] (ι → k)) (q : ι → ℤ) (Z : Set ι)
    (hZ : ∀ f, ∀ i ∈ Z, d f i = 0) :
    ∃ π : (ι → k) →ₗ[k] (ι → k), π ∘ₗ d = 0 ∧
      (∀ n, ∀ x ∈ degreeFiltration (Pi.basisFun k ι) q n,
        π x ∈ degreeFiltration (Pi.basisFun k ι) q n) ∧
      ∀ w : ι → k, (∀ i, w i ≠ 0 → i ∈ Z) → π w = w := by
  classical
  let π : (ι → k) →ₗ[k] (ι → k) :=
    LinearMap.pi fun i => if i ∈ Z then LinearMap.proj i else 0
  have hπ : ∀ f i, π f i = if i ∈ Z then f i else 0 := by
    intro f i
    simp only [π, LinearMap.pi_apply]
    split_ifs <;> simp
  refine ⟨π, ?_, ?_, ?_⟩
  · ext f i
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, Pi.zero_apply, hπ]
    split_ifs with hi
    · exact hZ _ i hi
    · rfl
  · intro n x hx
    rw [mem_degreeFiltration_basisFun_iff] at hx ⊢
    intro i hi
    rw [hπ] at hi
    split_ifs at hi with hiZ
    · exact hx i hi
    · exact absurd rfl hi
  · intro w hw
    funext i
    rw [hπ]
    split_ifs with hi
    · rfl
    · by_contra h
      exact hi (hw i (Ne.symm h))

/-- Let `Z` be a set of points at which every boundary of `d` vanishes. The class of a cycle
that vanishes outside `Z` has, for the filtration induced by a degree, the grading of the cycle:
the least degree of a point of its support. -/
theorem hasGrading_mk_iff_of_boundaryFree (d : (ι → k) →ₗ[k] (ι → k)) (q : ι → ℤ) (Z : Set ι)
    (hZ : ∀ f, ∀ i ∈ Z, d f i = 0) (z : LinearMap.ker d)
    (hz : ∀ i, (z : ι → k) i ≠ 0 → i ∈ Z) {n : ℤ} :
    HasGrading (inducedFiltration d (degreeFiltration (Pi.basisFun k ι) q))
      (Submodule.Quotient.mk z :
        LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) n ↔
      HasGrading (degreeFiltration (Pi.basisFun k ι) q) (z : ι → k) n := by
  obtain ⟨π, hπd, hπF, hfix⟩ := exists_restriction d q Z hZ
  exact hasGrading_mk_iff_of_retraction d _ π hπd hπF z (hfix _ hz)

/-- Let `d` be an endomorphism of the functions on a finite type `ι` whose homology has dimension
two, `q` a degree on `ι`, and `Z` a set of points at which every boundary vanishes. If two
cycles vanish outside `Z` and have least degrees `g₁ < g₂` on their supports, then `g₁` and `g₂`
are exactly the gradings of the nonzero homology classes for the filtration induced by `q`. -/
theorem gradings_eq_pair_of_boundaryFree (d : (ι → k) →ₗ[k] (ι → k)) (q : ι → ℤ) (Z : Set ι)
    (hZ : ∀ f, ∀ i ∈ Z, d f i = 0)
    (hrank : Module.finrank k
      (LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) = 2)
    (w₁ w₂ : LinearMap.ker d) (hw₁ : ∀ i, (w₁ : ι → k) i ≠ 0 → i ∈ Z)
    (hw₂ : ∀ i, (w₂ : ι → k) i ≠ 0 → i ∈ Z) {g₁ g₂ : ℤ}
    (h₁ : HasGrading (degreeFiltration (Pi.basisFun k ι) q) (w₁ : ι → k) g₁)
    (h₂ : HasGrading (degreeFiltration (Pi.basisFun k ι) q) (w₂ : ι → k) g₂) (hlt : g₁ < g₂) :
    {n | ∃ x : LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d),
      x ≠ 0 ∧ HasGrading (inducedFiltration d (degreeFiltration (Pi.basisFun k ι) q)) x n} =
      {g₁, g₂} := by
  obtain ⟨π, hπd, hπF, hfix⟩ := exists_restriction d q Z hZ
  exact gradings_eq_pair_of_retraction d _ π (degreeFiltration_antitone _ q) hπd hπF hrank w₁ w₂
    (hfix _ hw₁) (hfix _ hw₂) h₁ h₂ hlt

end Pi

end FilteredComplex


end
