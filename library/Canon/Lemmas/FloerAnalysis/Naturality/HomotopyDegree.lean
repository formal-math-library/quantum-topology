/-
Chain homotopies between graded complexes can be chosen homogeneous.
-/
import Canon.FloerAnalysis.Naturality.ChainSystem
import Mathlib.Algebra.DirectSum.Decomposition

/-!
# The degree of a chain homotopy

If complexes are graded and two chain maps keep the degree, then a chain homotopy between them can
be replaced by its homogeneous part, which raises the degree by as much as the differentials lower
it.

## Main results

* `FloerAnalysis.AreEquivariantlyHomotopic.exists_homogeneous`: the homogeneous homotopy.
-/

open DirectSum

namespace FloerAnalysis

variable {R M M' ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup M']
  [Module R M'] [AddCommGroup ι] [DecidableEq ι] (𝒜 : ι → Submodule R M) (𝒜' : ι → Submodule R M')
  [Decomposition 𝒜] [Decomposition 𝒜'] {U δ : Module.End R M} {U' δ' : Module.End R M'}
  {φ ψ : M →ₗ[R] M'} {a b : ι}

/-- The homogeneous parts of the values of a homogeneous map. -/
theorem decompose_apply_add (hδ : ∀ i, ∀ x ∈ 𝒜 i, δ x ∈ 𝒜 (i + a)) (x : M) (i : ι) :
    (decompose 𝒜 (δ x) (i + a) : M) = δ (decompose 𝒜 x i) := by
  induction x using Decomposition.inductionOn 𝒜 with
  | zero => simp
  | @homogeneous j x =>
    by_cases h : j = i
    · subst h
      rw [decompose_of_mem_same 𝒜 (hδ j x x.2), decompose_of_mem_same 𝒜 x.2]
    · rw [decompose_of_mem_ne 𝒜 (hδ j x x.2) fun e => h (add_right_cancel e),
        decompose_of_mem_ne 𝒜 x.2 h, map_zero]
  | add x y hx hy => simp [hx, hy]

/-- **Homogeneous homotopies.** Let the differentials of two graded complexes be homogeneous of one
degree, `-1` for instance, and the variables of another, and let `φ` and `ψ` keep the degree. If
they are homotopic, then by a homotopy that is homogeneous of the opposite degree of the
differentials. -/
theorem AreEquivariantlyHomotopic.exists_homogeneous
    (h : AreEquivariantlyHomotopic U δ U' δ' φ ψ)
    (hδ : ∀ i, ∀ x ∈ 𝒜 i, δ x ∈ 𝒜 (i + a)) (hδ' : ∀ i, ∀ x ∈ 𝒜' i, δ' x ∈ 𝒜' (i + a))
    (hU : ∀ i, ∀ x ∈ 𝒜 i, U x ∈ 𝒜 (i + b)) (hU' : ∀ i, ∀ x ∈ 𝒜' i, U' x ∈ 𝒜' (i + b))
    (hφ : ∀ i, ∀ x ∈ 𝒜 i, φ x ∈ 𝒜' i) (hψ : ∀ i, ∀ x ∈ 𝒜 i, ψ x ∈ 𝒜' i) :
    ∃ H : M →ₗ[R] M', (∀ i, ∀ x ∈ 𝒜 i, H x ∈ 𝒜' (i - a)) ∧ H ∘ₗ U = U' ∘ₗ H ∧
      φ - ψ = δ' ∘ₗ H + H ∘ₗ δ := by
  obtain ⟨-, -, H, hHU, hH⟩ := h
  let K : M →ₗ[R] M' := toModule R ι M' (fun i => (𝒜' (i - a)).subtype ∘ₗ
    component R ι (𝒜' ·) (i - a) ∘ₗ (decomposeLinearEquiv 𝒜').toLinearMap ∘ₗ H ∘ₗ
      (𝒜 i).subtype) ∘ₗ (decomposeLinearEquiv 𝒜).toLinearMap
  have hK : ∀ i, ∀ x ∈ 𝒜 i, K x = decompose 𝒜' (H x) (i - a) := fun i x hx => by
    lift x to 𝒜 i using hx
    simp only [K, LinearMap.comp_apply, LinearEquiv.coe_coe, decomposeLinearEquiv_apply_coe,
      toModule_lof]
    rfl
  refine ⟨K, fun i x hx => hK i x hx ▸ (decompose 𝒜' (H x) (i - a)).2,
    decompose_lhom_ext 𝒜 fun i => LinearMap.ext fun x => ?_,
    decompose_lhom_ext 𝒜 fun i => LinearMap.ext fun x => ?_⟩
  · show K (U x) = U' (K x)
    rw [hK _ _ (hU i x x.2), hK i x x.2, ← decompose_apply_add 𝒜' hU', add_sub_right_comm]
    exact congrArg (fun y => (decompose 𝒜' y (i - a + b) : M')) (LinearMap.congr_fun hHU x)
  · show φ x - ψ x = δ' (K x) + K (δ x)
    have h1 : φ x - ψ x = δ' (H x) + H (δ x) := LinearMap.congr_fun hH x
    rw [hK _ _ (hδ i x x.2), hK i x x.2, ← decompose_apply_add 𝒜' hδ', sub_add_cancel,
      add_sub_cancel_right, ← Submodule.coe_add, ← DirectSum.add_apply, ← decompose_add, ← h1,
      decompose_of_mem_same 𝒜' (sub_mem (hφ i x x.2) (hψ i x x.2))]

end FloerAnalysis
