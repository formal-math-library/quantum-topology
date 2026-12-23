import Canon.Geometry.Manifold.Riemannian.SymmetricOf

open Manifold
open scoped Topology

namespace SymmetryAtOfChecks

/-- The riemannian symmetry `IsSymmetryAt` is the form over the isometry group
`riemannianIsometryGroup I M`, by definition.
Catalogue: nt-def-symmetric-manifold-symmetry-at-a-point. -/
theorem isSymmetryAt_iff_isSymmetryAtOf {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace I x)] (p : M) (s : Equiv.Perm M) :
    IsSymmetryAt I p s ↔ IsSymmetryAtOf (riemannianIsometryGroup I M) p s :=
  Iff.rfl

/-- Separating example: `x ↦ -x` is not a symmetry of `ℝ` at `0` relative to the trivial group `⊥`,
though it is an involution with `0` as an isolated fixed point: the clause `s ∈ A` bites.
Catalogue: nt-def-symmetric-manifold-symmetry-at-a-point. -/
theorem not_isSymmetryAtOf_bot_neg :
    ¬ IsSymmetryAtOf (⊥ : Subgroup (Equiv.Perm ℝ)) 0 (Equiv.neg ℝ) := by
  rintro ⟨h, -⟩
  have h1 : (Equiv.neg ℝ) 1 = (1 : Equiv.Perm ℝ) 1 := by rw [Subgroup.mem_bot.mp h]
  norm_num at h1

/-- `x ↦ -x` is a symmetry of a real normed space `F` at `0` relative to the group it generates.
-/
theorem isSymmetryAtOf_zpowers_neg {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    IsSymmetryAtOf (Subgroup.zpowers (Equiv.neg F)) 0 (Equiv.neg F) := by
  refine ⟨Subgroup.mem_zpowers _, ?_, by simp, Filter.Eventually.of_forall fun x hx ↦ ?_⟩
  · ext x; simp
  · have hx' : -x = x := hx
    rw [neg_eq_iff_add_eq_zero, ← two_smul ℝ x] at hx'
    exact (smul_eq_zero.mp hx').resolve_left two_ne_zero

end SymmetryAtOfChecks

