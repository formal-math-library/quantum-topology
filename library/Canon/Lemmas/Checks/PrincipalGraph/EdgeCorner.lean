import Canon.Lemmas.PlanarAlgebra.Embedding.PrincipalGraphShape

/-!
# The edges of the principal graph from either side

The number of edges between the vertices of two projections `p` and `q` is defined as the dimension
of `q P ι(p)`. The involution carries this space onto `ι(p) P q`, which has the same dimension.

## Main results

* `Checks.PrincipalGraph.edgeDim_eq_finrank_adjoint`
-/

noncomputable section

namespace Checks.PrincipalGraph

open ShadedPlanar PlanarEmbedding Module

universe u

variable {P : Colour → Type u} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)]
  {O : Operations P} {δ : ℝ} {n : ℕ}

/-- **The corner and its adjoint.** For projections `p` of `P (+, n)` and `q` of `P (+, n + 1)` the
spaces `q P ι(p)` and `ι(p) P q` have the same dimension. -/
theorem edgeDim_eq_finrank_adjoint (h : IsSubfactor O δ) {p : P (false, n)}
    {q : P (false, n + 1)} (hp : O.IsProjection p) (hq : O.IsProjection q) :
    O.edgeDim p q =
      finrank ℂ (Submodule.span ℂ {z | ∃ x, O.mul (O.mul (O.incl p) x) q = z}) := by
  have e : boxEquiv h (n + 1) '' {z | ∃ x, O.mul (O.mul (O.incl p) x) q = z} =
      (corner (SubfactorCalculus.EndBox.addStrand (boxEquiv h n p)) (boxEquiv h (n + 1) q) :
        Set _) := by
    ext y
    rw [SetLike.mem_coe, mem_corner, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨boxEquiv h (n + 1) x, by rw [boxEquiv_mul, boxEquiv_mul, boxEquiv_incl]⟩
    · rintro ⟨x, rfl⟩
      obtain ⟨x, rfl⟩ := (boxEquiv h (n + 1)).surjective x
      exact ⟨_, ⟨x, rfl⟩, by rw [boxEquiv_mul, boxEquiv_mul, boxEquiv_incl]⟩
  rw [edgeDim_eq_finrank_corner (h := h),
    finrank_corner_comm ((isProjection_iff h q).1 hq)
      (SubfactorCalculus.EndBox.isStarProjection_addStrand ((isProjection_iff h p).1 hp)),
    ← LinearEquiv.finrank_map_eq (boxEquiv h (n + 1)) (Submodule.span ℂ _), Submodule.map_span,
    LinearEquiv.coe_coe, e, Submodule.span_eq]

end Checks.PrincipalGraph

end
