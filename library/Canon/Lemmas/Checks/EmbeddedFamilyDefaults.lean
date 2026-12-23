import Canon.Bordism.Higher.Stable
import Canon.Bordism.Higher.VerticalSpace
import Canon.Lemmas.Bordism.Higher.TangentSpace

/-!
# Conventions for families of embedded bordisms

Every finite-dimensional subspace of `ℝ^∞` lies in some `ℝ^r`, so the spaces of bordisms embedded
in `ℝ^r × ℝ^d` have the same union as those for all finite-dimensional subspaces. The vertical
tangent space of a set at a point without a local equation is the whole space.
-/

open HigherBord

namespace Checks

/-- **The chain `ℝ^0 ⊂ ℝ^1 ⊂ ⋯` is cofinal**: every finite-dimensional subspace of its union
`ℝ^∞` lies in some `ℝ^r`. -/
theorem exists_subset_range_extendZero (V : Submodule ℝ (ℕ → ℝ)) [FiniteDimensional ℝ V]
    (hV : (V : Set (ℕ → ℝ)) ⊆ ⋃ r, Set.range (extendZero r)) :
    ∃ r, (V : Set (ℕ → ℝ)) ⊆ Set.range (extendZero r) := by
  obtain ⟨s, hs⟩ := Module.Finite.iff_fg.1 ‹FiniteDimensional ℝ V›
  have hr : ∀ v : s, ∃ r, ∀ i ≥ r, v.1 i = 0 := fun v => by
    obtain ⟨r, w, hw⟩ := Set.mem_iUnion.1 (hV (hs ▸ Submodule.subset_span v.2))
    exact ⟨r, fun i hi => by rw [← hw, extendZero, dif_neg hi.not_gt]⟩
  choose r hr using hr
  refine ⟨Finset.univ.sup r, fun v hv => ⟨fun i => v i, funext fun i => ?_⟩⟩
  rw [extendZero]
  split_ifs with hi
  · rfl
  · rw [SetLike.mem_coe, ← hs] at hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      exact (hr ⟨x, hx⟩ i ((Finset.le_sup (Finset.mem_univ _)).trans (not_lt.1 hi))).symm
    | zero => rfl
    | add x y _ _ hx hy => rw [Pi.add_apply, ← hx, ← hy, add_zero]
    | smul a x _ hx => rw [Pi.smul_apply, ← hx, smul_zero]

/-- At a point where a family has no local equation its vertical tangent space is everything. -/
theorem verticalSpace_eq_top_of_forall_not_isLocalEquation {r d l : ℕ} {M : Set (Total r d l)}
    {x : Total r d l} (h : ∀ (c : ℕ) (F : Ambient r d l → Fin c → ℝ),
      ¬ IsLocalEquation (Total.toAmbient '' M) x.toAmbient F) : verticalSpace M x = ⊤ :=
  eq_top_iff.2 fun _ _ => mem_tangentSpace_iff.2 fun c F hF => (h c F hF).elim

end Checks
