/-
Negligibility passes to larger open sets.
-/
import Canon.Lemmas.DiscEmbedding.Grope.FlatNegligible
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Negligibility in a larger open set

A small loop round a negligible set bounds in a ball of a chart, so it is null-homotopic off the
set.  So the meridians of a negligible set die, also in any larger open set, and a flat one is
negligible there when nothing of it is added.

## Main results

* `DiscEmbedding.IsNegligible.hasNullMeridianAt`: the small loops die.
-/

open Set Metric Topology

noncomputable section

namespace DiscEmbedding

variable {M : Type*} [TopologicalSpace M] {W W' C : Set M}

/-- Round a set negligible in `W` the small loops at a point of `W` in a chart are null-homotopic
off it in any larger set. -/
theorem IsNegligible.hasNullMeridianAt (h : IsNegligible W C) (hW : IsOpen W) (hWW' : W ⊆ W')
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : OpenPartialHomeomorph E M) {q : E}
    (hq : q ∈ e.source) (hy : e q ∈ W) : HasNullMeridianAt W' C (e q) := by
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1
    (e.continuousOn.isOpen_inter_preimage e.open_source hW) q ⟨hq, hy⟩
  refine ⟨e '' ball q r, (e.isOpen_image_of_subset_source isOpen_ball fun x hx =>
    (hsub hx).1).mem_nhds ⟨q, mem_ball_self hr, rfl⟩, fun γ hγ => ?_⟩
  have hinv : ∀ z, e.symm (γ z) ∈ ball q r ∧ e (e.symm (γ z)) = γ z := fun z => by
    obtain ⟨x, hx, hxe⟩ := hγ z
    rw [← hxe, e.left_inv (hsub hx).1]
    exact ⟨hx, rfl⟩
  let f : C(ball q r, W) := ⟨fun x => ⟨e x, (hsub x.2).2⟩,
    (e.continuousOn.comp_continuous continuous_subtype_val fun x => (hsub x.2).1).subtype_mk _⟩
  let g : C(Circle, ball q r) := ⟨fun z => ⟨e.symm (γ z), (hinv z).1⟩,
    (e.continuousOn_symm.comp_continuous (continuous_subtype_val.comp γ.continuous) fun z => by
      have h := e.map_source (hsub (hinv z).1).1
      rwa [(hinv z).2] at h).subtype_mk _⟩
  have : ContractibleSpace (ball q r) :=
    (convex_ball q r).contractibleSpace ⟨q, mem_ball_self hr⟩
  have hγW : ∀ z, (γ z : M) ∈ W := fun z => by
    have h : e (e.symm (γ z)) ∈ W := (hsub (hinv z).1).2
    rwa [(hinv z).2] at h
  let γ₀ : C(Circle, ↥(W \ C)) := ⟨fun z => ⟨γ z, hγW z, (γ z).2.2⟩,
    (continuous_subtype_val.comp γ.continuous).subtype_mk _⟩
  have heq : (ContinuousMap.inclusion (sdiff_subset : W \ C ⊆ W)).comp γ₀ = f.comp g :=
    ContinuousMap.ext fun z => Subtype.ext (hinv z).2.symm
  have hnull : ((ContinuousMap.inclusion (sdiff_subset : W \ C ⊆ W)).comp γ₀).Nullhomotopic :=
    heq ▸ ((id_nullhomotopic (ball q r)).comp_left g).comp_right f
  exact (h γ₀ hnull).comp_right (ContinuousMap.inclusion (sdiff_subset_sdiff_left hWW'))

end DiscEmbedding
