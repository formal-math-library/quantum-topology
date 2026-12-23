/-
Regular slabs with short intervals.
-/
import Canon.Lemmas.Bordism.Torus.SlabCuts
import Canon.Lemmas.Bordism.Torus.StructuredRegular

/-!
# Regular slabs with short intervals

Cells with short intervals whose second function is submersive over the box are invertible, and
submersion over a box passes to cells given on smaller boxes.

## Main results

* `HigherBord.StructuredSubset.invVert_cell_pairMap_of_submersive`: regular slabs.
-/

open Bundle Set Function CategoryTheory Simplicial Opposite HigherCat HigherCat.TwoFold
open scoped ContDiff

namespace HigherBord

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] {n a : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1)}
  {Z : (symmMonoidalFun (PBordStrGamma F E n (1 + 1)) C).Obj}

/-- **Regular slabs.** -/
theorem StructuredSubset.invVert_cell_pairMap_of_submersive (hC : IsSymmetricMonoidalComplete C)
    (N : StructuredSubset F E n V) {s t : V → ℝ} (hs : ContDiff ℝ ∞ s) (ht : ContDiff ℝ ∞ t)
    {I : Cuts a 1} (h : N.Fits (pairMap s t) I)
    (hreg : ∀ v ∈ N.carrier, I.InBox (pairMap s t v) → N.IsSubmersiveAt t v) :
    InvVert C Z (N.cell _ (contDiff_pairMap hs ht) I h) := by
  refine N.invVert_cell_of_regular hC _ h fun v hv hb => ?_
  obtain ⟨u, hu, hne⟩ := hreg v hv hb
  refine ⟨u, hu, ?_⟩
  rw [fderiv_pairMap_apply (hs.differentiable (by simp) v) (ht.differentiable (by simp) v)]
  exact hne

end HigherBord
