/-
The empty polarised manifold.
-/
import Canon.FieldTheory.BVBFV.PolarisedManifold
import Canon.Manifold.CutAlong
import Canon.Manifold.Orientation.Sum
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# The empty polarised manifold

The empty manifold is a polarised manifold in every dimension, and together with any other it is
that one cut along nothing.
-/

open scoped Manifold ContDiff
open Set Manifold

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV.EmptyModel

variable (n : ℕ)

local instance : ChartedSpace (EuclideanHalfSpace (n + 1)) Empty := ChartedSpace.empty _ _

local instance : ChartedSpace (EuclideanSpace ℝ (Fin n)) Empty := ChartedSpace.empty _ _

local instance : IsManifold (𝓡∂ (n + 1)) ∞ Empty where
  compatible := fun h => absurd h (notMem_empty _)

local instance : IsManifold (𝓡 n) ∞ Empty where
  compatible := fun h => absurd h (notMem_empty _)

/-- The orientation of the empty boundary. -/
def noPoints : Manifold.Orientation (𝓡 n) Empty where
  toFun x := x.elim
  locally_const x := x.elim

/-- The empty polarised manifold. -/
def emptyPiece : PolarisedManifold n where
  M := Empty
  orientation := { toFun := fun x => x.elim, locally_const := fun x => x.elim }
  N := Empty
  boundaryOrientation := noPoints n
  incl := id
  smooth_incl := fun x => x.elim
  isBoundary := ⟨fun x => x.elim, Topology.IsEmbedding.id, Subsingleton.elim _ _, fun x => x.elim,
    by simp, fun x => x.elim⟩
  aPart := ∅
  isClopen_aPart := isClopen_empty

variable {n}

/-- The disjoint union with the empty manifold is a manifold cut along nothing. -/
theorem isCutAlong_emptyPiece (P : PolarisedManifold n) :
    IsCutAlong (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (𝓡 n)
      (fun s : (emptyPiece n).N => ((s : Empty).elim : P.M))
      (Sum.elim (fun x : (emptyPiece n).M => (x : Empty).elim) id)
      (Sum.inl ∘ (emptyPiece n).incl ∘ fun s : (emptyPiece n).N => (s : Empty).elim)
      (Sum.inr ∘ P.incl ∘ fun s : (emptyPiece n).N => (s : Empty).elim) := by
  have hc : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞
      (Sum.elim (fun x : (emptyPiece n).M => (x : Empty).elim) (id : P.M → P.M)) :=
    ContMDiff.sumElim (fun x => (x : Empty).elim) contMDiff_id
  refine ⟨by simp, ⟨fun s => (s : Empty).elim, @Topology.IsEmbedding.of_subsingleton _ _ _ _ (inferInstanceAs (Subsingleton Empty)) _, fun s => (s : Empty).elim,
      fun x hx => (hx.choose : Empty).elim⟩,
    ⟨fun s => (s : Empty).elim, @Topology.IsEmbedding.of_subsingleton _ _ _ _ (inferInstanceAs (Subsingleton Empty)) _, fun s => (s : Empty).elim⟩,
    ⟨fun s => (s : Empty).elim, @Topology.IsEmbedding.of_subsingleton _ _ _ _ (inferInstanceAs (Subsingleton Empty)) _, fun s => (s : Empty).elim⟩,
    disjoint_iff_inf_le.2 fun x hx => (hx.1.choose : Empty).elim,
    ⟨hc, hc.continuous.isProperMap, fun x => ⟨Sum.inr x, rfl⟩, ?_⟩,
    ⟨funext fun s => (s : Empty).elim, funext fun s => (s : Empty).elim,
      (eq_empty_of_forall_notMem fun x hx => (hx.choose : Empty).elim).trans
        (eq_empty_of_forall_notMem fun x hx => (hx.elim (fun h => (h.choose : Empty).elim)
          fun h => (h.choose : Empty).elim : False)).symm, ?_⟩, ?_⟩
  · rintro (x | x)
    · exact (x : Empty).elim
    · rw [← mfderiv_comp_inr _ x, Sum.elim_comp_inr, mfderiv_id]
      exact Function.bijective_id
  · rintro (s | s) - (t | t) - h
    all_goals first | exact (s : Empty).elim | exact (t : Empty).elim | exact congrArg _ h
  · rw [ModelWithCorners.boundary_disjointUnion]
    ext (x | x)
    · exact (x : Empty).elim
    · simp only [mem_preimage, mem_union, Sum.elim_inr, id_eq]
      refine ⟨fun h => Or.inl ?_, fun h => ?_⟩
      · simpa using h
      · exact h.elim (fun h => by simpa using h)
          (fun h => (h.elim (fun h => (h.choose : Empty).elim) fun h => (h.choose : Empty).elim))

end BVBFV.EmptyModel

end
