/-
A discontinuous functional of the fields on the second part of the boundary.
-/
import Canon.FieldTheory.BVBFV.DistributionalFunctional
import Canon.Lemmas.FieldTheory.BVBFV.CircleSequences
import Canon.Lemmas.FieldTheory.BVBFV.SingleField

/-!
# Continuity in the fields on the second part of the boundary

The disc whose circle lies in the `B`-representation has only fields of the second kind.  A linear
functional of them that is one on a sequence tending to zero is formal and, there being no fields
of the first kind, continuous in these; it is not distributional.

## Main results

* `Checks.DistributionalSecondPart.exists_not_isDistributional`.
-/

open scoped Manifold ContDiff Topology
open Filter BVBFV BVBFV.DiscModel

set_option maxSynthPendingDepth 3

noncomputable section

namespace Checks.DistributionalSecondPart

/-- The disc with the circle in the `B`-representation. -/
def secondDisc : PolarisedManifold 1 :=
  { disc with
    aPart := ∅
    isClopen_aPart := isClopen_empty }

/-- The functions on the circle as fields of the second kind. -/
def toSecond : formsOn disc disc.aPart 0 →ₗ[ℝ] formsOn secondDisc secondDisc.bPart 0 where
  toFun η := ⟨η.1, η.2.1, fun _ hy => absurd (Set.notMem_empty _) hy⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **Continuity in the fields of the second kind is not automatic**: a formal functional of one
field that is continuous in the fields of the first kind and not distributional. -/
theorem exists_not_isDistributional (V : ℤ → Type) [∀ g, AddCommGroup (V g)]
    [∀ g, Module ℝ (V g)] :
    ∃ f ∈ formalFunctionals ((GradedSpace.ofDegrees V).prod (boundaryFields secondDisc)) ℂ,
      (∀ (q : ℕ) (l : List ((GradedSpace.ofDegrees V).prod (boundaryFields secondDisc)).Point)
        (α : ℕ → formsOn secondDisc secondDisc.aPart q),
        Tendsto (fun j => f (⟨Sum.inr (Sum.inl q), α j⟩ :: l)) atTop (𝓝 0)) ∧
      ¬ IsDistributional f := by
  obtain ⟨g, hg⟩ := exists_functional_of_linearIndependent
    (linearIndependent_expField.map' toSecond (LinearMap.ker_eq_bot.2 fun a b h =>
      Subtype.ext (congrArg (fun η => η.1) h :)))
  let i : (boundaryFields secondDisc).Index := Sum.inr 0
  refine ⟨singleField V i g, singleField_mem (j := i) g, fun q l α => ?_, fun h => ?_⟩
  · refine tendsto_const_nhds.congr fun j => ?_
    rcases l with _ | ⟨x, l⟩
    · exact (singleField_of_ne (V := V) (j := i) (i := Sum.inl q) g Sum.inl_ne_inr (α j)).symm
    · exact (singleField_of_length (V := V) (j := i) g (by simp)).symm
  · have h1 := (h.2 0 []).2 (fun j => toSecond (expField j)) tendstoUniformlyOn_expField
    have h2 : (fun j => singleField V i g [⟨Sum.inr (Sum.inr 0), toSecond (expField j)⟩]) =
        fun _ => 1 := funext fun j => (singleField_self (V := V) (j := i) g _).trans (hg j)
    rw [h2] at h1
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h1)

end Checks.DistributionalSecondPart
