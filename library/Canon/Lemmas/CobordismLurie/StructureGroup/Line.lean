import Canon.Lemmas.HigherCat.Equivariant
import Canon.Lemmas.HomotopyGroup.Basic
import Canon.Lemmas.Topology.OrthonormalFrameTrivial
import Canon.HigherCat.SingularAction
import Canon.HigherCat.Equivariant
import Canon.Topology.ClassifyingReduction

/-!
# The line as a classifying pair of a trivial group

The real line is weakly contractible, so, over itself, it is the classifying pair of a group with
one element. An equivariant map from the universal space of that group to the line exists through
every point of the line, which makes it an example in which the choice of that map can be seen.
-/

open CategoryTheory Simplicial Opposite HigherCat

namespace CobordismLurie

/-- The line with the frames that are the standard basis is a classifying pair of the group with
one element, the trivial subgroup of the units of the reals. -/
theorem isClassifyingReduction_line (n : ℕ) :
    Bundle.IsClassifyingReduction
      (1 : (⊥ : Subgroup ℝˣ) →* Matrix.orthogonalGroup (Fin n) ℝ) (id : ℝ → ℝ)
      (fun t : ℝ => (Bundle.OrthonormalFrameB.trivialHomeomorph ℝ n).symm (t, 1)) := by
  refine ⟨IsPrincipalBundle.of_homeomorph (Homeomorph.prodUnique ℝ (⊥ : Subgroup ℝˣ)).symm
      (fun g t => ?_), ⟨⟨0⟩, fun k t => HomotopyGroup.subsingleton_of_module t⟩,
    (Bundle.OrthonormalFrameB.trivialHomeomorph ℝ n).symm.continuous.comp
      (continuous_id.prodMk continuous_const), fun _ => rfl, fun g t => ?_⟩
  · exact Prod.ext ((congrArg (fun h : (⊥ : Subgroup ℝˣ) => h • t)
      (Subsingleton.elim g 1)).trans (one_smul _ t)) (Subsingleton.elim _ _)
  · obtain rfl : g = 1 := Subsingleton.elim _ _
    exact (congrArg (fun s : ℝ => (Bundle.OrthonormalFrameB.trivialHomeomorph ℝ n).symm (s, 1))
      (one_smul (⊥ : Subgroup ℝˣ) t)).trans (one_smul _ _).symm

/-- Through every point of the line goes an equivariant map from the universal space of the group
with one element. -/
theorem exists_fixedPoint_line (t : ℝ) :
    ∃ u : (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop (⊥ : Subgroup ℝˣ))
        (ContinuousMap.yonedaPresheaf extSimplexTop ℝ)) _⦋0⦌,
      (homotopyFixedPoints.forget _ _).app (op ⦋0⦌) u = ContinuousMap.const _ t := by
  let x : (ContinuousMap.yonedaPresheaf extSimplexTop ℝ) _⦋0⦌ := ContinuousMap.const _ t
  refine ⟨⟨Functor.HomObj.ofNatTrans (SSet.const x), fun c _ g _ => ?_⟩, ?_⟩
  · have hg : g = oneApp (ContinuousMap.yonedaPresheaf extSimplexTop (⊥ : Subgroup ℝˣ)) c :=
      ContinuousMap.ext fun _ => Subsingleton.elim _ _
    rw [hg]
    exact (oneApp_smulApp _ _ _).symm
  · refine (homotopyFixedPoints.forget_app_of_eq_const _ _ x (op ⦋0⦌) _ rfl).trans ?_
    rfl

end CobordismLurie
