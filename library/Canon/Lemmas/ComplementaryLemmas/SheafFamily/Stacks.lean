import Canon.AlgebraicGeometry.Perverse.SingularSupport.Betti.Compact
import Canon.Lemmas.ComplementaryLemmas.SheafFamily.Evaluation
import Canon.Lemmas.InfinityCat.Generation.PreservesCoproducts

/-!
# Pullback of sheaves on stacks

The sheaves on an algebraic stack have small coproducts, and the `!`-pullback to an affine chart is
a triangulated functor that preserves them. So is the pullback along a map of stacks.

## Main results

* `ComplementaryLemmas.exists_isTriangulated_upperShriek`
* `ComplementaryLemmas.preservesCoproducts_upperShriek`
* `ComplementaryLemmas.pullback_comp_upperShriek`
* `ComplementaryLemmas.exists_isTriangulated_pullback`
-/

universe w v u

open AlgebraicGeometry CategoryTheory Limits Opposite Simplicial SSet InfinityCat SatakeTheory
  MicrolocalSheafTheory SheavesOnStack

noncomputable section

namespace ComplementaryLemmas

variable {k : Type u} [Field k] {P : MicrolocalSheafTheory.{w, v, u} k} [E : SheafFamily P]
  {𝒳 : ArtinStack (Spec (.of k))}

variable (P) in
/-- Pullback of sheaves along a map of affine schemes preserves small colimits. -/
theorem exists_preservesSmallColimits {S T : AffineOver k} (f : T ⟶ S) :
    ∃ F : familyMember E.proj S ⟶ familyMember E.proj T,
      IsAssociatedFunctor E.proj (nerve.edgeMk f.op) F ∧ SSet.PreservesSmallColimits.{u} F :=
  (E.pullback f).imp fun _ h => ⟨h.1, h.2.1⟩

variable (P 𝒳) in
/-- The sheaves on a stack have small colimits. -/
theorem hasSmallColimits_stackSheaves : HasSmallColimits.{u} (stackSheaves P 𝒳) :=
  familyLimit.hasSmallColimits _ E.isCoCartesianFibration E.hasSmallColimits
    (exists_preservesSmallColimits P)

variable (P) in
/-- Evaluation on an affine chart preserves small colimits. -/
theorem preservesSmallColimits_eval (S : AffineChart 𝒳) :
    SSet.PreservesSmallColimits.{u} (familyLimit.eval E.proj (AffineChart.toAffine 𝒳) S) :=
  familyLimit.preservesSmallColimits_eval _ E.isCoCartesianFibration E.hasSmallColimits
    (exists_preservesSmallColimits P) S

instance hasCoproducts_sheavesOnStack : HasCoproducts.{u} (P.SheavesOnStack 𝒳) :=
  have := (isStableCategory_stackSheaves P 𝒳).quasicategory
  DiscreteDiagram.hasCoproducts (C := stackSheaves P 𝒳)
    (show SSet.IsCocomplete.{u} _ from hasSmallColimits_stackSheaves P 𝒳)

variable {S : Over (Spec (.of k))} [hS : IsAffine S.left] (f : S ⟶ ArtinStack.atlas 𝒳)

variable (P) in
/-- The pullback to an affine chart, in the homotopy category of the ∞-category of sheaves on it. -/
abbrev chartPullback :
    P.SheavesOnStack 𝒳 ⥤ StableHomotopy (E.isStable ⟨S, hS⟩) :=
  StableHomotopy.map (isStableCategory_stackSheaves P 𝒳) (E.isStable ⟨S, hS⟩)
    (familyLimit.eval E.proj (AffineChart.toAffine 𝒳) ⟨⟨S, hS⟩, f⟩)

variable (P) in
/-- The `!`-pullback to an affine chart is triangulated. -/
theorem exists_isTriangulated_upperShriek :
    ∃ _ : (upperShriek (P := P) f).CommShift ℤ, (upperShriek (P := P) f).IsTriangulated := by
  obtain ⟨_, _⟩ : ∃ _ : (chartPullback P f).CommShift ℤ, (chartPullback P f).IsTriangulated :=
    StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_stackSheaves P 𝒳)
      (hD := E.isStable ⟨S, hS⟩) (preservesSmallColimits_eval P ⟨⟨S, hS⟩, f⟩)
  obtain ⟨_, _⟩ := E.isTriangulated ⟨S, hS⟩
  exact ⟨inferInstanceAs ((chartPullback P f ⋙ (E.homotopyCategory ⟨S, hS⟩).functor).CommShift ℤ),
    inferInstanceAs (chartPullback P f ⋙ (E.homotopyCategory ⟨S, hS⟩).functor).IsTriangulated⟩

variable (P) in
/-- The `!`-pullback to an affine chart preserves coproducts. -/
theorem preservesCoproducts_upperShriek (J : Type u) :
    PreservesColimitsOfShape (Discrete J) (upperShriek (P := P) f) := by
  have := (isStableCategory_stackSheaves P 𝒳).quasicategory
  have : SSet.Quasicategory (familyMember E.proj ((AffineChart.toAffine 𝒳).obj ⟨⟨S, hS⟩, f⟩)) :=
    (E.isStable ⟨S, hS⟩).quasicategory
  have : PreservesColimitsOfShape (Discrete J) (chartPullback P f) :=
    DiscreteDiagram.preservesCoproducts (C := stackSheaves P 𝒳) _
      (show SSet.IsCocomplete.{u} _ from hasSmallColimits_stackSheaves P 𝒳)
      (fun _ h => (preservesSmallColimits_iff _).1 (preservesSmallColimits_eval P _) _ fun _ => h) J
  exact inferInstanceAs (Limits.PreservesColimitsOfShape _
    (chartPullback P f ⋙ (E.homotopyCategory ⟨S, hS⟩).functor))

variable (P) in
/-- If all affine charts map uniquely to one, then the sheaves on the stack are those on it. -/
theorem isEquivalence_upperShriek (h : IsTerminal (⟨⟨S, hS⟩, f⟩ : AffineChart 𝒳)) :
    (upperShriek (P := P) f).IsEquivalence := by
  have : (chartPullback P f).IsEquivalence := StableHomotopy.isEquivalence_map
    (familyLimit.isEquivalence_eval _ E.isCoCartesianFibration h)
  exact inferInstanceAs (chartPullback P f ⋙ (E.homotopyCategory ⟨S, hS⟩).functor).IsEquivalence

section Pullback

variable {𝒴 : ArtinStack (Spec (.of k))} (φ : 𝒳.Hom 𝒴)

/-- The pullback along a map of stacks, followed by the pullback to an affine chart, is the pullback
to the chart that it gives. -/
theorem pullback_comp_upperShriek :
    SheavesOnStack.pullback (P := P) φ ⋙ upperShriek f =
      upperShriek (f ≫ ArtinStack.atlasMap φ) :=
  congrArg (· ⋙ (E.homotopyCategory ⟨S, hS⟩).functor) ((StableHomotopy.map_comp
    (hC := isStableCategory_stackSheaves P 𝒴) (hD := isStableCategory_stackSheaves P 𝒳)
      (hE := E.isStable ⟨S, hS⟩) _ _).symm.trans (congrArg (StableHomotopy.map _ _)
        (familyLimit.restrict_eval (AffineChart.toAffine 𝒴) (AffineChart.functor φ) ⟨⟨S, hS⟩, f⟩)))

variable (P) in
/-- The pullback along a map of stacks preserves small colimits. -/
theorem preservesSmallColimits_pullback :
    SSet.PreservesSmallColimits.{u} (stackSheaves.pullback P φ) :=
  familyLimit.preservesSmallColimits_restrict _ E.isCoCartesianFibration E.hasSmallColimits
    (exists_preservesSmallColimits P) _

variable (P) in
/-- The pullback along a map of stacks is triangulated. -/
theorem exists_isTriangulated_pullback :
    ∃ _ : (SheavesOnStack.pullback (P := P) φ).CommShift ℤ,
      (SheavesOnStack.pullback (P := P) φ).IsTriangulated :=
  StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_stackSheaves P 𝒴)
    (hD := isStableCategory_stackSheaves P 𝒳) (preservesSmallColimits_pullback P φ)

variable (P) in
/-- The pullback along a map of stacks preserves coproducts. -/
theorem preservesCoproducts_pullback (J : Type u) :
    PreservesColimitsOfShape (Discrete J) (SheavesOnStack.pullback (P := P) φ) := by
  have := (isStableCategory_stackSheaves P 𝒳).quasicategory
  have := (isStableCategory_stackSheaves P 𝒴).quasicategory
  exact DiscreteDiagram.preservesCoproducts (C := stackSheaves P 𝒴) _
    (show SSet.IsCocomplete.{u} _ from hasSmallColimits_stackSheaves P 𝒴)
    (fun _ h => (preservesSmallColimits_iff _).1 (preservesSmallColimits_pullback P φ) _
      fun _ => h) J

end Pullback

end ComplementaryLemmas
