import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Semisimple.Integral
import Canon.Lemmas.DerivedGeometry.AffineStack.Products
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.DiscreteConerves
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.LoopsTransfer
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.Subgroup.Loops
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.Subgroup.Quotient
import Canon.Lemmas.DerivedGeometry.Sieves.Proofs.RelativeStacks

/-!
# The loops of the classifying stack of a reductive group

Let `G = Spec H` be a connected reductive group that is a closed subgroup of `G' = Spec H'`, and
let `S` be a derived stack under the points of `pt/G'` with loops `G'` at the trivial torsor.
Semifree dg algebras modelling animated algebras, relative mapping objects into derived stacks
are derived stacks, affine prestacks are, and étale coverings of algebras give Čech conerves, so
there is a classifying stack of `G` with loops `G` at the trivial torsor.

## Main results

* `DerivedGeometry.isDerivedStack_relativeMaps_torsorVertex`: relative mapping objects out of the
  arrows of the trivial torsor.
* `DerivedGeometry.exists_isClassifyingStack_loops_of_isReductive`: the stack with loops `G`.
* `DerivedGeometry.isInitialOver_torsorArrows_of_isReductive`: so every classifying stack has.
-/

universe u

open CategoryTheory Limits Simplicial Opposite
open SSet InfinityCat InfinityCat.LeftLocalization InfinityCat.mappingFibration

noncomputable section

namespace DerivedGeometry

/-- **Relative mapping objects out of the arrows of the trivial torsor** into derived stacks are
derived stacks. -/
theorem isDerivedStack_relativeMaps_torsorVertex {k : Type u} [CommRing k] [Algebra ℚ k]
    {H : Type u} [CommRing H] [HopfAlgebra k H] (hT : InfinityCat.IsEquivalence (toAnimated k))
    {S : Over (animatedAlgebras k)} (η : classifyingPoints k H ⟶ S) (hS : IsDerivedStack S)
    (V : Over (animatedAlgebras k)) (hV : IsDerivedStack V) :
    IsDerivedStack (relativeMaps (Over.mk (sliceEnd (torsorVertex H η))) V) := by
  have := animatedAlgebras.quasicategory k
  have := hS.1.innerFibration
  have : Quasicategory S.left := quasicategory_of_innerFibration S.hom
  exact isDerivedStack_relativeMaps_of_isEquivalence hT hS hV (leftFibrations_sliceEnd _)

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H H' : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] [CommRing H'] [HopfAlgebra k H']

/-- **A connected reductive closed subgroup has a classifying stack with loops itself**, when
some derived stack under the points of the classifying prestack of the group has the group as
loops at the trivial torsor. -/
theorem exists_isClassifyingStack_loops_of_isReductive
    (hT : InfinityCat.IsEquivalence (toAnimated k)) (hG : HopfAlgebra.IsReductive k H)
    (π : H' →ₐc[k] H) (hπ : Function.Surjective π) {S : Over (animatedAlgebras k)}
    (ηS : classifyingPoints k H' ⟶ S) (hS : IsDerivedStack S)
    (hloop : ∀ R : TrivialTorsors k H', IsInitialOver
      (pullback.snd (sliceEnd (torsorVertex H' ηS)) (arrowTarget S.left) ≫ arrowSource S.left)
      ((torsorArrows ηS).app _ (universalPair R))) :
    ∃ (BG : Prestack k) (η : classifyingPoints k H ⟶ BG.obj), IsClassifyingStack k H η ∧
      ∀ R : TrivialTorsors k H, IsInitialOver
        (pullback.snd (sliceEnd (torsorVertex H η)) (arrowTarget BG.obj.left) ≫
          arrowSource BG.obj.left)
        ((torsorArrows η).app _ (universalPair R)) := by
  have : Algebra.Smooth k H := hG.1
  obtain ⟨μ, hμ⟩ := hG.exists_isNormalizedIntegral
  obtain ⟨B, ι, hι, hfib, hcover⟩ := exists_affineCosets π hπ hμ
  obtain ⟨BG, η, φ, hη, -, -, hloop'⟩ := exists_classifyingStack_loops_of_subgroup π ηS hT hS
    (isDerivedStack_relativeMaps_torsorVertex hT ηS hS) hloop hπ ι hι hfib hcover
    (fun F hF => ⟨_, _, _, hF.isAugmentedCechConerve_ofAlgebra hT⟩)
    (Prestack.isDerivedStack_spec hT _)
  exact ⟨⟨BG, hη.1⟩, η, hη, hloop'⟩

/-- **Every classifying stack of a connected reductive closed subgroup has loops the subgroup** at
the trivial torsor, under the same hypothesis on the group. -/
theorem isInitialOver_torsorArrows_of_isReductive
    (hT : InfinityCat.IsEquivalence (toAnimated k)) (hG : HopfAlgebra.IsReductive k H)
    (π : H' →ₐc[k] H) (hπ : Function.Surjective π) {S : Over (animatedAlgebras k)}
    (ηS : classifyingPoints k H' ⟶ S) (hS : IsDerivedStack S)
    (hloop : ∀ R : TrivialTorsors k H', IsInitialOver
      (pullback.snd (sliceEnd (torsorVertex H' ηS)) (arrowTarget S.left) ≫ arrowSource S.left)
      ((torsorArrows ηS).app _ (universalPair R)))
    {BG : Over (animatedAlgebras k)} {η : classifyingPoints k H ⟶ BG}
    (hη : IsUniversalMapTo IsDerivedStack η) (R : TrivialTorsors k H) :
    IsInitialOver
      (pullback.snd (sliceEnd (torsorVertex H η)) (arrowTarget BG.left) ≫ arrowSource BG.left)
      ((torsorArrows η).app _ (universalPair R)) := by
  obtain ⟨BG₁, η₁, hη₁, hloop₁⟩ :=
    exists_isClassifyingStack_loops_of_isReductive hT hG π hπ ηS hS hloop
  exact (isInitialOver_torsorArrows_iff_of_isUniversalMapTo η hη hη₁ R).2 (hloop₁ R)

end DerivedGeometry

end
