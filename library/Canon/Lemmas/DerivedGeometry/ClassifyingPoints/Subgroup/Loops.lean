import Canon.Lemmas.DerivedGeometry.AnimatedDG.GroundInitial
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.Subgroup.Fibre
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.SubgroupCosetLoops
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.QuotientFibre.Model
import Canon.Lemmas.DerivedGeometry.SchemeStacks.Existence

/-!
# The classifying stack of a closed subgroup and its loops

Let `G ⊂ G'` be a closed subgroup with `G'/G = Spec B` and let `S` be a stack under the points of
`pt/G'` with loops `G'` at the trivial torsor.  Then `pt/G` has a universal map to a derived stack
that lies strictly over `S` and has loops `G` at the trivial torsor.

## Main result

* `DerivedGeometry.exists_classifyingStack_loops_of_subgroup`
-/

universe u

open CategoryTheory Limits Simplicial Opposite
open SSet InfinityCat InfinityCat.LeftLocalization InfinityCat.mappingFibration

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [Field k] [Algebra ℚ k] {H H' : Type u} [CommRing H] [HopfAlgebra k H]
  [CommRing H'] [HopfAlgebra k H'] (π : H' →ₐc[k] H) {S : Over (animatedAlgebras k)}

/-- **The classifying stack of a closed subgroup has the subgroup as loops**, when that of the
group has the group as loops and the cosets are affine. -/
theorem exists_classifyingStack_loops_of_subgroup (ηS : classifyingPoints k H' ⟶ S)
    (hT : InfinityCat.IsEquivalence (toAnimated k)) (hS : IsDerivedStack S)
    (hM : ∀ V : Over (animatedAlgebras k), IsDerivedStack V →
      IsDerivedStack (relativeMaps (Over.mk (sliceEnd (torsorVertex H' ηS))) V))
    (hloop : ∀ R : TrivialTorsors k H', IsInitialOver
      (pullback.snd (sliceEnd (torsorVertex H' ηS)) (arrowTarget S.left) ≫ arrowSource S.left)
      ((torsorArrows ηS).app _ (universalPair R)))
    (hπ : Function.Surjective π) {B : CommAlgCat.{u} k} (ι : B →ₐ[k] H') (hι : ι.toRingHom.Flat)
    (hfib : ∀ (R : CommAlgCat.{u} k) (g₁ g₂ : HopfAlgebra.Points k H' R),
      (g₁ : WithConv (H' →ₐ[k] R)).ofConv.comp ι = (g₂ : WithConv (H' →ₐ[k] R)).ofConv.comp ι ↔
        g₁⁻¹ * g₂ ∈ subgroupPoints π R)
    (hcover : ∀ (R : CommAlgCat.{u} k) (y : B ⟶ R), ∃ (R' : CommAlgCat.{u} k) (f : R ⟶ R')
      (g : HopfAlgebra.Points k H' R'), f.hom.toRingHom.Etale ∧ f.hom.toRingHom.FaithfullyFlat ∧
        (g : WithConv (H' →ₐ[k] R')).ofConv.comp ι = (y ≫ f).hom)
    (hconerve : ∀ F : AugmentedSimplexCategory ⥤ CommAlgCat.{u} k, IsEtaleConerve F →
      ∃ (A B : (animatedAlgebras k) _⦋0⦌) (f : SSet.Edge A B),
        animatedAlgebras.IsEtale f.edge ∧ animatedAlgebras.IsFaithfullyFlat f.edge ∧
          IsAugmentedCechConerve f (conerveDiagram F ≫ animatedAlgebras.ofAlgebraFunctor k))
    (hB : IsDerivedStack (Prestack.Spec ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ B))).obj) :
    ∃ (BG : Over (animatedAlgebras k)) (η : classifyingPoints k H ⟶ BG) (φ : BG ⟶ S),
      IsUniversalMapTo IsDerivedStack η ∧ leftFibrations φ.left ∧
        η.left ≫ φ.left = nerveMap (classifyingFunctor π).toFunctor ≫ ηS.left ∧
        ∀ R : TrivialTorsors k H, IsInitialOver
          (pullback.snd (sliceEnd (torsorVertex H η)) (arrowTarget BG.left) ≫ arrowSource BG.left)
          ((torsorArrows η).app _ (universalPair R)) := by
  obtain ⟨L, l, hl⟩ := exists_stackification k
  obtain ⟨W, φ, -, η', hφ, -, hη', hfac, -⟩ := exists_quotientModel ηS
    (l.app (ClassicalPrestack.quotient (cosetAction π)).animatedPoints) hS (hl _)
  obtain ⟨x, hx, -, hedge⟩ := exists_isStronglyInitial_cosetFibre π ηS η' φ hfac hS hη' hφ
    (isStronglyInitial_ofAlgebraFunctor_ground k) hM hloop ι hfib hcover hconerve hB
  refine ⟨W, _, φ, isUniversalMapTo_toCosets_comp π hπ hconerve hη', hφ, ?_,
    isInitialOver_torsorArrows_of_cosets π ι ηS η' φ hfac hT hS.1 hφ hloop hπ hι hfib hx
      fun R g => ?_⟩
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hfac).trans rfl)
  · obtain ⟨a, ha⟩ := hedge ⟨R, QuotientGroup.mk (1 : HopfAlgebra.Points k H' R)⟩ g
    refine ⟨a, ?_⟩
    rw [show pullback.fst φ.left (sliceEnd (torsorVertex H' ηS)) ≫ φ.left ≫ S.hom =
      pullback.snd φ.left (sliceEnd (torsorVertex H' ηS)) ≫ sliceEnd (torsorVertex H' ηS) ≫ S.hom
      from pullback.condition_assoc _]
    refine ha.trans (congrArg (fun f => (ofAlgebraEdge k f).edge) ?_)
    change CommAlgCat.ofHom ((((g⁻¹ : HopfAlgebra.Points k H' R) * 1 :
      HopfAlgebra.Points k H' R) : WithConv (H' →ₐ[k] R)).ofConv.comp ι) = _
    rw [mul_one]

end DerivedGeometry
