import Canon.Lemmas.AlgebraicGroup.GeneralLinearHopf
import Canon.Lemmas.DerivedGeometry.AnimatedDG.GroundInitial
import Canon.Lemmas.DerivedGeometry.AnimatedDG.ResolvedLifts
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.GeneralLinear.FrameStack
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.GeneralLinear.TorsorFamilyLoops
import Canon.Lemmas.DerivedGeometry.FlatDescent.ConerveSections
import Canon.Lemmas.InfinityCat.LeftFibrationTransport
import Canon.Lemmas.InfinityCat.StronglyInitialEquivalence
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.Equivalence

/-!
# Derived stacks with loops a general linear group

Modules satisfy flat descent, so the families of single modules form a derived stack.  The family
of free modules of the trivial torsors of `GL_n` lies, up to natural equivalence, over their
algebras, so it gives a map of the classifying prestack of `GL_n` to that stack, and its universal
loops say that the loops at the trivial torsor are `GL_n`.

## Main results

* `DerivedGeometry.Frame.exists_stack_loops`: for a group whose points are the invertible matrices.
* `DerivedGeometry.exists_generalLinear_loops`: for `GL_n`.
-/

universe u

open CategoryTheory Limits Opposite Simplicial SimplicialCategory MonoidalCategory
  CartesianMonoidalCategory SSet InfinityCat InfinityCat.LeftLocalization
  InfinityCat.mappingFibration

noncomputable section

namespace DerivedGeometry.Frame

variable (k : Type u) [CommRing k] [Algebra ℚ k]

/-- The resolved ground ring is strongly initial, when semifree algebras model animated ones. -/
theorem isStronglyInitial_resolvedGround (hT : InfinityCat.IsEquivalence (toAnimated k)) :
    IsStronglyInitial (dgVertex (resolvedObj k (CommAlgCat.of k k))) := by
  have := animatedAlgebras.quasicategory k
  refine hT.isStronglyInitial_of_app ?_
  obtain ⟨Θ, h₀, h₁, hΘ⟩ := (areNaturallyEquivalent_resolvedPoints_toAnimated k).symm
  let c : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋0⦌ :=
    ComposableArrows.mk₀ (CommAlgCat.of k k)
  have hi : IsInvertibleEdge (InfinityCat.MapEdge.component Θ h₀ h₁ c) :=
    isInvertibleEdge_of_edge_eq (f := SSet.Edge.mk' _) rfl (hΘ c)
  obtain ⟨I⟩ := hi.nonempty_invStruct
  have hc : IsStronglyInitial ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) c) :=
    isStronglyInitial_ofAlgebraFunctor_ground k
  refine (congrArg IsStronglyInitial ?_).mp (IsStronglyInitial.of_invStruct hc I)
  exact congrArg (fun v => (toAnimated k).app _ ((CoherentNerve.ofNerve _).app _ v))
    (ComposableArrows.ext₀ rfl)

variable {k} {ι : Type u} [Fintype ι] [DecidableEq ι] {H : Type u} [CommRing H] [HopfAlgebra k H]
  (ρ : ∀ R : CommAlgCat.{u} k, (affineGroupFunctor k H).obj R →* (Matrix ι ι R)ˣ)
  (hρ : IsNaturalAction ρ)

include hρ in
/-- **A group whose points are the invertible matrices has a derived stack with loops itself.** -/
theorem exists_stack_loops (hbij : ∀ R, Function.Bijective (ρ R))
    (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hflat : ∀ (R S : {R : CommDGAlgCat.{u} k // IsSemifree R}) (φ : R.1 ⟶ S.1),
      CommDGAlgCat.IsFaithfullyFlatMap φ →
      ∀ X : nerve (AsSmall.{u + 1} AugmentedSimplexCategory) ⟶ DGAlgebra k,
        IsAugmentedCechConerve (algebraEdge φ) X →
        X.app (op ⦋0⦌) augmentationIndex = algebraVertex R →
          InfinityCat.IsEquivalence (coCartesianSectionsRestrict (moduleFamilyProj k)
            (X ▷ NFin.{u + 1}) cosimplicialInclusion)) :
    ∃ (S : Over (animatedAlgebras k)) (η : classifyingPoints k H ⟶ S), IsDerivedStack S ∧
      ∀ R : TrivialTorsors k H, IsInitialOver
        (pullback.snd (sliceEnd (torsorVertex H η)) (arrowTarget S.left) ≫ arrowSource S.left)
        ((torsorArrows η).app _ (universalPair R)) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨L, F, hL, hF⟩ := exists_torsorFamily ρ hρ
  obtain ⟨S, hS, Φ, hΦ, hΦp⟩ := exists_singleModuleStack hT hflat
  have := hS.1.innerFibration
  have : Quasicategory S.left := quasicategory_of_innerFibration S.hom
  have : Quasicategory (singleModuleFamilies k) := quasicategory_singleModuleFamilies
  have hbase : AreNaturallyEquivalent (classifyingPoints k H).hom ((F ≫ Φ) ≫ S.hom) :=
    ((Category.assoc F Φ S.hom).trans ((congrArg (F ≫ ·) hΦp).trans
      (Category.assoc F _ (toAnimated k)).symm)).symm ▸
        (areNaturallyEquivalent_torsorFamily ρ hρ hL hF).symm
  obtain ⟨η₀, hη₀, hηF⟩ := exists_eq_hom_of_areNaturallyEquivalent hS.1 (F ≫ Φ) hbase
  refine ⟨S, Over.homMk η₀ hη₀, hS, fun R => ?_⟩
  exact isInitialOver_torsorArrows_of_hasUniversalLoops (Over.homMk η₀ hη₀)
    (((hasUniversalLoops_comp_iff F hΦ).2 (hasUniversalLoops_torsorFamily ρ hρ hL hF hbij
      (isStronglyInitial_resolvedGround k hT))).of_areNaturallyEquivalent _ hηF.symm) R

end Frame

/-- **For each `n` some derived stack under the points of `pt/GL_n` has loops `GL_n`.** -/
theorem exists_generalLinear_loops {k : Type u} [Field k] [CharZero k] (n : ℕ) :
    ∃ (S : Over (animatedAlgebras k))
      (η : classifyingPoints k (Module.GeneralLinearBasis.CoordRing k n) ⟶ S), IsDerivedStack S ∧
      ∀ R : TrivialTorsors k (Module.GeneralLinearBasis.CoordRing k n), IsInitialOver
        (pullback.snd (sliceEnd (torsorVertex (Module.GeneralLinearBasis.CoordRing k n) η))
          (arrowTarget S.left) ≫ arrowSource S.left)
        ((torsorArrows η).app _ (universalPair R)) := by
  classical
  let e : ∀ R : CommAlgCat.{u} k, Matrix (Fin n) (Fin n) R ≃+* Matrix (ULift.{u} (Fin n))
      (ULift.{u} (Fin n)) R := fun R =>
    (Matrix.reindexAlgEquiv R R Equiv.ulift.symm).toRingEquiv
  let ρ : ∀ R : CommAlgCat.{u} k,
      (affineGroupFunctor k (Module.GeneralLinearBasis.CoordRing k n)).obj R →*
        (Matrix (ULift.{u} (Fin n)) (ULift.{u} (Fin n)) R)ˣ := fun R =>
    ((Module.GeneralLinearBasis.groupPointsEquiv k n R).trans
      (Units.mapEquiv (e R).toMulEquiv)).toMonoidHom
  exact Frame.exists_stack_loops ρ (fun f g => Matrix.ext fun i j => rfl)
    (fun R => ((Module.GeneralLinearBasis.groupPointsEquiv k n R).trans
      (Units.mapEquiv (e R).toMulEquiv)).bijective)
    (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k)
    fun R S φ hφ X hX hR => (sections_clauses_of_conerve hX hφ hR).2.2.2.1

end DerivedGeometry

end
