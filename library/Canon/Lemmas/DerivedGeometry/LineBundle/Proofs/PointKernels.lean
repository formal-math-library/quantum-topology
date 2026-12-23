import Canon.Lemmas.DerivedGeometry.IndCoherent.Proofs.CoherentSmall
import Canon.Lemmas.DerivedGeometry.LineBundle.Proofs.PointwiseUnits
import Canon.Lemmas.InfinityCat.CommaAdjoint
import Canon.Lemmas.InfinityCat.PresentableLimits.OverObjects
import Canon.Lemmas.IntegralTransform.GeneratorUnits

/-!
# Non-invertible endomorphisms of line bundles at rational points

With presentable sheaves the value at a dg point has a right adjoint, the pushforward from the
point.  An endomorphism of a line bundle which is not invertible vanishes at some rational point,
so it kills the unit of that adjunction at the bundle, which is not zero.  This is how the
skyscrapers tell the units in the comparison of comonads for the Fourier transform in rank one.

## Main results

* `DerivedGeometry.PerfectStacks.isLeftAdjoint_pointFunctor`: pushforward from a point.
* `DerivedGeometry.PerfectStacks.exists_point_ne_zero_comp_eq_zero`: the map that is killed.
-/

universe w u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SSet MonoidalCategory InfinityCat
  InfinityCat.Operators InfinityFoundations

noncomputable section

namespace DerivedGeometry.PerfectStacks

open Prestack

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Prestack k}
  (hY : IsSymmetricMonoidal (qcohProj X))

/-- The value at a dg point has a right adjoint when the sheaves are presentable. -/
theorem isLeftAdjoint_pointFunctor [hX₀ : Quasicategory (QCoh X : SSet.{u + 1})]
    (hX : InfinityCat.IsPresentable.{u} (QCoh X : SSet.{u + 1}))
    {z : (dgPoints X : SSet.{u + 1}) _⦋0⦌} {S : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (hS : (dgPoints.algebra X).app _ z = algebraVertex S) :
    (pointFunctor hY hS).IsLeftAdjoint := by
  have := quasicategory_dgAlgebra k
  let v := (dgPoints.algebra X).app _ z
  have hM : Quasicategory (underlying (modProj v) : SSet.{u + 1}) :=
    isStableCategory_underlying_modProj.quasicategory
  have hfill : HasSmallFillers.{u} (underlying (modProj v) : SSet.{u + 1}) := by
    obtain ⟨R, hR⟩ : ∃ R, v = algebraVertex R := ⟨_, CoherentNerve.eq_ofNerve_zero v⟩
    rw [hR]
    have := quasicategory_moduleCategory R
    exact hasSmallFillers_of_locallySmall (exists_small_homSpace_moduleCategory R)
  let F : (⟨_, hX₀⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hM⟩ :=
    ObjectProperty.homMk (underlyingEvaluation X z)
  obtain ⟨G, ⟨adj⟩⟩ := exists_adjunction_of_overObjects F fun d =>
    exists_isStronglyFinal_overObjects hX hfill F.hom
      ((preservesSmallColimits_iff _).1 (preservesSmallColimits_underlyingEvaluation X z)) d
  have : (hoFunctor.map (underlyingEvaluation X z)).toFunctor.IsLeftAdjoint :=
    adj.homotopyCategoryAdjunction.isLeftAdjoint
  let LC := underlyingToColours (qcohTensorCategory X hY)
  have : LC.IsEquivalence := isEquivalence_underlyingToColours _
  let LD := underlyingToColours (moduleTensorCategoryAt v)
  have : LD.IsEquivalence := isEquivalence_underlyingToColours _
  have : (evaluationColours hY z).IsLeftAdjoint :=
    ((LC.asEquivalence.symm.toAdjunction.comp (adj.homotopyCategoryAdjunction.comp
      LD.asEquivalence.toAdjunction)).ofNatIsoLeft (evaluationColoursIso hY z)).isLeftAdjoint
  obtain ⟨K, hK, ⟨e⟩, -⟩ := exists_pointFunctor_iso hY hS
  exact Functor.isLeftAdjoint_of_iso e

/-- The modules over a dg algebra with non-trivial functions have a non-zero unit. -/
theorem not_isZero_unitObject {S : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    [Nontrivial S.1.zeroHomology] : ¬IsZero (hoObj (unitObject S)) := fun h =>
  zero_ne_one ((bijective_scalarEnd_unitObject (R := S)).1 (h.eq_of_src _ _))

variable [IsAlgClosed k] {κ : Type w} {y : κ → (dgPoints X : SSet.{u + 1}) _⦋0⦌}
  (hy : ∀ i, IsAffineOpenPoint X (y i).1.1)
  (hcov : ∀ x, IsField (pointRing (animatedAlgebras.piZero k) X.proj x) →
    ∃ i, Nonempty (Edge (y i).1.1 x))
  (hft : ∀ i, Algebra.FiniteType k (schemeRing (y i)))

include hy hcov hft

/-- **A non-invertible endomorphism of a line bundle kills a non-zero map to a sheaf pushed
forward from a rational point.** -/
theorem exists_point_ne_zero_comp_eq_zero
    [HasZeroMorphisms (HomotopyQCoh X hY)] [HasZeroObject (HomotopyQCoh X hY)]
    {M N : HomotopyQCoh X hY} (eM : M ⊗ N ≅ 𝟙_ _)
    (hM : ∀ z, IsRationalPoint z → Nonempty (𝟙_ _ ≅ (evaluationColours hY z).obj M))
    (v : M ⟶ M) (hv : ¬IsIso v) :
    ∃ (z : (dgPoints X : SSet.{u + 1}) _⦋0⦌) (S : {R : CommDGAlgCat.{u} k // IsSemifree R})
      (hS : (dgPoints.algebra X).app _ z = algebraVertex S), IsRationalPoint z ∧
      ∀ (G : hoFunctor.obj (moduleCategory S) ⥤ HomotopyQCoh X hY),
        (pointFunctor hY hS ⊣ G) →
          ∃ φ : M ⟶ G.obj ((pointFunctor hY hS).obj M), φ ≠ 0 ∧ v ≫ φ = 0 := by
  by_contra h
  refine hv (isIso_of_forall_point_ne_zero hY hy hcov hft eM hM v fun z S hS hz h0 => h ?_)
  refine ⟨z, S, hS, hz, fun G adj => ?_⟩
  let := hoPreadditive (isStableCategory_moduleCategory S)
  have := adj.isLeftAdjoint
  have := adj.isRightAdjoint
  refine exists_ne_zero_comp_eq_zero_of_adjunction adj h0 fun hzero => ?_
  obtain ⟨K, -, ⟨e⟩, ⟨k₁⟩⟩ := exists_pointFunctor_iso hY hS
  obtain ⟨j⟩ := hM z hz
  have : Nontrivial S.1.zeroHomology := by
    have hb : Function.Bijective (algebraMap k (schemeRing z)) := hz.2
    obtain rfl : algebraOf ((dgPoints.algebra X).app _ z) = S := congrArg algebraOf hS
    exact hb.1.nontrivial
  exact not_isZero_unitObject
    (hzero.of_iso (k₁.symm ≪≫ K.mapIso j ≪≫ e.app M))

end DerivedGeometry.PerfectStacks

end
