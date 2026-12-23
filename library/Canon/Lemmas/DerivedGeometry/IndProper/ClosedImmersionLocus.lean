import Canon.Lemmas.DerivedGeometry.IndProper.DeRhamLocus
import Canon.Lemmas.DerivedGeometry.ClosedSupport.Equations
import Canon.Lemmas.DerivedGeometry.IndProper.LocusSections
import Canon.Lemmas.DerivedGeometry.IndProper.LocusTorsion

/-!
# Closed immersions are left adjointable when their loci are

For a closed immersion `i : Z ⟶ X` the fibre product of `i_dR` with an affine point of `X_dR` has
the sheaves of the points of the affine prestack with image in `Z`.  On the dg points of the affine
prestack these points and those with image in the complement are cut out by finitely many cycles
of degree zero.  So `i_dR` is universally left adjointable as soon as restriction of sections to
such a locus has a fully faithful left adjoint onto the sections with zero values on the
complement.

## Main results

* `DerivedGeometry.ClosedSupport.exists_affineLocus_equations`: the equations.
* `DerivedGeometry.ClosedSupport.isUniversallyLeftAdjointable_deRhamMap_of_sections`.
-/

universe u

open CategoryTheory Simplicial Opposite Limits SSet AlgebraicGeometry InfinityCat
  InfinityCat.MarkedPair

noncomputable section

namespace DerivedGeometry.ClosedSupport

open Prestack Prestack.subprestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {X₀ Z₀ : Over (Spec (CommRingCat.of k))}
  {X Z : Prestack k} {eX : (classicalPoints X.obj).left ⟶ schemePointsNerve X₀}
  {eZ : (classicalPoints Z.obj).left ⟶ schemePointsNerve Z₀} {i : Z ⟶ X} {i₀ : Z₀ ⟶ X₀}
  (hi : IsUnderlyingMap i.hom eZ eX i₀) (hX : IsUnderlyingScheme X.obj X₀ eX)
  (hZ : IsUnderlyingScheme Z.obj Z₀ eZ)

include hX in
/-- **Equations of a closed subset on the dg points over a point of `X_dR`.** -/
theorem exists_affineLocus_equations [IsNoetherianRing k] [IsSeparated X₀.hom]
    [LocallyOfFiniteType X₀.hom] [QuasiCompact X₀.hom] {T : Set X₀.left} (hT : IsClosed T)
    {U : Prestack k} (t : U ⟶ deRham X) (b : (dgPoints U : SSet.{u + 1}) _⦋0⦌) :
    ∃ (r : ℕ) (f : Fin r → CommDGAlgCat.zeroCycles (algebraOf ((dgPoints.algebra U).app _ b)).1),
      ∀ (y : (dgPoints U : SSet.{u + 1}) _⦋0⦌) (g : Edge b y),
        (y ∈ dgPointsIn ((Hom.points t).app _ ⁻¹' deRhamLocusSet eX T) ↔
          ∀ a, IsNilpotent (CommDGAlgCat.toZeroHomology _
            (CommDGAlgCat.zeroCyclesMap (edgeAlgebraMap (g.map (dgPoints.algebra U))) (f a)))) ∧
        (y ∈ dgPointsIn ((Hom.points t).app _ ⁻¹' deRhamLocusSet eX Tᶜ) ↔
          Ideal.span (Set.range fun a => CommDGAlgCat.toZeroHomology _
            (CommDGAlgCat.zeroCyclesMap (edgeAlgebraMap (g.map (dgPoints.algebra U))) (f a))) =
              ⊤) := by
  obtain ⟨r, f, hf⟩ := exists_locus_equations hX hT.isOpen_compl ((dgPointsMap t).app _ b)
  refine ⟨r, f, fun y g => ?_⟩
  have h := hf _ (g.map (dgPointsMap t))
  rw [compl_compl] at h
  exact h

variable [InnerFibration (moduleFamilyProj k)] [SSet.Quasicategory (moduleFamily k)]

include hi hX hZ in
/-- **A closed immersion is universally left adjointable on de Rham prestacks when restriction of
sections to its loci has fully faithful left adjoints onto the sections with zero values on the
complements.** -/
theorem isUniversallyLeftAdjointable_deRhamMap_of_sections [IsClosedImmersion i₀.left]
    (hM : IsCoCartesianFibration (moduleFamilyProj k))
    (H : ∀ (A : (animatedAlgebras k) _⦋0⦌) (t : Prestack.Spec A ⟶ deRham X),
      ∃ L : sectionsOver (moduleOneProj k) ((InfinityCat.fullSubcomplex _
            (dgPointsIn ((Hom.points t).app _ ⁻¹' deRhamLocusSet eX (Set.range i₀.left)))).ι ≫
            dgPoints.algebra (Prestack.Spec A)) ⟶
          sectionsOver (moduleOneProj k) (dgPoints.algebra (Prestack.Spec A)),
        IsLeftAdjoint L (restriction (moduleOneProj k) (InfinityCat.fullSubcomplex _
            (dgPointsIn ((Hom.points t).app _ ⁻¹' deRhamLocusSet eX (Set.range i₀.left)))).ι rfl) ∧
          InfinityCat.IsFullyFaithful L ∧ essentialImage L = InfinityCat.fullSubcomplex _
            (zeroSections ((Hom.points t).app _ ⁻¹' deRhamLocusSet eX (Set.range i₀.left)ᶜ))) :
    IsUniversallyLeftAdjointable (deRhamMap i) := by
  rw [isUniversallyLeftAdjointable_iff_forall]
  intro A t
  rw [← toDeRhamLocus_ι eX hi]
  refine (hasKeptUniversalArrows_comp_iff (isPointwiseEquivalence_toDeRhamLocus eX hi hX hZ) _
    t).2 (hasKeptUniversalArrows_of_torsion _
      (ZeroValuesOn hM (deRhamLocusSet eX (Set.range i₀.left)ᶜ)) (zeroValuesOn_pullback hM _) t
      (fun M => ?_) fun A' t' N hN W => ?_)
  · obtain ⟨L, hL, hff, himg⟩ := H A t
    exact exists_zeroValuesOn_pullback_iso
      (deRhamLocusSet_closed eX (Set.range i₀.left)) hM _ t hL hff himg M
  · obtain ⟨L, hL, hff, himg⟩ := H A' t'
    exact bijective_map_of_zeroValuesOn
      (deRhamLocusSet_closed eX (Set.range i₀.left)) hM _ t' hL hff himg N hN W

end DerivedGeometry.ClosedSupport

end
