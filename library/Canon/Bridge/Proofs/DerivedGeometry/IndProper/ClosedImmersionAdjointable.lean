import Canon.Bridge.Proofs.DerivedGeometry.ClosedSupport.PointStep
import Canon.Lemmas.DerivedGeometry.IndProper.ClosedImmersionScheme
import Canon.Lemmas.DerivedGeometry.IndProper.ProperScheme
import Canon.Lemmas.DerivedGeometry.SmoothDescent.Bridge
import Canon.Lemmas.InfinityCat.MarkedDescent.Proofs.PointwiseLeftAdjoint

/-!
# Closed immersions of schemes are universally left adjointable on de Rham prestacks

Over a point of `X_dR` a closed subset of `X` and its complement are
cut out at each dg point by finitely many cycles of degree zero.  On the slice under such a
point the sections vanishing on the open locus restrict essentially surjectively to the closed
locus without change of mapping spaces, so restriction of sections to the closed locus has a fully
faithful left adjoint onto them, and the closed immersion is universally left adjointable.

## Main results

* `DerivedGeometry.ClosedSupport.exists_isLeftAdjoint_restriction_affineLocus`.
* `DerivedGeometry.ClosedSupport.isUniversallyLeftAdjointable_schemeDeRham_of_isClosedImmersion`.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat InfinityCat.MarkedPair
  MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry CommDGAlgCat

noncomputable section

namespace DerivedGeometry.ClosedSupport

open Prestack MappingFamily

variable {k : Type u} [Field k] [CharZero k]

/-- **Restriction of sections to a closed locus over an affine derived scheme has a fully faithful
left adjoint onto the sections vanishing on the open one.** -/
theorem exists_isLeftAdjoint_restriction_affineLocus
    {X : Prestack k} {X₀ : Over (Spec (CommRingCat.of k))} [IsSeparated X₀.hom]
    [LocallyOfFiniteType X₀.hom] [QuasiCompact X₀.hom]
    {eX : (classicalPoints X.obj).left ⟶ schemePointsNerve X₀}
    (hX : IsUnderlyingScheme X.obj X₀ eX) {T : Set X₀.left} (hT : IsClosed T)
    {Y : Prestack k} (t : Y ⟶ deRham X) :
    ∃ L : sectionsOver (moduleOneProj k) ((InfinityCat.fullSubcomplex _
          (dgPointsIn ((Hom.points t).app _ ⁻¹' deRhamLocusSet eX T))).ι ≫ dgPoints.algebra Y) ⟶
        sectionsOver (moduleOneProj k) (dgPoints.algebra Y),
      IsLeftAdjoint L (restriction (moduleOneProj k) (InfinityCat.fullSubcomplex _
          (dgPointsIn ((Hom.points t).app _ ⁻¹' deRhamLocusSet eX T))).ι rfl) ∧
        InfinityCat.IsFullyFaithful L ∧ essentialImage L = InfinityCat.fullSubcomplex _
          (zeroSections ((Hom.points t).app _ ⁻¹' deRhamLocusSet eX Tᶜ)) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_dgPoints Y
  let K : SSet.{u + 1} := dgPoints Y
  let v : K ⟶ DGAlgebra k := dgPoints.algebra Y
  have hv : SSet.leftFibrations v :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
      (isPullback_dgPoints Y) Y.2
  have hq : IsCoCartesianFibration (moduleOneProj k) :=
    (isCoCartesianFibration_moduleFamilyProj k).of_isPullback isPullback_moduleOneProj
  let A : Set (K _⦋0⦌) := dgPointsIn ((Hom.points t).app _ ⁻¹' deRhamLocusSet eX T)
  let U : Set (K _⦋0⦌) := dgPointsIn ((Hom.points t).app _ ⁻¹' deRhamLocusSet eX Tᶜ)
  choose r c hc using exists_affineLocus_equations hX hT t
  have hA : ∀ (x y : K _⦋0⦌) (g : SSet.Edge x y)
      (S : {R : CommDGAlgCat.{u} k // IsSemifree R}) (φ : (algebraOf (v.app _ x)).1 ⟶ S.1),
      v.app _ g.edge = (algebraEdge φ).edge →
        (y ∈ A ↔ ∀ a, IsNilpotent
          (CommDGAlgCat.toZeroHomology S.1 (zeroCyclesMap φ (c x a)))) := fun x y g S φ hg =>
    (hc x y g).1.trans
      (edgeAlgebraMap_condition_iff (fun _ f => ∀ a, IsNilpotent (f a)) (g.map v) φ hg (c x))
  have hAclosed : ∀ a b : K _⦋0⦌, SSet.Edge a b → a ∈ A → b ∈ A := fun a b g h =>
    deRhamLocusSet_closed eX T _ _ ((g.map ((dgPoints Y).ι ≫ fst _ _)).map (Hom.points t)) h
  have hAP : ∀ y ∈ A, ∀ p : (InfinityCat.fibre (moduleOneProj k) (v.app _ y) : SSet.{u + 1}) _⦋0⦌,
      p.1 ∈ vanishingValues (moduleOneProj k) v U y := fun y hy p => by
    have hR : v.app _ y = algebraVertex (algebraOf (v.app _ y)) :=
      CoherentNerve.eq_vertexOf_obj _
    obtain ⟨φ, hφ⟩ := exists_algebraEdge_eq (((SSet.Edge.id y).map v).ofEq hR hR)
    exact mem_vanishingValues_of_isNilpotent
      (openEquations_of_edge (openEquations_of_edgeAlgebraMap fun y' g => (hc y y' g).2) hv
        (SSet.Edge.id y) hφ.symm) hR hv ((hA y y _ _ φ hφ.symm).1 hy) p
  have hext := fun x => extend_and_fullyFaithfulOut_point K v hv A U hAclosed hAP x
    (algebraOf (v.app _ x))
    (CoherentNerve.eq_vertexOf_obj _) (r x) (c x) (hA x)
    (openEquations_of_edgeAlgebraMap fun y g => (hc x y g).2)
  obtain ⟨L, hadj, hff, himg⟩ := exists_isLeftAdjoint_restriction_of_forall_slice hq
    (vanishingValues_coCartesian (v := v) (U := U) hq) (InfinityCat.fullSubcomplex K A)
    (fun x => (hext x).1) (fun x => (hext x).2)
  refine ⟨L, hadj, hff, himg.trans (congrArg (InfinityCat.fullSubcomplex _) (Set.ext fun s => ?_))⟩
  refine (mem_valuesIn_vanishingValues_iff hq s).trans (forall_congr' fun b => imp_congr Iff.rfl ?_)
  rw [InfinityCat.MarkedPair.value_app_eq]

/-- **Closed immersions of separated schemes of finite type are universally left adjointable on de
Rham prestacks.** -/
theorem isUniversallyLeftAdjointable_schemeDeRham_of_isClosedImmersion
    {X₀ Y₀ : Over (Spec (CommRingCat.of k))} (f : X₀ ⟶ Y₀) (hY : IsSeparatedFiniteType Y₀)
    [IsClosedImmersion f.left] :
    IsUniversallyLeftAdjointable ((schemeDeRham k).map f) := by
  have := quasicategory_dgAlgebra k
  have hfam := isCoCartesianFamily_moduleFamilyProj k
  have : InnerFibration (moduleFamilyProj k) := hfam.1.1
  have : Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  obtain ⟨_, _, _⟩ := hY
  exact isUniversallyLeftAdjointable_functorDeRham_of_sections f
    (isCoCartesianFibration_moduleFamilyProj k) fun _ t =>
      exists_isLeftAdjoint_restriction_affineLocus
        (X := functorPrestack ((Scheme.schemePoints (CommRingCat.of k)).obj Y₀)) (X₀ := Y₀)
        (eX := classicalElements _) (T := Set.range f.left)
        isUnderlyingScheme_functorPrestack f.left.isClosedMap.isClosed_range t

end DerivedGeometry.ClosedSupport

end
