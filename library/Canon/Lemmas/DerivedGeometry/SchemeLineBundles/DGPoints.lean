import Canon.Lemmas.DerivedGeometry.AnimatedDG.ResolvedPoints
import Canon.Lemmas.DerivedGeometry.FlatDescent.ConerveSections
import Canon.Lemmas.DerivedGeometry.FlatDescent.DescentCones
import Canon.Lemmas.DerivedGeometry.MappingPrestack.LeftLifting
import Canon.Lemmas.DerivedGeometry.QCohUniversalPoints
import Canon.Lemmas.DerivedGeometry.SchemeStacks.OrdinaryPoints
import Canon.Lemmas.InfinityCat.CoCartesianFamilyReplacement
import Canon.Lemmas.InfinityCat.LeftFibrationInvertible
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.Equivalence

/-!
# Affine points of a scheme as dg points of its stack

The affine points of a scheme, with the resolutions of their algebras, are dg points of every
prestack under the points of the scheme.  On the stack of the scheme restriction of quasi-coherent
sheaves to them is an equivalence.

## Main results

* `DerivedGeometry.exists_dgPoints_of_discrete`: the dg points.
* `DerivedGeometry.isEquivalence_restrict_schemeDGPoints`: restriction to them.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
  InfinityCat AlgebraicGeometry

noncomputable section

namespace DerivedGeometry

section

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- Maps to the points of a prestack over discrete algebras are given by dg points over the
resolutions of the algebras, up to equivalence. -/
theorem exists_dgPoints_of_discrete {T : SSet.{u + 1}} [Quasicategory T] {Z : Prestack k}
    (f : T ⟶ Z.points) (a : T ⟶ nerve (CommAlgCat.{u} k))
    (h : f ≫ Z.proj = a ≫ animatedAlgebras.ofAlgebraFunctor k) :
    ∃ s : T ⟶ (Prestack.dgPoints Z : SSet.{u + 1}),
      s ≫ Prestack.dgPoints.algebra Z = a ≫ resolvedPoints k ∧
        AreNaturallyEquivalent f (s ≫ (Prestack.dgPoints Z).ι ≫ fst _ _) := by
  have := animatedAlgebras.quasicategory k
  have : InnerFibration Z.proj := Z.2.innerFibration
  have : Quasicategory Z.points := quasicategory_of_innerFibration Z.proj
  have h' : AreNaturallyEquivalent (f ≫ Z.proj) ((a ≫ resolvedPoints k) ≫ toAnimated k) := by
    refine (congrArg₂ AreNaturallyEquivalent h (Category.assoc _ _ _)).mpr ?_
    exact (areNaturallyEquivalent_resolvedPoints_toAnimated k).symm.comp_left a
  obtain ⟨Φ, hΦ₀, hΦ₁, hΦ⟩ := h'
  let u₀ : ((⊥ : T.Subcomplex) : SSet.{u + 1}) ⊗ Δ[1] ⟶ Z.points :=
    { app := fun d => ↾fun x => (x.1.2 : False).elim
      naturality := fun _ _ _ => ConcreteCategory.hom_ext _ _ fun x => (x.1.2 : False).elim }
  obtain ⟨l, hl, -, hl₀⟩ := leftFibrations.exists_homotopy_lift Z.2
    (⊥ : T.Subcomplex).ι Φ u₀ f
    (NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => (x.1.2 : False).elim))
    hΦ₀.symm
    (NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => (x.2 : False).elim))
  let r : T ⟶ Z.points ⊗ DGAlgebra k := lift (ι₁ ≫ l) (a ≫ resolvedPoints k)
  have hr : Subcomplex.range r ≤ Prestack.dgPoints Z := by
    rintro d _ ⟨x, rfl⟩
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (((Category.assoc _ _ _).trans ((congrArg (ι₁ ≫ ·) hl).trans hΦ₁)) :
        (ι₁ ≫ l) ≫ Z.proj = (a ≫ resolvedPoints k) ≫ toAnimated k) d) x
  refine ⟨Subcomplex.lift r hr, (Subcomplex.lift_ι_assoc r hr _).trans (lift_snd _ _),
    l, hl₀, ((Subcomplex.lift_ι_assoc r hr _).trans (lift_fst _ _)).symm, fun z => ?_⟩
  have e : Z.proj.app _ (SSet.yonedaEquiv (lift (SSet.const z) (𝟙 Δ[1]) ≫ l)) =
      SSet.yonedaEquiv (lift (SSet.const z) (𝟙 Δ[1]) ≫ Φ) := by
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hl]
  obtain ⟨I⟩ := Z.2.isInvertibleEdge_of_map
    (e := SSet.yonedaEquiv (lift (SSet.const z) (𝟙 Δ[1]) ≫ l))
    ((hΦ z).nonempty_invStruct.map fun I => I.ofEq e.symm)
  exact ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩

end

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {Z : Prestack k}
  {η : (schemeOrdinaryPoints k).obj X ⟶ Z.obj}

variable (X) in
/-- The resolved algebras of the affine points of a scheme. -/
abbrev schemePointAlgebras :
    nerve ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements ⟶ DGAlgebra k :=
  nerveMap (CategoryOfElements.π ((Scheme.schemePoints (CommRingCat.of k)).obj X)) ≫
    resolvedPoints k

/-- **Quasi-coherent sheaves on the stack of a scheme are sections over its affine points.** -/
theorem isEquivalence_restrict_schemeDGPoints (hη : IsUniversalMapTo IsDerivedStack η)
    (s : nerve ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements ⟶
      (Prestack.dgPoints Z : SSet.{u + 1}))
    (hs : AreNaturallyEquivalent (η.left : nerve _ ⟶ Z.points)
      (s ≫ (Prestack.dgPoints Z).ι ≫ fst _ _)) :
    InfinityCat.IsEquivalence (coCartesianSectionsRestrict (moduleFamilyProj k)
      (Prestack.dgPoints.algebra Z ▷ NFin.{u + 1}) s) := by
  have hT := SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k
  obtain ⟨XM, qM, j, hqM, hj, hw⟩ :=
    IsCoCartesianFamily.exists_replacement (isCoCartesianFamily_moduleFamilyProj k) hT
  have hdesc := isEquivalence_restrict_descentCone hT (fun R S φ hφ X hX hR =>
    (sections_clauses_of_conerve hX hφ hR).2.2.2.1) hqM.1 hj hw
  have : Quasicategory ((schemeOrdinaryPoints k).obj X).left :=
    inferInstanceAs (Quasicategory (nerve _))
  exact Prestack.isEquivalence_restrict_universalPoints hT
    (isCoCartesianFibration_moduleFamilyProj k) hqM.1 hj hw
    (fun c => by rw [Category.comp_id]; exact hdesc c) hη s hs

end DerivedGeometry

end
