import Canon.DerivedGeometry.UnderlyingScheme
import Canon.Lemmas.DerivedGeometry.DiscretePiZero
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.Cylinder
import Canon.Lemmas.InfinityCat.NerveEquivalent
import Canon.Lemmas.InfinityCat.UpwardClosed

/-!
# Prestacks cut out by a property of components

A property of commutative algebras that passes along every map of algebras cuts out a prestack:
the animated algebras whose `π₀` has it.  When a scheme has one point over the algebras with the
property and none over the others, that scheme underlies the prestack.

## Main definitions and results

* `DerivedGeometry.algebraLocus P hP`: the prestack, with `DerivedGeometry.algebraLocusMap`
  between two such.
* `DerivedGeometry.isUnderlyingScheme_algebraLocus`, `DerivedGeometry.isUnderlyingMap_algebraLocus`.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

variable (P : CommAlgCat.{u} k → Prop) (hP : ∀ ⦃R S : CommAlgCat.{u} k⦄, (R ⟶ S) → P R → P S)

/-- The animated algebras whose components have the property `P`. -/
abbrev algebraLocusSet : Set ((animatedAlgebras k) _⦋0⦌) :=
  {A | P (piZeroObj A)}

/-- The prestack of the animated algebras whose components have the property `P`. -/
def algebraLocus : Prestack k :=
  ⟨Over.mk (InfinityCat.fullSubcomplex (animatedAlgebras k) (algebraLocusSet P)).ι,
    InfinityCat.leftFibrations_fullSubcomplex_ι _ fun _ _ e h =>
      (nonempty_hom_piZero e).elim fun g => hP g h⟩

variable {P} {Q : CommAlgCat.{u} k → Prop}
  (hQ : ∀ ⦃R S : CommAlgCat.{u} k⦄, (R ⟶ S) → Q R → Q S)

/-- The inclusion of the locus of a stronger property in that of a weaker one. -/
def algebraLocusMap (h : ∀ R, P R → Q R) : algebraLocus P hP ⟶ algebraLocus Q hQ :=
  ObjectProperty.homMk (Over.homMk
    (SSet.Subcomplex.homOfLE (S₁ := InfinityCat.fullSubcomplex _ (algebraLocusSet P))
      (S₂ := InfinityCat.fullSubcomplex _ (algebraLocusSet Q)) fun _ _ hx v => h _ (hx v)) rfl)

/-- Chains of elements of a functor with at most one element everywhere are determined by their
projections. -/
theorem composableArrows_elements_ext {C : Type (u + 1)} [Category.{u} C] {F : C ⥤ Type u} {n : ℕ}
    (hF : ∀ (c : C) (a b : F.obj c), a = b) {x y : ComposableArrows F.Elements n}
    (h : x ⋙ CategoryOfElements.π F = y ⋙ CategoryOfElements.π F) : x = y := by
  refine CategoryTheory.Functor.ext (fun i => Functor.Elements.ext _ _
    (congrArg (fun t : ComposableArrows C n => t.obj i) h) (hF _ _ _)) fun i j g =>
      CategoryOfElements.ext _ _ _ ?_
  have := CategoryTheory.Functor.congr_hom h g
  refine this.trans ?_
  change _ = (CategoryOfElements.π F).map (eqToHom _ ≫ y.map g ≫ eqToHom _)
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, eqToHom_map, eqToHom_map]
  rfl

/-- Two maps into the points of a scheme with at most one point over each algebra agree when they
lie over the same algebras. -/
theorem schemePointsNerve_hom_ext {T₀ : Over (Spec (CommRingCat.of k))} {Z : SSet.{u + 1}}
    (hT : ∀ R, Subsingleton (((Scheme.schemePoints (CommRingCat.of k)).obj T₀).obj R))
    {f g : Z ⟶ schemePointsNerve T₀}
    (h : f ≫ schemePointsProjection T₀ = g ≫ schemePointsProjection T₀) : f = g := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_)
  exact composableArrows_elements_ext (fun R => (hT R).elim)
    (congrArg (fun m => m.app d z) h)

section Scheme

variable {X₀ : Over (Spec (CommRingCat.of k))}
  (hne : ∀ R, Nonempty (((Scheme.schemePoints (CommRingCat.of k)).obj X₀).obj R) ↔ P R)

include hP hne in
/-- The points of such a scheme lie over the locus. -/
theorem schemePoints_mem_algebraLocus (d : SimplexCategoryᵒᵖ) (x : (schemePointsNerve X₀).obj d) :
    (schemePointsProjection X₀ ≫ animatedAlgebras.ofAlgebraFunctor k).app d x ∈
      (InfinityCat.fullSubcomplex (animatedAlgebras k) (algebraLocusSet P)).obj d := fun v => by
  rw [← NatTrans.naturality_apply]
  generalize (schemePointsNerve X₀).map v.op x = z
  obtain ⟨z, rfl⟩ := nerveEquiv.symm.surjective z
  exact hP (piZeroOfAlgebraIso z.1).inv ((hne z.1).1 ⟨z.2⟩)

/-- The points of such a scheme, mapped to the points of the locus on ordinary algebras. -/
def toAlgebraLocus :
    schemePointsNerve X₀ ⟶ (classicalPoints (algebraLocus P hP).obj).left :=
  SSet.Subcomplex.lift (lift (Subfunctor.lift (schemePointsProjection X₀ ≫
      animatedAlgebras.ofAlgebraFunctor k)
      (by rintro d _ ⟨x, rfl⟩; exact schemePoints_mem_algebraLocus hP hne d x))
    (schemePointsProjection X₀)) (by rintro d _ ⟨x, rfl⟩; rfl)

/-- It keeps the algebras. -/
theorem toAlgebraLocus_algebra :
    toAlgebraLocus hP hne ≫ classicalPointsAlgebra (algebraLocus P hP).obj =
      schemePointsProjection X₀ :=
  rfl

/-- At a point of the locus on an ordinary algebra the algebra has the property. -/
theorem property_of_vertex (v : (classicalPoints (algebraLocus P hP).obj).left _⦋0⦌) :
    P (nerveEquiv ((classicalPointsAlgebra (algebraLocus P hP).obj).app _ v)) := by
  have h := v.1.1.2 (𝟙 _)
  rw [op_id, CategoryTheory.Functor.map_id_apply] at h
  have hc : v.1.1.1 = (animatedAlgebras.ofAlgebraFunctor k).app _ v.1.2 := v.2
  rw [hc, ← nerveEquiv.symm_apply_apply v.1.2] at h
  exact hP (piZeroOfAlgebraIso _).hom h

variable (hX : ∀ R, Subsingleton (((Scheme.schemePoints (CommRingCat.of k)).obj X₀).obj R))

include hX in
/-- The points of the scheme are the points of the locus on ordinary algebras. -/
theorem isIso_toAlgebraLocus : IsIso (toAlgebraLocus hP hne) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro d
  rw [isIso_iff_bijective]
  refine ⟨fun x y h => ?_, fun x => ?_⟩
  · exact composableArrows_elements_ext (fun R => (hX R).elim) (congrArg (fun z => z.1.2) h)
  · let t : ComposableArrows (CommAlgCat.{u} k) d.unop.len := x.1.2
    have hpt : ∀ i, Nonempty (((Scheme.schemePoints (CommRingCat.of k)).obj X₀).obj (t.obj i)) :=
      fun i => (hne _).2 (property_of_vertex hP
        ((classicalPoints (algebraLocus P hP).obj).left.map
          (SimplexCategory.const ⦋0⦌ d.unop i).op x))
    let s : ComposableArrows ((Scheme.schemePoints (CommRingCat.of k)).obj X₀).Elements
        d.unop.len :=
      { obj i := ⟨t.obj i, (hpt i).some⟩
        map {i j} g := CategoryOfElements.homMk _ _ (t.map g) ((hX _).elim _ _)
        map_id _ := CategoryOfElements.ext _ _ _ (t.map_id _)
        map_comp _ _ := CategoryOfElements.ext _ _ _ (t.map_comp _ _) }
    exact ⟨s, Subtype.ext (Prod.ext (Subtype.ext (x.2 : x.1.1.1 = _).symm) rfl)⟩

/-- The points of the locus on ordinary algebras, mapped to the points of the scheme. -/
def algebraLocusPoints :
    (classicalPoints (algebraLocus P hP).obj).left ⟶ schemePointsNerve X₀ :=
  have := isIso_toAlgebraLocus hP hne hX
  inv (toAlgebraLocus hP hne)

/-- They lie over the same algebras. -/
theorem algebraLocusPoints_projection :
    algebraLocusPoints hP hne hX ≫ schemePointsProjection X₀ =
      classicalPointsAlgebra (algebraLocus P hP).obj := by
  have := isIso_toAlgebraLocus hP hne hX
  exact (IsIso.inv_comp_eq _).2 (toAlgebraLocus_algebra hP hne).symm

/-- The scheme underlies the locus. -/
theorem isUnderlyingScheme_algebraLocus :
    IsUnderlyingScheme (algebraLocus P hP).obj X₀ (algebraLocusPoints hP hne hX) := by
  have := isIso_toAlgebraLocus hP hne hX
  have : SSet.Quasicategory (classicalPoints (algebraLocus P hP).obj).left :=
    InfinityCat.quasicategory_of_iso (asIso (toAlgebraLocus hP hne))
  refine ⟨algebraLocusPoints_projection hP hne hX, ?_⟩
  exact InfinityCat.isEquivalence_of_isIso (inv (toAlgebraLocus hP hne))

variable {T₀ : Over (Spec (CommRingCat.of k))}
  (hne' : ∀ R, Nonempty (((Scheme.schemePoints (CommRingCat.of k)).obj T₀).obj R) ↔ Q R)
  (hT : ∀ R, Subsingleton (((Scheme.schemePoints (CommRingCat.of k)).obj T₀).obj R))

/-- Every map of these schemes is the one underlying the inclusion of loci. -/
theorem isUnderlyingMap_algebraLocus (h : ∀ R, P R → Q R) (f : X₀ ⟶ T₀) :
    IsUnderlyingMap (algebraLocusMap hP hQ h).hom (algebraLocusPoints hP hne hX)
      (algebraLocusPoints hQ hne' hT) f := by
  refine schemePointsNerve_hom_ext hT ?_
  rw [Category.assoc, algebraLocusPoints_projection, Category.assoc]
  refine Eq.trans ?_ (algebraLocusPoints_projection hP hne hX).symm
  rfl

end Scheme

/-- The points of an affine scheme are the algebra maps. -/
def affinePointsEquiv (A R : CommAlgCat.{u} k) :
    (A ⟶ R) ≃ ((Scheme.schemePoints (CommRingCat.of k)).obj
      ((algSpec (CommRingCat.of k)).obj (op A))).obj R :=
  let F : (algSpec (CommRingCat.of k)).FullyFaithful :=
    ((commAlgCatEquivUnder (CommRingCat.of k)).op.fullyFaithfulFunctor.comp
      (Over.opEquivOpUnder (CommRingCat.of k)).fullyFaithfulInverse).comp
        (Functor.FullyFaithful.over _ Scheme.Spec Spec.fullyFaithful)
  { toFun φ := (algSpec (CommRingCat.of k)).map φ.op
    invFun a := (F.preimage a).unop
    left_inv φ := congrArg Quiver.Hom.unop (F.preimage_map φ.op)
    right_inv a := F.map_preimage a }

end DerivedGeometry

end
