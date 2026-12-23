import Canon.Bridge.Proofs.DerivedGeometry.BaseChange.Pushforward
import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohExact
import Canon.Bridge.Proofs.DerivedGeometry.ModuleGenerates
import Canon.Bridge.Proofs.DerivedGeometry.ModulePresentable.UnitShifts
import Canon.Bridge.Proofs.DerivedGeometry.ModuleShiftImages
import Canon.Bridge.Proofs.DerivedGeometry.ModuleTensorColimits
import Canon.Bridge.Proofs.InfinityCat.GeneratorTransport
import Canon.DerivedGeometry.ExteriorProduct
import Canon.Lemmas.DerivedGeometry.AffineSheaves.InitialPoint
import Canon.Lemmas.DerivedGeometry.AffineSheaves.SpecPoints
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilyLifts
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilySegal
import Canon.Lemmas.DerivedGeometry.QCohInitialPoint
import Canon.Lemmas.InfinityCat.Operators.ExteriorFactor
import Canon.Lemmas.InfinityCat.Operators.ProjectionUnitGenerated
import Canon.Lemmas.InfinityCat.Proofs.ClosurePresentable
import Canon.Lemmas.InfinityCat.UnitObjectExists

/-!
# Sheaves on affine prestacks and their pushforward

Quasi-coherent sheaves on a prestack with a strongly initial dg point, such as the point or the
spectrum of an animated algebra, are the modules over the algebra of that dg point.  So over a
field of characteristic zero they form a compactly generated stable presentably symmetric monoidal
infinity-category whose unit is a compact generator.  Pullback along a map of two such prestacks
sends the shifts of the unit to the shifts of the unit, so it has a right adjoint, and every right
adjoint preserves small colimits, is conservative and satisfies the projection formula
(Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, I.3.1 and I.3.2).

## Main results

* `DerivedGeometry.Prestack.forall_of_isUnitObject_of_closed`: the unit generates.
* `DerivedGeometry.Prestack.isPresentablySymmetricMonoidal_of_isStronglyInitial`.
* `DerivedGeometry.Prestack.exists_pushforward_of_isStronglyInitial`: the pushforward.
* `DerivedGeometry.Prestack.exists_pushforward_toPoint_spec`: the affine case over the point.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open InfinityCat.SymmetricMonoidalInfinityCategory
open scoped Cardinal

namespace DerivedGeometry

variable {k : Type u} [Field k] [CharZero k]

namespace Prestack

omit [CharZero k] in
/-- The point has a strongly initial dg point. -/
theorem exists_isStronglyInitial_point :
    ∃ y : (dgPoints (point k) : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial y :=
  ⟨groundPoint k, (isStronglyInitial_dgPoint_iff (point k) trivialFibrations_point
    (groundPoint k)).1 (isStronglyInitial_groundSemifree k)⟩

omit [CharZero k] in
/-- An affine prestack has a strongly initial dg point when dg algebras model animated
algebras. -/
theorem exists_isStronglyInitial_spec (hT : IsEquivalence (toAnimated k))
    (A : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌) :
    ∃ y : (dgPoints (Spec A) : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial y :=
  let ⟨y, hy⟩ := exists_dgPoint_isStronglyInitial hT A
  ⟨y, isStronglyInitial_dgPoint_of_point hT _ hy⟩

variable [Quasicategory (DGAlgebra k)] {X Y : Prestack k}
  {x : (dgPoints X : SSet.{u + 1}) _⦋0⦌} {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}

/-- Sheaves on a prestack with a strongly initial dg point are the modules over a semifree
algebra, the units corresponding. -/
theorem exists_equivalence_moduleCategory (hy : IsStronglyInitial y) :
    ∃ (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
      (e : (QCoh Y : SSet.{u + 1}) ⟶ moduleCategory R),
      IsEquivalence e ∧ ∀ z,
        (qcohMonoidal (isCoCartesianFamily_moduleFamilyProj k) Y).IsUnitObject z →
          Nonempty (hoObj (e.app _ z) ≅ hoObj (unitObject R)) := by
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1}) := ⟨fun n i σ h0 hn => by
    obtain ⟨l₁, h₁⟩ := Quasicategory.hornFilling h0 hn (σ ≫ fst _ _)
    obtain ⟨l₂, h₂⟩ := Quasicategory.hornFilling h0 hn (σ ≫ snd _ _)
    exact ⟨lift l₁ l₂, CartesianMonoidalCategory.hom_ext _ _ (by simpa using h₁)
      (by simpa using h₂)⟩⟩
  have hq := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨R, hR⟩ := exists_algebraVertex_eq ((dgPoints.algebra Y).app _ y)
  have key : ∀ (v : (DGAlgebra k) _⦋0⦌) (_ : algebraVertex R = v)
      (E : (QCohTensor Y : SSet.{u + 1}) ⟶ Mod v) (hE : IsSymMonFunctor (qcohProj Y) (modProj v) E),
      IsEquivalence (InfinityCat.underlyingMap E hE.1) →
      ∃ e : (QCoh Y : SSet.{u + 1}) ⟶ moduleCategory R,
        IsEquivalence e ∧ ∀ z, (qcohMonoidal hq Y).IsUnitObject z →
          Nonempty (hoObj (e.app _ z) ≅ hoObj (unitObject R)) := by
    rintro v rfl E hE he
    let D : SymmetricMonoidalInfinityCategory.{u + 1} :=
      ⟨_, modProj (algebraVertex R), isSymmetricMonoidal_modProj R⟩
    refine ⟨InfinityCat.underlyingMap E hE.1, he, fun z hz => ?_⟩
    have := Operators.isEquivalence_underlyingToColours D
    obtain ⟨i⟩ := Operators.nonempty_iso_unit_map (C := qcohMonoidal hq Y) (D := D) hE hz
    obtain ⟨j⟩ := Operators.nonempty_objColour_iso_unit
      (isUnitObject_unitObject R (isSymmetricMonoidal_modProj R))
    exact ⟨(Operators.underlyingToColours D).preimageIso
      (X := Truncated.HomotopyCategory.mk _) (Y := Truncated.HomotopyCategory.mk _) (i ≪≫ j.symm)⟩
  have hE := isSymMonFunctor_evaluation hq Y y
  have : Quasicategory (underlying (modProj ((dgPoints.algebra Y).app _ y)) : SSet.{u + 1}) :=
    hR ▸ quasicategory_moduleCategory R
  obtain ⟨e, he, hι⟩ := exists_isEquivalence_of_isStronglyInitial hq.1 Y hy
  have heq : e = InfinityCat.underlyingMap (evaluation Y y) hE.1 :=
    (cancel_mono (underlying _).ι).1 (hι.trans (underlyingMap_ι _ _).symm)
  exact ⟨R, key _ hR (evaluation Y y) hE (heq ▸ he)⟩

/-- Sheaves on a prestack with a strongly initial dg point form a compactly generated
infinity-category. -/
theorem isCompactlyGenerated_of_isStronglyInitial (hy : IsStronglyInitial y) :
    InfinityCat.IsCompactlyGenerated.{u} (QCoh Y : SSet.{u + 1}) := by
  obtain ⟨R, e, he, -⟩ := exists_equivalence_moduleCategory hy
  have := he.1
  have := he.2.1
  obtain ⟨hR, hP⟩ := isPresentable_moduleCategory R
  obtain ⟨hc, hl, -⟩ := (he.isPresentable_iff).2 hP
  have := isEquivalence_hoFunctor_map he
  let U : ℤ → (moduleCategory R) _⦋0⦌ := fun n =>
    moduleObject R ((SemifreeModule.unit R.1.obj).shift n)
  choose s hs using fun n => Truncated.HomotopyCategory.mk_surjective
    ((hoFunctor.map e).toFunctor.objPreimage (hoObj (U n)))
  have hiso : ∀ n, Nonempty (hoObj (e.app _ (s n)) ≅ hoObj (U n)) := fun n =>
    ⟨eqToIso (congrArg (hoFunctor.map e).toFunctor.obj (hs n)) ≪≫
      (hoFunctor.map e).toFunctor.objObjPreimageIso (hoObj (U n))⟩
  have : Small.{u} (Set.range s) := inferInstance
  refine @isCompactlyGenerated_of_detecting _ _ hc hl (Set.range s) this ?_
    (he.detectsInvertible (detectsInvertible_unitShifts R) ?_)
  · rintro _ ⟨n, rfl⟩
    obtain ⟨i⟩ := hiso n
    exact (he.isCardinalCompact_iff _ _).1 (isCardinalCompact_of_retract
      ⟨i.hom, i.inv, i.hom_inv_id⟩ (isCardinalCompact_shift_unit R n))
  · rintro _ ⟨n, rfl⟩
    exact ⟨s n, ⟨n, rfl⟩, hiso n⟩

/-- The unit sheaves on a prestack with a strongly initial dg point are compact. -/
theorem isCardinalCompact_unit_of_isStronglyInitial (hy : IsStronglyInitial y)
    {z : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (hz : (qcohMonoidal (isCoCartesianFamily_moduleFamilyProj k) Y).IsUnitObject z) :
    SSet.IsCardinalCompact.{u} ℵ₀ z := by
  obtain ⟨R, e, he, hu⟩ := exists_equivalence_moduleCategory hy
  have := he.2.1
  obtain ⟨i⟩ := hu z hz
  exact (he.isCardinalCompact_iff _ _).1
    (isCardinalCompact_of_retract ⟨i.hom, i.inv, i.hom_inv_id⟩ (isCardinalCompact_unitObject R))

/-- **The unit generates.**  A property of the sheaves on a prestack with a strongly initial dg
point that holds at a unit and is closed under small colimits and fibres holds at all of them. -/
theorem forall_of_isUnitObject_of_closed (hy : IsStronglyInitial y)
    {z₀ : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (hz₀ : (qcohMonoidal (isCoCartesianFamily_moduleFamilyProj k) Y).IsUnitObject z₀)
    (P : (QCoh Y : SSet.{u + 1}) _⦋0⦌ → Prop) (h0 : P z₀)
    (hcolim : ∀ (K : SSet.{u + 1}) (_ : ∀ n, Small.{u} (K.obj n))
      (p : K ⟶ (QCoh Y : SSet.{u + 1})) (c : (coconeSpace p) _⦋0⦌),
        (∀ v : K _⦋0⦌, P (p.app _ v)) → SSet.IsColimitCocone c → P (coconeApex c))
    (hfib : ∀ (a b z w : (QCoh Y : SSet.{u + 1}) _⦋0⦌) (f'' : Edge a z) (g : Edge z w)
      (g'' : Edge a b) (f : Edge b w) (h : Edge a w) (τ₁ : Edge.CompStruct f'' g h)
      (τ₂ : Edge.CompStruct g'' f h), SSet.IsZeroVertex (QCoh Y : SSet.{u + 1}) z →
        SSet.IsPullbackSquare τ₁ τ₂ → P b → P w → P a)
    (a : (QCoh Y : SSet.{u + 1}) _⦋0⦌) : P a := by
  obtain ⟨R, e, he, hu⟩ := exists_equivalence_moduleCategory hy
  obtain ⟨hQ, hM, G, h₁, h₂⟩ := id he
  obtain ⟨η⟩ := h₁.nonempty_iso_hoFunctor
  obtain ⟨i⟩ := hu z₀ hz₀
  exact IsEquivalence.forall_of_generator ⟨hM, hQ, e, h₂.symm, h₁.symm⟩
    ((hoFunctor.map G).toFunctor.mapIso i.symm ≪≫ (η.app (hoObj z₀)).symm)
    (forall_of_unitObject_of_closed R (isCardinalCompact_shift_unit R)
      (detectsInvertible_unitShifts R)) P h0 hcolim hfib a

/-- Sheaves on a prestack with a strongly initial dg point are presentably symmetric monoidal. -/
theorem isPresentablySymmetricMonoidal_of_isStronglyInitial (hy : IsStronglyInitial y) :
    (qcohMonoidal (isCoCartesianFamily_moduleFamilyProj k) Y).IsPresentablySymmetricMonoidal.{u} :=
  isPresentablySymmetricMonoidal_qcoh (isCoCartesianFamily_moduleFamilyProj k)
    (fun R => isSymmetricMonoidal_modProj R) isPresentable_moduleCategory
    isStableCategory_moduleCategory
    isCompatibleWithColimitsOfShape_modProj exists_adjunction_baseChange
    (isCompactlyGenerated_of_isStronglyInitial hy)

/-- Pullback between prestacks with strongly initial dg points carries a small set of compact
objects that detects invertible edges to one. -/
theorem exists_detecting_underlyingPullback (f : X ⟶ Y) (hx : IsStronglyInitial x)
    (hy : IsStronglyInitial y) :
    ∃ s : ℤ → (QCoh Y : SSet.{u + 1}) _⦋0⦌,
      (∀ n, SSet.IsCardinalCompact.{u} ℵ₀ (s n) ∧
        SSet.IsCardinalCompact.{u} ℵ₀ ((underlyingPullback f).app _ (s n))) ∧
      DetectsInvertible (Set.range s) ∧
      DetectsInvertible (Set.range fun n => (underlyingPullback f).app _ (s n)) := by
  obtain ⟨R, eY, heY, huY⟩ := exists_equivalence_moduleCategory hy
  obtain ⟨S, eX, heX, huX⟩ := exists_equivalence_moduleCategory hx
  obtain ⟨hQY, hMR, G, h₁, h₂⟩ := id heY
  have := heX.1
  have := heX.2.1
  have hG : IsEquivalence G := ⟨hMR, hQY, eY, h₂.symm, h₁.symm⟩
  obtain ⟨η⟩ := h₁.nonempty_iso_hoFunctor
  obtain ⟨θ⟩ := h₂.nonempty_iso_hoFunctor
  have hq := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨zY, hzY⟩ := exists_unit_object (C := qcohMonoidal hq Y)
  obtain ⟨zX, hzX⟩ := exists_unit_object (C := qcohMonoidal hq X)
  -- pullback keeps the units
  obtain ⟨i⟩ := Operators.nonempty_iso_unit_map (C := qcohMonoidal hq Y) (D := qcohMonoidal hq X)
    (isSymMonFunctor_pullback hq f) hzY
  obtain ⟨j⟩ := Operators.nonempty_objColour_iso_unit hzX
  have := Operators.isEquivalence_underlyingToColours (qcohMonoidal hq X)
  let iu : hoObj ((underlyingPullback f).app _ zY) ≅ hoObj zX :=
    (Operators.underlyingToColours (qcohMonoidal hq X)).preimageIso
      (X := Truncated.HomotopyCategory.mk _) (Y := Truncated.HomotopyCategory.mk _) (i ≪≫ j.symm)
  obtain ⟨iY⟩ := huY zY hzY
  obtain ⟨iX⟩ := huX zX hzX
  -- so the corresponding functor of modules keeps the shifts of the units
  have hF : SSet.PreservesSmallColimits.{u} (G ≫ underlyingPullback f ≫ eX) :=
    PresentableObj.preservesSmallColimits_comp hG.preservesSmallColimits
      (PresentableObj.preservesSmallColimits_comp
        (preservesSmallColimits_underlyingPullback_field f) heX.preservesSmallColimits)
  have hU : Nonempty (hoObj ((G ≫ underlyingPullback f ≫ eX).app _ (unitObject R)) ≅
      hoObj (unitObject S)) :=
    ⟨(hoFunctor.map eX).toFunctor.mapIso
      ((hoFunctor.map (underlyingPullback f)).toFunctor.mapIso
        ((hoFunctor.map G).toFunctor.mapIso iY.symm ≪≫ (η.app (hoObj zY)).symm) ≪≫ iu) ≪≫ iX⟩
  let U : ℤ → (moduleCategory R) _⦋0⦌ := fun n =>
    moduleObject R ((SemifreeModule.unit R.1.obj).shift n)
  let U' : ℤ → (moduleCategory S) _⦋0⦌ := fun n =>
    moduleObject S ((SemifreeModule.unit S.1.obj).shift n)
  have hs : ∀ n, Nonempty (hoObj (eY.app _ (G.app _ (U n))) ≅ hoObj (U n)) := fun n =>
    ⟨θ.app (hoObj (U n))⟩
  have ht : ∀ n, Nonempty (hoObj (eX.app _ ((underlyingPullback f).app _ (G.app _ (U n)))) ≅
      hoObj (U' n)) := fun n => nonempty_iso_map_shift_unit hF hU n
  refine ⟨fun n => G.app _ (U n), fun n => ⟨?_, ?_⟩,
    heY.detectsInvertible (detectsInvertible_unitShifts R) ?_,
    heX.detectsInvertible (detectsInvertible_unitShifts S) ?_⟩
  · obtain ⟨i⟩ := hs n
    exact (heY.isCardinalCompact_iff _ _).1 (isCardinalCompact_of_retract
      ⟨i.hom, i.inv, i.hom_inv_id⟩ (isCardinalCompact_shift_unit R n))
  · obtain ⟨i⟩ := ht n
    exact (heX.isCardinalCompact_iff _ _).1 (isCardinalCompact_of_retract
      ⟨i.hom, i.inv, i.hom_inv_id⟩ (isCardinalCompact_shift_unit S n))
  · rintro _ ⟨n, rfl⟩
    exact ⟨_, ⟨n, rfl⟩, hs n⟩
  · rintro _ ⟨n, rfl⟩
    exact ⟨_, ⟨n, rfl⟩, ht n⟩

/-- **Pushforward along a map of prestacks with strongly initial dg points**: pullback has a
right adjoint, and every right adjoint preserves small colimits, is conservative and satisfies
the projection formula. -/
theorem exists_pushforward_of_isStronglyInitial (f : X ⟶ Y) (hx : IsStronglyInitial x)
    (hy : IsStronglyInitial y) :
    ∃ (hY₀ : Quasicategory (QCoh Y : SSet.{u + 1})) (hX₀ : Quasicategory (QCoh X : SSet.{u + 1}))
      (hCY : IsSymmetricMonoidal (qcohProj Y)) (hCX : IsSymmetricMonoidal (qcohProj X))
      (hf : IsSymmetricMonoidalFunctor ⟨_, qcohProj Y, hCY⟩ ⟨_, qcohProj X, hCX⟩ (pullback f)),
      let F : (⟨_, hY₀⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hX₀⟩ :=
        ObjectProperty.homMk (underlyingPullback f)
      (∃ G, Nonempty (InfinityCat.Adjunction F G)) ∧
      ∀ (G : (⟨_, hX₀⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hY₀⟩) (adj : InfinityCat.Adjunction F G),
        SSet.PreservesSmallColimits.{u} G.hom ∧ IsConservative G.hom ∧
          SatisfiesProjectionFormula hf adj := by
  have hgY := isCompactlyGenerated_of_isStronglyInitial hy
  have hgX := isCompactlyGenerated_of_isStronglyInitial hx
  have := hgY.1
  have := hgX.1
  refine ⟨hgY.1, hgX.1, isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) Y,
    isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) X,
    isSymMonFunctor_pullback (isCoCartesianFamily_moduleFamilyProj k) f,
    exists_adjunction_of_overObjects _ fun d => exists_isStronglyFinal_overObjects
      hgY.isPresentable (hasSmallFillers_of_locallySmall hgX.2.2.1) _
      ((preservesSmallColimits_iff _).1 (preservesSmallColimits_underlyingPullback_field f)) d,
    fun G adj => ?_⟩
  obtain ⟨s, hs, hdY, hdX⟩ := exists_detecting_underlyingPullback f hx hy
  have hG : SSet.PreservesSmallColimits.{u} G.hom := by
    refine adj.preservesSmallColimits_of_detectsInvertible (isStableCategory_qcoh Y)
      (isStableCategory_qcoh X) hgY.2.1 hgX.2.1 hgY.2.2.1 hgX.2.2.1
      (S := Set.range s) ?_ ?_ hdY
      (Set.range fun n => (underlyingPullback f).app _ (s n)) ?_ hdX
    all_goals rintro _ ⟨n, rfl⟩
    exacts [(hs n).1, (hs n).2, (hs n).2]
  refine ⟨hG, adj.isConservative_of_detectsInvertible hdX ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact ⟨s n, ⟨Iso.refl _⟩⟩
  · have hq := isCoCartesianFamily_moduleFamilyProj k
    obtain ⟨z, hz⟩ := exists_unit_object (C := qcohMonoidal hq Y)
    exact Operators.satisfiesProjectionFormula_of_generator (C := qcohMonoidal hq Y)
      (D := qcohMonoidal hq X) _ adj
      (isStableCategory_qcoh Y)
      (isPresentablySymmetricMonoidal_of_isStronglyInitial hy).2
      (isPresentablySymmetricMonoidal_of_isStronglyInitial hx).2 hG z
      (Operators.isDualisable_of_isUnitObject hz) (forall_of_isUnitObject_of_closed hy hz)

omit [Quasicategory (DGAlgebra k)] in
/-- **Pushforward to the point from an affine prestack.**  When dg algebras model animated
algebras, pullback from the point to `Spec A` has a right adjoint, and every right adjoint
preserves small colimits, is conservative and satisfies the projection formula. -/
theorem exists_pushforward_toPoint_spec (hT : IsEquivalence (toAnimated k))
    (A : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌) :
    ∃ (hY₀ : Quasicategory (QCoh (point k) : SSet.{u + 1}))
      (hX₀ : Quasicategory (QCoh (Spec A) : SSet.{u + 1}))
      (hCY : IsSymmetricMonoidal (qcohProj (point k)))
      (hCX : IsSymmetricMonoidal (qcohProj (Spec A)))
      (hf : IsSymmetricMonoidalFunctor ⟨_, qcohProj (point k), hCY⟩ ⟨_, qcohProj (Spec A), hCX⟩
        (pullback (toPoint (Spec A)))),
      let F : (⟨_, hY₀⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hX₀⟩ :=
        ObjectProperty.homMk (underlyingPullback (toPoint (Spec A)))
      (∃ G, Nonempty (InfinityCat.Adjunction F G)) ∧
      ∀ (G : (⟨_, hX₀⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hY₀⟩) (adj : InfinityCat.Adjunction F G),
        SSet.PreservesSmallColimits.{u} G.hom ∧ IsConservative G.hom ∧
          SatisfiesProjectionFormula hf adj :=
  have := quasicategory_dgAlgebra k
  let ⟨_, hx⟩ := exists_isStronglyInitial_spec hT A
  let ⟨_, hy⟩ := exists_isStronglyInitial_point (k := k)
  exists_pushforward_of_isStronglyInitial (toPoint (Spec A)) hx hy

end Prestack

end DerivedGeometry
