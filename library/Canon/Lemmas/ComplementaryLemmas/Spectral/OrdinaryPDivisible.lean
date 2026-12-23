import Canon.Lemmas.ComplementaryLemmas.Spectral.OpenComponents
import Canon.Lemmas.ComplementaryLemmas.Spectral.OrdinaryPart
import Canon.Lemmas.ComplementaryLemmas.Spectral.Pi0Localization
import Canon.Lemmas.ComplementaryLemmas.Spectral.ZigzagSection

/-!
# p-divisible groups over an ordinary ring

The functions on a p-divisible group over an ordinary ring `k` are flat over `k`, so they are
ordinary rings up to equivalence. So the infinity-category of p-divisible groups over the discrete
ring spectrum `k` is the category of ordinary p-divisible groups over `k`.

## Main results

* `ComplementaryLemmas.ordinaryGroup`: the p-divisible group over the discrete ring spectrum `k` that an
  ordinary p-divisible group gives.
* `ComplementaryLemmas.isLocalization_ordinaryPart`: the ordinary p-divisible groups are the localisation
  at the equivalences.
-/

universe u

open CategoryTheory EInfinityRingSpace Opposite SSet InfinityCat

noncomputable section

namespace ComplementaryLemmas

variable (P : Operad.EInfinityPair.{u}) (p : ℕ) [Fact p.Prime] (k : Type u) [CommRing k]

/-- The projection of an algebra with open path components to the path components. -/
def openedToDiscrete : Spectral.opened P k ⟶
    pathComponentsFunctor (discretePi0 P k) ⋙ discreteAlgebra P k :=
  Spectral.openedToOrdinary P k

section

variable {P k p} {F : AddCommGrpCat.FinitePrimaryGroup.{u} ⟨p, Fact.out⟩ ⥤ Under (ofCommRing P k)}
  (hF : IsPDivisibleGroup (discretePi0 P k) p F)
include hF

/-- The functions on a p-divisible group over an ordinary ring are ordinary rings, up to
equivalence. -/
theorem isEquivalence_openedToDiscrete
    (M : AddCommGrpCat.FinitePrimaryGroup.{u} ⟨p, Fact.out⟩) :
    Hom.IsEquivalence ((openedToDiscrete P k).app (F.obj M)).right := by
  have : Module.Projective k ((pathComponentsFunctor (discretePi0 P k)).obj (F.obj M)) :=
    (finite_and_projective_of_isPDivisibleGroup (discretePi0 P k) hF M).2
  have h : Hom.IsFlat ((Spectral.opened P k).obj (F.obj M)).hom :=
    (Spectral.isFlat_comp_iff ((Spectral.opened P k).obj (F.obj M)).hom
      (ModuleFunctor.isEquivalence_openComponentsTo (F.obj M).right)).1 (hF.isFlat M)
  refine Spectral.isEquivalence_of_isFlat h ?_
    ((Spectral.isIso_pi0Algebra_map_iff _).1 (Spectral.isIso_map_openedToOrdinary _))
  rw [Under.w ((openedToDiscrete P k).app (F.obj M))]
  exact isFlat_discreteAlgebra P k ((pathComponentsFunctor (discretePi0 P k)).obj (F.obj M))

/-- A p-divisible group with the path components of its functions made open is one. -/
theorem isPDivisibleGroup_opened :
    IsPDivisibleGroup (discretePi0 P k) p (F ⋙ Spectral.opened P k) :=
  (isPDivisibleGroup_iff (Functor.whiskerLeft F (Spectral.openedTo P k)) fun M =>
    ModuleFunctor.isEquivalence_openComponentsTo (F.obj M).right).2 hF

end

/-- The discrete algebras of functions on an ordinary p-divisible group form a p-divisible group. -/
theorem isPDivisibleGroup_discreteAlgebra
    {O : AddCommGrpCat.FinitePrimaryGroup.{u} ⟨p, Fact.out⟩ ⥤ CommAlgCat.{u} k}
    {G : PDivisibleGroupCat (discretePi0 P k) p}
    (e : torsionPresheaf p G.obj ≅ (mapsOutOf _ _).obj (op O)) :
    IsPDivisibleGroup (discretePi0 P k) p (O ⋙ discreteAlgebra P k) := by
  refine ⟨fun M => ?_, G, ⟨e ≪≫ (mapsOutOf _ _).mapIso
      (Functor.isoWhiskerLeft O (discreteAlgebraPathComponents P k)).symm.op⟩⟩
  obtain ⟨O', hO', ⟨e'⟩⟩ := exists_torsionAlgebras (discretePi0 P k) G
  obtain ⟨i⟩ := nonempty_iso_of_mapsOutOf (e'.symm ≪≫ e) M
  have : Module.Projective k (O'.obj M) := (hO' M).2
  have : Module.Projective k (O.obj M) := .of_equiv (CommAlgCat.algEquivOfIso i).toLinearEquiv
  exact isFlat_discreteAlgebra P k (O.obj M)

/-- An ordinary p-divisible group over an ordinary ring, as one over the discrete ring spectrum. -/
def ordinaryGroup : PDivisibleGroupCat (discretePi0 P k) p ⥤
    (ObjectProperty.FullSubcategory (IsPDivisibleGroup (discretePi0 P k) p))ᵒᵖ :=
  (ObjectProperty.lift _ (torsionFunctions (discretePi0 P k) p ⋙
    ((Functor.whiskeringRight _ _ _).obj (discreteAlgebra P k)).op).leftOp fun G =>
      isPDivisibleGroup_discreteAlgebra P p k
        ((torsionFunctionsIso (discretePi0 P k) p).symm.app G.unop)).rightOp

/-- The ordinary part of the discrete group is the given group. -/
def ordinaryGroupOrdinaryPart : ordinaryGroup P p k ⋙ ordinaryPart (discretePi0 P k) p ≅ 𝟭 _ :=
  haveI := (fullyFaithfulTorsionPoints (discretePi0 P k) p).full
  haveI := (fullyFaithfulTorsionPoints (discretePi0 P k) p).faithful
  Functor.fullyFaithfulCancelRight (torsionPoints (discretePi0 P k) p)
    (Functor.isoWhiskerLeft (ordinaryGroup P p k) (ordinaryPartIso (discretePi0 P k) p) ≪≫
      (Functor.isoWhiskerLeft (torsionFunctions (discretePi0 P k) p) (Functor.isoWhiskerRight
        (NatIso.op ((Functor.whiskeringRight _ _ _).mapIso (discreteAlgebraPathComponents P k)))
          (mapsOutOf _ _)) ≪≫ torsionFunctionsIso (discretePi0 P k) p))

/-- The p-divisible groups over an ordinary ring, with the path components of the functions made
open. -/
def openedGroup : (ObjectProperty.FullSubcategory (IsPDivisibleGroup (discretePi0 P k) p))ᵒᵖ ⥤
    (ObjectProperty.FullSubcategory (IsPDivisibleGroup (discretePi0 P k) p))ᵒᵖ :=
  (ObjectProperty.lift _ (ObjectProperty.ι _ ⋙
    (Functor.whiskeringRight _ _ _).obj (Spectral.opened P k)) fun F =>
      isPDivisibleGroup_opened F.property).op

/-- The identity, as a map to the p-divisible group with open path components. -/
def toOpenedGroup : 𝟭 _ ⟶ openedGroup P p k where
  app F := (ObjectProperty.homMk (Functor.whiskerLeft F.unop.obj (Spectral.openedTo P k)) :
    ((openedGroup P p k).obj F).unop ⟶ F.unop).op
  naturality _ _ _ := rfl

/-- The map from the discrete group to the p-divisible group with open path components. -/
def discreteToOpenedGroup :
    ordinaryPart (discretePi0 P k) p ⋙ ordinaryGroup P p k ⟶ openedGroup P p k where
  app F := (ObjectProperty.homMk (Functor.whiskerLeft F.unop.obj (openedToDiscrete P k) ≫
    Functor.whiskerRight ((ordinaryPartFunctionsIso (discretePi0 P k) p).hom.app F).unop
      (discreteAlgebra P k)) : ((openedGroup P p k).obj F).unop ⟶
        ((ordinaryPart (discretePi0 P k) p ⋙ ordinaryGroup P p k).obj F).unop).op
  naturality F F' f := by
    refine Quiver.Hom.unop_inj (ObjectProperty.hom_ext _ (NatTrans.ext (funext fun M => ?_)))
    let i := (ordinaryPartFunctionsIso (discretePi0 P k) p).hom
    have h : (discreteAlgebra P k).map ((i.app F').unop.app M ≫
        ((torsionFunctions (discretePi0 P k) p).map
          ((ordinaryPart (discretePi0 P k) p).map f)).unop.app M) =
        (discreteAlgebra P k).map ((pathComponentsFunctor (discretePi0 P k)).map
          (f.unop.hom.app M) ≫ (i.app F).unop.app M) :=
      congrArg (fun g => (discreteAlgebra P k).map (g.unop.app M)) (i.naturality f)
    rw [Functor.map_comp, Functor.map_comp] at h
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans ?_)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      ((openedToDiscrete P k).naturality (f.unop.hom.app M)).symm).trans (Category.assoc _ _ _))

/-- The map from the discrete group is an equivalence. -/
theorem pDivisibleGroupEquivalences_discreteToOpenedGroup
    (F : (ObjectProperty.FullSubcategory (IsPDivisibleGroup (discretePi0 P k) p))ᵒᵖ) :
    pDivisibleGroupEquivalences (discretePi0 P k) p ((discreteToOpenedGroup P p k).app F) := by
  intro M
  let π := pathComponentsFunctor (discretePi0 P k)
  let g := ((discreteToOpenedGroup P p k).app F).unop.hom.app M
  let i := ((ordinaryPartFunctionsIso (discretePi0 P k) p).app F).unop.app M
  have h₁ : IsIso (π.map ((openedToDiscrete P k).app (F.unop.obj.obj M))) :=
    isIso_map_pathComponentsFunctor _ _ (isEquivalence_openedToDiscrete F.unop.property M)
  have h₂ : IsIso (π.map ((discreteAlgebra P k).map i.hom)) :=
    ((discreteAlgebra P k ⋙ π).mapIso i).isIso_hom
  have h : IsIso (π.map g) :=
    (congrArg IsIso (π.map_comp _ _)).mpr (@IsIso.comp_isIso _ _ _ _ _ _ _ h₁ h₂)
  refine Spectral.isEquivalence_of_isFlat (((openedGroup P p k).obj F).unop.property.isFlat M) ?_
    ((ConcreteCategory.isIso_iff_bijective _).1 h)
  rw [Under.w g]
  exact ((ordinaryGroup P p k).obj _).unop.property.isFlat M

/-- The ordinary part has a section over an ordinary ring: the discrete groups. -/
theorem hasZigzagSection_ordinaryPart : HasZigzagSection (ordinaryPart (discretePi0 P k) p) :=
  ⟨ordinaryGroup P p k, openedGroup P p k, toOpenedGroup P p k, discreteToOpenedGroup P p k,
    ⟨ordinaryGroupOrdinaryPart P p k⟩, fun F => ⟨(isIso_map_ordinaryPart_iff _ p _).2 fun M =>
      ModuleFunctor.isEquivalence_openComponentsTo (F.unop.obj.obj M).right,
        (isIso_map_ordinaryPart_iff _ p _).2
          (pDivisibleGroupEquivalences_discreteToOpenedGroup P p k F)⟩⟩

/-- **The infinity-category of p-divisible groups over an ordinary ring is the category of ordinary
p-divisible groups.** -/
theorem isLocalization_ordinaryPart : IsLocalization (nerveMap (ordinaryPart (discretePi0 P k) p))
    {e | pDivisibleGroupEquivalences (discretePi0 P k) p (e : ComposableArrows _ 1).hom} :=
  (congrArg (IsLocalization _) (Set.ext fun _ => isIso_map_ordinaryPart_iff _ p _)).mp
    (hasZigzagSection_ordinaryPart P p k).isLocalization

end ComplementaryLemmas
