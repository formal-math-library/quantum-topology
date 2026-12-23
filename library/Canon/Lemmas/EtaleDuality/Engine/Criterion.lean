import Canon.Lemmas.EtaleDuality.BaseChange
import Canon.Lemmas.EtaleDuality.Engine.AcyclicClass
import Canon.Lemmas.EtaleDuality.Engine.DerivedMate
import Canon.Lemmas.EtaleDuality.Engine.PreservesCoproducts
import Canon.Lemmas.EtaleDuality.Noetherian.Functors
import Canon.Lemmas.EtaleDuality.SheafBaseChange

/-!
# Base change maps and injective sheaves

A commutative square of noetherian schemes has a base change map `g^* f_* K ⟶ f'_* g'^* K` for
complexes of étale sheaves. It is an isomorphism for all `K` if injective sheaves have a property
that is stable under coproducts and direct summands.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry ComparisonTheorems.GeometricCanonicalBasis
open StatementNotions.EtaleCohomology

noncomputable section

attribute [local instance] EtaleDuality.hasDerivedCategory

namespace EtaleDuality

variable {κ : Type u} [CommRing κ] [Finite κ] {X Y X' Y' : Scheme.{u}}

omit [Finite κ] in
instance (J : Type u) : HasColimitsOfShape (Discrete J) (EtaleSheaf κ X) :=
  (IsGrothendieckAbelian.hasColimits.{u} _).has_colimits_of_shape _

/-- The direct image of étale sheaves on a noetherian scheme preserves coproducts. -/
instance [IsLocallyNoetherian X] [IsNoetherian Y] (f : Y ⟶ X) (J : Type u) :
    PreservesColimitsOfShape (Discrete J) (EtaleSheaf.push κ f) :=
  preservesCoproducts_of_isNoetherianObject (EtaleSheaf.pullPushAdj κ f)
    isSeparating_isNoetherianObject (fun T hT ↦ have : IsNoetherianObject T := ⟨hT⟩; inferInstance)
    isSeparating_isNoetherianObject isSeparating_isNoetherianObject J

section BaseChange

variable {g' : Y' ⟶ Y} {f : Y ⟶ X} {f' : Y' ⟶ X'} {g : X' ⟶ X} (w : g' ≫ f = f' ≫ g)
  (P : ObjectProperty (EtaleSheaf κ X'))

/-- The étale sheaves whose direct image commutes with a base change, and that have no higher direct
images after the base change. The objects of `P` are used to test this. -/
def baseChangeProperty : ObjectProperty (EtaleSheaf κ Y) := fun F ↦
  IsPushAcyclic (EtaleSheaf.pull κ f') P 0 ((EtaleSheaf.pull κ g').obj F) ∧
    IsIso ((EtaleSheaf.baseChange w).app F)

omit [Finite κ] in
/-- A direct summand of a sheaf that commutes with a base change does so. -/
theorem baseChangeProperty_of_retract {F G : EtaleSheaf κ Y} (r : Retract F G)
    (h : baseChangeProperty w P G) : baseChangeProperty w P F :=
  ⟨h.1.of_retract (r.map _), (MorphismProperty.isomorphisms _).of_retract
    (NatTrans.retractArrowApp (EtaleSheaf.baseChange w) r) h.2⟩

/-- Coproducts of sheaves that commute with a base change do so. -/
theorem baseChangeProperty_sigma [IsLocallyNoetherian X] [IsLocallyNoetherian X'] [IsNoetherian Y]
    [IsNoetherian Y'] (hP : P ≤ isNoetherianObject) {J : Type u} {F : J → EtaleSheaf κ Y}
    (h : ∀ j, baseChangeProperty w P (F j)) : baseChangeProperty w P (∐ F) := by
  constructor
  · have hL (T) (hT : P T) : IsNoetherianObject ((EtaleSheaf.pull κ f').obj T) :=
      have : IsNoetherianObject T := ⟨hP T hT⟩
      inferInstance
    have key := IsPushAcyclic.sigma isSeparating_isNoetherianObject hL fun j ↦ (h j).1
    exact key.of_iso (PreservesCoproduct.iso (EtaleSheaf.pull κ g') F).symm
  · have (j : Discrete J) :
        IsIso ((Functor.whiskerLeft (Discrete.functor F) (EtaleSheaf.baseChange w)).app j) :=
      (h j.as).2
    have := NatIso.isIso_of_isIso_app
      (Functor.whiskerLeft (Discrete.functor F) (EtaleSheaf.baseChange (κ := κ) w))
    exact isIso_app_coconePt_of_preservesColimit _ (EtaleSheaf.baseChange w) _
      (colimit.isColimit (Discrete.functor F))

omit [Finite κ] in
/-- The base change map is an isomorphism for all complexes if it is one for injective sheaves, and
these have no higher direct images after the base change. -/
theorem isIso_baseChange_app (hP : P.IsSeparating)
    (h : ∀ (I : EtaleSheaf κ Y) [Injective I], baseChangeProperty w P I) (K : EtaleComplex κ Y) :
    IsIso ((EtaleComplex.baseChange w).app K) :=
  have : PreservesAcyclic (EtaleSheaf.pull κ g') (EtaleSheaf.push κ f') :=
    preservesAcyclic_of_isAcyclicClass
      (isAcyclicClass_isPushAcyclic (EtaleSheaf.pullPushAdj κ f') hP) fun I _ ↦ (h I).1
  isIso_mate_derivedPlus_app (EtaleSheaf.pullPushAdj κ g') (EtaleSheaf.pullPushAdj κ g)
    (EtaleSheaf.pushComp w) (EtaleSheaf.pushComp rfl) (fun I _ ↦ (h I).2) K

end BaseChange

section Unit

variable (p : Y ⟶ X) (P : ObjectProperty (EtaleSheaf κ X))

/-- The étale sheaves that are the direct images of their inverse images along `p`, without higher
direct images. The objects of `P` are used to test this. -/
def unitProperty : ObjectProperty (EtaleSheaf κ X) := fun F ↦
  IsPushAcyclic (EtaleSheaf.pull κ p) P 0 ((EtaleSheaf.pull κ p).obj F) ∧
    IsIso ((EtaleSheaf.pullPushAdj κ p).unit.app F)

omit [Finite κ] in
/-- A direct summand of a sheaf that is the direct image of its inverse image has this property. -/
theorem unitProperty_of_retract {F G : EtaleSheaf κ X} (r : Retract F G) (h : unitProperty p P G) :
    unitProperty p P F :=
  ⟨h.1.of_retract (r.map _), (MorphismProperty.isomorphisms _).of_retract
    (NatTrans.retractArrowApp (EtaleSheaf.pullPushAdj κ p).unit r) h.2⟩

/-- Coproducts of sheaves that are the direct images of their inverse images have this property. -/
theorem unitProperty_sigma [IsLocallyNoetherian X] [IsNoetherian Y] (hP : P ≤ isNoetherianObject)
    {J : Type u} {F : J → EtaleSheaf κ X} (h : ∀ j, unitProperty p P (F j)) :
    unitProperty p P (∐ F) := by
  let η := (EtaleSheaf.pullPushAdj κ p).unit
  constructor
  · have hL (T) (hT : P T) : IsNoetherianObject ((EtaleSheaf.pull κ p).obj T) :=
      have : IsNoetherianObject T := ⟨hP T hT⟩
      inferInstance
    have key := IsPushAcyclic.sigma isSeparating_isNoetherianObject hL fun j ↦ (h j).1
    exact key.of_iso (PreservesCoproduct.iso (EtaleSheaf.pull κ p) F).symm
  · have (j : Discrete J) : IsIso ((Functor.whiskerLeft (Discrete.functor F) η).app j) := (h j.as).2
    have := NatIso.isIso_of_isIso_app (Functor.whiskerLeft (Discrete.functor F) η)
    exact isIso_app_coconePt_of_preservesColimit _ η _ (colimit.isColimit (Discrete.functor F))

omit [Finite κ] in
/-- All complexes are the direct images of their inverse images if injective sheaves are, without
higher direct images. -/
theorem isIso_unit_app (hP : P.IsSeparating)
    (h : ∀ (I : EtaleSheaf κ X) [Injective I], unitProperty p P I) (K : EtaleComplex κ X) :
    IsIso ((EtaleComplex.pullPushAdj κ p).unit.app K) :=
  have : PreservesAcyclic (EtaleSheaf.pull κ p) (EtaleSheaf.push κ p) :=
    preservesAcyclic_of_isAcyclicClass
      (isAcyclicClass_isPushAcyclic (EtaleSheaf.pullPushAdj κ p) hP) fun I _ ↦ (h I).1
  isIso_derivedPlus_unit_app (EtaleSheaf.pullPushAdj κ p) (fun I _ ↦ (h I).2) K

end Unit

end EtaleDuality
