import Canon.Lemmas.Algebra.SimplicialModules.FlatWhisker
import Canon.Lemmas.Algebra.SimplicialModules.PushoutBasis
import Canon.Lemmas.DerivedGeometry.SimplicialModules.PushAdjunction
import Canon.Lemmas.DerivedGeometry.SimplicialModules.StableVertical
import Canon.Lemmas.DerivedGeometry.SimplicialModules.TransportSingle
import Mathlib.Algebra.Category.Ring.Constructions

/-!
# Base change of simplicial modules along flat pushouts

Let a square of simplicial algebras be a pushout at every level, with a flat map from the corner
to one of the middle algebras.  Then transport keeps the total quasi-isomorphisms from modules
over the corner to modules over that algebra, so transport and restriction commute up to total
quasi-isomorphism.

## Main results

* `DerivedGeometry.SimplicialModuleTuple.isHomologyEquiv_of_fibre_singleton_of_flat`.
* `DerivedGeometry.SimplicialModuleTuple.isTotalQuasiIso_transport_of_flat`.
* `DerivedGeometry.SimplicialModuleTuple.isTotalQuasiIso_exchangeHom`: base change.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory InfinityCat DerivedGeometry.Koszul
  SimplicialDifferential TensorProduct

namespace DerivedGeometry.SimplicialModuleTuple

variable {k : Type u} [CommRing k]

/-- The map of simplicial commutative rings of a map of simplicial algebras. -/
noncomputable abbrev algebraRingMap {A B : SimplicialObject (CommAlgCat.{u} k)} (φ : A ⟶ B) :
    algebraRing A ⟶ algebraRing B :=
  Functor.whiskerRight φ (forget₂ (CommAlgCat.{u} k) CommRingCat)

section Square

variable {X X' Y Y' : SimplicialModuleTuple k} {φ : X ⟶ X'} {φ' : Y ⟶ Y'} {w : X ⟶ Y}
  {w' : X' ⟶ Y'} (hφ : ∀ n, ModuleTuple.IsLevelLift (φ.hom.app n))
  (hφ' : ∀ n, ModuleTuple.IsLevelLift (φ'.hom.app n)) (hcomm : φ ≫ w' = w ≫ φ')
  {j : Fin (X'.obj.obj (op ⦋0⦌)).index.card} {j' : Fin (Y'.obj.obj (op ⦋0⦌)).index.card}
  (hj : fibre (w'.hom.app (op ⦋0⦌)).indexHom j' = {j})
  {a : Fin (X.obj.obj (op ⦋0⦌)).index.card} {a' : Fin (Y.obj.obj (op ⦋0⦌)).index.card}
  (ha : fibre (w.hom.app (op ⦋0⦌)).indexHom a' = {a})

/-- The map of commutative rings of a map of tuples at a level. -/
noncomputable abbrev commRingMap {U V : SimplicialModuleTuple k} (h : U ⟶ V)
    (n : SimplexCategoryᵒᵖ) : U.simplicialRing.obj n ⟶ V.simplicialRing.obj n :=
  (forget₂ (CommAlgCat.{u} k) CommRingCat).map (((toSimplicialAlgebra k).map h).app n)

include hφ' in
/-- In a pushout square of rings the base change of the target is bijective. -/
theorem smulHom_restrictedHomAt_bijective_of_isPushout
    (h' : fibre (φ'.hom.app (op ⦋0⦌)).indexHom j' = {a'})
    (hpush : ∀ n, IsPushout (commRingMap w n) (commRingMap φ n) (commRingMap φ' n)
      (commRingMap w' n)) (n : SimplexCategoryᵒᵖ) :
    Function.Bijective ((smulHom (ringMap φ) (restrictedHomAt hcomm h')).app n) := by
  obtain ⟨ι, e, b, hb⟩ := ModuleTuple.exists_basis_of_fibre_eq_singleton (Y.property.2.2 n) _
    (hφ' n) (fibre_app_positionAt φ' h' n)
  exact smulHom_bijective_of_isPushout (u := ringMap w) (v := ringMap φ) (u' := ringMap w')
    (T := Y.moduleAt a') (T' := Y'.moduleAt j') (restrictedHomAt hcomm h') (f := commRingMap φ' n)
    (hpush n) e b (levelHom φ' h' n) (fun _ => rfl)
    (fun β y => MultilinearMap.extend_smul _ (fibre_app_positionAt φ' h' n) β y)
    fun i => (hb i).symm

include hφ hφ' hcomm in
/-- **At a position with one preimage, transport along a pushout of a flat map keeps total
equivalences.** -/
theorem isHomologyEquiv_of_fibre_singleton_of_flat
    (h : fibre (φ.hom.app (op ⦋0⦌)).indexHom j = {a})
    (h' : fibre (φ'.hom.app (op ⦋0⦌)).indexHom j' = {a'})
    (hflat : ∀ n, ((ringMap w).app n).hom.Flat)
    (hpush : ∀ n, IsPushout (commRingMap w n) (commRingMap φ n) (commRingMap φ' n)
      (commRingMap w' n))
    (hq : IsHomologyEquiv (X.totalDifferential a) (Y.totalDifferential a') (totalHomAt w ha)) :
    IsHomologyEquiv (X'.totalDifferential j) (Y'.totalDifferential j') (totalHomAt w' hj) := by
  rw [← isTotalQuasiIsoAt_iff w' hj, ← isTotalEquiv_homAt_iff w' hj]
  rw [← isTotalQuasiIsoAt_iff w ha, ← isTotalEquiv_homAt_iff w ha] at hq
  exact IsTotalEquiv.of_smulHom (v := ringMap φ) (differentialAt_comp_homAt φ h)
    (differential_comp_restrictedHomAt hcomm h') (homAt_square hcomm hj ha h h')
    (smulHom_homAt_bijective hφ h)
    (smulHom_restrictedHomAt_bijective_of_isPushout hφ' hcomm h' hpush)
    (IsTotalEquiv.whiskerRight_of_flat (X.isLevelwiseSemifree_moduleAt a)
      (Y.isLevelwiseSemifree_moduleAt a') hflat (differentialAt_comp_homAt w ha)
      (signAt_comp_homAt w ha) Limits.comp_zero hq)

end Square

variable {A B A' B' : SimplicialObject (CommAlgCat.{u} k)} {φ : A ⟶ B} {χ : A ⟶ A'}
  {ψ : B ⟶ B'} {φ' : A' ⟶ B'}

/-- Maps over a pushout square of algebras have a pushout square of rings at every level. -/
theorem isPushout_commRingMap {X : (base k).Fiber (singleBase A)}
    {Y : (base k).Fiber (singleBase B)} {X' : (base k).Fiber (singleBase A')}
    {Y' : (base k).Fiber (singleBase B')} {w : X.1 ⟶ Y.1} {p : X.1 ⟶ X'.1} {q : Y.1 ⟶ Y'.1}
    {w' : X'.1 ⟶ Y'.1} (hw : (base k).IsHomLift (pushBase φ) w)
    (hp : (base k).IsHomLift (pushBase χ) p) (hq : (base k).IsHomLift (pushBase ψ) q)
    (hw' : (base k).IsHomLift (pushBase φ') w') (n : SimplexCategoryᵒᵖ)
    (hpush : IsPushout ((algebraRingMap φ).app n) ((algebraRingMap χ).app n)
      ((algebraRingMap ψ).app n) ((algebraRingMap φ').app n)) :
    IsPushout (commRingMap w n) (commRingMap p n) (commRingMap q n) (commRingMap w' n) := by
  have key : ∀ {C D : SimplicialObject (CommAlgCat.{u} k)} {U : (base k).Fiber (singleBase C)}
      {V : (base k).Fiber (singleBase D)} (f : C ⟶ D) (h : U.1 ⟶ V.1),
      (base k).IsHomLift (pushBase f) h →
      commRingMap h n ≫ (forget₂ (CommAlgCat.{u} k) CommRingCat).map
          ((eqToHom (fibre_algebra V)).app n) =
        (forget₂ (CommAlgCat.{u} k) CommRingCat).map ((eqToHom (fibre_algebra U)).app n) ≫
          (algebraRingMap f).app n := by
    intro C D U V f h hh
    refine CommRingCat.hom_ext (RingHom.ext fun r => ?_)
    have hU : ∀ r, toFibreAlgebra U n (((eqToHom (fibre_algebra U)).app n).hom r) = r := fun r =>
      ConcreteCategory.congr_hom (show (eqToHom (fibre_algebra U)).app n ≫
        (eqToHom (fibre_algebra U).symm).app n = 𝟙 _ by simp) r
    have hV : ∀ r, ((eqToHom (fibre_algebra V)).app n).hom (toFibreAlgebra V n r) = r := fun r =>
      ConcreteCategory.congr_hom (show (eqToHom (fibre_algebra V).symm).app n ≫
        (eqToHom (fibre_algebra V)).app n = 𝟙 _ by simp) r
    obtain ⟨r, rfl⟩ : ∃ s, toFibreAlgebra U n s = r := ⟨_, hU r⟩
    change ((eqToHom (fibre_algebra V)).app n).hom ((h.hom.app n).algHom.hom.toAlgHom
      (toFibreAlgebra U n r)) = (f.app n).hom _
    rw [algHom_toFibreAlgebra h f hh n r, hV]
    exact congrArg (f.app n).hom (ConcreteCategory.congr_hom
      (show (eqToHom (fibre_algebra U).symm).app n ≫ (eqToHom (fibre_algebra U)).app n = 𝟙 _ by
        simp) r).symm
  let e := fun {C : SimplicialObject (CommAlgCat.{u} k)} (U : (base k).Fiber (singleBase C)) =>
    (forget₂ (CommAlgCat.{u} k) CommRingCat).mapIso ((eqToIso (fibre_algebra U)).app n)
  exact hpush.of_iso (e X).symm (e Y).symm (e X').symm (e Y').symm
    ((Iso.eq_inv_comp (e X)).2 (((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (e Y).inv) (key φ w hw).symm).trans (Category.assoc _ _ _))).trans
        ((congrArg (commRingMap w n ≫ ·) (e Y).hom_inv_id).trans (Category.comp_id _))))
    ((Iso.eq_inv_comp (e X)).2 (((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (e X').inv) (key χ p hp).symm).trans (Category.assoc _ _ _))).trans
        ((congrArg (commRingMap p n ≫ ·) (e X').hom_inv_id).trans (Category.comp_id _))))
    ((Iso.eq_inv_comp (e Y)).2 (((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (e Y').inv) (key ψ q hq).symm).trans (Category.assoc _ _ _))).trans
        ((congrArg (commRingMap q n ≫ ·) (e Y').hom_inv_id).trans (Category.comp_id _))))
    ((Iso.eq_inv_comp (e X')).2 (((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (e Y').inv) (key φ' w' hw').symm).trans (Category.assoc _ _ _))).trans
        ((congrArg (commRingMap w' n ≫ ·) (e Y').hom_inv_id).trans (Category.comp_id _))))

/-- A map over a map of algebras has a bijective map of positions. -/
theorem isIso_indexHom_of_isHomLift_pushBase {X : (base k).Fiber (singleBase A)}
    {Y : (base k).Fiber (singleBase B)} (h : X.1 ⟶ Y.1) (hh : (base k).IsHomLift (pushBase φ) h) :
    IsIso (h.hom.app (op ⦋0⦌)).indexHom := by
  have e : ((base k).map h).2 =
      eqToHom ((congrArg Prod.snd X.2).trans (congrArg Prod.snd Y.2).symm) := by
    rw [IsHomLift.fac' (base k) (pushBase φ) h]
    simp [CategoryTheory.prod_comp, eqToHom_snd]
  have : IsIso ((base k).map h).2 := e ▸ inferInstance
  exact ⟨⟨fun c => inv ((base k).map h).2 c, IsIso.hom_inv_id ((base k).map h).2,
    IsIso.inv_hom_id ((base k).map h).2⟩⟩

/-- A map over a flat map of algebras has flat maps of rings. -/
theorem flat_ringMap {X : (base k).Fiber (singleBase A)} {Y : (base k).Fiber (singleBase B)}
    {w : X.1 ⟶ Y.1} (hw : (base k).IsHomLift (pushBase φ) w) (n : SimplexCategoryᵒᵖ)
    (hflat : (φ.app n).hom.toRingHom.Flat) : ((ringMap w).app n).hom.Flat := by
  let eX : (X.1.obj.obj n).alg.obj.carrier →+* A.obj n :=
    ((eqToHom (fibre_algebra X)).app n).hom.toRingHom
  let eY : A.obj n → (X.1.obj.obj n).alg.obj.carrier := toFibreAlgebra X n
  have hX : ∀ r, eY (eX r) = r := fun r =>
    ConcreteCategory.congr_hom (show (eqToHom (fibre_algebra X)).app n ≫
      (eqToHom (fibre_algebra X).symm).app n = 𝟙 _ by simp) r
  have hbX : Function.Bijective eX :=
    ConcreteCategory.bijective_of_isIso ((eqToHom (fibre_algebra X)).app n)
  have hbY : Function.Bijective (toFibreAlgebra Y n) :=
    ConcreteCategory.bijective_of_isIso ((eqToHom (fibre_algebra Y).symm).app n)
  have h : ((ringMap w).app n).hom =
      ((toFibreAlgebra Y n).toRingHom.comp (φ.app n).hom.toRingHom).comp eX :=
    RingHom.ext fun r => (congrArg _ (hX r).symm).trans (algHom_toFibreAlgebra w φ hw n (eX r))
  rw [h]
  exact (RingHom.Flat.of_bijective hbX).comp (hflat.comp (RingHom.Flat.of_bijective hbY))

/-- **Transport along a pushout of a flat map keeps total quasi-isomorphisms.** -/
theorem isTotalQuasiIso_transport_of_flat
    (hflat : ∀ n, (φ.app n).hom.toRingHom.Flat)
    (hpush : ∀ n, IsPushout ((algebraRingMap φ).app n) ((algebraRingMap χ).app n)
      ((algebraRingMap ψ).app n) ((algebraRingMap φ').app n))
    {X : (base k).Fiber (singleBase A)} {Y : (base k).Fiber (singleBase B)}
    {X' : (base k).Fiber (singleBase A')} {Y' : (base k).Fiber (singleBase B')}
    (w : X.1 ⟶ Y.1) [(base k).IsHomLift (pushBase φ) w]
    (p : X.1 ⟶ X'.1) [(base k).IsStronglyCocartesian (pushBase χ) p]
    (q : Y.1 ⟶ Y'.1) [(base k).IsStronglyCocartesian (pushBase ψ) q]
    (w' : X'.1 ⟶ Y'.1) [(base k).IsHomLift (pushBase φ') w'] (hcomm : p ≫ w' = w ≫ q)
    (hw : IsTotalQuasiIso w) : IsTotalQuasiIso w' := by
  obtain ⟨X₁, p₁, hp₁, hp₁c⟩ := exists_levelwise_cocartesian X.1 X.2 (pushBase χ)
  obtain ⟨Y₁, q₁, hq₁, hq₁c⟩ := exists_levelwise_cocartesian Y.1 Y.2 (pushBase ψ)
  let i := Functor.IsCocartesian.codomainUniqueUpToIso (base k) (pushBase χ) p₁ p
  let j := Functor.IsCocartesian.codomainUniqueUpToIso (base k) (pushBase ψ) q₁ q
  let X₁' : (base k).Fiber (singleBase A') :=
    ⟨X₁, IsHomLift.codomain_eq (base k) (pushBase χ) p₁⟩
  let Y₁' : (base k).Fiber (singleBase B') :=
    ⟨Y₁, IsHomLift.codomain_eq (base k) (pushBase ψ) q₁⟩
  have hi : (base k).IsHomLift (𝟙 (singleBase A')) i.hom :=
    Functor.IsCocartesian.map_isHomLift (base k) (pushBase χ) p₁ p
  have hj : (base k).IsHomLift (𝟙 (singleBase B')) j.inv :=
    Functor.IsCocartesian.map_isHomLift (base k) (pushBase ψ) q q₁
  let w₁ : X₁'.1 ⟶ Y₁'.1 := i.hom ≫ w' ≫ j.inv
  have : (base k).IsHomLift (pushBase φ') (w' ≫ j.inv) :=
    IsHomLift.comp_lift_id_right (base k) (pushBase φ') w' j.inv
  have hw₁ : (base k).IsHomLift (pushBase φ') w₁ :=
    IsHomLift.comp_lift_id_left (base k) (pushBase φ') (w' ≫ j.inv) i.hom
  have hc : p₁ ≫ w₁ = w ≫ q₁ := by
    rw [show w₁ = i.hom ≫ w' ≫ j.inv from rfl, ← Category.assoc,
      show p₁ ≫ i.hom = p from Functor.IsCocartesian.fac (base k) (pushBase χ) p₁ p,
      reassoc_of% hcomm]
    exact congrArg (w ≫ ·) (Functor.IsCocartesian.fac (base k) (pushBase ψ) q q₁)
  have key : IsTotalQuasiIso w₁ := by
    refine (isTotalQuasiIso_iff_isHomologyEquiv w₁).2
      ⟨isIso_indexHom_of_isHomLift_pushBase (X := X₁') (Y := Y₁') w₁ hw₁, fun a b ha => ?_⟩
    obtain rfl := eq_onlyPosition X₁' a
    obtain rfl := eq_onlyPosition Y₁' b
    have hwl : (base k).IsHomLift (pushBase φ) w := inferInstance
    have hpl : (base k).IsHomLift (pushBase χ) p₁ := inferInstance
    have hql : (base k).IsHomLift (pushBase ψ) q₁ := inferInstance
    exact isHomologyEquiv_of_fibre_singleton_of_flat hp₁ hq₁ hc ha
      (fibre_onlyPosition w φ hwl) (fibre_onlyPosition (X := X) (Y := X₁') p₁ χ hpl)
      (fibre_onlyPosition (X := Y) (Y := Y₁') q₁ ψ hql) (fun n => flat_ringMap hwl n (hflat n))
      (fun n => isPushout_commRingMap (X' := X₁') (Y' := Y₁') hwl hpl hql hw₁ n (hpush n))
      (((isTotalQuasiIso_iff_isHomologyEquiv w).1 hw).2 _ _ _)
  have e : w' = i.inv ≫ w₁ ≫ j.hom := by simp [w₁]
  rw [e]
  exact isTotalQuasiIso_comp (isTotalQuasiIso_of_isIso i.inv)
    (isTotalQuasiIso_comp key (isTotalQuasiIso_of_isIso j.hom))

/-- The map of totalizations of a map over a map of algebras, and that of its complexes. -/
theorem totalHomAt_totalValue_flatHom {X : (base k).Fiber (singleBase A)}
    {Y : (base k).Fiber (singleBase B)} (h : X.1 ⟶ Y.1)
    (hh : (base k).IsHomLift (pushBase φ) h)
    (x : DirectSum ℕ fun p => (sumModule ((fibreComplex A).obj X)).obj (op ⦋p⦌)) :
    totalHomAt h (fibre_onlyPosition h φ hh) (totalValue X x) =
      totalValue Y (totalHom _ (sumHom (flatHom φ h hh)) x) := by
  refine DFinsupp.ext fun p => ?_
  refine (totalHom_apply _ _ _ p).trans (Eq.trans ?_ (totalValue_apply _ p).symm)
  refine Eq.trans ?_ (congrArg (valueSum Y (op ⦋p⦌)) (totalHom_apply _ _ x p)).symm
  refine Eq.trans ?_ (valueSum_flatHom φ h hh _ _).symm
  exact congrArg (levelHom h (fibre_onlyPosition h φ hh) _) (totalValue_apply x p)

/-- A map over a map of algebras is a total quasi-isomorphism when its map of complexes is. -/
theorem isTotalQuasiIso_of_flatHom {X : (base k).Fiber (singleBase A)}
    {Y : (base k).Fiber (singleBase B)} (h : X.1 ⟶ Y.1)
    (hh : (base k).IsHomLift (pushBase φ) h)
    (hq : totalQuasiIsos (algebraRing A) (flatHom φ h hh)) : IsTotalQuasiIso h := by
  refine (isTotalQuasiIso_iff_isHomologyEquiv h).2
    ⟨isIso_indexHom_of_isHomLift_pushBase h hh, fun a b ha => ?_⟩
  obtain rfl := eq_onlyPosition X a
  obtain rfl := eq_onlyPosition Y b
  exact IsHomologyEquiv.of_square (F := totalValue X) (F' := totalValue Y)
    bijective_totalValue bijective_totalValue totalValue_totalMap totalValue_totalMap
    (totalHomAt_totalValue_flatHom h hh) hq

variable (hsq : φ ≫ ψ = χ ≫ φ')

include hsq in
/-- The unit of transport after the counit of restriction lies over the square. -/
theorem isHomLift_restrictCounit_comp_pushLift (Y : (base k).Fiber (singleBase B)) :
    (base k).IsHomLift (pushBase χ ≫ pushBase φ') (restrictCounit φ Y ≫ pushLift ψ Y) := by
  have := isHomLift_restrictCounit φ Y
  rw [show pushBase χ ≫ pushBase φ' = pushBase φ ≫ pushBase ψ from
    Prod.ext hsq.symm rfl]
  infer_instance

/-- The exchange map of transport and restriction along a square of algebras. -/
noncomputable def exchangeHom (Y : (base k).Fiber (singleBase B)) :
    (pushObj χ ((restrictTuple φ).obj Y)).1 ⟶ (pushObj ψ Y).1 :=
  have := isHomLift_restrictCounit_comp_pushLift hsq Y
  Functor.IsStronglyCocartesian.map (base k) (pushBase χ) (pushLift χ ((restrictTuple φ).obj Y))
    (g := pushBase φ') rfl (restrictCounit φ Y ≫ pushLift ψ Y)

/-- The exchange map lies over the map of algebras. -/
theorem isHomLift_exchangeHom (Y : (base k).Fiber (singleBase B)) :
    (base k).IsHomLift (pushBase φ') (exchangeHom hsq Y) :=
  have := isHomLift_restrictCounit_comp_pushLift hsq Y
  Functor.IsStronglyCocartesian.map_isHomLift (base k) (pushBase χ)
    (pushLift χ ((restrictTuple φ).obj Y)) (g := pushBase φ') rfl
      (restrictCounit φ Y ≫ pushLift ψ Y)

/-- **Base change along a pushout of a flat map**: restriction followed by transport agrees with
transport followed by restriction up to total quasi-isomorphism. -/
theorem isTotalQuasiIso_exchangeHom (hflat : ∀ n, (φ.app n).hom.toRingHom.Flat)
    (hpush : ∀ n, IsPushout ((algebraRingMap φ).app n) ((algebraRingMap χ).app n)
      ((algebraRingMap ψ).app n) ((algebraRingMap φ').app n))
    (Y : (base k).Fiber (singleBase B)) : IsTotalQuasiIso (exchangeHom hsq Y) := by
  have := isHomLift_exchangeHom hsq Y
  have := isHomLift_restrictCounit φ Y
  have := isHomLift_restrictCounit_comp_pushLift hsq Y
  refine isTotalQuasiIso_transport_of_flat hflat hpush (restrictCounit φ Y)
    (pushLift χ ((restrictTuple φ).obj Y)) (pushLift ψ Y) (exchangeHom hsq Y)
    (Functor.IsStronglyCocartesian.fac (base k) (pushBase χ) _ (g := pushBase φ') rfl _) ?_
  refine isTotalQuasiIso_of_flatHom (restrictCounit φ Y) (isHomLift_restrictCounit φ Y) ?_
  rw [flatHom_restrictCounit]
  exact quasiIso_le_totalQuasiIsos _ (quasiIso_resolutionCounit _)

end DerivedGeometry.SimplicialModuleTuple
