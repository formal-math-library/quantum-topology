import Canon.Lemmas.DerivedGeometry.FlatDescent.ComplexBaseChange
import Canon.Lemmas.DerivedGeometry.FlatDescent.SemilinearBaseChange
import Canon.Lemmas.DerivedGeometry.SmoothDescent.HeartSystems
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.LevelNerve
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.SmoothLevels
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.KoszulFunctorBaseChange

/-!
# Cartesian modules over a level nerve as systems along the injections

A cartesian module over the nerve of rings of algebras on nonempty finite sets is extended along
every map out of a nonempty set.  Along the injections it is thus a system of modules with base
changes as transition maps, functorially, and with finite values where its values are finitely
presented.

## Main definitions and results

* `DerivedGeometry.SupportConditions.levelSystems`: the systems, as a functor.
* `DerivedGeometry.SupportConditions.finite_levelSystems`: finite values.
-/

universe w v u

open CategoryTheory Opposite
open DerivedGeometry.tuplePower (Index InjectiveIndex SmallIndex injectiveMaps)

noncomputable section

namespace DerivedGeometry.SupportConditions

open NerveModule (eval transition restriction IsCartesian)

variable {k : Type u} [CommRing k] {r : SmallIndex.{u} ⥤ CommAlgCat.{u} k}

/-- The finite set of an index. -/
abbrev levelSet (d : InjectiveIndex.{u}) : Index :=
  AsSmall.down.obj d.obj

/-- The map of finite sets of a map of indices. -/
abbrev levelSetHom {a b : InjectiveIndex.{u}} (θ : a ⟶ b) : (levelSet a).1 ⟶ (levelSet b).1 :=
  (AsSmall.down.map θ.hom).hom

/-- The algebra at an index acts through the nerve of rings at its set. -/
def levelScalar (r : SmallIndex.{u} ⥤ CommAlgCat.{u} k) (d : InjectiveIndex.{u}) :
    r.obj d.obj →+* (levelNerve (AsSmall.up ⋙ r)).obj (levelSet d).1 :=
  (levelNerveIso (AsSmall.up ⋙ r) (levelSet d)).inv.hom

/-- The identification is natural. -/
theorem levelScalar_map {a b : InjectiveIndex.{u}} (θ : a ⟶ b) (c : r.obj a.obj) :
    (levelNerve (AsSmall.up ⋙ r)).map (levelSetHom θ) (levelScalar r a c) =
      levelScalar r b ((r.map θ.hom).hom c) := by
  rw [levelScalar, levelScalar, levelNerve_map (AsSmall.up ⋙ r) (AsSmall.down.map θ.hom)]
  exact congrArg (fun z => (levelNerveIso (AsSmall.up ⋙ r) (levelSet b)).inv
    ((forget₂ (CommAlgCat.{u} k) CommRingCat).map (r.map θ.hom) z))
      ((levelNerveIso (AsSmall.up ⋙ r) (levelSet a)).inv_hom_id_apply c)

/-- The values of a module along the injections, over the algebras. -/
abbrev levelSystemObj (M : NerveModule (levelNerve (AsSmall.up ⋙ r))) (d : InjectiveIndex.{u}) :
    ModuleCat.{u} ((wideSubcategoryInclusion injectiveMaps.{u} ⋙ r).obj d) :=
  (ModuleCat.restrictScalars (levelScalar r d)).obj ((eval _ (levelSet d).1).obj M)

/-- The transition maps, over the maps of algebras. -/
def levelSystemMap (M : NerveModule (levelNerve (AsSmall.up ⋙ r))) {a b : InjectiveIndex.{u}}
    (θ : a ⟶ b) :
    levelSystemObj M a →ₛₗ[ringTransition (wideSubcategoryInclusion injectiveMaps.{u} ⋙ r) θ]
      levelSystemObj M b where
  toFun := transition M (levelSetHom θ)
  map_add' := map_add (transition M (levelSetHom θ))
  map_smul' c x := (ModuleCat.toSemilinearAddHom_smul ((restriction _ (levelSetHom θ)).app M)
    (levelScalar r a c) x).trans
      (congrArg (fun z : (levelNerve (AsSmall.up ⋙ r)).obj (levelSet b).1 =>
        z • (transition M (levelSetHom θ) x : (eval _ (levelSet b).1).obj M))
          (levelScalar_map θ c))

/-- The transition maps of a cartesian module are base changes. -/
theorem isSemilinearBaseChange_levelSystemMap {M : NerveModule (levelNerve (AsSmall.up ⋙ r))}
    (hM : IsCartesian M) {a b : InjectiveIndex.{u}} (θ : a ⟶ b) :
    (levelSystemMap M θ).IsSemilinearBaseChange := by
  have h := (RingHom.IsBaseChangeMap.isSemilinearBaseChange
    (g := NerveModule.transitionMap M (levelSetHom θ))
    (hM.isBaseChangeMap_transition (levelSetHom θ) (levelSet a).2))
  have hinv : ∀ (d : InjectiveIndex.{u}) c, levelScalar r d
      ((levelNerveIso (AsSmall.up ⋙ r) (levelSet d)).hom c) = c := fun d c =>
    (levelNerveIso (AsSmall.up ⋙ r) (levelSet d)).hom_inv_id_apply c
  refine h.of_equiv (levelSystemMap M θ)
    (levelNerveIso (AsSmall.up ⋙ r) (levelSet a)).hom.hom
    (levelNerveIso (AsSmall.up ⋙ r) (levelSet b)).hom.hom (AddMonoidHom.id _)
    (AddMonoidHom.id _) (fun c => ⟨levelScalar r b c,
      (levelNerveIso (AsSmall.up ⋙ r) (levelSet b)).inv_hom_id_apply c⟩)
    Function.surjective_id Function.bijective_id (fun c => ?_) (fun c m => ?_) (fun c m => ?_)
    fun _ => rfl
  · rw [levelNerve_map (AsSmall.up ⋙ r) (AsSmall.down.map θ.hom)]
    exact (levelNerveIso (AsSmall.up ⋙ r) (levelSet b)).inv_hom_id_apply _
  · exact congrArg (fun z : (levelNerve (AsSmall.up ⋙ r)).obj (levelSet a).1 =>
      z • (m : (eval _ (levelSet a).1).obj M)) (hinv a c).symm
  · exact congrArg (fun z : (levelNerve (AsSmall.up ⋙ r)).obj (levelSet b).1 =>
      z • (m : (eval _ (levelSet b).1).obj M)) (hinv b c).symm

/-- The system of a cartesian module along the injections. -/
def levelSystem {M : NerveModule (levelNerve (AsSmall.up ⋙ r))} (hM : IsCartesian M) :
    BaseChangeSystem (wideSubcategoryInclusion injectiveMaps.{u} ⋙ r) where
  obj := levelSystemObj M
  map := levelSystemMap M
  map_id a x := NerveModule.transition_id_apply M (levelSet a).1 x
  map_comp θ θ' x := NerveModule.transition_comp_apply M (levelSetHom θ) (levelSetHom θ') x
  isBaseChange := isSemilinearBaseChange_levelSystemMap hM

/-- **The systems of cartesian modules**, functorially. -/
def levelSystems {I : Type w} [Category.{v} I] (V : I ⥤ NerveModule (levelNerve (AsSmall.up ⋙ r)))
    (hV : ∀ a, IsCartesian (V.obj a)) :
    I ⥤ BaseChangeSystem (wideSubcategoryInclusion injectiveMaps.{u} ⋙ r) where
  obj a := levelSystem (hV a)
  map h :=
    { app := fun d => (ModuleCat.restrictScalars (levelScalar r d)).map
        ((eval _ (levelSet d).1).map (V.map h))
      comm := fun θ x => DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom
        (((NerveModule.underlying (levelNerve (AsSmall.up ⋙ r))).map
          (V.map h)).naturality (levelSetHom θ))) x }
  map_id a := BaseChangeSystem.Hom.ext (funext fun d => by
    simp only [CategoryTheory.Functor.map_id]
    rfl)
  map_comp h h' := BaseChangeSystem.Hom.ext (funext fun d => by
    simp only [CategoryTheory.Functor.map_comp]
    rfl)

/-- The values of the systems are finite when those of the modules are finitely presented. -/
theorem finite_levelSystems {I : Type w} [Category.{v} I]
    (V : I ⥤ NerveModule (levelNerve (AsSmall.up ⋙ r))) (hV : ∀ a, IsCartesian (V.obj a))
    (a : I) (d : InjectiveIndex.{u})
    [Module.FinitePresentation ((levelNerve (AsSmall.up ⋙ r)).obj (levelSet d).1)
      ((eval _ (levelSet d).1).obj (V.obj a))] :
    Module.Finite ((wideSubcategoryInclusion injectiveMaps.{u} ⋙ r).obj d)
      (((levelSystems V hV).obj a).obj d) := by
  let σ : (levelNerve (AsSmall.up ⋙ r)).obj (levelSet d).1 →+*
      (wideSubcategoryInclusion injectiveMaps.{u} ⋙ r).obj d :=
    (levelNerveIso (AsSmall.up ⋙ r) (levelSet d)).hom.hom
  have : RingHomSurjective σ := ⟨fun c => ⟨levelScalar r d c,
    (levelNerveIso (AsSmall.up ⋙ r) (levelSet d)).inv_hom_id_apply c⟩⟩
  let f : (eval _ (levelSet d).1).obj (V.obj a) →ₛₗ[σ] ((levelSystems V hV).obj a).obj d :=
    { toFun := fun x => x
      map_add' := fun _ _ => rfl
      map_smul' := fun c x => congrArg
        (fun z : (levelNerve (AsSmall.up ⋙ r)).obj (levelSet d).1 =>
          z • (x : (eval _ (levelSet d).1).obj (V.obj a)))
        ((levelNerveIso (AsSmall.up ⋙ r) (levelSet d)).hom_inv_id_apply c).symm }
  exact Module.Finite.of_surjective f fun x => ⟨x, rfl⟩

end DerivedGeometry.SupportConditions

end
