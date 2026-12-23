import Canon.Lemmas.DerivedGeometry.SupportConditions.EquivariantGraded
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.FunctorialKoszulMap

/-!
# The Koszul duals of an equivariant graded module

An equivariant graded module over a bundle on a nerve, with a second bundle paired with the first,
gives a functor from nonempty finite sets to dg modules over the exterior algebras of the second
bundle.

## Main definitions

* `DerivedGeometry.SupportConditions.NerveModule.Pairing`: pairings of bundles.
* `DerivedGeometry.SupportConditions.EquivariantGraded.gradedAction`: the operators at a set.
* `DerivedGeometry.SupportConditions.EquivariantGraded.koszulFunctor`: the functor.
-/

universe w v u

open CategoryTheory DirectSum Opposite

namespace DerivedGeometry.SupportConditions

namespace NerveModule

variable {U : FintypeCat.{0} ⥤ CommRingCat.{u}}

theorem transition_id_apply (M : NerveModule U) (S : FintypeCat.{0}) (x : (eval U S).obj M) :
    transition M (𝟙 S) x = x :=
  DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom (M.presheaf.map_id (op (op S)))) x

theorem transition_comp_apply (M : NerveModule U) {S T R : FintypeCat.{0}} (f : S ⟶ T)
    (g : T ⟶ R) (x : (eval U S).obj M) :
    transition M (f ≫ g) x = transition M g (transition M f x) :=
  DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom (M.presheaf.map_comp f.op.op g.op.op)) x

/-- The transition map, semilinear over the map of rings. -/
noncomputable def transitionMap (M : NerveModule U) {S T : FintypeCat.{0}} (f : S ⟶ T) :
    (eval U S).obj M →ₛₗ[(U.map f).hom] (eval U T).obj M where
  toFun := transition M f
  map_add' := map_add _
  map_smul' := ModuleCat.toSemilinearAddHom_smul ((restriction U f).app M)

/-- A pairing of two modules over the nerve, natural at the nonempty sets. -/
structure Pairing (W E : NerveModule U) where
  /-- The forms. -/
  app : ∀ S : FintypeCat.{0}, Nonempty S →
    (eval U S).obj W →ₗ[U.obj S] Module.Dual (U.obj S) ((eval U S).obj E)
  app_transition : ∀ {S T : FintypeCat.{0}} (f : S ⟶ T) (hS : Nonempty S) (hT : Nonempty T)
    (x : (eval U S).obj W) (e : (eval U S).obj E),
    app T hT (transition W f x) (transition E f e) = U.map f (app S hS x e)

end NerveModule

namespace EquivariantGraded

open NerveModule

variable {U : FintypeCat.{0} ⥤ CommRingCat.{u}} {E W : NerveModule U} (M : EquivariantGraded E)

/-- The graded module with operators at a nonempty set. -/
noncomputable def gradedAction {S : FintypeCat.{0}} (hS : Nonempty S) :
    GradedAction (U.obj S) ((eval U S).obj E) where
  obj m := (eval U S).obj (M.piece m)
  act m := M.act m S hS
  act_comm m := M.act_comm m S hS

/-- The map of graded modules along a map of sets. -/
noncomputable def gradedActionMap {S T : FintypeCat.{0}} (f : S ⟶ T) (hS : Nonempty S)
    (hT : Nonempty T) : GradedAction.Hom (M.gradedAction hS) (M.gradedAction hT) (U.map f).hom
      (transitionMap E f) where
  app m := transitionMap (M.piece m) f
  app_act m e v := M.act_transition m f hS hT e v

variable {k : Type u} [CommRing k] [∀ S, Algebra k (U.obj S)]
  (hk : ∀ {S T : FintypeCat.{0}} (f : S ⟶ T) (r : k),
    U.map f (algebraMap k (U.obj S) r) = algebraMap k (U.obj T) r)
  (p : Pairing W E)

/-- The map of rings as one of algebras over the ground ring. -/
noncomputable def ringMap {S T : FintypeCat.{0}} (f : S ⟶ T) : U.obj S →ₐ[k] U.obj T :=
  { (U.map f).hom with commutes' := hk f }

variable (k) in
/-- **The dg module at a nonempty set**: the Koszul dual over the exterior algebra. -/
noncomputable def koszulObj {S : FintypeCat.{0}} (hS : Nonempty S) : DGModuleOver.{u} k :=
  letI : Module k ((eval U S).obj W) := Module.compHom _ (algebraMap k (U.obj S))
  haveI : IsScalarTower k (U.obj S) ((eval U S).obj W) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  ⟨(exteriorDG k (U.obj S) ((eval U S).obj W)).obj,
    (M.gradedAction hS).koszulDual (p.app S hS) k⟩

/-- The map of dg modules along a map of nonempty sets. -/
noncomputable def koszulObjMap {S T : FintypeCat.{0}} (f : S ⟶ T) (hS : Nonempty S)
    (hT : Nonempty T) : M.koszulObj k p hS ⟶ M.koszulObj k p hT :=
  letI : Module k ((eval U S).obj W) := Module.compHom _ (algebraMap k (U.obj S))
  haveI : IsScalarTower k (U.obj S) ((eval U S).obj W) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  letI : Module k ((eval U T).obj W) := Module.compHom _ (algebraMap k (U.obj T))
  haveI : IsScalarTower k (U.obj T) ((eval U T).obj W) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  GradedAction.Hom.koszulMap (g := ringMap hk f) (M.gradedActionMap f hS hT)
    (transition W f) (ModuleCat.toSemilinearAddHom_smul ((restriction U f).app W))
    (fun x e => p.app_transition f hS hT x e)

/-- The map along a map of nonempty sets on elements. -/
theorem koszulObjMap_apply {S T : FintypeCat.{0}} (f : S ⟶ T) (hS : Nonempty S) (hT : Nonempty T)
    (y : (M.gradedAction hS).Carrier) :
    (M.koszulObjMap hk p f hS hT).apply y = (M.gradedActionMap f hS hT).carrierMap y :=
  rfl

variable {J : Type v} [Category.{w} J] (G : J ⥤ FintypeCat.{0}) (hG : ∀ j, Nonempty (G.obj j))

/-- **The Koszul duals along a diagram of nonempty finite sets.** -/
noncomputable def koszulFunctor : J ⥤ DGModuleOver.{u} k where
  obj j := M.koszulObj k p (hG j)
  map f := M.koszulObjMap hk p (G.map f) (hG _) (hG _)
  map_id j := by
    let : Module k ((eval U (G.obj j)).obj W) :=
      Module.compHom _ (algebraMap k (U.obj (G.obj j)))
    have : IsScalarTower k (U.obj (G.obj j)) ((eval U (G.obj j)).obj W) :=
      IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    exact GradedAction.Hom.koszulMap_id _ _ _ _
      (fun c => by
        change U.map (G.map (𝟙 j)) c = c
        rw [G.map_id, U.map_id]
        rfl)
      (fun z => by rw [G.map_id]; exact transition_id_apply W _ z)
      (fun e => by
        change transition E (G.map (𝟙 j)) e = e
        rw [G.map_id]
        exact transition_id_apply E _ e)
      (fun m y => by
        change transition (M.piece m) (G.map (𝟙 j)) y = y
        rw [G.map_id]
        exact transition_id_apply (M.piece m) _ y)
  map_comp {a b c} f g := by
    let (j : J) : Module k ((eval U (G.obj j)).obj W) :=
      Module.compHom _ (algebraMap k (U.obj (G.obj j)))
    have (j : J) : IsScalarTower k (U.obj (G.obj j)) ((eval U (G.obj j)).obj W) :=
      IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    exact (GradedAction.Hom.koszulMap_comp _ _ _ _ _ _ _ _ _ _ _ _
      (fun x => by
        change U.map (G.map (f ≫ g)) x = U.map (G.map g) (U.map (G.map f) x)
        rw [G.map_comp, U.map_comp]
        rfl)
      (fun z => by rw [G.map_comp]; exact transition_comp_apply W _ _ z)
      (fun e => by
        change transition E (G.map (f ≫ g)) e = transition E (G.map g) (transition E (G.map f) e)
        rw [G.map_comp]
        exact transition_comp_apply E _ _ e)
      (fun m y => by
        change transition (M.piece m) (G.map (f ≫ g)) y =
          transition (M.piece m) (G.map g) (transition (M.piece m) (G.map f) y)
        rw [G.map_comp]
        exact transition_comp_apply (M.piece m) _ _ y)).symm

end EquivariantGraded

end DerivedGeometry.SupportConditions
