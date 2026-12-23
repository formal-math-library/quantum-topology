import Canon.Lemmas.DerivedGeometry.FlatDescent.CopowerHomology
import Canon.Lemmas.DerivedGeometry.SmoothDescent.ProductModulesExtension
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.ExteriorFlat
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.KoszulFunctorBaseChange
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.RestrictedDiagram
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.StrictPathDiagram
import Canon.Lemmas.InfinityCat.RelativeNerveArrows

/-!
# Koszul duals over semifree models of the levels

Let a diagram of algebras map naturally, bijectively on homology, to the exterior algebras of a
bundle on a nerve along a diagram of nonempty finite sets.  The Koszul duals of an equivariant
graded module restrict to a strict diagram of modules over the semifree models of the diagram.
Along a map that is flat on scalars the models are flat when the bundle is cartesian, and the
resolved modules are derived base changes when the operators form a cartesian bundle as well.

## Main definitions and results

* `DerivedGeometry.SupportConditions.NerveModule.exterior`, `exteriorTransition`;
* `DerivedGeometry.SupportConditions.isFlatMap_semifreeResolutionMaps`;
* `DerivedGeometry.SupportConditions.EquivariantGraded.koszulDiagram`, with
  `koszulDiagram_toAlgebra`;
* `DerivedGeometry.SupportConditions.EquivariantGraded.quasiIsomorphisms_koszulDiagram`;
* `DerivedGeometry.algebraEdge_nerveToCoherent`: the edges of a strict diagram of algebras.
-/

universe u v w

open CategoryTheory Opposite Simplicial

namespace DerivedGeometry

open InfinityCat in
/-- The edges of a strict diagram of semifree algebras are those of its maps. -/
theorem algebraEdge_nerveToCoherent {k : Type u} [CommRing k] {J : Type (u + 1)} [SmallCategory J]
    (R : J ⥤ SemifreeAlgebraMaps k) {a b : J} (f : a ⟶ b) :
    (CoherentNerve.nerveToCoherent (R ⋙ algebraConstantForms k)).app (op ⦋1⦌)
        (ComposableArrows.mk₁ f) = (algebraEdge (R.map f).hom).edge :=
  congrArg (fun y => CoherentNerve.ofOrderFunctor (CoherentNerve.down.{u} 1 ⋙ y))
    (ComposableArrows.ext₁ (F := ComposableArrows.mk₁ f ⋙ R ⋙ algebraConstantForms k) rfl rfl
      ((Category.id_comp _).trans (Category.comp_id _)).symm)

namespace SupportConditions

namespace NerveModule

variable {U : FintypeCat.{0} ⥤ CommRingCat.{u}} {k : Type u} [CommRing k]
  [∀ S, Algebra k (U.obj S)]

variable (k) in
/-- The exterior algebra of a bundle on a nerve at a set, in degree one. -/
noncomputable abbrev exterior (W : NerveModule U) (S : FintypeCat.{0}) : CommDGAlgCat.{u} k :=
  letI : Module k ((eval U S).obj W) := Module.compHom _ (algebraMap k (U.obj S))
  haveI : IsScalarTower k (U.obj S) ((eval U S).obj W) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  exteriorDG k (U.obj S) ((eval U S).obj W)

variable (hk : ∀ {S T : FintypeCat.{0}} (f : S ⟶ T) (r : k),
    U.map f (algebraMap k (U.obj S) r) = algebraMap k (U.obj T) r) (W : NerveModule U)

/-- The map of exterior algebras along a map of sets. -/
noncomputable abbrev exteriorTransition {S T : FintypeCat.{0}} (f : S ⟶ T) :
    exterior k W S ⟶ exterior k W T :=
  letI : Module k ((eval U S).obj W) := Module.compHom _ (algebraMap k (U.obj S))
  haveI : IsScalarTower k (U.obj S) ((eval U S).obj W) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  letI : Module k ((eval U T).obj W) := Module.compHom _ (algebraMap k (U.obj T))
  haveI : IsScalarTower k (U.obj T) ((eval U T).obj W) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  exteriorMap (EquivariantGraded.ringMap hk f) (transition W f)
    (ModuleCat.toSemilinearAddHom_smul ((restriction U f).app W))

/-- **Along a flat map of scalars the exterior algebra of a cartesian bundle maps flatly.** -/
theorem isFlatMap_exteriorTransition (hW : IsCartesian W) {S T : FintypeCat.{0}} (f : S ⟶ T)
    (hS : Nonempty S) (hU : (U.map f).hom.Flat) :
    CommDGAlgCat.IsFlatMap (exteriorTransition hk W f) :=
  letI : Module k ((eval U S).obj W) := Module.compHom _ (algebraMap k (U.obj S))
  haveI : IsScalarTower k (U.obj S) ((eval U S).obj W) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  letI : Module k ((eval U T).obj W) := Module.compHom _ (algebraMap k (U.obj T))
  haveI : IsScalarTower k (U.obj T) ((eval U T).obj W) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  isFlatMap_exteriorMap (EquivariantGraded.ringMap hk f) (transition W f)
    (ModuleCat.toSemilinearAddHom_smul ((restriction U f).app W)) hU
    (hW.isBaseChangeMap_transition f hS)

end NerveModule

open NerveModule

variable {U : FintypeCat.{0} ⥤ CommRingCat.{u}} {k : Type u} [CommRing k] [Algebra ℚ k]
  [∀ S, Algebra k (U.obj S)]
  (hk : ∀ {S T : FintypeCat.{0}} (f : S ⟶ T) (r : k),
    U.map f (algebraMap k (U.obj S) r) = algebraMap k (U.obj T) r)
  {W : NerveModule U} {J : Type v} [Category.{w} J] {G : J ⥤ FintypeCat.{0}}
  (hG : ∀ j, Nonempty (G.obj j)) {T : J ⥤ CommDGAlgCat.{u} k}
  (θ : ∀ j, T.obj j ⟶ exterior k W (G.obj j))
  (hθ : ∀ {a b : J} (f : a ⟶ b), T.map f ≫ θ b = θ a ≫ exteriorTransition hk W (G.map f))

include hθ in
/-- The projections from the semifree models are natural. -/
theorem resolutionProj_comparison_naturality {a b : J} (f : a ⟶ b) :
    resolutionMap (T.map f) ≫ resolutionProj (T.obj b) ≫ θ b =
      (resolutionProj (T.obj a) ≫ θ a) ≫ exteriorTransition hk W (G.map f) :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ θ b) (resolutionMap_proj (T.map f))).trans
    ((Category.assoc _ _ _).trans ((congrArg (resolutionProj (T.obj a) ≫ ·) (hθ f)).trans
      (Category.assoc _ _ _).symm)))

variable (hneg : ∀ j, ∀ m : ℤ, m < 0 → ∀ a ∈ (T.obj j).obj.deg m, a = 0)
  (hqi : ∀ j, IsHomologyBijective (θ j))

include hneg hqi in
/-- The semifree models map bijectively on homology to the exterior algebras. -/
theorem isHomologyBijective_resolutionProj_comparison (j : J) :
    IsHomologyBijective (resolutionProj (T.obj j) ≫ θ j) :=
  (isHomologyBijective_resolutionProj_of_exact fun m hm a ha _ =>
    ⟨0, by rw [map_zero, hneg j m hm a ha]⟩).trans (hqi j)

include hθ hneg hqi hG in
/-- **The models are flat along a flat map of scalars.** -/
theorem isFlatMap_semifreeResolutionMaps (hW : IsCartesian W) {a b : J} (f : a ⟶ b)
    (hU : (U.map (G.map f)).hom.Flat) :
    CommDGAlgCat.IsFlatMap (resolutionMap (T.map f)) := by
  refine CommDGAlgCat.IsFlatMap.of_comp_bijective
    (isHomologyBijective_resolutionProj_comparison θ hneg hqi b) ?_
  rw [resolutionProj_comparison_naturality hk θ hθ f]
  exact (CommDGAlgCat.isFlatMap_of_isHomologyBijective
    (isHomologyBijective_resolutionProj_comparison θ hneg hqi a)).comp
      (isFlatMap_exteriorTransition hk W hW (G.map f) (hG a) hU)

namespace EquivariantGraded

variable {E : NerveModule U} (M : EquivariantGraded E) (p : Pairing W E)

/-- **The Koszul duals over the semifree models**, as a strict diagram of modules. -/
noncomputable def koszulDiagram : J ⥤ DGModulePair k :=
  DGModulePair.restrictDiagram (T ⋙ semifreeResolutionMaps k) (M.koszulFunctor hk p G hG)
    (fun j => (resolutionProj (T.obj j) ≫ θ j).hom)
    (by
      intro a b f
      exact congrArg InducedCategory.Hom.hom (resolutionProj_comparison_naturality hk θ hθ f))

/-- The diagram lies over the semifree models. -/
theorem koszulDiagram_toAlgebra :
    koszulDiagram hk hG θ hθ M p ⋙ DGModulePair.toAlgebra k = T ⋙ semifreeResolutionMaps k :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl

include hneg hqi in
/-- **The resolved Koszul duals are derived base changes** along a flat map of scalars. -/
theorem quasiIsomorphisms_koszulDiagram (hW : IsCartesian W) (hE : IsCartesian E) {a b : J}
    (f : a ⟶ b) (hU : (U.map (G.map f)).hom.Flat) :
    DGModule.quasiIsomorphisms _ (DGModule.baseChangeLift _
      ((DGModulePair.resolution k).map ((koszulDiagram hk hG θ hθ M p).map f)).map) := by
  refine DGModulePair.quasiIsomorphisms_baseChangeLift_resolution _
    (isFlatMap_semifreeResolutionMaps hk hG θ hθ hneg hqi hW f hU) fun n => ?_
  have hbij : ∀ j, Function.Bijective (CommDGAlgCat.zeroHomologyMap
      (resolutionProj (T.obj j) ≫ θ j)) := fun j =>
    CommDGAlgCat.bijective_zeroHomologyMap_of_isHomologyBijective
      (isHomologyBijective_resolutionProj_comparison θ hneg hqi j)
  let e : ∀ j, U.obj (G.obj j) ≃+*
      CommDGAlgCat.zeroHomology ((koszulDiagram hk hG θ hθ M p).obj j).alg.1 := fun j =>
    letI : Module k ((eval U (G.obj j)).obj W) :=
      Module.compHom _ (algebraMap k (U.obj (G.obj j)))
    haveI : IsScalarTower k (U.obj (G.obj j)) ((eval U (G.obj j)).obj W) :=
      IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    (exteriorZeroHomology k (U.obj (G.obj j)) ((eval U (G.obj j)).obj W)).toRingEquiv.trans
      (RingEquiv.ofBijective _ (hbij j)).symm
  let (j : J) : Module (U.obj (G.obj j)) ((koszulDiagram hk hG θ hθ M p).obj j).module.carrier :=
    (inferInstance : Module (U.obj (G.obj j)) (M.gradedAction (hG j)).Carrier)
  have key : ∀ {A : CommDGAlgCat.{u} k} (x y : CommDGAlgCat.zeroCycles A),
      CommDGAlgCat.toZeroHomology A x = CommDGAlgCat.toZeroHomology A y →
        x - y ∈ CommDGAlgCat.zeroBoundaries A := fun x y h => Ideal.Quotient.eq.1 h
  have he : ∀ j c, ∃ x : CommDGAlgCat.zeroCycles ((koszulDiagram hk hG θ hθ M p).obj j).alg.1,
      CommDGAlgCat.toZeroHomology _ x = e j c ∧
        ∀ y : ((koszulDiagram hk hG θ hθ M p).obj j).module.carrier, x.1 • y = c • y := by
    intro j c
    let : Module k ((eval U (G.obj j)).obj W) :=
      Module.compHom _ (algebraMap k (U.obj (G.obj j)))
    have : IsScalarTower k (U.obj (G.obj j)) ((eval U (G.obj j)).obj W) :=
      IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (e j c)
    refine ⟨x, hx, fun y => ?_⟩
    have h : CommDGAlgCat.toZeroHomology _
        (CommDGAlgCat.zeroCyclesMap (resolutionProj (T.obj j) ≫ θ j) x) =
          CommDGAlgCat.toZeroHomology _
            (exteriorScalars k (U.obj (G.obj j)) ((eval U (G.obj j)).obj W) c) :=
      ((CommDGAlgCat.zeroHomologyMap_toZeroHomology _ x).symm.trans
        (congrArg _ hx)).trans ((RingEquiv.ofBijective _ (hbij j)).apply_symm_apply _)
    obtain ⟨z, -, hz⟩ := key _ _ h
    have hx' : (resolutionProj (T.obj j) ≫ θ j).hom.toAlgHom x.1 =
        algebraMap (U.obj (G.obj j)) (ExteriorAlgebra _ ((eval U (G.obj j)).obj W)) c :=
      sub_eq_zero.1 hz.symm
    show ((M.gradedAction (hG j)).exteriorAction (p.app _ (hG j))).act
      ((resolutionProj (T.obj j) ≫ θ j).hom.toAlgHom x.1) y = c • y
    let y' : (M.gradedAction (hG j)).Carrier := y
    let act := ((M.gradedAction (hG j)).exteriorAction (p.app _ (hG j))).act
    exact (congrArg (fun r => act r y') hx').trans
      ((congrArg (fun F : Module.End _ (M.gradedAction (hG j)).Carrier => F y')
        (act.commutes c)).trans (Module.algebraMap_end_apply ..))
  refine DGModule.isSemilinearBaseChange_homologyMapAlong_of_flat _ _ hU (e a) (e b) (he a) (he b)
    (fun c => ?_) (M.gradedActionMap (G.map f) (hG a) (hG b)).carrierMap (fun _ => rfl)
    (M.isBaseChangeMap_gradedActionMap hE (G.map f) (hG a) (hG b)) n
  let (j : J) : Module k ((eval U (G.obj j)).obj W) :=
    Module.compHom _ (algebraMap k (U.obj (G.obj j)))
  have (j : J) : IsScalarTower k (U.obj (G.obj j)) ((eval U (G.obj j)).obj W) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  refine (hbij b).1 (Eq.trans ?_ ((RingEquiv.ofBijective _ (hbij b)).apply_symm_apply _).symm)
  refine (DFunLike.congr_fun (CommDGAlgCat.zeroHomologyMap_comp
    (resolutionMap (T.map f)) (resolutionProj (T.obj b) ≫ θ b)) (e a c)).symm.trans
      ?_
  rw [resolutionProj_comparison_naturality hk θ hθ f, CommDGAlgCat.zeroHomologyMap_comp]
  exact (congrArg _ ((RingEquiv.ofBijective _ (hbij a)).apply_symm_apply _)).trans
    (zeroHomologyMap_exteriorMap _ _ _ c)

end EquivariantGraded

end SupportConditions

end DerivedGeometry
