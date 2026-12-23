import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.LevelNerve
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.LevelSection
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.LevelBaseChange
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.LevelDescent
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.LevelModules

/-!
# The conormal bundle of levels

The classical fibres of levels indexed by nonempty finite sets make a nerve of rings, and their
conormal modules a bundle on it.  The exterior algebras of the levels are those of this bundle,
naturally, and the bundle is cartesian when along the maps from the one-point set the middle
algebras map flatly and the kernels of the retractions generate.

## Main definitions and results

* `DerivedGeometry.SupportConditions.fibreDiagram`, `fibreNerve`: the classical fibres.
* `DerivedGeometry.SupportConditions.conormalBundle`: the bundle.
* `DerivedGeometry.SupportConditions.levelComparison`, with `levelComparison_naturality` and
  `isHomologyBijective_levelComparison`.
* `DerivedGeometry.SupportConditions.isCartesian_conormalBundle`.
-/

universe u

open CategoryTheory FintypeCat Opposite
open DerivedGeometry.tuplePower (Index SmallIndex singleton)

noncomputable section

namespace DerivedGeometry.SupportConditions

namespace NerveModule

variable {U : FintypeCat.{0} ⥤ CommRingCat.{u}}

/-- A module whose transition maps from the points are base changes is cartesian. -/
theorem isCartesian_of_isBaseChangeMap (M : NerveModule U)
    (h : ∀ (S : FintypeCat.{0}) (s : S),
      (U.map (vertex s)).hom.IsBaseChangeMap (transition M (vertex s))) :
    IsCartesian M := by
  intro S s
  rw [ConcreteCategory.isIso_iff_bijective]
  refine (ModuleCat.isBaseChangeMap_tmul (U.map (vertex s)).hom _).bijective_of_comp (h S s)
    ((baseChange U (vertex s)).app M).hom fun x => ?_
  exact (ModuleCat.liftAddHom_tmul ((restriction U (vertex s)).app M) 1 x).trans (one_smul _ _)

end NerveModule

section Bundle

variable {k : Type u} [CommRing k] {FA FB FC : SmallIndex.{u} ⥤ CommAlgCat.{u} k}
  (ε : FB ⟶ FA) (γ : FB ⟶ FC)

/-- The classical fibres of the levels. -/
def fibreDiagram : Index ⥤ CommAlgCat.{u} k where
  obj S := CommAlgCat.of k
    (ClassicalFibre (ε.app (AsSmall.up.obj S)).hom (γ.app (AsSmall.up.obj S)).hom)
  map φ := CommAlgCat.ofHom (ClassicalFibre.map (naturality_apply ε (AsSmall.up.map φ))
    (naturality_apply γ (AsSmall.up.map φ)))
  map_id S := by
    refine CommAlgCat.hom_ext (AlgHom.ext fun c => ?_)
    exact ClassicalFibre.map_eq_id (naturality_apply ε (AsSmall.up.map (𝟙 S)))
      (naturality_apply γ (AsSmall.up.map (𝟙 S)))
      (fun c => congrArg (fun m : FC.obj (AsSmall.up.obj S) ⟶ FC.obj _ => m.hom c)
        (FC.map_id (AsSmall.up.obj S))) c
  map_comp {S T R} φ ψ := by
    refine CommAlgCat.hom_ext (AlgHom.ext fun c => ?_)
    exact ClassicalFibre.map_comp_apply (naturality_apply ε (AsSmall.up.map φ))
      (naturality_apply γ (AsSmall.up.map φ)) (naturality_apply ε (AsSmall.up.map ψ))
      (naturality_apply γ (AsSmall.up.map ψ)) (naturality_apply ε (AsSmall.up.map (φ ≫ ψ)))
      (naturality_apply γ (AsSmall.up.map (φ ≫ ψ)))
      (fun c => congrArg (fun m : FC.obj (AsSmall.up.obj S) ⟶ FC.obj (AsSmall.up.obj R) => m.hom c)
        (FC.map_comp (AsSmall.up.map φ) (AsSmall.up.map ψ))) c

/-- The nerve of the classical fibres. -/
abbrev fibreNerve : FintypeCat.{0} ⥤ CommRingCat.{u} :=
  levelNerve (fibreDiagram ε γ)

/-- The structure maps of the nerve. -/
instance fibreNerveAlgebra (S : FintypeCat.{0}) : Algebra k ((fibreNerve ε γ).obj S) :=
  inferInstanceAs (Algebra k (levelObj (fibreDiagram ε γ) S))

/-- The transition maps of the nerve commute with the structure maps. -/
theorem fibreNerve_map_algebraMap {S T : FintypeCat.{0}} (φ : S ⟶ T) (r : k) :
    (fibreNerve ε γ).map φ (algebraMap k ((fibreNerve ε γ).obj S) r) =
      algebraMap k ((fibreNerve ε γ).obj T) r :=
  levelNerve_map_algebraMap _ φ r

variable (S T R : FintypeCat.{0})

/-- The ring of the nerve at a nonempty set, in the classical fibre. -/
def fibreValue (h : Nonempty S) : (fibreNerve ε γ).obj S →ₐ[k]
    ClassicalFibre (ε.app (AsSmall.up.obj ⟨S, h⟩)).hom (γ.app (AsSmall.up.obj ⟨S, h⟩)).hom :=
  (levelObjIso (fibreDiagram ε γ) S h).hom.hom

/-- The values of the bundle: the conormal module at a nonempty set, nothing at the empty one. -/
abbrev BundleValue : Type u :=
  ∀ h : PLift (Nonempty S),
    Conormal (ε.app (AsSmall.up.obj ⟨S, h.down⟩)).hom (γ.app (AsSmall.up.obj ⟨S, h.down⟩)).hom

/-- The scalars act through the classical fibre. -/
instance bundleValueModule : Module ((fibreNerve ε γ).obj S) (BundleValue ε γ S) :=
  @Pi.module (PLift (Nonempty S)) _ _ _ _ fun h =>
    Module.compHom _ (fibreValue ε γ S h.down).toRingHom

theorem bundleValue_smul (c : (fibreNerve ε γ).obj S) (x : BundleValue ε γ S) (h : Nonempty S) :
    (c • x) ⟨h⟩ = fibreValue ε γ S h c • x ⟨h⟩ :=
  rfl

variable {S T R}

theorem fibreValue_map (φ : S ⟶ T) (hS : Nonempty S) (hT : Nonempty T)
    (r : (fibreNerve ε γ).obj S) :
    fibreValue ε γ T hT ((fibreNerve ε γ).map φ r) =
      ClassicalFibre.map (naturality_apply ε (AsSmall.up.map
          (ObjectProperty.homMk φ : (⟨S, hS⟩ : Index) ⟶ ⟨T, hT⟩)))
        (naturality_apply γ (AsSmall.up.map
          (ObjectProperty.homMk φ : (⟨S, hS⟩ : Index) ⟶ ⟨T, hT⟩))) (fibreValue ε γ S hS r) :=
  (congrArg (fibreValue ε γ T hT) (RingHom.congr_fun (congrArg CommRingCat.Hom.hom
    (levelNerve_map (fibreDiagram ε γ) (S := ⟨S, hS⟩) (T := ⟨T, hT⟩) (ObjectProperty.homMk φ)))
      r)).trans (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom
        (levelObjIso (fibreDiagram ε γ) T hT).inv_hom_id) _)

open Classical in
/-- The transition maps on values. -/
def bundleMap (φ : S ⟶ T) : BundleValue ε γ S →+ BundleValue ε γ T where
  toFun x hT :=
    if hS : Nonempty S then
      conormalMap (naturality_apply ε (AsSmall.up.map
          (ObjectProperty.homMk φ : (⟨S, hS⟩ : Index) ⟶ ⟨T, hT.down⟩)))
        (naturality_apply γ (AsSmall.up.map
          (ObjectProperty.homMk φ : (⟨S, hS⟩ : Index) ⟶ ⟨T, hT.down⟩))) (x ⟨hS⟩)
    else 0
  map_zero' := funext fun hT => by
    dsimp only [Pi.zero_apply]
    split_ifs <;> simp
  map_add' x y := funext fun hT => by
    dsimp only [Pi.add_apply]
    split_ifs <;> simp

theorem bundleMap_apply (φ : S ⟶ T) (x : BundleValue ε γ S) (hS : Nonempty S) (hT : Nonempty T) :
    bundleMap ε γ φ x ⟨hT⟩ = conormalMap (naturality_apply ε (AsSmall.up.map
        (ObjectProperty.homMk φ : (⟨S, hS⟩ : Index) ⟶ ⟨T, hT⟩)))
      (naturality_apply γ (AsSmall.up.map
        (ObjectProperty.homMk φ : (⟨S, hS⟩ : Index) ⟶ ⟨T, hT⟩))) (x ⟨hS⟩) :=
  dif_pos hS

theorem bundleMap_of_not_nonempty (φ : S ⟶ T) (x : BundleValue ε γ S) (hS : ¬Nonempty S)
    (hT : Nonempty T) : bundleMap ε γ φ x ⟨hT⟩ = 0 :=
  dif_neg hS

/-- The transition maps are semilinear. -/
theorem bundleMap_smul (φ : S ⟶ T) (r : (fibreNerve ε γ).obj S) (z : BundleValue ε γ S) :
    bundleMap ε γ φ (r • z) = (fibreNerve ε γ).map φ r • bundleMap ε γ φ z :=
  funext fun ⟨hT⟩ => by
    rw [bundleValue_smul]
    by_cases hS : Nonempty S
    · rw [bundleMap_apply ε γ φ (r • z) hS hT, bundleMap_apply ε γ φ z hS hT,
        bundleValue_smul, conormalMap_smul]
      exact congrArg (· • _) (fibreValue_map ε γ φ hS hT r).symm
    · rw [bundleMap_of_not_nonempty ε γ φ (r • z) hS hT,
        bundleMap_of_not_nonempty ε γ φ z hS hT, smul_zero]

/-- The values as a functor to abelian groups. -/
def bundleFunctor : FintypeCat.{0} ⥤ AddCommGrpCat.{u} where
  obj S := AddCommGrpCat.of (BundleValue ε γ S)
  map φ := AddCommGrpCat.ofHom (bundleMap ε γ φ)
  map_id S := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x => funext fun ⟨hS⟩ => by
    refine (bundleMap_apply ε γ (𝟙 S) x hS hS).trans (conormalMap_eq_id _ _ (fun b => ?_)
      (fun c => ?_) _)
    · exact congrArg (fun m : FB.obj _ ⟶ FB.obj _ => m.hom b) (FB.map_id _)
    · exact congrArg (fun m : FC.obj _ ⟶ FC.obj _ => m.hom c) (FC.map_id _))
  map_comp {S T R} φ ψ := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x => funext fun ⟨hR⟩ => by
    show bundleMap ε γ (φ ≫ ψ) x ⟨hR⟩ = bundleMap ε γ ψ (bundleMap ε γ φ x) ⟨hR⟩
    by_cases hS : Nonempty S
    · rw [bundleMap_apply ε γ (φ ≫ ψ) x hS hR, bundleMap_apply ε γ ψ _ (hS.map φ) hR,
        bundleMap_apply ε γ φ x hS (hS.map φ)]
      refine conormalMap_comp_apply _ _ _ _ _ _ (fun b => ?_) (fun c => ?_) _
      · exact congrArg (fun m : FB.obj _ ⟶ FB.obj _ => m.hom b) (FB.map_comp
          (AsSmall.up.map (ObjectProperty.homMk φ : (⟨S, hS⟩ : Index) ⟶ ⟨T, hS.map φ⟩))
          (AsSmall.up.map (ObjectProperty.homMk ψ : (⟨T, hS.map φ⟩ : Index) ⟶ ⟨R, hR⟩)))
      · exact congrArg (fun m : FC.obj _ ⟶ FC.obj _ => m.hom c) (FC.map_comp
          (AsSmall.up.map (ObjectProperty.homMk φ : (⟨S, hS⟩ : Index) ⟶ ⟨T, hS.map φ⟩))
          (AsSmall.up.map (ObjectProperty.homMk ψ : (⟨T, hS.map φ⟩ : Index) ⟶ ⟨R, hR⟩)))
    · rw [bundleMap_of_not_nonempty ε γ (φ ≫ ψ) x hS hR]
      by_cases hT : Nonempty T
      · rw [bundleMap_apply ε γ ψ _ hT hR, bundleMap_of_not_nonempty ε γ φ x hS hT, map_zero]
      · rw [bundleMap_of_not_nonempty ε γ ψ _ hT hR])

/-- **The conormal modules, as a bundle on the nerve of the classical fibres.** -/
def conormalBundle : NerveModule (fibreNerve ε γ) :=
  @PresheafOfModules.ofPresheaf FintypeCat.{0}ᵒᵖ _
    (ringPresheaf (fibreNerve ε γ) ⋙ forget₂ CommRingCat RingCat)
    (unopUnop _ ⋙ bundleFunctor ε γ)
    (fun X => inferInstanceAs (Module ((fibreNerve ε γ).obj X.unop.unop)
      (BundleValue ε γ X.unop.unop)))
    (fun _ _ f r z => bundleMap_smul ε γ f.unop.unop r z)

/-- The classical fibre of a level, in the nerve. -/
def fibreScalars (j : SmallIndex.{u}) :
    ClassicalFibre (ε.app j).hom (γ.app j).hom →ₐ[k]
      (fibreNerve ε γ).obj (AsSmall.down.obj j).1 :=
  (levelObjIso (fibreDiagram ε γ) (AsSmall.down.obj j).1 (AsSmall.down.obj j).2).inv.hom

/-- The conormal module of a level, in the bundle. -/
def bundleEquiv (j : SmallIndex.{u}) :
    Conormal (ε.app j).hom (γ.app j).hom ≃+
      (NerveModule.eval (fibreNerve ε γ) (AsSmall.down.obj j).1).obj (conormalBundle ε γ) where
  toFun y := (fun _ => y : BundleValue ε γ (AsSmall.down.obj j).1)
  invFun x := (x : BundleValue ε γ (AsSmall.down.obj j).1) ⟨(AsSmall.down.obj j).2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

theorem fibreValue_fibreScalars (j : SmallIndex.{u}) (h : Nonempty (AsSmall.down.obj j).1)
    (c : ClassicalFibre (ε.app j).hom (γ.app j).hom) :
    fibreValue ε γ (AsSmall.down.obj j).1 h (fibreScalars ε γ j c) = c :=
  DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom
    (levelObjIso (fibreDiagram ε γ) (AsSmall.down.obj j).1 h).inv_hom_id) c

theorem bundleEquiv_smul (j : SmallIndex.{u}) (c : ClassicalFibre (ε.app j).hom (γ.app j).hom)
    (y : Conormal (ε.app j).hom (γ.app j).hom) :
    bundleEquiv ε γ j (c • y) = fibreScalars ε γ j c • bundleEquiv ε γ j y :=
  funext fun ⟨h⟩ => (congrArg (fun c' : ClassicalFibre (ε.app j).hom (γ.app j).hom => c' • y)
    (fibreValue_fibreScalars ε γ j h c)).symm

theorem bundleEquiv_transition {i j : SmallIndex.{u}} (φ : i ⟶ j)
    (y : Conormal (ε.app i).hom (γ.app i).hom) :
    NerveModule.transition (conormalBundle ε γ) (AsSmall.down.map φ).hom (bundleEquiv ε γ i y) =
      bundleEquiv ε γ j (conormalMap (naturality_apply ε φ) (naturality_apply γ φ) y) :=
  funext fun ⟨h⟩ => bundleMap_apply ε γ _ _ (AsSmall.down.obj i).2 h

theorem fibreScalars_map {i j : SmallIndex.{u}} (φ : i ⟶ j)
    (c : ClassicalFibre (ε.app i).hom (γ.app i).hom) :
    (fibreNerve ε γ).map (AsSmall.down.map φ).hom (fibreScalars ε γ i c) =
      fibreScalars ε γ j (ClassicalFibre.map (naturality_apply ε φ) (naturality_apply γ φ) c) := by
  refine (RingHom.congr_fun (congrArg CommRingCat.Hom.hom
    (levelNerve_map (fibreDiagram ε γ) (AsSmall.down.map φ))) _).trans
      (congrArg (fibreScalars ε γ j) ?_)
  exact congrArg ((fibreDiagram ε γ).map (AsSmall.down.map φ)).hom
    (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom
      (levelObjIso (fibreDiagram ε γ) _ (AsSmall.down.obj i).2).inv_hom_id) c)

/-- The exterior algebra of a level is that of the bundle at the set of the level. -/
def levelComparison (j : SmallIndex.{u}) :
    (levelDiagram ε γ).obj j ⟶
      NerveModule.exterior k (conormalBundle ε γ) (AsSmall.down.obj j).1 :=
  letI : Module k ((NerveModule.eval (fibreNerve ε γ) (AsSmall.down.obj j).1).obj
      (conormalBundle ε γ)) :=
    Module.compHom _ (algebraMap k ((fibreNerve ε γ).obj (AsSmall.down.obj j).1))
  haveI : IsScalarTower k ((fibreNerve ε γ).obj (AsSmall.down.obj j).1)
      ((NerveModule.eval (fibreNerve ε γ) (AsSmall.down.obj j).1).obj (conormalBundle ε γ)) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  exteriorMap (fibreScalars ε γ j) (bundleEquiv ε γ j).toAddMonoidHom (bundleEquiv_smul ε γ j)

/-- **The comparisons are natural.** -/
theorem levelComparison_naturality {i j : SmallIndex.{u}} (φ : i ⟶ j) :
    (levelDiagram ε γ).map φ ≫ levelComparison ε γ j = levelComparison ε γ i ≫
      NerveModule.exteriorTransition (fibreNerve_map_algebraMap ε γ) (conormalBundle ε γ)
        (AsSmall.down.map φ).hom := by
  let (j : SmallIndex.{u}) : Module k ((NerveModule.eval (fibreNerve ε γ)
      (AsSmall.down.obj j).1).obj (conormalBundle ε γ)) :=
    Module.compHom _ (algebraMap k ((fibreNerve ε γ).obj (AsSmall.down.obj j).1))
  have (j : SmallIndex.{u}) : IsScalarTower k ((fibreNerve ε γ).obj (AsSmall.down.obj j).1)
      ((NerveModule.eval (fibreNerve ε γ) (AsSmall.down.obj j).1).obj (conormalBundle ε γ)) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let f := (EquivariantGraded.ringMap (fibreNerve_map_algebraMap ε γ)
    (AsSmall.down.map φ).hom).comp (fibreScalars ε γ i)
  let w := (NerveModule.transition (conormalBundle ε γ) (AsSmall.down.map φ).hom).comp
    (bundleEquiv ε γ i).toAddMonoidHom
  have hw : ∀ c y, w (c • y) = f c • w y := fun c y =>
    (congrArg _ (bundleEquiv_smul ε γ i c y)).trans
      (ModuleCat.toSemilinearAddHom_smul ((NerveModule.restriction _ _).app _) _ _)
  refine (exteriorMap_comp _ _ _ _ _ _ hw (fun c => ?_) fun y => ?_).trans
    (exteriorMap_comp _ _ _ _ _ _ hw (fun _ => rfl) fun _ => rfl).symm
  · exact fibreScalars_map ε γ φ c
  · exact bundleEquiv_transition ε γ φ y

/-- **The comparisons are bijective on homology**, being isomorphisms. -/
theorem isHomologyBijective_levelComparison (j : SmallIndex.{u}) :
    IsHomologyBijective (levelComparison ε γ j) := by
  let : Module k ((NerveModule.eval (fibreNerve ε γ) (AsSmall.down.obj j).1).obj
      (conormalBundle ε γ)) :=
    Module.compHom _ (algebraMap k ((fibreNerve ε γ).obj (AsSmall.down.obj j).1))
  have : IsScalarTower k ((fibreNerve ε γ).obj (AsSmall.down.obj j).1)
      ((NerveModule.eval (fibreNerve ε γ) (AsSmall.down.obj j).1).obj (conormalBundle ε γ)) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let v : (fibreNerve ε γ).obj (AsSmall.down.obj j).1 →ₐ[k]
      ClassicalFibre (ε.app j).hom (γ.app j).hom :=
    fibreValue ε γ (AsSmall.down.obj j).1 (AsSmall.down.obj j).2
  have hv : ∀ c x, (bundleEquiv ε γ j).symm.toAddMonoidHom (c • x) =
      v c • (bundleEquiv ε γ j).symm.toAddMonoidHom x := fun _ _ => rfl
  have h₁ : ∀ c, v (fibreScalars ε γ j c) = c :=
    fibreValue_fibreScalars ε γ j (AsSmall.down.obj j).2
  have h₂ : ∀ c, fibreScalars ε γ j (v c) = c := fun c =>
    DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom
      (levelObjIso (fibreDiagram ε γ) (AsSmall.down.obj j).1 (AsSmall.down.obj j).2).hom_inv_id) c
  refine CommDGAlgCat.isHomologyBijective_of_inverse
    (g := exteriorMap v (bundleEquiv ε γ j).symm.toAddMonoidHom hv) ?_ ?_
  · exact (exteriorMap_comp _ _ _ _ (AlgHom.id k _) (AddMonoidHom.id _) (fun _ _ => rfl)
      (fun c => (h₁ c).symm) fun y => ((bundleEquiv ε γ j).symm_apply_apply y).symm).trans
        (exteriorMap_id (AlgHom.id k _) _ _ (fun _ => rfl) fun _ => rfl)
  · exact (exteriorMap_comp _ _ _ _ (AlgHom.id k _) (AddMonoidHom.id _) (fun _ _ => rfl)
      (fun c => (h₂ c).symm) fun y => ((bundleEquiv ε γ j).apply_symm_apply y).symm).trans
        (exteriorMap_id (AlgHom.id k _) _ _ (fun _ => rfl) fun _ => rfl)

/-- **The bundle is cartesian** when, along the maps from the one-point set, the middle algebras
map flatly and the kernels of the retractions generate. -/
theorem isCartesian_conormalBundle
    (hB : ∀ {j : SmallIndex.{u}} (φ : singleton ⟶ j), (FB.map φ).hom.toRingHom.Flat)
    (hker : ∀ {j : SmallIndex.{u}} (φ : singleton ⟶ j), RingHom.ker (ε.app j).hom =
      (RingHom.ker (ε.app singleton).hom).map (FB.map φ).hom) :
    NerveModule.IsCartesian (conormalBundle ε γ) := by
  refine NerveModule.isCartesian_of_isBaseChangeMap _ fun S s => ?_
  let j : SmallIndex.{u} := AsSmall.up.obj ⟨S, ⟨s⟩⟩
  let φ : singleton.{u} ⟶ j := AsSmall.up.map (ObjectProperty.homMk (vertex s))
  let e := fun i : SmallIndex.{u} =>
    (levelNerveIso (fibreDiagram ε γ) (AsSmall.down.obj i)).commRingCatIsoToRingEquiv.symm
  refine (isBaseChangeMap_conormalMap (naturality_apply ε φ) (naturality_apply γ φ) (hker φ)
    (hB φ)).of_addEquiv (e singleton) (e j) (fibreScalars_map ε γ φ) (bundleEquiv ε γ singleton)
      (bundleEquiv ε γ j) (bundleEquiv_smul ε γ singleton) (bundleEquiv_smul ε γ j)
      (bundleEquiv_transition ε γ φ)

/-- The classical fibres map flatly out of the one-point set when the third algebras do. -/
theorem flat_fibreNerve_map {j : SmallIndex.{u}} (φ : singleton ⟶ j)
    (hC : (FC.map φ).hom.toRingHom.Flat)
    (hker : RingHom.ker (ε.app j).hom =
      (RingHom.ker (ε.app singleton).hom).map (FB.map φ).hom) :
    ((fibreNerve ε γ).map (AsSmall.down.map φ).hom).hom.Flat := by
  rw [levelNerve_map, CommRingCat.hom_comp, CommRingCat.hom_comp]
  refine (RingHom.Flat.of_bijective
    (levelNerveIso (fibreDiagram ε γ) _).commRingCatIsoToRingEquiv.bijective).comp
      (RingHom.Flat.comp ?_ (RingHom.Flat.of_bijective
        (levelNerveIso (fibreDiagram ε γ) _).commRingCatIsoToRingEquiv.symm.bijective))
  exact ClassicalFibre.map_flat (naturality_apply ε φ) (naturality_apply γ φ) hker hC

end Bundle

end DerivedGeometry.SupportConditions
