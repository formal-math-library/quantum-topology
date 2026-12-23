import Canon.Lemmas.DerivedGeometry.SimplicialModules.FibreLocalisation
import Mathlib.Algebra.Category.ModuleCat.Presheaf.ChangeOfRings

/-!
# Complexes of simplicial modules along maps of simplicial algebras

A map of tuples over a map of simplicial algebras gives a map of complexes to the restricted
complex.  The resolution of a restricted complex maps to that of the complex, compatibly with the
maps to tuples.

## Main definitions and results

* `DerivedGeometry.SimplicialModuleTuple.restrictComplex φ`, `flatHom h φ hφ`.
* `DerivedGeometry.SimplicialModuleTuple.resolvedScalars φ`: the map of resolutions over `φ`.
* `DerivedGeometry.SimplicialModuleTuple.resolvedScalars_naturality`, `flatHom_restrictCounit`.
-/

universe u

open CategoryTheory Opposite Simplicial InfinityCat DerivedGeometry.Koszul SimplicialDifferential
  DirectSum

namespace DerivedGeometry.SimplicialModuleTuple

variable {k : Type u} [CommRing k] {A B : SimplicialObject (CommAlgCat.{u} k)} (φ : A ⟶ B)

/-- The map of simplicial rings of a map of simplicial algebras. -/
noncomputable abbrev ringHomOf :
    algebraRing A ⋙ forget₂ CommRingCat RingCat ⟶ algebraRing B ⋙ forget₂ CommRingCat RingCat :=
  Functor.whiskerRight φ (forget₂ (CommAlgCat.{u} k) CommRingCat ⋙ forget₂ CommRingCat RingCat)

/-- Restriction of complexes along a map of simplicial algebras. -/
noncomputable abbrev restrictComplex :
    ModuleComplex (algebraRing B) ⥤ ModuleComplex (algebraRing A) :=
  (PresheafOfModules.restrictScalars (ringHomOf φ)).mapHomologicalComplex _

/-- Restriction keeps the total quasi-isomorphisms. -/
theorem totalQuasiIsos_restrictComplex_map {K L : ModuleComplex (algebraRing B)} {f : K ⟶ L}
    (hf : totalQuasiIsos (algebraRing B) f) :
    totalQuasiIsos (algebraRing A) ((restrictComplex φ).map f) :=
  hf

/-- The identity of a sum as a map over a map of algebras, at a level. -/
noncomputable def sumScalars (b : ModuleComplex (algebraRing B)) (n : SimplexCategoryᵒᵖ) :
    (⟨(dgAlgebras A n).obj, levelDGModule ((restrictComplex φ).obj b) n⟩ : DGModuleOver.{u} k) ⟶
      ⟨(dgAlgebras B n).obj, levelDGModule b n⟩ :=
  DGModuleOver.homMk (DGModule.degreeZeroHom (φ.app n).hom) (AddMonoidHom.id _)
    (fun _ _ => rfl) (fun {m x} hx => hx) (fun _ => rfl)

/-- The identities of sums commute with the operators. -/
noncomputable def sumLevelsScalars (b : ModuleComplex (algebraRing B)) :
    (sumLevels A).obj ((restrictComplex φ).obj b) ⟶ (sumLevels B).obj b where
  app := sumScalars φ b
  naturality n l θ := DGModuleOver.hom_ext
    ((DGModule.degreeZeroHom_comp _ _).symm.trans
      ((congrArg (fun f => DGModule.degreeZeroHom f)
        (congrArg CommAlgCat.Hom.hom (φ.naturality θ))).trans
          (DGModule.degreeZeroHom_comp _ _)))
    fun _ => rfl

/-- **The resolution of a restricted complex maps to that of the complex**, over the map of
algebras. -/
noncomputable def resolvedScalars (b : ModuleComplex (algebraRing B)) :
    ((fibreResolution A).obj ((restrictComplex φ).obj b)).1 ⟶ ((fibreResolution B).obj b).1 :=
  ObjectProperty.homMk
    { app := fun n => ModuleTuple.singleHom (R := dgAlgebras A n) (S := dgAlgebras B n)
        ((DGModuleOver.resolution k).map ((sumLevelsScalars φ b).app n))
      naturality := fun n l θ => by
        refine (ModuleTuple.singleHom_comp _ _).symm.trans
          (Eq.trans (congrArg _ ?_) (ModuleTuple.singleHom_comp _ _))
        exact ((DGModuleOver.resolution k).map_comp _ _).symm.trans
          ((congrArg _ ((sumLevelsScalars φ b).naturality θ)).trans
            ((DGModuleOver.resolution k).map_comp _ _)) }

/-- The map of resolutions lies over the map of algebras. -/
theorem base_resolvedScalars (b : ModuleComplex (algebraRing B)) :
    (base k).map (resolvedScalars φ b) =
      (show singleBase A ⟶ singleBase B from (φ, 𝟙 (FinPtd.of.{u + 1} 1))) :=
  rfl

/-- The map of resolutions is a lift of the map of algebras. -/
theorem isHomLift_resolvedScalars (b : ModuleComplex (algebraRing B)) :
    (base k).IsHomLift (show singleBase A ⟶ singleBase B from (φ, 𝟙 (FinPtd.of.{u + 1} 1)))
      (resolvedScalars φ b) :=
  IsHomLift.map (base k) (resolvedScalars φ b)

/-- The map of resolutions is natural in the complex. -/
theorem resolvedScalars_naturality {b b' : ModuleComplex (algebraRing B)} (f : b ⟶ b') :
    ((fibreResolution A).map ((restrictComplex φ).map f)).1 ≫ resolvedScalars φ b' =
      resolvedScalars φ b ≫ ((fibreResolution B).map f).1 := by
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun n => ?_))
  refine (ModuleTuple.singleHom_comp _ _).symm.trans
    (Eq.trans (congrArg _ ?_) (ModuleTuple.singleHom_comp _ _))
  refine ((DGModuleOver.resolution k).map_comp _ _).symm.trans
    ((congrArg _ ?_).trans ((DGModuleOver.resolution k).map_comp _ _))
  exact DGModuleOver.hom_ext ((Category.id_comp _).trans (Category.comp_id _).symm) fun _ => rfl

/-- The values of the map of resolutions. -/
theorem resolvedProj_resolvedScalars (b : ModuleComplex (algebraRing B)) (n : SimplexCategoryᵒᵖ)
    (x : (fibreLevel ((fibreResolution A).obj ((restrictComplex φ).obj b)) n).carrier) :
    resolvedProj b n (levelHom (resolvedScalars φ b)
        (fibre_onlyPosition (resolvedScalars φ b) φ (isHomLift_resolvedScalars φ b)) n x) =
      resolvedProj ((restrictComplex φ).obj b) n x := by
  refine (congrArg (resolvedProj b n) (ModuleTuple.extend_singleHom (R := dgAlgebras A n)
    (S := dgAlgebras B n) ((DGModuleOver.resolution k).map ((sumLevelsScalars φ b).app n))
      _ x)).trans ?_
  exact DGModuleOver.apply_resolutionMap_map ((sumLevelsScalars φ b).app n) x

variable {X : (base k).Fiber (singleBase A)} {Y : (base k).Fiber (singleBase B)} (h : X.1 ⟶ Y.1)
  (hφ : (base k).IsHomLift
    (show singleBase A ⟶ singleBase B from (φ, 𝟙 (FinPtd.of.{u + 1} 1))) h)

/-- The maps of degrees over a map of algebras commute with the differentials. -/
theorem degreeMap_comm (i j : ℤ) (hij : j + 1 = i) :
    degreeMap h φ hφ i ≫ ((restrictComplex φ).obj (degreeComplex Y)).d i j =
      (degreeComplex X).d i j ≫ degreeMap h φ hφ j :=
  PresheafOfModules.hom_ext fun n => ModuleCat.hom_ext (LinearMap.ext fun x =>
    degreeValue_injective Y j n (by
      refine (degreeValue_d Y i j hij n _).trans (Eq.trans ?_
        ((congrArg _ (degreeValue_d X i j hij n x).symm).trans
          (degreeValue_degreeGroupMap h φ hφ j n _).symm))
      refine (congrArg _ (degreeValue_degreeGroupMap h φ hφ i n x)).trans ?_
      exact (MultilinearMap.extend_d _
        (fibre_app_positionAt h (fibre_onlyPosition h φ hφ) n) _).symm))

/-- A map over a map of algebras, as a map to the restricted complex. -/
noncomputable def flatHom :
    (fibreComplex A).obj X ⟶ (restrictComplex φ).obj ((fibreComplex B).obj Y) where
  f := degreeMap h φ hφ
  comm' i j hij := degreeMap_comm φ h hφ i j hij

/-- The values of the map to the restricted complex. -/
theorem degreeValue_flatHom (m : ℤ) (n : SimplexCategoryᵒᵖ) (x : (degreeTerm X m).obj n) :
    degreeValue Y m n (((flatHom φ h hφ).f m).app n x) =
      levelHom h (fibre_onlyPosition h φ hφ) n (degreeValue X m n x) :=
  rfl

/-- Restricted, a map over `B` composes with a map over the map of algebras. -/
theorem flatHom_comp {Y' : (base k).Fiber (singleBase B)} (g : Y ⟶ Y')
    (hφ' : (base k).IsHomLift
      (show singleBase A ⟶ singleBase B from (φ, 𝟙 (FinPtd.of.{u + 1} 1))) (h ≫ g.1)) :
    flatHom φ h hφ ≫ (restrictComplex φ).map ((fibreComplex B).map g) =
      flatHom φ (h ≫ g.1) hφ' :=
  HomologicalComplex.hom_ext _ _ fun m => PresheafOfModules.hom_ext fun n =>
    ModuleCat.hom_ext (LinearMap.ext fun x => degreeValue_injective Y' m n (by
      refine (degreeValue_fibreTermMap g m n _).trans ?_
      refine (congrArg _ (degreeValue_flatHom φ h hφ m n x)).trans ?_
      exact (levelHom_comp h g.1 (fibre_onlyPosition h φ hφ)
        (fibre_onlyPosition g.1 (𝟙 B) (isHomLift_fibre g))
          (fibre_onlyPosition (h ≫ g.1) φ hφ') n _).symm))

/-- A map over `A` composes with a map over the map of algebras. -/
theorem comp_flatHom {X' : (base k).Fiber (singleBase A)} (g : X' ⟶ X)
    (hφ' : (base k).IsHomLift
      (show singleBase A ⟶ singleBase B from (φ, 𝟙 (FinPtd.of.{u + 1} 1))) (g.1 ≫ h)) :
    (fibreComplex A).map g ≫ flatHom φ h hφ = flatHom φ (g.1 ≫ h) hφ' :=
  HomologicalComplex.hom_ext _ _ fun m => PresheafOfModules.hom_ext fun n =>
    ModuleCat.hom_ext (LinearMap.ext fun x => degreeValue_injective Y m n (by
      refine (degreeValue_flatHom φ h hφ m n _).trans ?_
      refine (congrArg _ (degreeValue_fibreTermMap g m n x)).trans ?_
      exact (levelHom_comp g.1 h (fibre_onlyPosition g.1 (𝟙 A) (isHomLift_fibre g))
        (fibre_onlyPosition h φ hφ) (fibre_onlyPosition (g.1 ≫ h) φ hφ') n _).symm))

/-- Equal maps give equal maps to the restricted complex. -/
theorem flatHom_congr {h' : X.1 ⟶ Y.1} (e : h = h')
    (hφ' : (base k).IsHomLift
      (show singleBase A ⟶ singleBase B from (φ, 𝟙 (FinPtd.of.{u + 1} 1))) h') :
    flatHom φ h hφ = flatHom φ h' hφ' := by
  subst e
  rfl

/-- The sums of degrees commute with a map over a map of algebras. -/
theorem valueSum_flatHom (n : SimplexCategoryᵒᵖ)
    (x : (sumModule ((fibreComplex A).obj X)).obj n) :
    valueSum Y n ((sumHom (flatHom φ h hφ)).app n x) =
      levelHom h (fibre_onlyPosition h φ hφ) n (valueSum X n x) := by
  induction x using sum_induction X with
  | h₀ =>
    exact (congrArg (valueSum Y n) (map_zero _)).trans ((map_zero _).trans
      ((congrArg _ (map_zero (valueSum X n))).trans (map_zero _)).symm)
  | hadd x y hx hy =>
    exact (congrArg (valueSum Y n) (map_add _ x y)).trans ((map_add _ _ _).trans
      ((congrArg₂ (· + ·) hx hy).trans
        ((congrArg _ (map_add (valueSum X n) x y)).trans (map_add _ _ _)).symm))
  | hof m v =>
    rw [sumHom_sumOf]
    refine (valueSum_sumOf Y n m _).trans ((degreeValue_flatHom φ h hφ m n v).trans ?_)
    exact (congrArg (levelHom h (fibre_onlyPosition h φ hφ) n) (valueSum_sumOf X n m v)).symm

/-- The map of the resolution of the restricted complex of a tuple to the tuple. -/
noncomputable def restrictCounit (Y : (base k).Fiber (singleBase B)) :
    ((fibreResolution A).obj ((restrictComplex φ).obj ((fibreComplex B).obj Y))).1 ⟶ Y.1 :=
  resolvedScalars φ ((fibreComplex B).obj Y) ≫ (tupleCounit Y).1

/-- The map from the resolution of the restricted complex lies over the map of algebras. -/
theorem isHomLift_restrictCounit (Y : (base k).Fiber (singleBase B)) :
    (base k).IsHomLift (show singleBase A ⟶ singleBase B from (φ, 𝟙 (FinPtd.of.{u + 1} 1)))
      (restrictCounit φ Y) := by
  have := isHomLift_resolvedScalars φ ((fibreComplex B).obj Y)
  have := (tupleCounit Y).2
  exact IsHomLift.comp_lift_id_right (base k) _ (resolvedScalars φ ((fibreComplex B).obj Y))
    (tupleCounit Y).1

/-- The values of the map from the resolution of the restricted complex. -/
theorem levelHom_restrictCounit (Y : (base k).Fiber (singleBase B)) (n : SimplexCategoryᵒᵖ)
    (x : (fibreLevel
      ((fibreResolution A).obj ((restrictComplex φ).obj ((fibreComplex B).obj Y))) n).carrier) :
    levelHom (restrictCounit φ Y)
        (fibre_onlyPosition (restrictCounit φ Y) φ (isHomLift_restrictCounit φ Y)) n x =
      valueSum Y n (resolvedProj ((restrictComplex φ).obj ((fibreComplex B).obj Y)) n x) := by
  refine (levelHom_comp (resolvedScalars φ ((fibreComplex B).obj Y)) (tupleCounit Y).1
    (fibre_onlyPosition _ φ (isHomLift_resolvedScalars φ ((fibreComplex B).obj Y)))
    (fibre_onlyPosition _ (𝟙 B) (isHomLift_fibre (tupleCounit Y)))
    (fibre_onlyPosition (restrictCounit φ Y) φ (isHomLift_restrictCounit φ Y)) n x).trans ?_
  refine (extend_counitApp Y n _ _).trans ?_
  exact congrArg (valueSum Y n) (resolvedProj_resolvedScalars φ ((fibreComplex B).obj Y) n x)

/-- On complexes the map from the resolution of the restricted complex is the resolution map. -/
theorem flatHom_restrictCounit (Y : (base k).Fiber (singleBase B)) :
    flatHom φ (restrictCounit φ Y) (isHomLift_restrictCounit φ Y) =
      (resolutionCounit A).app ((restrictComplex φ).obj ((fibreComplex B).obj Y)) :=
  HomologicalComplex.hom_ext _ _ fun m => PresheafOfModules.hom_ext fun n =>
    ModuleCat.hom_ext (LinearMap.ext fun x => degreeValue_injective Y m n (by
      refine (levelHom_restrictCounit φ Y n _).trans ?_
      refine Eq.trans ?_ (valueSum_sumOf Y n m _)
      exact congrArg (valueSum Y n) (sumOf_sumPart_of_mem _
        (resolvedProj_mem ((restrictComplex φ).obj ((fibreComplex B).obj Y)) n x.2)).symm))

include hφ in
/-- **The maps to tuples are natural along maps over maps of algebras.** -/
theorem fibreResolution_map_flatHom_comp_restrictCounit :
    ((fibreResolution A).map (flatHom φ h hφ)).1 ≫ restrictCounit φ Y =
      (tupleCounit X).1 ≫ h := by
  let g := (fibreResolution A).map (flatHom φ h hφ)
  let R := (fibreResolution A).obj ((fibreComplex A).obj X)
  have hg := fibre_onlyPosition g.1 (𝟙 A) (isHomLift_fibre g)
  have hc := fibre_onlyPosition (restrictCounit φ Y) φ (isHomLift_restrictCounit φ Y)
  have ht := fibre_onlyPosition (tupleCounit X).1 (𝟙 A) (isHomLift_fibre (tupleCounit X))
  have hh := fibre_onlyPosition h φ hφ
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun n => ?_))
  have h₂ := ModuleTuple.fibre_comp_onlyIndex (R := dgAlgebras A n) (g.1.hom.app n)
    ((restrictCounit φ Y).hom.app n) (i := (0 : Fin 1)) (fibre_app_positionAt g.1 hg n)
    (fibre_app_positionAt (restrictCounit φ Y) hc n)
  have h₃ := ModuleTuple.fibre_comp_onlyIndex (R := dgAlgebras A n)
    ((tupleCounit X).1.hom.app n) (h.hom.app n) (fibre_app_positionAt (tupleCounit X).1 ht n)
    (fibre_app_positionAt h hh n)
  refine ModuleTuple.single_hom_ext (R := dgAlgebras A n) (fibre_index_eq Y n)
    (DegreeZero.hom_ext (AlgHom.ext fun r => ?_)) h₂ h₃ fun x => ?_
  · exact (algHom_toFibreAlgebra (restrictCounit φ Y) φ (isHomLift_restrictCounit φ Y) n r).trans
      (algHom_toFibreAlgebra h φ hφ n r).symm
  refine (ModuleTuple.extend_comp_maps _ _ (fibre_app_positionAt g.1 hg n)
    (fibre_app_positionAt (restrictCounit φ Y) hc n) h₂ x).trans (Eq.trans ?_
      (ModuleTuple.extend_comp_maps _ _ (fibre_app_positionAt (tupleCounit X).1 ht n)
        (fibre_app_positionAt h hh n) h₃ x).symm)
  refine (levelHom_restrictCounit φ Y n _).trans ?_
  refine Eq.trans ?_ (congrArg (levelHom h hh n) (extend_counitApp X n _ x).symm)
  exact (congrArg (valueSum Y n) (resolvedProj_levelHom ((fibreComplex A).obj X)
    (flatHom φ h hφ) n x)).trans (valueSum_flatHom φ h hφ n _)

end DerivedGeometry.SimplicialModuleTuple
