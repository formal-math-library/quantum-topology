import Canon.Lemmas.DerivedGeometry.Cells.Semifree
import Canon.Lemmas.DerivedGeometry.DG.MultilinearUnary
import Canon.Lemmas.DerivedGeometry.DGModule.ModulePairs

/-!
# Commutative dg algebras with a module

The commutative dg algebras with one dg module form a category, the part of the operator category
of dg modules with one position that is kept.  Over a ring that contains the rational numbers every
such pair has a functorial resolution by a semifree algebra with a semifree module.

## Main definitions

* `DerivedGeometry.ModulePair k`, with `DerivedGeometry.ModulePair.toTuple k`;
* `DerivedGeometry.ModulePair.resolution k`, with its natural map `ModulePair.resolutionMap`.
-/

universe u

open CategoryTheory InfinityCat DerivedGeometry.Koszul

namespace DerivedGeometry

variable (k : Type u) [CommRing k]

/-- A commutative dg algebra with a dg module over it. -/
structure ModulePair where
  /-- The algebra. -/
  alg : CommDGAlgCat.{u} k
  /-- The module. -/
  module : DGModule alg.obj

namespace ModulePair

variable {k}

/-- The pair with the algebra forgotten to be commutative. -/
abbrev toOver (X : ModulePair k) : DGModuleOver.{u} k :=
  ⟨X.alg.obj, X.module⟩

instance : Category.{u} (ModulePair k) where
  Hom X Y := X.toOver ⟶ Y.toOver
  id X := 𝟙 X.toOver
  comp f g := f ≫ g

/-- The map of algebras of a map of pairs. -/
abbrev algMap {X Y : ModulePair k} (f : X ⟶ Y) : X.alg ⟶ Y.alg :=
  InducedCategory.homMk (DGModuleOver.Hom.algHom f)

/-- A pair as a tuple with one position. -/
abbrev tuple (X : ModulePair k) : ModuleTuple.{u} k :=
  ⟨X.alg, FinPtd.of 1, fun _ => X.module⟩

/-- A map of pairs as a map of tuples. -/
def tupleHom {X Y : ModulePair k} (f : X ⟶ Y) : X.tuple ⟶ Y.tuple where
  algHom := algMap f
  indexHom := 𝟙 (FinPtd.of 1)
  maps a := MultilinearMap.ofSemilinear (algMap f).hom X.tuple.obj a
    (ModuleTuple.fibre_id a) Y.module
    (AddMonoidHom.mk' (DGModuleOver.Hom.apply f) (DGModuleOver.Hom.apply_add f))
    (fun h => DGModuleOver.Hom.apply_mem f h) (DGModuleOver.Hom.apply_smul f)
    (DGModuleOver.Hom.apply_d f)

variable (k) in
/-- Pairs as tuples with one position. -/
def toTuple : ModulePair k ⥤ ModuleTuple.{u} k where
  obj X := X.tuple
  map f := tupleHom f
  map_id _ := ModuleTuple.Hom.ext rfl rfl fun _ _ => rfl
  map_comp f g := by
    refine ModuleTuple.Hom.ext rfl (Category.comp_id _).symm fun a x => ?_
    change DGModuleOver.Hom.apply g (DGModuleOver.Hom.apply f (x a).val) =
      ((crossing _ _ _).negOnePow : ℤ) •
        DGModuleOver.Hom.apply g (DGModuleOver.Hom.apply f (x a).val)
    rw [crossing_eq_zero, Int.negOnePow_zero, Units.val_one, one_smul]
    rintro b - c - ⟨hbc, -⟩
    exact absurd hbc (not_lt.2 (le_of_eq (Subsingleton.elim (α := Fin 1) c b)))

variable {X Y Z : ModulePair k}

theorem toTuple_map_injective {f g : X ⟶ Y} (h : (toTuple k).map f = (toTuple k).map g) :
    f = g := by
  refine DGModuleOver.hom_ext (congrArg (fun m => (ModuleTuple.Hom.algHom m).hom) h) fun x => ?_
  induction x using X.module.induction_deg with
  | zero => exact (DGModuleOver.apply_zero f).trans (DGModuleOver.apply_zero g).symm
  | add x y hx hy =>
    exact (DGModuleOver.Hom.apply_add f x y).trans
      ((congrArg₂ (· + ·) hx hy).trans (DGModuleOver.Hom.apply_add g x y).symm)
  | homog n u hu =>
    exact congrArg (fun m : X.tuple ⟶ Y.tuple => (m.maps (0 : Fin 1)).toFun fun _ => ⟨n, u, hu⟩) h

instance : (toTuple k).Faithful := ⟨toTuple_map_injective⟩

/-- A map of tuples that keeps the position is one of pairs. -/
theorem exists_toTuple_map_eq (F : X.tuple ⟶ Y.tuple) (hF : F.indexHom = 𝟙 (FinPtd.of.{u} 1)) :
    ∃ f : X ⟶ Y, (toTuple k).map f = F := by
  obtain ⟨φ, α, F⟩ := F
  obtain rfl : α = 𝟙 _ := hF
  obtain ⟨g, hmem, hsmul, hd, hg⟩ := (F 0).exists_eq_ofSemilinear (ModuleTuple.fibre_id 0)
  refine ⟨DGModuleOver.homMk (X := X.toOver) (Y := Y.toOver) φ.hom g hsmul hmem hd, ?_⟩
  refine ModuleTuple.Hom.ext rfl rfl fun a x => ?_
  obtain rfl : (0 : Fin 1) = a := Subsingleton.elim (α := Fin 1) _ _
  exact (congrArg (fun m => m.toFun x) hg).symm

variable (k) in
/-- The pair of a semifree algebra and a semifree module. -/
noncomputable def ofSemifree : SemifreePair k ⥤ ModulePair k where
  obj X := ⟨X.alg.1, X.module.toDGModule⟩
  map f := f

section Resolution

variable [Algebra ℚ k]

/-- The module of a pair over the semifree resolution of the algebra. -/
noncomputable abbrev overResolution (X : ModulePair k) : DGModulePair k :=
  ⟨⟨semifreeResolution X.alg, isSemifree_semifreeResolution X.alg⟩,
    X.module.restrictScalars (resolutionProj X.alg).hom⟩

/-- The map of modules over the resolutions of the algebras. -/
noncomputable def overResolutionMap (f : X ⟶ Y) :
    X.overResolution.toDGModuleOver ⟶ Y.overResolution.toDGModuleOver :=
  DGModuleOver.homMk (DerivedGeometry.resolutionMap (algMap f)).hom
    (show X.module.carrier →+ Y.module.carrier from
      AddMonoidHom.mk' (DGModuleOver.Hom.apply f) (DGModuleOver.Hom.apply_add f))
    (fun a x => (DGModuleOver.Hom.apply_smul f ((resolutionProj X.alg).hom.toAlgHom a) x).trans
      (congrArg (fun m => m.hom.toAlgHom a • DGModuleOver.Hom.apply f x)
        (resolutionMap_proj (algMap f)).symm))
    (fun h => DGModuleOver.Hom.apply_mem f h) (DGModuleOver.Hom.apply_d f)

/-- The map from the module over the resolution. -/
noncomputable def overResolutionProj (X : ModulePair k) :
    X.overResolution.toDGModuleOver ⟶ X.toOver :=
  DGModuleOver.homMk (resolutionProj X.alg).hom (AddMonoidHom.id X.module.carrier)
    (fun _ _ => rfl) (fun h => h) fun _ => rfl

theorem overResolutionMap_id (X : ModulePair k) : overResolutionMap (𝟙 X) = 𝟙 _ :=
  DGModuleOver.hom_ext (congrArg (fun m => m.hom) (resolutionMap_id X.alg)) fun _ => rfl

theorem overResolutionMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    overResolutionMap (f ≫ g) = overResolutionMap f ≫ overResolutionMap g :=
  DGModuleOver.hom_ext (congrArg (fun m => m.hom)
    (resolutionMap_comp (algMap f) (algMap g))) fun _ => rfl

theorem overResolutionMap_proj (f : X ⟶ Y) : overResolutionMap f ≫ Y.overResolutionProj =
    X.overResolutionProj ≫ (show X.toOver ⟶ Y.toOver from f) :=
  DGModuleOver.hom_ext (congrArg (fun m => m.hom) (resolutionMap_proj (algMap f))) fun _ => rfl

variable (k) in
/-- The functorial resolution of a pair by a semifree algebra with a semifree module. -/
noncomputable def resolution : ModulePair k ⥤ SemifreePair k where
  obj X := (DGModulePair.resolution k).obj X.overResolution
  map f := (DGModulePair.resolution k).map (overResolutionMap f)
  map_id X := (congrArg _ (overResolutionMap_id X)).trans ((DGModulePair.resolution k).map_id _)
  map_comp f g := (congrArg _ (overResolutionMap_comp f g)).trans
    ((DGModulePair.resolution k).map_comp (X := overResolution _) (overResolutionMap f)
      (overResolutionMap g))

/-- The map from the resolution to the pair. -/
noncomputable def resolutionMap (X : ModulePair k) :
    (ofSemifree k).obj ((resolution k).obj X) ⟶ X :=
  show ((DGModuleOver.resolution k).obj X.overResolution.toDGModuleOver).toDGModuleOver ⟶
      X.toOver from
    DGModuleOver.resolutionMap _ ≫ X.overResolutionProj

/-- The maps from the resolutions are natural. -/
theorem resolutionMap_naturality (f : X ⟶ Y) :
    (ofSemifree k).map ((resolution k).map f) ≫ Y.resolutionMap = X.resolutionMap ≫ f := by
  have h := congrArg (· ≫ Y.overResolutionProj)
    (DGModuleOver.resolutionMap_naturality (overResolutionMap f))
  rw [Category.assoc, Category.assoc, overResolutionMap_proj, ← Category.assoc] at h
  exact h

end Resolution

end ModulePair

end DerivedGeometry
