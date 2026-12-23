import Canon.Lemmas.DerivedGeometry.SimplicialModules.DegreeSign
import Canon.Lemmas.DerivedGeometry.SimplicialModules.Lifts
import Canon.Lemmas.DerivedGeometry.SimplicialModules.Unary
import Mathlib.Algebra.Category.ModuleCat.Presheaf
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Abelian
import Mathlib.Algebra.Category.Ring.Basic

/-!
# The simplicial modules at the positions of a tuple

At each position a simplicial module tuple gives a module over its simplicial algebra, with the
differential, the sign of the degree and the even part as endomorphisms.

## Main definitions and results

* `DerivedGeometry.SimplicialModuleTuple.moduleAt X a`, `differentialAt`, `signAt`,
  `evenAt`.
-/

universe u

open CategoryTheory Opposite Simplicial InfinityCat DerivedGeometry.Koszul

namespace DerivedGeometry.SimplicialModuleTuple

variable {k : Type u} [CommRing k] (X : SimplicialModuleTuple k)

/-- The simplicial commutative ring of a tuple. -/
noncomputable abbrev simplicialRing : SimplicialObject CommRingCat.{u} :=
  (toSimplicialAlgebra k).obj X ⋙ forget₂ (CommAlgCat.{u} k) CommRingCat

/-- The simplicial ring, without commutativity. -/
noncomputable abbrev ringPresheaf : SimplexCategoryᵒᵖ ⥤ RingCat.{u} :=
  X.simplicialRing ⋙ forget₂ CommRingCat RingCat

/-- The differential of the algebra of a tuple vanishes. -/
theorem alg_d_eq_zero (n : SimplexCategoryᵒᵖ) (r : (X.obj.obj n).alg.obj.carrier) :
    (X.obj.obj n).alg.obj.d r = 0 := by
  have h := (X.obj.obj n).alg.obj.d_mem (X.mem_deg_zero n r)
  rwa [X.property.1 n _ (by norm_num), Submodule.mem_bot] at h

variable (a : Fin (X.obj.obj (op ⦋0⦌)).index.card)

/-- The position `a` at a level. -/
def positionAt (n : SimplexCategoryᵒᵖ) : Fin (X.obj.obj n).index.card :=
  Fin.cast (congrArg FinPtd.card (X.index_eq n).symm) a

theorem eqToHom_positionAt {m l : FinPtd.{u}} (h : m = l) (i : Fin m.card) :
    (eqToHom h : m ⟶ l) i = some (Fin.cast (congrArg FinPtd.card h) i) := by
  subst h
  rfl

/-- The maps of a tuple keep the position. -/
theorem fibre_map_positionAt {n l : SimplexCategoryᵒᵖ} (f : n ⟶ l) :
    fibre (X.obj.map f).indexHom (X.positionAt a l) = {X.positionAt a n} := by
  ext b
  rw [mem_fibre, Finset.mem_singleton, X.indexHom_map, eqToHom_positionAt,
    Option.some_inj]
  simp only [positionAt, Fin.ext_iff, Fin.val_cast]

/-- The simplicial map at a position. -/
noncomputable def levelMap {n l : SimplexCategoryᵒᵖ} (f : n ⟶ l) :
    ((X.obj.obj n).obj (X.positionAt a n)).carrier →+
      ((X.obj.obj l).obj (X.positionAt a l)).carrier :=
  ((X.obj.map f).maps (X.positionAt a l)).extend
    ((X.fibre_map_positionAt a f).symm ▸ Finset.mem_singleton_self _)

theorem levelMap_smul {n l : SimplexCategoryᵒᵖ} (f : n ⟶ l) (r : (X.obj.obj n).alg.obj.carrier)
    (x : ((X.obj.obj n).obj (X.positionAt a n)).carrier) :
    X.levelMap a f (r • x) = (X.obj.map f).algHom.hom.toAlgHom r • X.levelMap a f x :=
  MultilinearMap.extend_smul _ (X.fibre_map_positionAt a f) r x

theorem levelMap_d {n l : SimplexCategoryᵒᵖ} (f : n ⟶ l)
    (x : ((X.obj.obj n).obj (X.positionAt a n)).carrier) :
    X.levelMap a f (((X.obj.obj n).obj (X.positionAt a n)).d x) =
      ((X.obj.obj l).obj (X.positionAt a l)).d (X.levelMap a f x) :=
  MultilinearMap.extend_d _ (X.fibre_map_positionAt a f) x

theorem levelMap_mem {n l : SimplexCategoryᵒᵖ} (f : n ⟶ l) {i : ℤ}
    {x : ((X.obj.obj n).obj (X.positionAt a n)).carrier}
    (hx : x ∈ ((X.obj.obj n).obj (X.positionAt a n)).deg i) :
    X.levelMap a f x ∈ ((X.obj.obj l).obj (X.positionAt a l)).deg i :=
  MultilinearMap.extend_mem _ (X.fibre_map_positionAt a f) hx

theorem levelMap_id (n : SimplexCategoryᵒᵖ)
    (x : ((X.obj.obj n).obj (X.positionAt a n)).carrier) : X.levelMap a (𝟙 n) x = x := by
  have key : ∀ (h : (X.obj.obj n) ⟶ X.obj.obj n) (_ : h = 𝟙 _)
      (hh : X.positionAt a n ∈ fibre h.indexHom (X.positionAt a n)),
      (h.maps (X.positionAt a n)).extend hh x = x := by
    rintro h rfl hh
    induction x using DGModule.induction_on with
    | h₀ => simp
    | hadd u v hu hv => rw [map_add, hu, hv]
    | hmem i u hu =>
      rw [MultilinearMap.extend_apply_mem _ _ i u hu]
      change (DGModule.slot _ _ _ _).val = u
      simp
  exact key _ (X.obj.map_id n) _

theorem levelMap_comp {n m l : SimplexCategoryᵒᵖ} (f : n ⟶ m) (g : m ⟶ l)
    (x : ((X.obj.obj n).obj (X.positionAt a n)).carrier) :
    X.levelMap a (f ≫ g) x = X.levelMap a g (X.levelMap a f x) := by
  have key : ∀ (h : X.obj.obj n ⟶ X.obj.obj l) (_ : h = X.obj.map f ≫ X.obj.map g)
      (hh : fibre h.indexHom (X.positionAt a l) = {X.positionAt a n}),
      (h.maps (X.positionAt a l)).extend (hh.symm ▸ Finset.mem_singleton_self _) x =
        X.levelMap a g (X.levelMap a f x) := by
    rintro h rfl hh
    exact ModuleTuple.extend_comp_maps _ _ (X.fibre_map_positionAt a f)
      (X.fibre_map_positionAt a g) hh x
  exact key _ (X.obj.map_comp f g) (X.fibre_map_positionAt a (f ≫ g))

/-- The simplicial abelian group at a position. -/
noncomputable def groupAt : SimplexCategoryᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj n := AddCommGrpCat.of ((X.obj.obj n).obj (X.positionAt a n)).carrier
  map f := AddCommGrpCat.ofHom (X.levelMap a f)
  map_id n := AddCommGrpCat.ext fun x => X.levelMap_id a n x
  map_comp f g := AddCommGrpCat.ext fun x => X.levelMap_comp a f g x

noncomputable instance (n : SimplexCategoryᵒᵖ) : Module (X.ringPresheaf.obj n) ((X.groupAt a).obj n) :=
  inferInstanceAs (Module (X.obj.obj n).alg.obj.carrier
    ((X.obj.obj n).obj (X.positionAt a n)).carrier)

/-- The simplicial module at a position. -/
noncomputable def moduleAt : PresheafOfModules.{u} X.ringPresheaf :=
  PresheafOfModules.ofPresheaf (X.groupAt a) fun _ _ f r x => X.levelMap_smul a f r x

/-- The differential at a position. -/
noncomputable def differentialAt : X.moduleAt a ⟶ X.moduleAt a :=
  PresheafOfModules.homMk
    { app := fun n => AddCommGrpCat.ofHom ((X.obj.obj n).obj (X.positionAt a n)).d
      naturality := fun _ _ f => AddCommGrpCat.ext fun x => (X.levelMap_d a f x).symm }
    fun n r x => DGModule.d_smul_of_cycle _ (X.mem_deg_zero n r) (X.alg_d_eq_zero n r) x

/-- The sign of the degree at a position. -/
noncomputable def signAt : X.moduleAt a ⟶ X.moduleAt a :=
  PresheafOfModules.homMk
    { app := fun n => AddCommGrpCat.ofHom ((X.obj.obj n).obj (X.positionAt a n)).signMap
      naturality := fun _ _ f => AddCommGrpCat.ext fun x =>
        (DGModule.map_signMap _ _ (fun h => X.levelMap_mem a f h) x).symm }
    fun n r x => DGModule.signMap_smul _ (X.mem_deg_zero n r) x

/-- The projection to the even degrees at a position. -/
noncomputable def evenAt : X.moduleAt a ⟶ X.moduleAt a :=
  PresheafOfModules.homMk
    { app := fun n => AddCommGrpCat.ofHom ((X.obj.obj n).obj (X.positionAt a n)).evenMap
      naturality := fun _ _ f => AddCommGrpCat.ext fun x =>
        (DGModule.map_degreeScale _ _ _ (fun h => X.levelMap_mem a f h) x).symm }
    fun n r x => DGModule.degreeScale_smul _ _ (X.mem_deg_zero n r) x

theorem differentialAt_comp_self : X.differentialAt a ≫ X.differentialAt a = 0 :=
  PresheafOfModules.hom_ext fun n => ModuleCat.hom_ext (LinearMap.ext fun x =>
    ((X.obj.obj n).obj (X.positionAt a n)).d_d x)

theorem signAt_comp_self : X.signAt a ≫ X.signAt a = 𝟙 _ :=
  PresheafOfModules.hom_ext fun _ => ModuleCat.hom_ext (LinearMap.ext fun x =>
    DGModule.signMap_signMap _ x)

theorem signAt_comp_differentialAt :
    X.signAt a ≫ X.differentialAt a = -(X.differentialAt a ≫ X.signAt a) :=
  PresheafOfModules.hom_ext fun _ => ModuleCat.hom_ext (LinearMap.ext fun x =>
    (neg_eq_iff_eq_neg.2 (DGModule.signMap_d _ x)).symm)

theorem evenAt_comp_self : X.evenAt a ≫ X.evenAt a = X.evenAt a :=
  PresheafOfModules.hom_ext fun _ => ModuleCat.hom_ext (LinearMap.ext fun x =>
    DGModule.evenMap_evenMap _ x)

theorem evenAt_comp_differentialAt :
    X.evenAt a ≫ X.differentialAt a = X.differentialAt a ≫ (𝟙 _ - X.evenAt a) :=
  PresheafOfModules.hom_ext fun _ => ModuleCat.hom_ext (LinearMap.ext fun x =>
    DGModule.d_evenMap _ x)

theorem evenAt_sub : X.evenAt a - (𝟙 _ - X.evenAt a) = X.signAt a :=
  PresheafOfModules.hom_ext fun _ => ModuleCat.hom_ext (LinearMap.ext fun x =>
    DGModule.evenMap_sub_eq_signMap _ x)

end DerivedGeometry.SimplicialModuleTuple
