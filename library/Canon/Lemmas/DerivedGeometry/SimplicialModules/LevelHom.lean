import Canon.Lemmas.DerivedGeometry.SimplicialModules.LevelModules
import Mathlib.Algebra.Category.ModuleCat.Presheaf.ChangeOfRings

/-!
# The maps of simplicial modules given by maps of tuples

A map of tuples that sends exactly one position to a position gives a map of the simplicial
modules there, semilinear over its map of simplicial rings.

## Main definitions and results

* `DerivedGeometry.SimplicialModuleTuple.ringMap h`, `restrictAt`, `homAt h ha`.
-/

universe u

open CategoryTheory Opposite Simplicial InfinityCat DerivedGeometry.Koszul

namespace DerivedGeometry.SimplicialModuleTuple

variable {k : Type u} [CommRing k] {X Y : SimplicialModuleTuple k} (h : X ⟶ Y)

/-- The map of simplicial rings of a map of tuples. -/
noncomputable abbrev ringMap : X.ringPresheaf ⟶ Y.ringPresheaf :=
  Functor.whiskerRight (Functor.whiskerRight ((toSimplicialAlgebra k).map h)
    (forget₂ (CommAlgCat.{u} k) CommRingCat)) (forget₂ CommRingCat RingCat)

variable (b : Fin (Y.obj.obj (op ⦋0⦌)).index.card)

/-- The simplicial module of the target at a position, over the rings of the source. -/
noncomputable abbrev restrictAt : PresheafOfModules.{u} X.ringPresheaf :=
  (PresheafOfModules.restrictScalars (ringMap h)).obj (Y.moduleAt b)

/-- The differential of the restricted module. -/
noncomputable abbrev restrictDifferential : restrictAt h b ⟶ restrictAt h b :=
  (PresheafOfModules.restrictScalars (ringMap h)).map (Y.differentialAt b)

/-- The sign of the restricted module. -/
noncomputable abbrev restrictSign : restrictAt h b ⟶ restrictAt h b :=
  (PresheafOfModules.restrictScalars (ringMap h)).map (Y.signAt b)

/-- The even part of the restricted module. -/
noncomputable abbrev restrictEven : restrictAt h b ⟶ restrictAt h b :=
  (PresheafOfModules.restrictScalars (ringMap h)).map (Y.evenAt b)

variable {b} {a : Fin (X.obj.obj (op ⦋0⦌)).index.card}
  (ha : fibre (h.hom.app (op ⦋0⦌)).indexHom b = {a})
include ha

/-- The position is the only one over its image at every level. -/
theorem fibre_app_positionAt (n : SimplexCategoryᵒᵖ) :
    fibre (h.hom.app n).indexHom (Y.positionAt b n) = {X.positionAt a n} := by
  have key : ∀ {m m' l l' : FinPtd.{u}} (e : m = m') (e' : l = l') (g : m' ⟶ l') (i : Fin m.card)
      (j : Fin l.card), (eqToHom e ≫ g ≫ eqToHom e'.symm : m ⟶ l) i = some j ↔
        g (Fin.cast (congrArg FinPtd.card e) i) = some (Fin.cast (congrArg FinPtd.card e') j) := by
    rintro m _ l _ rfl rfl g i j
    simp
  ext c
  rw [mem_fibre, Finset.mem_singleton, X.indexHom_app h n, key _ (Y.index_eq n)]
  refine (mem_fibre (α := (h.hom.app (op ⦋0⦌)).indexHom) (j := b)).symm.trans ?_
  rw [ha, Finset.mem_singleton]
  simp only [positionAt, Fin.ext_iff, Fin.val_cast]

/-- The additive map of a map of tuples at a position and a level. -/
noncomputable def levelHom (n : SimplexCategoryᵒᵖ) :
    ((X.obj.obj n).obj (X.positionAt a n)).carrier →+
      ((Y.obj.obj n).obj (Y.positionAt b n)).carrier :=
  ((h.hom.app n).maps (Y.positionAt b n)).extend
    ((fibre_app_positionAt h ha n).symm ▸ Finset.mem_singleton_self _)

theorem levelHom_naturality {n l : SimplexCategoryᵒᵖ} (f : n ⟶ l)
    (x : ((X.obj.obj n).obj (X.positionAt a n)).carrier) :
    levelHom h ha l (X.levelMap a f x) = Y.levelMap b f (levelHom h ha n x) := by
  have key : ∀ (g g' : X.obj.obj n ⟶ Y.obj.obj l) (_ : g = g')
      (hg : X.positionAt a n ∈ fibre g.indexHom (Y.positionAt b l))
      (hg' : X.positionAt a n ∈ fibre g'.indexHom (Y.positionAt b l)),
      (g.maps (Y.positionAt b l)).extend hg x = (g'.maps (Y.positionAt b l)).extend hg' x := by
    rintro g _ rfl hg hg'
    rfl
  have h₁ : fibre (X.obj.map f ≫ h.hom.app l).indexHom (Y.positionAt b l) =
      {X.positionAt a n} := by
    ext c
    rw [Finset.mem_singleton, mem_fibre]
    change ((X.obj.map f).indexHom ≫ (h.hom.app l).indexHom) c = _ ↔ _
    rw [X.indexHom_map]
    change ((eqToHom _ : (X.obj.obj n).index ⟶ _) c).bind _ = _ ↔ _
    rw [eqToHom_positionAt, Option.bind_some, ← mem_fibre, fibre_app_positionAt h ha,
      Finset.mem_singleton]
    simp only [positionAt, Fin.ext_iff, Fin.val_cast]
  have h₂ : fibre (h.hom.app n ≫ Y.obj.map f).indexHom (Y.positionAt b l) =
      {X.positionAt a n} := by
    rw [← h.hom.naturality f]
    exact h₁
  refine (ModuleTuple.extend_comp_maps (X.obj.map f) (h.hom.app l) (X.fibre_map_positionAt a f)
    (fibre_app_positionAt h ha l) h₁ x).symm.trans ?_
  refine (key _ _ (h.hom.naturality f) _ (h₂.symm ▸ Finset.mem_singleton_self _)).trans ?_
  exact ModuleTuple.extend_comp_maps (h.hom.app n) (Y.obj.map f) (fibre_app_positionAt h ha n)
    (Y.fibre_map_positionAt b f) h₂ x

/-- The map of simplicial modules of a map of tuples at a position. -/
noncomputable def homAt : X.moduleAt a ⟶ restrictAt h b :=
  PresheafOfModules.homMk
    { app := fun n => AddCommGrpCat.ofHom (levelHom h ha n)
      naturality := fun _ _ f => AddCommGrpCat.ext fun x => levelHom_naturality h ha f x }
    fun n r x => MultilinearMap.extend_smul _ (fibre_app_positionAt h ha n) r x

theorem differentialAt_comp_homAt :
    X.differentialAt a ≫ homAt h ha = homAt h ha ≫ restrictDifferential h b :=
  PresheafOfModules.hom_ext fun n => ModuleCat.hom_ext (LinearMap.ext fun x =>
    MultilinearMap.extend_d _ (fibre_app_positionAt h ha n) x)

theorem signAt_comp_homAt : X.signAt a ≫ homAt h ha = homAt h ha ≫ restrictSign h b :=
  PresheafOfModules.hom_ext fun n => ModuleCat.hom_ext (LinearMap.ext fun x =>
    DGModule.map_signMap _ _ (fun hu => MultilinearMap.extend_mem _
      (fibre_app_positionAt h ha n) hu) x)

theorem evenAt_comp_homAt : X.evenAt a ≫ homAt h ha = homAt h ha ≫ restrictEven h b :=
  PresheafOfModules.hom_ext fun n => ModuleCat.hom_ext (LinearMap.ext fun x =>
    DGModule.map_degreeScale _ _ _ (fun hu => MultilinearMap.extend_mem _
      (fibre_app_positionAt h ha n) hu) x)

end DerivedGeometry.SimplicialModuleTuple
