import Canon.Lemmas.DerivedGeometry.AnimatedDG.ResolutionComparison
import Canon.Lemmas.DerivedGeometry.Cells.Basic
import Canon.Lemmas.DerivedGeometry.EtaleLift.SquareCoCartesian
import Canon.Lemmas.DerivedGeometry.ReducedPoints.TowerMappingSpace

/-!
# Pushing cells forward along a map

Cells attached to `B` along cycles push forward along `φ : B ⟶ B'` to cells attached to `B'`
along the images of the cycles, and the maps out of the square of the four algebras form a
pullback square of mapping spaces.

* `DerivedGeometry.CellExtension.pushCells`: the map of the two extensions.
* `DerivedGeometry.isPullback_mapsPrecomp_pushCells`: the pullback square of mapping spaces.
* `DerivedGeometry.eHomWhiskerRight_homOfMap`: composition in `semifreeAlgebras` is composition
  of maps of algebras on mapping spaces.
-/

universe w v u

open CategoryTheory Opposite Simplicial SimplicialCategory Limits

namespace CoherentNerve

variable {C : Type w} [Category.{v} C] [SimplicialCategory C]

/-- Whiskering a mapping object is composition with the morphism. -/
theorem eHomWhiskerRight_eq_sPrecomp {X X' : C} (f : X ⟶ X') (Y : C) :
    eHomWhiskerRight SSet f Y = sPrecomp f Y := by
  ext d x
  refine congrArg (fun y => (sHomComp X X' Y).app d (y, x)) ?_
  exact (congrArg ((eHomEquiv SSet f).app d) (Subsingleton.elim (α := PUnit) _ _)).trans
    (NatTrans.naturality_apply (eHomEquiv SSet f) (d.unop.const ⦋0⦌ 0).op PUnit.unit)

end CoherentNerve

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- Composition with the morphism of a map of algebras, on mapping spaces. -/
theorem eHomWhiskerRight_homOfMap {R E : (semifreeAlgebras k).Obj} (ι : R.1 ⟶ E.1)
    (Z : (semifreeAlgebras k).Obj) :
    eHomWhiskerRight SSet (homOfMap ι) Z = mapsPrecomp Z.1 ι := by
  rw [CoherentNerve.eHomWhiskerRight_eq_sPrecomp]
  ext d y
  apply (mapsUnderFormsEquiv R.1 Z.1 d).injective
  exact (underlyingMap_sPrecomp ι Z d y).trans
    (mapsUnderFormsEquiv_mapsPrecomp Z.1 ι d y).symm

/-- Composition with a map, as composition of algebras on mapping spaces. -/
theorem sPrecomp_homOfMap {X Y : (semifreeAlgebras k).Obj} (f : X.1 ⟶ Y.1)
    (Z : (semifreeAlgebras k).Obj) :
    CoherentNerve.sPrecomp (homOfMap f) Z = mapsPrecomp Z.1 f :=
  (CoherentNerve.eHomWhiskerRight_eq_sPrecomp _ _).symm.trans (eHomWhiskerRight_homOfMap f Z)

variable [Algebra ℚ k] {B B' : CommDGAlgCat.{u} k} {ι : Type u} (d : ι → ℕ)
  (z : ι → B.obj.carrier) (hz : ∀ i, z i ∈ B.obj.deg ((d i : ℤ) - 1))
  (hdz : ∀ i, B.obj.d (z i) = 0) (φ : B ⟶ B')

/-- The map out of cells has the given restriction. -/
theorem CellExtension.incl_liftCycles {S : CommDGAlgCat.{u} k} (g : B ⟶ S)
    {y : ι → S.obj.carrier} (hy : ∀ i, y i ∈ S.obj.deg (d i : ℤ))
    (h : ∀ i, S.obj.d (y i) = g.hom.toAlgHom (z i)) :
    (CellExtension.ofCycles B d z hz hdz).incl ≫ CellExtension.liftCycles d z hz hdz g hy h = g :=
  CellExtension.incl_lift (E := CellExtension.ofCycles B d z hz hdz) g hy _

/-- The map out of cells has the given values on them. -/
theorem CellExtension.liftCycles_gen {S : CommDGAlgCat.{u} k} (g : B ⟶ S)
    {y : ι → S.obj.carrier} (hy : ∀ i, y i ∈ S.obj.deg (d i : ℤ))
    (h : ∀ i, S.obj.d (y i) = g.hom.toAlgHom (z i)) (i : ι) :
    (CellExtension.liftCycles d z hz hdz g hy h).hom.toAlgHom
      ((CellExtension.ofCycles B d z hz hdz).gen i) = y i :=
  CellExtension.lift_gen (E := CellExtension.ofCycles B d z hz hdz) g hy _ i

omit [Algebra ℚ k] in
/-- The image of a cycle is a cycle. -/
theorem d_map_eq_zero (i : ι) (h : ∀ i, B.obj.d (z i) = 0) :
    B'.obj.d (φ.hom.toAlgHom (z i)) = 0 := by
  rw [← φ.hom.map_d, h, map_zero]

/-- Cells attached along the images of given cycles. -/
noncomputable abbrev CellExtension.pushedCells : CellExtension B' :=
  CellExtension.ofCycles B' d (fun i => φ.hom.toAlgHom (z i)) (fun i => φ.hom.map_mem (hz i))
    (fun i => d_map_eq_zero z φ i hdz)

/-- The map from cells to the pushed forward cells. -/
noncomputable def CellExtension.pushCells :
    (CellExtension.ofCycles B d z hz hdz).total ⟶ (CellExtension.pushedCells d z hz hdz φ).total :=
  CellExtension.liftCycles d z hz hdz (φ ≫ (CellExtension.pushedCells d z hz hdz φ).incl)
    (fun i => CellExtension.gen_mem (CellExtension.pushedCells d z hz hdz φ) i)
    fun i => CellExtension.ofCycles_d_gen (B := B') d (fun i => φ.hom.toAlgHom (z i))
      (fun i => φ.hom.map_mem (hz i)) (fun i => d_map_eq_zero z φ i hdz) i

theorem CellExtension.incl_pushCells :
    (CellExtension.ofCycles B d z hz hdz).incl ≫ CellExtension.pushCells d z hz hdz φ =
      φ ≫ (CellExtension.pushedCells d z hz hdz φ).incl :=
  CellExtension.incl_liftCycles d z hz hdz _ _ _

theorem CellExtension.pushCells_gen (i : ι) :
    (CellExtension.pushCells d z hz hdz φ).hom.toAlgHom
        ((CellExtension.ofCycles B d z hz hdz).gen i) =
      (CellExtension.pushedCells d z hz hdz φ).gen i :=
  CellExtension.liftCycles_gen d z hz hdz _ _ _ i

/-- **Maps out of pushed forward cells are a pullback.** -/
theorem isPullback_mapsPrecomp_pushCells (S : CommDGAlgCat.{u} k) :
    IsPullback (mapsPrecomp S (CellExtension.pushCells d z hz hdz φ))
      (mapsPrecomp S (CellExtension.pushedCells d z hz hdz φ).incl)
      (mapsPrecomp S (CellExtension.ofCycles B d z hz hdz).incl) (mapsPrecomp S φ) := by
  let E := CellExtension.ofCycles B d z hz hdz
  let E' := CellExtension.pushedCells d z hz hdz φ
  let ψ := CellExtension.pushCells d z hz hdz φ
  refine IsPullback.of_forall_isPullback_app fun m => ?_
  rw [Types.isPullback_iff]
  refine ⟨?_, fun x y h => ?_, fun x y h => ?_⟩
  · rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← mapsPrecomp_comp, ← mapsPrecomp_comp,
      CellExtension.incl_pushCells]
  · apply (mapsUnderFormsEquiv E'.total S m).injective
    have h₁ := congrArg (mapsUnderFormsEquiv E.total S m) h.1
    have h₂ := congrArg (mapsUnderFormsEquiv B' S m) h.2
    rw [mapsUnderFormsEquiv_mapsPrecomp, mapsUnderFormsEquiv_mapsPrecomp] at h₁ h₂
    refine CellExtension.hom_ext (E := E') h₂ fun i => ?_
    rw [← CellExtension.pushCells_gen]
    exact congrArg (fun F : E.total ⟶ (tensorForms S).obj m => F.hom.toAlgHom (E.gen i)) h₁
  · have h₁ := congrArg (mapsUnderFormsEquiv B S m) h
    rw [mapsUnderFormsEquiv_mapsPrecomp, mapsUnderFormsEquiv_mapsPrecomp] at h₁
    let X := mapsUnderFormsEquiv E.total S m x
    let Y := mapsUnderFormsEquiv B' S m y
    have hX (i : ι) : ((tensorForms S).obj m).obj.d (X.hom.toAlgHom (E.gen i)) =
        Y.hom.toAlgHom (φ.hom.toAlgHom (z i)) := by
      rw [← X.hom.map_d, CellExtension.ofCycles_d_gen]
      exact congrArg (fun F : B ⟶ (tensorForms S).obj m => F.hom.toAlgHom (z i)) h₁
    let G : E'.total ⟶ (tensorForms S).obj m :=
      CellExtension.liftCycles d (fun i => φ.hom.toAlgHom (z i)) (fun i => φ.hom.map_mem (hz i))
        (fun i => d_map_eq_zero z φ i hdz) Y (fun i => X.hom.map_mem (E.gen_mem i)) hX
    have hG₁ : E'.incl ≫ G = Y := CellExtension.incl_liftCycles d _ _ _ Y _ _
    refine ⟨(mapsUnderFormsEquiv E'.total S m).symm G, ?_, ?_⟩
    · apply (mapsUnderFormsEquiv E.total S m).injective
      rw [mapsUnderFormsEquiv_mapsPrecomp, Equiv.apply_symm_apply]
      refine CellExtension.hom_ext (E := E) ?_ fun i => ?_
      · rw [← Category.assoc, CellExtension.incl_pushCells, Category.assoc, hG₁]
        exact h₁.symm
      · show G.hom.toAlgHom ((CellExtension.pushCells d z hz hdz φ).hom.toAlgHom (E.gen i)) = _
        rw [CellExtension.pushCells_gen]
        exact CellExtension.liftCycles_gen d _ _ _ Y _ _ i
    · apply (mapsUnderFormsEquiv B' S m).injective
      rw [mapsUnderFormsEquiv_mapsPrecomp, Equiv.apply_symm_apply]
      exact hG₁

end DerivedGeometry
