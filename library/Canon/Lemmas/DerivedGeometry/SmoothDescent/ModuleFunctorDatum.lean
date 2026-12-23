import Canon.Lemmas.DerivedGeometry.SmoothDescent.AtlasCover
import Canon.Lemmas.DerivedGeometry.SmoothDescent.HeartPullback

/-!
# The descent datum of a functor of modules

Let a functor on the homotopy category of points give modules over the rings of the points, such
that every map out of a point `u i` is a base change.  Its values at the `u i` form a descent datum:
the two pullbacks to a point of `U ×_Y U` are identified through the value at that point.  The same
holds for a functor on a homotopy category that is equivalent to that of the points.

## Main definitions and results

* `DerivedGeometry.PointModules.descentDatum`: the datum.
* `DerivedGeometry.TuplePoints.exists_descentDatum`: the datum for an equivalent homotopy category.
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat
open SSet.Truncated (HomotopyCategory)
open SSet.Truncated.HomotopyCategory (homMk)

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {B Y : SSet.{u + 1}} {π : B ⟶ nerve (CommAlgCat.{u} k)}
  {q : Y ⟶ B} {ι : Type (u + 1)} {u : ι → Y _⦋0⦌}

namespace PointModules

variable (G : ((truncation 2).obj Y).HomotopyCategory ⥤ RingModule k)
  (ρ : pointRingFunctor π q ≅ G ⋙ RingModule.ringFunctor)

/-- The ring of a point, in the ring of the functor there. -/
abbrev ringHom (z : Y _⦋0⦌) : pointRing π q z →+* (G.obj (hoObj z)).ring :=
  (ρ.hom.app (hoObj z)).hom.toRingHom

/-- The module of the functor at a point, over the ring of the point. -/
abbrev module (z : Y _⦋0⦌) : ModuleCat.{u} (pointRing π q z) :=
  (ModuleCat.restrictScalars (ringHom G ρ z)).obj (G.obj (hoObj z)).module

/-- The rings commute with a map of points. -/
theorem ringHom_comp {z z' : Y _⦋0⦌} (e : SSet.Edge z z') (r : pointRing π q z) :
    (G.map (homMk e.toTruncated)).ring.hom (ringHom G ρ z r) =
      ringHom G ρ z' ((pointMap π q e).hom r) :=
  (ConcreteCategory.congr_hom (ρ.hom.naturality (homMk e.toTruncated)) r).symm.trans
    (congrArg (fun φ : pointRing π q z ⟶ pointRing π q z' => ringHom G ρ z' (φ.hom r))
      (pointRingFunctor_map_homMk π q e))

/-- The map of modules of a map of points. -/
def map {z z' : Y _⦋0⦌} (e : SSet.Edge z z') :
    module G ρ z →ₛₗ[(pointMap π q e).hom.toRingHom] module G ρ z' where
  toFun := (G.map (homMk e.toTruncated)).map
  map_add' := map_add (G.map (homMk e.toTruncated)).map
  map_smul' r m := ((G.map (homMk e.toTruncated)).map_smul _ _).trans
    (congrArg (fun a : (G.obj (hoObj z')).ring => a • (G.map (homMk e.toTruncated)).map m)
      (ringHom_comp G ρ e r))

/-- When the functor takes the class of a map of points to a base change, so is its map of
modules. -/
theorem isSemilinearBaseChange_map {z z' : Y _⦋0⦌} (e : SSet.Edge z z')
    (h : (RingModule.Hom.semilinear (G.map (homMk e.toTruncated))).IsSemilinearBaseChange) :
    (map G ρ e).IsSemilinearBaseChange := by
  let ε : pointRing π q z ≃+* (G.obj (hoObj z)).ring :=
    (CommAlgCat.algEquivOfIso (ρ.app (hoObj z))).toRingEquiv
  let ε' : pointRing π q z' ≃+* (G.obj (hoObj z')).ring :=
    (CommAlgCat.algEquivOfIso (ρ.app (hoObj z'))).toRingEquiv
  let incl : module G ρ z →ₛₗ[ringHom G ρ z] (G.obj (hoObj z)).module :=
    { toFun := id, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let back : (G.obj (hoObj z')).module →ₛₗ[ε'.symm.toRingHom] module G ρ z' :=
    { toFun := id
      map_add' := fun _ _ => rfl
      map_smul' := fun a m => (congrArg
        (fun b : (G.obj (hoObj z')).ring => b • (show (G.obj (hoObj z')).module from m))
          (ε'.apply_symm_apply a)).symm }
  have h₁ : incl.IsSemilinearBaseChange :=
    LinearMap.IsSemilinearBaseChange.of_bijective (g := incl) ε.bijective Function.bijective_id
  have h₂ : back.IsSemilinearBaseChange :=
    LinearMap.IsSemilinearBaseChange.of_bijective (g := back) ε'.symm.bijective
      Function.bijective_id
  exact (h₂.compAlong h rfl).compAlong h₁
    (RingHom.ext fun r => ε'.eq_symm_apply.2 (ringHom_comp G ρ e r).symm)

/-- The map of points of a point over `z` of the affine of `u i`. -/
abbrev legEdge {i : ι} {z : Y _⦋0⦌} (x : PointOver u i z) : SSet.Edge (u i) z :=
  SSet.Edge.mk (slicePointEdge x.1).edge (slicePointEdge x.1).src_eq
    ((slicePointEdge x.1).tgt_eq.trans x.2)

/-- The module at `u i`, in that at a point over which it has a point. -/
abbrev legMap {i : ι} {z : Y _⦋0⦌} (x : PointOver u i z) :
    module G ρ (u i) →ₛₗ[projectionMap π q u x] module G ρ z :=
  map G ρ (legEdge x)

/-- Along a map of points of the affine of `u i` the maps of modules compose. -/
theorem map_legMap [Quasicategory Y] {i : ι} {z z' : Y _⦋0⦌} {x : PointOver u i z}
    {x' : PointOver u i z'} (e : SSet.Edge x.1 x'.1) (E : SSet.Edge z z')
    (h : (e.map (atlasMap u i)).edge = E.edge) (m : module G ρ (u i)) :
    map G ρ E (legMap G ρ x m) = legMap G ρ x' m := by
  obtain ⟨x, rfl⟩ := x
  obtain ⟨x', rfl⟩ := x'
  obtain rfl : e.map (atlasMap u i) = E := SSet.Edge.ext h
  obtain ⟨t⟩ := nonempty_compStruct_slicePointEdge e
  have h₁ := (G.map_comp _ _).symm.trans
    (congrArg G.map (Truncated.HomotopyCategory.homMk_comp_homMk t.toTruncated))
  exact congrArg (fun f : G.obj (hoObj (u i)) ⟶ G.obj (hoObj _) => f.map m) h₁

variable (hbc : ∀ {i : ι} {z : Y _⦋0⦌} (x : PointOver u i z),
  (legMap G ρ x).IsSemilinearBaseChange)

/-- The pullback along a leg of the module at `u i` is the module at its end. -/
def legEquiv {i : ι} {z : Y _⦋0⦌} (x : PointOver u i z) :
    ((ModuleCat.extendScalars (projectionMap π q u x)).obj (module G ρ (u i)) : ModuleCat.{u} _)
      ≃ₗ[pointRing π q z] module G ρ z :=
  (ModuleCat.isSemilinearBaseChange_oneTmul _ _).equivOfBaseChange (hbc x)

/-- The value at `1 ⊗ m`. -/
theorem legEquiv_oneTmul {i : ι} {z : Y _⦋0⦌} (x : PointOver u i z) (m : module G ρ (u i)) :
    legEquiv G ρ hbc x (ModuleCat.oneTmul (projectionMap π q u x) (module G ρ (u i)) m) =
      legMap G ρ x m :=
  LinearMap.IsSemilinearBaseChange.equivOfBaseChange_apply _ _ m

/-- The identifications are natural in maps of points of the affine of `u i`. -/
theorem legEquiv_extendScalarsMap [Quasicategory Y] {i : ι} {z z' : Y _⦋0⦌} {x : PointOver u i z}
    {x' : PointOver u i z'} (e : SSet.Edge x.1 x'.1) (E : SSet.Edge z z')
    (h : (e.map (atlasMap u i)).edge = E.edge)
    (c : projectionMap π q u x' =
      (pointMap π q E).hom.toRingHom.comp (projectionMap π q u x)) (v) :
    legEquiv G ρ hbc x' (extendScalarsMap c (module G ρ (u i)) v) =
      map G ρ E (legEquiv G ρ hbc x v) :=
  DFunLike.congr_fun ((ModuleCat.isSemilinearBaseChange_oneTmul
      (projectionMap π q u x) (module G ρ (u i))).hom_ext
    (g := (legEquiv G ρ hbc x').toLinearMap.compAlong
      (ModuleCat.toSemilinear (extendScalarsMap c (module G ρ (u i)))) (RingHom.id_comp _).symm)
    (g' := (map G ρ E).compAlong (legEquiv G ρ hbc x).toLinearMap (RingHom.comp_id _).symm)
    fun m => by
      refine (congrArg (legEquiv G ρ hbc x')
        (extendScalarsMap_one_tmul c (module G ρ (u i)) m)).trans ?_
      refine (legEquiv_oneTmul G ρ hbc x' m).trans (Eq.trans ?_
        (congrArg (map G ρ E) (legEquiv_oneTmul G ρ hbc x m)).symm)
      exact (map_legMap G ρ e E h m).symm) v

/-- The descent datum of a functor of modules. -/
def descentDatum [Quasicategory Y] [Fact (leftFibrations q)] : ModuleDescentDatum π q u where
  obj i := module G ρ (u i)
  glue i j w := ((legEquiv G ρ hbc (overlap.fst w)).trans
    (legEquiv G ρ hbc (overlap.snd w)).symm).toModuleIso
  natural i j w w' e := by
    refine ModuleCat.hom_ext (LinearMap.ext fun v =>
      (legEquiv G ρ hbc (overlap.snd w')).injective ?_)
    refine (legEquiv_extendScalarsMap G ρ hbc (x := overlap.snd w) (x' := overlap.snd w')
      (e.map ((overlap u i j).ι ≫ CartesianMonoidalCategory.snd _ _ ≫
        CartesianMonoidalCategory.snd _ _)) (overlap.edge e) e.edge.2.2
        (overlap.projectionMap_snd π q e) _).trans ?_
    refine Eq.trans ?_ ((legEquiv G ρ hbc (overlap.snd w')).apply_symm_apply _).symm
    refine (congrArg (map G ρ (overlap.edge e))
      ((legEquiv G ρ hbc (overlap.snd w)).apply_symm_apply _)).trans ?_
    exact (legEquiv_extendScalarsMap G ρ hbc (x := overlap.fst w) (x' := overlap.fst w')
      (e.map ((overlap u i j).ι ≫ CartesianMonoidalCategory.snd _ _ ≫
        CartesianMonoidalCategory.fst _ _)) (overlap.edge e) e.edge.2.1
        (overlap.projectionMap_fst π q e) v).symm
  cocycle i j l w := ModuleCat.hom_ext (LinearMap.ext fun v =>
    (congrArg (legEquiv G ρ hbc (overlap.snd (tripleOverlap.p₁₃ w))).symm
      ((legEquiv G ρ hbc (overlap.snd (tripleOverlap.p₁₂ w))).apply_symm_apply _)).symm)

end PointModules

namespace TuplePoints

variable {A : SSet.{u + 1}} (t : A ⟶ Y)
  (H : ((truncation 2).obj A).HomotopyCategory ⥤ RingModule k)
  (ρ : (hoFunctor.map t).toFunctor ⋙ pointRingFunctor π q ≅ H ⋙ RingModule.ringFunctor)
  [(hoFunctor.map t).toFunctor.IsEquivalence]

/-- The functor of modules, on the homotopy category of the points. -/
abbrev pointFunctor : ((truncation 2).obj Y).HomotopyCategory ⥤ RingModule k :=
  (hoFunctor.map t).toFunctor.inv ⋙ H

/-- Its rings are those of the points. -/
def pointFunctorRings : pointRingFunctor π q ≅ pointFunctor t H ⋙ RingModule.ringFunctor :=
  (Functor.leftUnitor _).symm ≪≫ Functor.isoWhiskerRight
    (hoFunctor.map t).toFunctor.asEquivalence.counitIso.symm (pointRingFunctor π q) ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (hoFunctor.map t).toFunctor.inv ρ ≪≫
      (Functor.associator _ _ _).symm

/-- The map to the module of the functor at a point of `A` from that at its image. -/
abbrev pointUnitMap (v : A _⦋0⦌) : (pointFunctor t H).obj (hoObj (t.app _ v)) ⟶ H.obj (hoObj v) :=
  H.map ((hoFunctor.map t).toFunctor.asEquivalence.unitInv.app (hoObj v))

/-- The identifications of the rings agree. -/
theorem pointFunctorRings_pointUnitMap (v : A _⦋0⦌) :
    (pointFunctorRings t H ρ).hom.app (hoObj (t.app _ v)) ≫ (pointUnitMap t H v).ring =
      ρ.hom.app (hoObj v) := by
  let e := (hoFunctor.map t).toFunctor.asEquivalence
  let p := pointRingFunctor π q
  have h₀ : (pointFunctorRings t H ρ).hom.app (hoObj (t.app _ v)) =
      p.map (e.counitInv.app (e.functor.obj (hoObj v))) ≫
        ρ.hom.app (e.inverse.obj (e.functor.obj (hoObj v))) :=
    (Category.id_comp _).trans (congrArg (p.map _ ≫ ·)
      ((Category.id_comp _).trans (Category.comp_id _)))
  have h₁ : ρ.hom.app (e.inverse.obj (e.functor.obj (hoObj v))) ≫ (pointUnitMap t H v).ring =
      p.map (e.functor.map (e.unitInv.app (hoObj v))) ≫ ρ.hom.app (hoObj v) :=
    (ρ.hom.naturality (e.unitInv.app (hoObj v))).symm
  refine (congrArg (· ≫ (pointUnitMap t H v).ring) h₀).trans ((Category.assoc _ _ _).trans
    ((congrArg (p.map _ ≫ ·) h₁).trans ((Category.assoc _ _ _).symm.trans ?_)))
  exact (congrArg (· ≫ ρ.hom.app (hoObj v)) ((p.map_comp _ _).symm.trans ((congrArg p.map
    (e.counitInv_functor_comp (hoObj v))).trans (p.map_id _)))).trans (Category.id_comp _)

/-- At the image of a point of `A` the module is that of the functor at the point. -/
def pointFunctorEquiv (v : A _⦋0⦌) :
    PointModules.module (pointFunctor t H) (pointFunctorRings t H ρ) (t.app _ v)
      ≃ₗ[pointRing π q (t.app _ v)] pointModule t H ρ v where
  toFun := (pointUnitMap t H v).map
  invFun := (H.map ((hoFunctor.map t).toFunctor.asEquivalence.unit.app (hoObj v))).map
  map_add' := map_add (pointUnitMap t H v).map
  map_smul' r m := ((pointUnitMap t H v).map_smul _ _).trans
    (congrArg (fun a : (H.obj (hoObj v)).ring => a • (pointUnitMap t H v).map m)
      (ConcreteCategory.congr_hom (pointFunctorRings_pointUnitMap t H ρ v) r))
  left_inv m := congrArg (fun f : (pointFunctor t H).obj (hoObj (t.app _ v)) ⟶ _ => f.map m)
    ((H.map_comp _ _).symm.trans ((congrArg H.map
      ((hoFunctor.map t).toFunctor.asEquivalence.unitIso.inv_hom_id_app (hoObj v))).trans
        (H.map_id _)))
  right_inv m := congrArg (fun f : H.obj (hoObj v) ⟶ _ => f.map m)
    ((H.map_comp _ _).symm.trans ((congrArg H.map
      ((hoFunctor.map t).toFunctor.asEquivalence.unitIso.hom_inv_id_app (hoObj v))).trans
        (H.map_id _)))

/-- The identifications are natural in maps of points of `A`. -/
theorem pointFunctorEquiv_map {v v' : A _⦋0⦌} (E : SSet.Edge v v') (m) :
    pointFunctorEquiv t H ρ v' (PointModules.map (pointFunctor t H) (pointFunctorRings t H ρ)
        (E.map t) m) = (H.map (homMk E.toTruncated)).map (pointFunctorEquiv t H ρ v m) :=
  congrArg (fun f : (pointFunctor t H).obj (hoObj (t.app _ v)) ⟶ H.obj (hoObj v') => f.map m)
    ((H.map_comp _ _).symm.trans ((congrArg H.map
      ((hoFunctor.map t).toFunctor.asEquivalence.unitIso.inv.naturality
        (homMk E.toTruncated))).trans (H.map_comp _ _)))

variable [Quasicategory A] [Quasicategory Y] [Fact (leftFibrations q)]

/-- **The descent datum of a functor of modules** in which the maps out of the points equivalent to
the `u i` are base changes. -/
theorem exists_descentDatum
    (hbc : ∀ {i : ι} {v v' : A _⦋0⦌} (E : SSet.Edge v v'),
      Nonempty (hoObj (t.app _ v) ≅ hoObj (u i)) →
        (RingModule.Hom.semilinear (H.map (homMk E.toTruncated))).IsSemilinearBaseChange) :
    ∃ (D : ModuleDescentDatum π q u) (φ : ∀ (i : ι) (v : A _⦋0⦌) (x : PointOver u i (t.app _ v)),
        ((ModuleCat.extendScalars (projectionMap π q u x)).obj (D.obj i) :
          ModuleCat.{u} _) ≃ₗ[pointRing π q (t.app _ v)] pointModule t H ρ v),
      (∀ i i' v x y m, φ i' v y ((D.iso i i' (t.app _ v) x y).hom m) = φ i v x m) ∧
      ∀ (i : ι) (v v' : A _⦋0⦌) (E : SSet.Edge v v') (x : PointOver u i (t.app _ v))
        (x' : PointOver u i (t.app _ v')) (s : SSet.Edge x.1 x'.1),
        (atlasMap u i).app _ s.edge = (E.map t).edge → ∀ m,
          φ i v' x' (ModuleCat.oneTmul (projectionMap π q u x') (D.obj i) m) =
            (H.map (homMk E.toTruncated)).map
              (φ i v x (ModuleCat.oneTmul (projectionMap π q u x) (D.obj i) m)) := by
  let G := pointFunctor t H
  let ρ' := pointFunctorRings t H ρ
  have hG : ∀ {i : ι} {z : Y _⦋0⦌} (x : PointOver u i z),
      (PointModules.legMap G ρ' x).IsSemilinearBaseChange := fun {i z} x => by
    refine PointModules.isSemilinearBaseChange_map G ρ' _ ?_
    obtain ⟨E, hE⟩ := TwoCells.exists_homMk_eq ((hoFunctor.map t).toFunctor.inv.map
      (homMk (PointModules.legEdge x).toTruncated))
    exact (congrArg (fun c => (RingModule.Hom.semilinear (H.map c)).IsSemilinearBaseChange) hE).mp
      (hbc E ⟨(hoFunctor.map t).toFunctor.asEquivalence.counitIso.app (hoObj (u i))⟩)
  refine ⟨PointModules.descentDatum G ρ' hG, fun i v x =>
    (PointModules.legEquiv G ρ' hG x).trans (pointFunctorEquiv t H ρ v), fun i i' v x y m =>
      congrArg (pointFunctorEquiv t H ρ v)
        ((PointModules.legEquiv G ρ' hG y).apply_symm_apply _), fun i v v' E x x' s hs m => ?_⟩
  refine (congrArg (pointFunctorEquiv t H ρ v') ((PointModules.legEquiv_oneTmul G ρ' hG x' m).trans
    (PointModules.map_legMap G ρ' s (E.map t) hs m).symm)).trans ?_
  refine (pointFunctorEquiv_map t H ρ E _).trans ?_
  exact congrArg (fun n => (H.map (homMk E.toTruncated)).map (pointFunctorEquiv t H ρ v n))
    (PointModules.legEquiv_oneTmul G ρ' hG x m).symm

end TuplePoints

end DerivedGeometry

end
