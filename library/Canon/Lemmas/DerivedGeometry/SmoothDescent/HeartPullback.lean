import Canon.Lemmas.DerivedGeometry.SmoothDescent.HeartDescentDatum
import Canon.Lemmas.DerivedGeometry.SmoothDescent.HeartPointArrows
import Canon.Lemmas.DerivedGeometry.SmoothDescent.HeartSingleHomology

/-!
# The descent datum of a system is the pullback of a functor of modules

Let `t : A ⟶ Y` be fully faithful on homotopy categories, with a diagram over the universal tuples
of the points `u i`, and let a functor on the homotopy category of `A` give modules over the rings
of the images, in which every map is a base change.  When a system on labelled tuples is this
functor along the diagram, the modules of its descent datum are, after base change along a leg, the
modules of the functor, compatibly with pairs of legs and with maps of points.

## Main results

* `DerivedGeometry.TuplePoints.exists_pullbackEquiv`: the identifications.
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat
open SSet.Truncated (HomotopyCategory)
open SSet.Truncated.HomotopyCategory (homMk)

noncomputable section

namespace DerivedGeometry.TuplePoints

variable {k : Type u} [CommRing k] {B Y : SSet.{u + 1}} {π : B ⟶ nerve (CommAlgCat.{u} k)}
  {q : Y ⟶ B} {ι : Type (u + 1)} {u : ι → Y _⦋0⦌} {A : SSet.{u + 1}} (t : A ⟶ Y)
  (H : ((truncation 2).obj A).HomotopyCategory ⥤ RingModule k)
  (ρ : (hoFunctor.map t).toFunctor ⋙ pointRingFunctor π q ≅ H ⋙ RingModule.ringFunctor)

/-- The ring of the image of a point, in the ring of the functor there. -/
abbrev pointRingHom (v : A _⦋0⦌) : pointRing π q (t.app _ v) →+* (H.obj (hoObj v)).ring :=
  (ρ.hom.app (hoObj v)).hom.toRingHom

/-- The module of the functor at a point, over the ring of the image. -/
abbrev pointModule (v : A _⦋0⦌) : ModuleCat.{u} (pointRing π q (t.app _ v)) :=
  (ModuleCat.restrictScalars (pointRingHom t H ρ v)).obj (H.obj (hoObj v)).module

variable (π q) in
/-- The ring map of a class, between the rings of the images. -/
abbrev classRingMap {v v' : A _⦋0⦌} (c : hoObj v ⟶ hoObj v') :
    pointRing π q (t.app _ v) →+* pointRing π q (t.app _ v') :=
  ((pointRingFunctor π q).map ((hoFunctor.map t).toFunctor.map c)).hom.toRingHom

/-- The map of modules of a class. -/
def classModuleMap {v v' : A _⦋0⦌} (c : hoObj v ⟶ hoObj v') :
    pointModule t H ρ v →ₛₗ[classRingMap π q t c] pointModule t H ρ v' where
  toFun := (H.map c).map
  map_add' := map_add (H.map c).map
  map_smul' r m := ((H.map c).map_smul _ _).trans
    (congrArg (fun a : (H.obj (hoObj v')).ring => a • (H.map c).map m)
      (ConcreteCategory.congr_hom (ρ.hom.naturality c) r).symm)

/-- The maps of modules compose. -/
theorem classModuleMap_comp {v v' v'' : A _⦋0⦌} (c : hoObj v ⟶ hoObj v')
    (d : hoObj v' ⟶ hoObj v'') (m : pointModule t H ρ v) :
    classModuleMap t H ρ (c ≫ d) m = classModuleMap t H ρ d (classModuleMap t H ρ c m) :=
  congrArg (fun f : H.obj (hoObj v) ⟶ H.obj (hoObj v'') => f.map m) (H.map_comp c d)

/-- When the maps of edges are base changes, so are the maps of all classes. -/
theorem isSemilinearBaseChange_classModuleMap [Quasicategory A]
    (hbc : ∀ {v v' : A _⦋0⦌} (E : SSet.Edge v v'),
      (RingModule.Hom.semilinear (H.map (homMk E.toTruncated))).IsSemilinearBaseChange)
    {v v' : A _⦋0⦌} (c : hoObj v ⟶ hoObj v') :
    (classModuleMap t H ρ c).IsSemilinearBaseChange := by
  obtain ⟨E, rfl⟩ := TwoCells.exists_homMk_eq c
  let e : pointRing π q (t.app _ v) ≃+* (H.obj (hoObj v)).ring :=
    (CommAlgCat.algEquivOfIso (ρ.app (hoObj v))).toRingEquiv
  let e' : pointRing π q (t.app _ v') ≃+* (H.obj (hoObj v')).ring :=
    (CommAlgCat.algEquivOfIso (ρ.app (hoObj v'))).toRingEquiv
  let incl : pointModule t H ρ v →ₛₗ[pointRingHom t H ρ v] (H.obj (hoObj v)).module :=
    { toFun := id, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let back : (H.obj (hoObj v')).module →ₛₗ[e'.symm.toRingHom] pointModule t H ρ v' :=
    { toFun := id
      map_add' := fun _ _ => rfl
      map_smul' := fun a m => (congrArg
        (fun b : (H.obj (hoObj v')).ring => b • (show (H.obj (hoObj v')).module from m))
          (e'.apply_symm_apply a)).symm }
  have h₁ : incl.IsSemilinearBaseChange :=
    LinearMap.IsSemilinearBaseChange.of_bijective (g := incl) e.bijective Function.bijective_id
  have h₂ : back.IsSemilinearBaseChange :=
    LinearMap.IsSemilinearBaseChange.of_bijective (g := back) e'.symm.bijective
      Function.bijective_id
  let d := H.map (homMk E.toTruncated)
  have hring : classRingMap π q t (homMk E.toTruncated) = (e'.symm.toRingHom.comp
      d.ring.hom.toRingHom).comp (pointRingHom t H ρ v) :=
    RingHom.ext fun r => (e'.eq_symm_apply.2
      (ConcreteCategory.congr_hom (ρ.hom.naturality (homMk E.toTruncated)) r))
  exact (h₂.compAlong (hbc E) rfl).compAlong h₁ hring

variable (P : TuplePoints π q u) (M : BaseChangeSystem P.rings)
  [(hoFunctor.map t).toFunctor.Full] [(hoFunctor.map t).toFunctor.Faithful] [Quasicategory A]
  (hini : ∀ a, IsStronglyInitial (tupleVertex a (P.leg a)))
  (j : nerve (LabelledTuple.{u} ι) ⟶ A)
  (hpt : ∀ a, t.app _ (j.app (op ⦋0⦌) (nerveEquiv.symm a)) = P.base a)
  (hmap : ∀ (a : LabelledTuple.{u} ι) (z : Y _⦋0⦌) (X : ∀ p, PointOver u (a.label p) z)
    (e : SSet.Edge (tupleVertex a (P.leg a)) (tupleVertex a X)),
    P.ringMap a X ≍ pointMap π q (e.map (partImage u a)))
  (hedge : ∀ {a b : LabelledTuple.{u} ι} (θ : a ⟶ b),
    ∃ e : SSet.Edge (tupleVertex a (P.leg a)) (tupleVertex a (tupleComap θ (P.leg b))),
      (partImage u a).app _ e.edge = t.app _ (j.app (op ⦋1⦌) (nerve.edgeMk θ).edge))
  (hbc : ∀ {v v' : A _⦋0⦌} (E : SSet.Edge v v'),
    (RingModule.Hom.semilinear (H.map (homMk E.toTruncated))).IsSemilinearBaseChange)
  (σ : ∀ a, M.obj a ≃+ (H.obj (hoObj (j.app (op ⦋0⦌) (nerveEquiv.symm a)))).module)
  (hσ : ∀ a (r : pointRing π q (P.base a))
    (r' : pointRing π q (t.app _ (j.app (op ⦋0⦌) (nerveEquiv.symm a)))), r ≍ r' → ∀ m,
      σ a (r • m) = pointRingHom t H ρ (j.app (op ⦋0⦌) (nerveEquiv.symm a)) r' • σ a m)
  (hσθ : ∀ {a b : LabelledTuple.{u} ι} (θ : a ⟶ b) (m : M.obj a),
    σ b (M.map θ m) = (H.map (homMk ((nerve.edgeMk θ).map j).toTruncated)).map (σ a m))

include hini hpt hmap hedge hbc hσ hσθ in
/-- **The modules of the descent datum are the pullbacks of the functor.** -/
theorem exists_pullbackEquiv :
    ∃ φ : ∀ (i : ι) (v : A _⦋0⦌) (x : PointOver u i (t.app _ v)),
        ((ModuleCat.extendScalars (projectionMap π q u x)).obj (P.vertexModule M i) :
          ModuleCat.{u} _) ≃ₗ[pointRing π q (t.app _ v)] pointModule t H ρ v,
      (∀ i i' v x y m, φ i' v y ((P.pairIso M i i' (t.app _ v) x y).hom m) = φ i v x m) ∧
      ∀ (i : ι) (v v' : A _⦋0⦌) (E : SSet.Edge v v') (x : PointOver u i (t.app _ v))
        (x' : PointOver u i (t.app _ v')) (s : SSet.Edge x.1 x'.1),
        (atlasMap u i).app _ s.edge = (E.map t).edge → ∀ m,
          φ i v' x' (ModuleCat.oneTmul (projectionMap π q u x') (P.vertexModule M i) m) =
            (H.map (homMk E.toTruncated)).map
              (φ i v x (ModuleCat.oneTmul (projectionMap π q u x) (P.vertexModule M i) m)) := by
  -- the ring of a universal tuple, at its point of `A`
  let w : LabelledTuple.{u} ι → A _⦋0⦌ := fun a => j.app (op ⦋0⦌) (nerveEquiv.symm a)
  let ring : ∀ a, pointRing π q (P.base a) ⟶ pointRing π q (t.app _ (w a)) := fun a =>
    eqToHom (congrArg (pointRing π q) (hpt a).symm)
  have heq : ∀ {R S : CommAlgCat.{u} k} (h : R = S) (r : R), r ≍ (eqToHom h).hom r := by
    rintro R _ rfl r
    rfl
  let σ' : ∀ a, M.obj a →ₛₗ[(ring a).hom.toRingHom] pointModule t H ρ (w a) := fun a =>
    { toFun := σ a
      map_add' := map_add (σ a)
      map_smul' := fun r m => hσ a r _ (heq _ r) m }
  have hσ' : ∀ a, (σ' a).IsSemilinearBaseChange := fun a =>
    LinearMap.IsSemilinearBaseChange.of_bijective
      (CommAlgCat.algEquivOfIso (eqToIso (congrArg (pointRing π q) (hpt a).symm))).bijective
      (σ a).bijective
  -- the map from a universal tuple to a point with legs
  have hring : ∀ a (v : A _⦋0⦌) (X : ∀ p, PointOver u (a.label p) (t.app _ v)),
      P.ringHom a X =
        (classRingMap π q t (P.tupleArrow hini t j hpt a X)).comp (ring a).hom.toRingHom := by
    intro a v X
    refine congrArg (fun f : pointRing π q (P.base a) ⟶ pointRing π q (t.app _ v) =>
      f.hom.toRingHom) (?_ : P.ringMap a X =
        ring a ≫ (pointRingFunctor π q).map
          ((hoFunctor.map t).toFunctor.map (P.tupleArrow hini t j hpt a X)))
    refine Eq.trans ?_ (congrArg (ring a ≫ ·) ((congrArg (pointRingFunctor π q).map
      (P.map_tupleArrow hini t j hpt a X)).trans (((pointRingFunctor π q).map_comp _ _).trans
        (congrArg₂ (· ≫ ·) (eqToHom_map _ _) (P.map_arrowTo hini hmap a X))))).symm
    exact (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ P.ringMap a X)
      (eqToHom_trans _ _))).trans (Category.id_comp _)).symm
  let base : ∀ a (v : A _⦋0⦌) (X : ∀ p, PointOver u (a.label p) (t.app _ v)),
      M.obj a →ₛₗ[P.ringHom a X] pointModule t H ρ v := fun a v X =>
    (classModuleMap t H ρ (P.tupleArrow hini t j hpt a X)).compAlong (σ' a) (hring a v X)
  have hbase : ∀ a v X, (base a v X).IsSemilinearBaseChange := fun a v X =>
    (isSemilinearBaseChange_classModuleMap t H ρ hbc _).compAlong (hσ' a) _
  -- the maps from the modules of the datum
  let at' : ∀ i (v : A _⦋0⦌) (x : PointOver u i (t.app _ v)),
      P.vertexModule M i →ₛₗ[projectionMap π q u x] pointModule t H ρ v := fun i v x =>
    (base (LabelledTuple.vertex i) v (fun _ => x)).compAlong (P.vertexIncl M i)
      (P.projectionMap_eq (LabelledTuple.vertex i) (fun _ => x) 0)
  have hat : ∀ i v x, (at' i v x).IsSemilinearBaseChange := fun i v x =>
    (hbase _ v _).compAlong (P.isSemilinearBaseChange_vertexIncl M i) _
  let φ := fun i v x => (ModuleCat.isSemilinearBaseChange_oneTmul
    (projectionMap π q u x) (P.vertexModule M i)).equivOfBaseChange (hat i v x)
  have hφ : ∀ i v x m, φ i v x (ModuleCat.oneTmul _ (P.vertexModule M i) m) = at' i v x m :=
    fun i v x m => LinearMap.IsSemilinearBaseChange.equivOfBaseChange_apply _ _ m
  -- at a position of a tuple
  have hpos : ∀ (a : LabelledTuple.{u} ι) (v : A _⦋0⦌)
      (X : ∀ p, PointOver u (a.label p) (t.app _ v)) (p : Fin (a.len + 1))
      (m : P.vertexModule M (a.label p)),
      base a v X (P.positionMap M a p m) = at' (a.label p) v (X p) m := by
    intro a v X p m
    refine (congrArg (classModuleMap t H ρ (P.tupleArrow hini t j hpt a X))
      (hσθ (a.position p) (P.vertexIncl M (a.label p) m))).trans ?_
    refine (classModuleMap_comp t H ρ (homMk ((nerve.edgeMk (a.position p)).map j).toTruncated)
      (P.tupleArrow hini t j hpt a X) _).symm.trans ?_
    exact congrArg (fun c => classModuleMap t H ρ c
      (σ' _ (P.vertexIncl M (a.label p) m))) (P.tupleArrow_comap hini t j hpt hedge (a.position p) X)
  let χ : ∀ a (v : A _⦋0⦌) (X : ∀ p, PointOver u (a.label p) (t.app _ v)),
      P.moved M a X →ₗ[pointRing π q (t.app _ v)] pointModule t H ρ v := fun a v X =>
    (ModuleCat.isSemilinearBaseChange_oneTmul (P.ringHom a X) (M.obj a)).liftAlong (RingHom.id _)
      (base a v X) (RingHom.id_comp _).symm
  have hχ : ∀ a v X p n, χ a v X (P.legEquiv M a X p n) = φ (a.label p) v (X p) n :=
    fun a v X p => DFunLike.congr_fun ((ModuleCat.isSemilinearBaseChange_oneTmul
      (projectionMap π q u (X p)) (P.vertexModule M (a.label p))).hom_ext
      (g := (χ a v X).comp (P.legEquiv M a X p).toLinearMap)
      (g' := (φ (a.label p) v (X p)).toLinearMap) fun m => by
      refine (congrArg (χ a v X) (P.legEquiv_oneTmul M a X p m)).trans ?_
      refine (LinearMap.IsSemilinearBaseChange.liftAlong_apply _ _ _ _ _).trans ?_
      exact (hpos a v X p m).trans (hφ _ v (X p) m).symm)
  refine ⟨φ, fun i i' v x y m => ?_, fun i v v' E x x' s hs m => ?_⟩
  · let a := LabelledTuple.pair i i'
    refine (hχ a v (pairLegs x y) 1 _).symm.trans (Eq.trans ?_ (hχ a v (pairLegs x y) 0 m))
    exact congrArg (χ a v (pairLegs x y)) (P.legEquiv_changeLeg M a (pairLegs x y) 0 1 m)
  · refine (hφ i v' x' m).trans (Eq.trans ?_
      (congrArg (H.map (homMk E.toTruncated)).map (hφ i v x m)).symm)
    exact (congrArg (fun c => classModuleMap t H ρ c (σ' _ (P.vertexIncl M i m)))
      (P.tupleArrow_comp hini t j hpt (LabelledTuple.vertex i)
        (vertexEdge s (E.map t) hs) E rfl)).symm.trans
      (classModuleMap_comp t H ρ (P.tupleArrow hini t j hpt (LabelledTuple.vertex i) fun _ => x)
        (homMk E.toTruncated) (σ' _ (P.vertexIncl M i m)))

end DerivedGeometry.TuplePoints

end
