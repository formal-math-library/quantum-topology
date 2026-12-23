import Canon.Lemmas.DerivedGeometry.SmoothDescent.HeartDescentFullyFaithful

/-!
# The system of pullbacks of a descent datum

A descent datum gives each universal tuple the pullback of its module along the first leg, and
each arrow of labelled tuples the base change followed by the identification of the two first
legs.  This is a system, and its descent datum is the one given, so systems on labelled tuples
are equivalent to descent data.

## Main definitions and results

* `DerivedGeometry.TuplePoints.pullbackSystem`: the system of a descent datum.
* `DerivedGeometry.TuplePoints.isEquivalence_toDescent`: the equivalence.
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {B Y : SSet.{u + 1}} {π : B ⟶ nerve (CommAlgCat.{u} k)}
  {q : Y ⟶ B} {ι : Type (u + 1)} {u : ι → Y _⦋0⦌} [Fact (leftFibrations q)]
  (D : ModuleDescentDatum π q u)

/-- The identification of two legs of a descent datum, as a linear equivalence. -/
noncomputable abbrev ModuleDescentDatum.legsEquiv {i j : ι} {z : Y _⦋0⦌} (x : PointOver u i z)
    (y : PointOver u j z) :
    ((ModuleCat.extendScalars (projectionMap π q u x)).obj (D.obj i) : ModuleCat.{u} _)
      ≃ₗ[pointRing π q z]
      ((ModuleCat.extendScalars (projectionMap π q u y)).obj (D.obj j) : ModuleCat.{u} _) :=
  (D.iso i j z x y).toLinearEquiv

theorem ModuleDescentDatum.legsEquiv_trans {i j l : ι} {z : Y _⦋0⦌} (x : PointOver u i z)
    (y : PointOver u j z) (t : PointOver u l z) (v) :
    D.legsEquiv y t (D.legsEquiv x y v) = D.legsEquiv x t v :=
  (ConcreteCategory.congr_hom
    (D.cocycle i j l ⟨(z, x.1, y.1, t.1), x.2, y.2, t.2⟩) v).symm

theorem ModuleDescentDatum.legsEquiv_self {i : ι} {z : Y _⦋0⦌} (x : PointOver u i z) (v) :
    D.legsEquiv x x v = v :=
  (D.legsEquiv x x).injective (D.legsEquiv_trans x x x v)

omit [Fact (leftFibrations q)] in
/-- A map of pairs of legs is one after renaming the index of a leg. -/
theorem isPairMap_legCast {i i' j : ι} (h : i = i') {z z' : Y _⦋0⦌} {x : PointOver u i z}
    {y : PointOver u j z} {x' : PointOver u i z'} {y' : PointOver u j z'}
    {g : pointRing π q z ⟶ pointRing π q z'} (hg : IsPairMap π q u x y x' y' g) :
    IsPairMap π q u (legCast h x) y (legCast h x') y' g := by
  subst h
  exact hg

namespace TuplePoints

variable (P : TuplePoints π q u)

/-- The pullback of the datum to a universal tuple along the first leg. -/
noncomputable abbrev pullbackModule (a : LabelledTuple.{u} ι) :
    ModuleCat.{u} (pointRing π q (P.base a)) :=
  (ModuleCat.extendScalars (projectionMap π q u (P.leg a 0))).obj (D.obj (a.label 0))

omit [Fact (leftFibrations q)] in
/-- The legs of a tuple and of an arrow into it factor through the maps of rings. -/
theorem projectionMap_comap {a b : LabelledTuple.{u} ι} (θ : a ⟶ b) (p : Fin (a.len + 1)) :
    projectionMap π q u (tupleComap θ (P.leg b) p) =
      (ringTransition P.rings θ).comp (projectionMap π q u (P.leg a p)) :=
  P.projectionMap_eq a (tupleComap θ (P.leg b)) p

/-- The transition of the pullbacks along an arrow. -/
noncomputable def pullbackMap {a b : LabelledTuple.{u} ι} (θ : a ⟶ b) :
    P.pullbackModule D a →ₛₗ[ringTransition P.rings θ] P.pullbackModule D b :=
  (D.legsEquiv (tupleComap θ (P.leg b) 0) (P.leg b 0)).toLinearMap.compAlong
    (ModuleCat.toSemilinear (extendScalarsMap (P.projectionMap_comap θ 0) (D.obj (a.label 0))))
    (RingHom.id_comp _).symm

theorem pullbackMap_oneTmul {a b : LabelledTuple.{u} ι} (θ : a ⟶ b) (m : D.obj (a.label 0)) :
    P.pullbackMap D θ (ModuleCat.oneTmul _ (D.obj (a.label 0)) m) =
      D.legsEquiv (tupleComap θ (P.leg b) 0) (P.leg b 0)
        (ModuleCat.oneTmul _ (D.obj (a.label 0)) m) :=
  congrArg (D.legsEquiv (tupleComap θ (P.leg b) 0) (P.leg b 0))
    (extendScalarsMap_one_tmul (P.projectionMap_comap θ 0) (D.obj (a.label 0)) m)

/-- The transitions are base changes. -/
theorem isSemilinearBaseChange_pullbackMap {a b : LabelledTuple.{u} ι} (θ : a ⟶ b) :
    (P.pullbackMap D θ).IsSemilinearBaseChange := by
  let V := P.pullbackModule D a
  let η := ModuleCat.oneTmul (ringTransition P.rings θ) V
  let N : ModuleCat.{u} (pointRing π q (P.base b)) :=
    (ModuleCat.extendScalars (ringTransition P.rings θ)).obj V
  have hη : η.IsSemilinearBaseChange := ModuleCat.isSemilinearBaseChange_oneTmul _ _
  have h := hη.compAlong
    (ModuleCat.isSemilinearBaseChange_oneTmul (projectionMap π q u (P.leg a 0)) (D.obj (a.label 0)))
    (P.projectionMap_comap θ 0)
  let e := (h.equivOfBaseChange (ModuleCat.isSemilinearBaseChange_oneTmul
    (projectionMap π q u (tupleComap θ (P.leg b) 0)) (D.obj (a.label 0)))).trans
      (D.legsEquiv (tupleComap θ (P.leg b) 0) (P.leg b 0))
  have he : P.pullbackMap D θ = e.toLinearMap.compAlong η (RingHom.id_comp _).symm :=
    (ModuleCat.isSemilinearBaseChange_oneTmul (projectionMap π q u (P.leg a 0))
      (D.obj (a.label 0))).hom_ext fun m => (P.pullbackMap_oneTmul D θ m).trans
        (congrArg (D.legsEquiv (tupleComap θ (P.leg b) 0) (P.leg b 0))
          (LinearMap.IsSemilinearBaseChange.equivOfBaseChange_apply h _ m).symm)
  rw [he]
  exact (LinearMap.IsSemilinearBaseChange.of_bijective (φ := RingHom.id _) Function.bijective_id
    e.bijective).compAlong hη _

/-- The identity gives the identity. -/
theorem pullbackMap_id (a : LabelledTuple.{u} ι) (x : P.pullbackModule D a) :
    P.pullbackMap D (𝟙 a) x = x :=
  (ModuleCat.isSemilinearBaseChange_oneTmul (projectionMap π q u (P.leg a 0))
    (D.obj (a.label 0))).eq_self_of_apply
      (fun r => ConcreteCategory.congr_hom (P.rings.map_id a) r)
      (fun m => (P.pullbackMap_oneTmul D (𝟙 a) m).trans
        (D.legsEquiv_self (P.leg a 0) _)) x

/-- The transitions compose. -/
theorem pullbackMap_comp {a b c : LabelledTuple.{u} ι} (θ : a ⟶ b) (θ' : b ⟶ c)
    (x : P.pullbackModule D a) :
    P.pullbackMap D (θ ≫ θ') x = P.pullbackMap D θ' (P.pullbackMap D θ x) := by
  refine DFunLike.congr_fun ((ModuleCat.isSemilinearBaseChange_oneTmul
      (projectionMap π q u (P.leg a 0)) (D.obj (a.label 0))).hom_ext
    (g := P.pullbackMap D (θ ≫ θ'))
    (g' := (P.pullbackMap D θ').compAlong (P.pullbackMap D θ)
      (congrArg (fun φ => φ.hom.toRingHom) (P.rings.map_comp θ θ'))) fun m => ?_) x
  let X := tupleComap θ' (P.leg c)
  let x₁ := tupleComap θ (P.leg b) 0
  let x₂ := tupleComap θ X 0
  have hc₀ : projectionMap π q u x₂ =
      (ringTransition P.rings θ').comp (projectionMap π q u x₁) := by
    have key : ∀ {i j : ι} (h : i = j) {z z' : Y _⦋0⦌} (x : PointOver u i z)
        (x' : PointOver u i z') (g : pointRing π q z →+* pointRing π q z'),
        projectionMap π q u x' = g.comp (projectionMap π q u x) →
        projectionMap π q u (legCast h x') = g.comp (projectionMap π q u (legCast h x)) := by
      rintro i _ rfl z z' x x' g e
      exact e
    exact key _ _ _ _ (P.projectionMap_comap θ' (θ.toOrderHom 0))
  have hnat := ConcreteCategory.congr_hom (D.natural_isPairMap
    (isPairMap_legCast (θ.label_eq 0) (P.isPairMap b X (θ.toOrderHom 0) 0))
    hc₀ (P.projectionMap_comap θ' 0)) (ModuleCat.oneTmul _ (D.obj (a.label 0)) m)
  refine (P.pullbackMap_oneTmul D (θ ≫ θ') m).trans ?_
  refine Eq.trans ?_ (congrArg (P.pullbackMap D θ') (P.pullbackMap_oneTmul D θ m)).symm
  refine Eq.trans ?_ (congrArg (D.legsEquiv (X 0) (P.leg c 0)) hnat).symm
  refine Eq.trans ?_ (congrArg (fun w => D.legsEquiv (X 0) (P.leg c 0) (D.legsEquiv x₂ (X 0) w))
    (extendScalarsMap_one_tmul hc₀ (D.obj (a.label 0)) m)).symm
  refine Eq.trans ?_ (D.legsEquiv_trans x₂ (X 0) (P.leg c 0) _).symm
  exact congrArg (fun y : PointOver u (a.label 0) (P.base c) => D.legsEquiv y (P.leg c 0)
    (ModuleCat.oneTmul _ (D.obj (a.label 0)) m)) (congrFun (tupleComap_comp u θ θ' (P.leg c)) 0)

/-- The system of the pullbacks. -/
noncomputable def pullbackSystem : BaseChangeSystem P.rings where
  obj := P.pullbackModule D
  map := P.pullbackMap D
  map_id := P.pullbackMap_id D
  map_comp := P.pullbackMap_comp D
  isBaseChange := P.isSemilinearBaseChange_pullbackMap D

/-- The module of the datum, as that of the system at a vertex. -/
noncomputable def unitMap (i : ι) : D.obj i ⟶ P.vertexModule (P.pullbackSystem D) i :=
  ModuleCat.ofHom
    (Y := P.vertexModule (P.pullbackSystem D) i)
    { toFun := ModuleCat.oneTmul (projectionMap π q u (P.leg (LabelledTuple.vertex i) 0)) (D.obj i)
      map_add' := map_add _
      map_smul' := fun r m =>
        (ModuleCat.oneTmul (projectionMap π q u (P.leg (LabelledTuple.vertex i) 0))
          (D.obj i)).map_smul' r m }

theorem isIso_unitMap (i : ι) : IsIso (P.unitMap D i) :=
  (ConcreteCategory.isIso_iff_bijective _).2
    ((ModuleCat.isSemilinearBaseChange_oneTmul _ _).bijective (P.bijective_projectionMap i))

/-- The modules of a datum commute with the identifications of the system. -/
theorem unitMap_comm (i j : ι) (z : Y _⦋0⦌) (x : PointOver u i z) (y : PointOver u j z) :
    (ModuleCat.extendScalars (projectionMap π q u x)).map (P.unitMap D i) ≫
        (P.pairIso (P.pullbackSystem D) i j z x y).hom =
      (D.iso i j z x y).hom ≫
        (ModuleCat.extendScalars (projectionMap π q u y)).map (P.unitMap D j) := by
  let a := LabelledTuple.pair i j
  let X := pairLegs x y
  let S := P.pullbackSystem D
  let ρ : ((ModuleCat.extendScalars (projectionMap π q u x)).obj (D.obj i) : ModuleCat.{u} _)
      →ₗ[pointRing π q z] P.moved S a X :=
    (ModuleCat.isSemilinearBaseChange_oneTmul (projectionMap π q u x) (D.obj i)).liftAlong
      (RingHom.id _) ((ModuleCat.oneTmul (P.ringHom a X) (S.obj a)).compAlong
        (ModuleCat.oneTmul (projectionMap π q u (i := i) (P.leg a 0)) (D.obj i))
        (P.projectionMap_eq a X 0))
      (RingHom.id_comp _).symm
  have hρ : ∀ v, ρ (extendScalarsMap (P.projectionMap_eq a X 0) (D.obj i) v) =
      ModuleCat.oneTmul (P.ringHom a X) (S.obj a) v :=
    DFunLike.congr_fun ((ModuleCat.isSemilinearBaseChange_oneTmul
        (projectionMap π q u (i := i) (P.leg a 0)) (D.obj i)).hom_ext
      (g := ρ.compAlong (ModuleCat.toSemilinear (extendScalarsMap (P.projectionMap_eq a X 0)
        (D.obj i))) (RingHom.id_comp _).symm)
      (g' := ModuleCat.oneTmul (P.ringHom a X) (S.obj a)) fun m =>
        (congrArg ρ (extendScalarsMap_one_tmul (P.projectionMap_eq a X 0) (D.obj i) m)).trans
          ((ModuleCat.isSemilinearBaseChange_oneTmul _ _).liftAlong_apply _ _ _ m))
  have hpos : ∀ (r : Fin (a.len + 1)) (m : D.obj (a.label r)),
      P.positionMap S a r (P.unitMap D (a.label r) m) =
        D.legsEquiv (P.leg a r) (P.leg a 0) (ModuleCat.oneTmul _ (D.obj (a.label r)) m) :=
    fun r m => P.pullbackMap_oneTmul D (a.position r) m
  have h₀ : ∀ v, P.legEquiv S a X 0
      ((ModuleCat.extendScalars (projectionMap π q u x)).map (P.unitMap D i) v) = ρ v :=
    DFunLike.congr_fun ((ModuleCat.isSemilinearBaseChange_oneTmul
        (projectionMap π q u x) (D.obj i)).hom_ext
      (g := (P.legEquiv S a X 0).toLinearMap.comp
        ((ModuleCat.extendScalars (projectionMap π q u x)).map (P.unitMap D i)).hom)
      (g' := ρ) fun m => by
      refine (P.legEquiv_oneTmul S a X 0 (P.unitMap D i m)).trans ?_
      refine Eq.trans ?_ ((ModuleCat.isSemilinearBaseChange_oneTmul
        (projectionMap π q u x) (D.obj i)).liftAlong_apply _ _ _ m).symm
      exact congrArg (ModuleCat.oneTmul (P.ringHom a X) (S.obj a))
        ((hpos 0 m).trans (D.legsEquiv_self _ _)))
  have h₁ : ∀ v, P.legEquiv S a X 1
      ((ModuleCat.extendScalars (projectionMap π q u y)).map (P.unitMap D j) v) =
        ρ (D.legsEquiv y x v) :=
    DFunLike.congr_fun ((ModuleCat.isSemilinearBaseChange_oneTmul
        (projectionMap π q u y) (D.obj j)).hom_ext
      (g := (P.legEquiv S a X 1).toLinearMap.comp
        ((ModuleCat.extendScalars (projectionMap π q u y)).map (P.unitMap D j)).hom)
      (g' := ρ.comp (D.legsEquiv y x).toLinearMap) fun m => by
      refine (P.legEquiv_oneTmul S a X 1 (P.unitMap D j m)).trans ?_
      refine (congrArg (ModuleCat.oneTmul (P.ringHom a X) (S.obj a)) (hpos 1 m)).trans
        ((hρ _).symm.trans (congrArg ρ ?_))
      refine (ConcreteCategory.congr_hom (D.natural_isPairMap (P.isPairMap a X 1 0)
        (P.projectionMap_eq a X 1) (P.projectionMap_eq a X 0))
          (ModuleCat.oneTmul _ (D.obj j) m)).trans ?_
      exact congrArg (D.legsEquiv y x)
        (extendScalarsMap_one_tmul (P.projectionMap_eq a X 1) (D.obj j) m))
  refine ModuleCat.hom_ext (LinearMap.ext fun v => (P.legEquiv S a X 1).injective ?_)
  refine ((P.legEquiv_changeLeg S a X 0 1 _).trans (h₀ v)).trans ?_
  refine Eq.trans ?_ (h₁ (D.legsEquiv x y v)).symm
  exact (congrArg ρ ((D.legsEquiv_trans x y x v).trans (D.legsEquiv_self x v))).symm

/-- The unit, as a map of descent data. -/
noncomputable def unitHom : D ⟶ P.descentDatum (P.pullbackSystem D) where
  hom := P.unitMap D
  comm i j w := P.unitMap_comm D i j _ (overlap.fst w) (overlap.snd w)

/-- The datum of the system of a datum is the datum. -/
theorem isIso_unitHom : IsIso (P.unitHom D) := by
  have : ∀ i, IsIso (P.unitMap D i) := P.isIso_unitMap D
  let v : ∀ i, P.vertexModule (P.pullbackSystem D) i ⟶ D.obj i := fun i => inv (P.unitMap D i)
  refine ⟨⟨v, fun i j w => ?_⟩,
    ModuleDescentDatum.Hom.ext (funext fun i => IsIso.hom_inv_id (P.unitMap D i)),
    ModuleDescentDatum.Hom.ext (funext fun i => IsIso.inv_hom_id (P.unitMap D i))⟩
  change (ModuleCat.extendScalars _).map (inv (P.unitMap D i)) ≫ (D.glue i j w).hom =
    (P.pairIso (P.pullbackSystem D) i j _ (overlap.fst w) (overlap.snd w)).hom ≫
      (ModuleCat.extendScalars _).map (inv (P.unitMap D j))
  rw [Functor.map_inv, Functor.map_inv, IsIso.inv_comp_eq, ← Category.assoc, IsIso.eq_comp_inv]
  exact (P.unitMap_comm D i j _ (overlap.fst w) (overlap.snd w)).symm

/-- **Systems on labelled tuples are equivalent to descent data.** -/
theorem isEquivalence_toDescent : P.toDescent.IsEquivalence :=
  { faithful := P.faithful_toDescent
    full := P.full_toDescent
    essSurj := ⟨fun D => ⟨P.pullbackSystem D,
      ⟨@Iso.symm _ _ _ _ (@asIso _ _ _ _ (P.unitHom D) (P.isIso_unitHom D))⟩⟩⟩ }

end TuplePoints

end DerivedGeometry
