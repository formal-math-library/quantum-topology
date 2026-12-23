import Canon.Lemmas.DerivedGeometry.ModuleDescentBaseChange
import Canon.Lemmas.DerivedGeometry.SmoothDescent.HeartTuplePoints

/-!
# The descent datum of a system on labelled tuples

A system of modules on the labelled tuples over the rings of universal tuples of points gives the
modules at the one-entry tuples, and at a pair of legs the identification of their base changes
through the module at the pair.  These form a descent datum, functorially in the system.

## Main definitions and results

* `DerivedGeometry.TuplePoints.legEquiv`, `DerivedGeometry.TuplePoints.changeLeg`: the base
  changes of the one-entry modules along the legs, identified through a tuple.
* `DerivedGeometry.TuplePoints.changeLeg_eq_pair`: the tuple does not matter.
* `DerivedGeometry.TuplePoints.toDescent`: the functor.
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace ModuleCat

/-- A map into a restriction of scalars, as a semilinear map. -/
noncomputable def toSemilinear {R S : Type u} [CommRing R] [CommRing S] {g : R →+* S}
    {V : ModuleCat.{u} R}
    {W : ModuleCat.{u} S} (f : V ⟶ (restrictScalars g).obj W) : V →ₛₗ[g] W where
  toFun := f
  map_add' := map_add f.hom
  map_smul' a v := f.hom.map_smul a v

end ModuleCat

namespace DerivedGeometry.TuplePoints

variable {k : Type u} [CommRing k] {B Y : SSet.{u + 1}} {π : B ⟶ nerve (CommAlgCat.{u} k)}
  {q : Y ⟶ B} {ι : Type (u + 1)} {u : ι → Y _⦋0⦌} (P : TuplePoints π q u)
  (M : BaseChangeSystem P.rings)

/-- The module of a system at an index of the family, over the ring of the point of the family. -/
noncomputable abbrev vertexModule (i : ι) : ModuleCat.{u} (pointRing π q (u i)) :=
  (ModuleCat.restrictScalars (projectionMap π q u (P.leg (LabelledTuple.vertex i) 0))).obj
    (M.obj (LabelledTuple.vertex i))

/-- The module at an index, in the module of the one-entry tuple. -/
def vertexIncl (i : ι) :
    P.vertexModule M i →ₛₗ[projectionMap π q u (P.leg (LabelledTuple.vertex i) 0)]
      M.obj (LabelledTuple.vertex i) where
  toFun m := m
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- It is a base change. -/
theorem isSemilinearBaseChange_vertexIncl (i : ι) :
    (P.vertexIncl M i).IsSemilinearBaseChange :=
  LinearMap.IsSemilinearBaseChange.of_bijective (P.bijective_projectionMap i)
    Function.bijective_id

/-- The module at the entry of a position, in the module of the tuple. -/
noncomputable def positionMap (a : LabelledTuple.{u} ι) (p : Fin (a.len + 1)) :
    P.vertexModule M (a.label p) →ₛₗ[projectionMap π q u (P.leg a p)] M.obj a :=
  (M.map (a.position p)).compAlong (P.vertexIncl M _) (P.projectionMap_position a p)

theorem isSemilinearBaseChange_positionMap (a : LabelledTuple.{u} ι) (p : Fin (a.len + 1)) :
    (P.positionMap M a p).IsSemilinearBaseChange :=
  (M.isBaseChange _).compAlong (P.isSemilinearBaseChange_vertexIncl M _) _

variable {z : Y _⦋0⦌}

/-- The module of a tuple, moved to a point with legs. -/
noncomputable abbrev moved (a : LabelledTuple.{u} ι) (X : ∀ p, PointOver u (a.label p) z) :
    ModuleCat.{u} (pointRing π q z) :=
  (ModuleCat.extendScalars (P.ringHom a X)).obj (M.obj a)

/-- The module at the entry of a position, in the moved module of the tuple. -/
noncomputable def movedPosition (a : LabelledTuple.{u} ι) (X : ∀ p, PointOver u (a.label p) z)
    (p : Fin (a.len + 1)) :
    P.vertexModule M (a.label p) →ₛₗ[projectionMap π q u (X p)] P.moved M a X :=
  (ModuleCat.oneTmul (P.ringHom a X) (M.obj a)).compAlong (P.positionMap M a p)
    (P.projectionMap_eq a X p)

theorem isSemilinearBaseChange_movedPosition (a : LabelledTuple.{u} ι)
    (X : ∀ p, PointOver u (a.label p) z) (p : Fin (a.len + 1)) :
    (P.movedPosition M a X p).IsSemilinearBaseChange :=
  (ModuleCat.isSemilinearBaseChange_oneTmul _ _).compAlong
    (P.isSemilinearBaseChange_positionMap M a p) _

/-- The base change of the module at an entry along its leg is the moved module of the tuple. -/
noncomputable def legEquiv (a : LabelledTuple.{u} ι) (X : ∀ p, PointOver u (a.label p) z)
    (p : Fin (a.len + 1)) :
    ((ModuleCat.extendScalars (projectionMap π q u (X p))).obj (P.vertexModule M (a.label p)) :
      ModuleCat.{u} _) ≃ₗ[pointRing π q z] P.moved M a X :=
  (ModuleCat.isSemilinearBaseChange_oneTmul _ _).equivOfBaseChange
    (P.isSemilinearBaseChange_movedPosition M a X p)

theorem legEquiv_oneTmul (a : LabelledTuple.{u} ι) (X : ∀ p, PointOver u (a.label p) z)
    (p : Fin (a.len + 1)) (m : P.vertexModule M (a.label p)) :
    P.legEquiv M a X p (ModuleCat.oneTmul (projectionMap π q u (X p)) _ m) =
      P.movedPosition M a X p m :=
  LinearMap.IsSemilinearBaseChange.equivOfBaseChange_apply _ _ m

/-- The base changes along two legs of a tuple, identified. -/
noncomputable def changeLeg (a : LabelledTuple.{u} ι) (X : ∀ p, PointOver u (a.label p) z)
    (p p' : Fin (a.len + 1)) :
    ((ModuleCat.extendScalars (projectionMap π q u (X p))).obj (P.vertexModule M (a.label p)) :
      ModuleCat.{u} _) ≃ₗ[pointRing π q z]
    ((ModuleCat.extendScalars (projectionMap π q u (X p'))).obj (P.vertexModule M (a.label p')) :
      ModuleCat.{u} _) :=
  (P.legEquiv M a X p).trans (P.legEquiv M a X p').symm

theorem legEquiv_changeLeg (a : LabelledTuple.{u} ι) (X : ∀ p, PointOver u (a.label p) z)
    (p p' : Fin (a.len + 1)) (v) :
    P.legEquiv M a X p' (P.changeLeg M a X p p' v) = P.legEquiv M a X p v :=
  (P.legEquiv M a X p').apply_symm_apply _

/-- Two legs of a larger tuple are identified as in the pair they form. -/
theorem changeLeg_eq_pair (b : LabelledTuple.{u} ι) (X : ∀ p, PointOver u (b.label p) z)
    {p p' : Fin (b.len + 1)} (h : p ≤ p') (v) :
    P.changeLeg M b X p p' v = P.changeLeg M (LabelledTuple.pair (b.label p) (b.label p'))
      (pairLegs (X p) (X p')) 0 1 v := by
  let θ : LabelledTuple.pair (b.label p) (b.label p') ⟶ b :=
    ⟨⟨![p, p'], Fin.monotone_iff_le_succ.2 fun i => by fin_cases i; exact h⟩,
      fun i => by fin_cases i <;> rfl⟩
  have hX : tupleComap θ X = pairLegs (X p) (X p') := by
    funext i
    fin_cases i <;> rfl
  let a := LabelledTuple.pair (b.label p) (b.label p')
  let τ : P.moved M a (pairLegs (X p) (X p')) →ₛₗ[RingHom.id _] P.moved M b X :=
    (ModuleCat.isSemilinearBaseChange_oneTmul _ _).liftAlong (RingHom.id _)
      ((ModuleCat.oneTmul (P.ringHom b X) (M.obj b)).compAlong (M.map θ) rfl)
      (((congrArg (P.ringHom a) hX).symm.trans (P.ringHom_comap θ X)).symm.trans
        (RingHom.id_comp _).symm)
  have hpos : ∀ (r : Fin (a.len + 1)) (w), τ (P.legEquiv M a (pairLegs (X p) (X p')) r
      (ModuleCat.oneTmul (projectionMap π q u (pairLegs (X p) (X p') r)) _ w)) =
        ModuleCat.oneTmul (P.ringHom b X) (M.obj b)
          (M.map (a.position r ≫ θ) (P.vertexIncl M (a.label r) w)) := fun r w => by
    rw [legEquiv_oneTmul]
    refine (LinearMap.IsSemilinearBaseChange.liftAlong_apply _ _ _ _ _).trans ?_
    exact congrArg (ModuleCat.oneTmul (P.ringHom b X) (M.obj b))
      (M.map_comp (a.position r) θ (P.vertexIncl M (a.label r) w)).symm
  have h₀ : ∀ v, τ (P.legEquiv M a (pairLegs (X p) (X p')) 0 v) = P.legEquiv M b X p v :=
    DFunLike.congr_fun ((ModuleCat.isSemilinearBaseChange_oneTmul
      (projectionMap π q u (X p)) (P.vertexModule M (b.label p))).hom_ext
      (g := τ.comp (P.legEquiv M a (pairLegs (X p) (X p')) 0).toLinearMap)
      (g' := (P.legEquiv M b X p).toLinearMap) fun w => by
        refine (hpos 0 w).trans (Eq.trans ?_ (P.legEquiv_oneTmul M b X p w).symm)
        exact congrArg (fun φ : LabelledTuple.vertex (b.label p) ⟶ b =>
          ModuleCat.oneTmul (P.ringHom b X) (M.obj b) (M.map φ (P.vertexIncl M (b.label p) w)))
          (LabelledTuple.hom_ext fun _ => rfl))
  have h₁ : ∀ v, τ (P.legEquiv M a (pairLegs (X p) (X p')) 1 v) = P.legEquiv M b X p' v :=
    DFunLike.congr_fun ((ModuleCat.isSemilinearBaseChange_oneTmul
      (projectionMap π q u (X p')) (P.vertexModule M (b.label p'))).hom_ext
      (g := τ.comp (P.legEquiv M a (pairLegs (X p) (X p')) 1).toLinearMap)
      (g' := (P.legEquiv M b X p').toLinearMap) fun w => by
        refine (hpos 1 w).trans (Eq.trans ?_ (P.legEquiv_oneTmul M b X p' w).symm)
        exact congrArg (fun φ : LabelledTuple.vertex (b.label p') ⟶ b =>
          ModuleCat.oneTmul (P.ringHom b X) (M.obj b) (M.map φ (P.vertexIncl M (b.label p') w)))
          (LabelledTuple.hom_ext fun _ => rfl))
  refine (P.legEquiv M b X p').injective ?_
  refine ((P.legEquiv_changeLeg M b X p p' v).trans (h₀ v).symm).trans (Eq.trans ?_ (h₁ _))
  exact congrArg τ (P.legEquiv_changeLeg M a (pairLegs (X p) (X p')) 0 1 v).symm

/-- The identification at a pair of legs. -/
noncomputable def pairIso (i j : ι) (z : Y _⦋0⦌) (x : PointOver u i z) (y : PointOver u j z) :
    (ModuleCat.extendScalars (projectionMap π q u x)).obj (P.vertexModule M i) ≅
      (ModuleCat.extendScalars (projectionMap π q u y)).obj (P.vertexModule M j) :=
  (P.changeLeg M (LabelledTuple.pair i j) (pairLegs x y) 0 1).toModuleIso

/-- The cocycle condition. -/
theorem pairIso_cocycle (i j l : ι) (z : Y _⦋0⦌) (x : PointOver u i z) (y : PointOver u j z)
    (t : PointOver u l z) :
    (P.pairIso M i l z x t).hom = (P.pairIso M i j z x y).hom ≫ (P.pairIso M j l z y t).hom := by
  refine ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
  let b := LabelledTuple.triple i j l
  let X : ∀ p, PointOver u (b.label p) z := Fin.cons x (Fin.cons y (Fin.cons t finZeroElim))
  have h₀₁ := P.changeLeg_eq_pair M b X (p := 0) (p' := 1) (show (0 : Fin 3) ≤ 1 by decide) v
  have h₀₂ := P.changeLeg_eq_pair M b X (p := 0) (p' := 2) (show (0 : Fin 3) ≤ 2 by decide) v
  have h₁₂ := P.changeLeg_eq_pair M b X (p := 1) (p' := 2) (show (1 : Fin 3) ≤ 2 by decide)
    (P.changeLeg M b X 0 1 v)
  refine h₀₂.symm.trans (Eq.trans ?_ (h₁₂.trans (congrArg _ h₀₁)))
  exact (P.legEquiv M b X 2).injective (((P.legEquiv_changeLeg M b X 0 2 v).trans
    (P.legEquiv_changeLeg M b X 0 1 v).symm).trans (P.legEquiv_changeLeg M b X 1 2 _).symm)

/-- The identifications are natural in maps of pairs of legs. -/
theorem pairIso_natural (i j : ι) (w w' : (overlap u i j : SSet.{u + 1}) _⦋0⦌)
    (e : SSet.Edge w w') :
    (P.pairIso M i j _ (overlap.fst w) (overlap.snd w)).hom ≫
        extendScalarsMap (overlap.projectionMap_snd π q e) (P.vertexModule M j) =
      extendScalarsMap (overlap.projectionMap_fst π q e) (P.vertexModule M i) ≫
        (ModuleCat.restrictScalars _).map
          (P.pairIso M i j _ (overlap.fst w') (overlap.snd w')).hom := by
  let a := LabelledTuple.pair i j
  let X := pairLegs (overlap.fst w) (overlap.snd w)
  let X' := pairLegs (overlap.fst w') (overlap.snd w')
  let g := (pointMap π q (overlap.edge e)).hom.toRingHom
  have hX : P.ringHom a X' = g.comp (P.ringHom a X) := by
    rw [ringHom, P.ringMap_edge w w' e]
    rfl
  let τ : P.moved M a X →ₛₗ[g] P.moved M a X' :=
    (ModuleCat.isSemilinearBaseChange_oneTmul _ _).liftAlong g
      (ModuleCat.oneTmul (P.ringHom a X') (M.obj a)) hX
  have hτ : ∀ (r : Fin (a.len + 1)) (c : projectionMap π q u (X' r) =
        g.comp (projectionMap π q u (X r))) (v),
      τ (P.legEquiv M a X r v) =
        P.legEquiv M a X' r (extendScalarsMap c (P.vertexModule M (a.label r)) v) := fun r c =>
    DFunLike.congr_fun ((ModuleCat.isSemilinearBaseChange_oneTmul
      (projectionMap π q u (X r)) (P.vertexModule M (a.label r))).hom_ext
      (g := τ.compAlong (P.legEquiv M a X r).toLinearMap (RingHom.comp_id g).symm)
      (g' := (P.legEquiv M a X' r).toLinearMap.compAlong
        (ModuleCat.toSemilinear (extendScalarsMap c (P.vertexModule M (a.label r))))
        (RingHom.id_comp g).symm) fun m => by
      refine ((congrArg τ (P.legEquiv_oneTmul M a X r m)).trans
        (LinearMap.IsSemilinearBaseChange.liftAlong_apply _ _ _ _ _)).trans ?_
      refine Eq.trans ?_ (congrArg (P.legEquiv M a X' r)
        (extendScalarsMap_one_tmul c (P.vertexModule M (a.label r)) m)).symm
      exact (P.legEquiv_oneTmul M a X' r m).symm)
  refine ModuleCat.hom_ext (LinearMap.ext fun v => (P.legEquiv M a X' 1).injective ?_)
  refine ((hτ 1 (overlap.projectionMap_snd π q e) _).symm.trans ?_).trans
    (P.legEquiv_changeLeg M a X' 0 1 _).symm
  exact (congrArg τ (P.legEquiv_changeLeg M a X 0 1 v)).trans
    (hτ 0 (overlap.projectionMap_fst π q e) v)

/-- The descent datum of a system. -/
noncomputable def descentDatum [Fact (leftFibrations q)] : ModuleDescentDatum π q u where
  obj := P.vertexModule M
  glue i j w := P.pairIso M i j _ (overlap.fst w) (overlap.snd w)
  natural := P.pairIso_natural M
  cocycle i j l _ := P.pairIso_cocycle M i j l _ _ _ _

variable {M} {N : BaseChangeSystem P.rings}

/-- A map of systems on the moved modules of a tuple. -/
noncomputable abbrev movedMap (φ : M ⟶ N) (a : LabelledTuple.{u} ι)
    (X : ∀ p, PointOver u (a.label p) z) : P.moved M a X ⟶ P.moved N a X :=
  (ModuleCat.extendScalars (P.ringHom a X)).map (φ.app a)

/-- The map at an index of a map of systems. -/
noncomputable abbrev vertexMap (φ : M ⟶ N) (i : ι) : P.vertexModule M i ⟶ P.vertexModule N i :=
  (ModuleCat.restrictScalars (projectionMap π q u (P.leg (LabelledTuple.vertex i) 0))).map
    (φ.app (LabelledTuple.vertex i))

/-- A map of systems commutes with the identifications along the legs. -/
theorem movedMap_legEquiv (φ : M ⟶ N) (a : LabelledTuple.{u} ι)
    (X : ∀ p, PointOver u (a.label p) z) (p : Fin (a.len + 1)) (v) :
    P.movedMap φ a X (P.legEquiv M a X p v) =
      P.legEquiv N a X p
        ((ModuleCat.extendScalars (projectionMap π q u (X p))).map
          (P.vertexMap φ (a.label p)) v) :=
  DFunLike.congr_fun ((ModuleCat.isSemilinearBaseChange_oneTmul
      (projectionMap π q u (X p)) (P.vertexModule M (a.label p))).hom_ext
    (g := (P.movedMap φ a X).hom.comp (P.legEquiv M a X p).toLinearMap)
    (g' := (P.legEquiv N a X p).toLinearMap.comp
      ((ModuleCat.extendScalars (projectionMap π q u (X p))).map
        (P.vertexMap φ (a.label p))).hom) fun m => by
      refine (congrArg (P.movedMap φ a X) (P.legEquiv_oneTmul M a X p m)).trans ?_
      refine Eq.trans ?_ (P.legEquiv_oneTmul N a X p (P.vertexMap φ (a.label p) m)).symm
      exact congrArg (ModuleCat.oneTmul (P.ringHom a X) (N.obj a))
        (φ.comm (a.position p) (P.vertexIncl M (a.label p) m))) v

/-- The functor from systems to descent data. -/
noncomputable def toDescent [Fact (leftFibrations q)] :
    BaseChangeSystem P.rings ⥤ ModuleDescentDatum π q u where
  obj M := P.descentDatum M
  map {M N} φ :=
    { hom := P.vertexMap φ
      comm := fun i j w => by
        let a := LabelledTuple.pair i j
        let X := pairLegs (overlap.fst w) (overlap.snd w)
        refine ModuleCat.hom_ext (LinearMap.ext fun v => (P.legEquiv N a X 1).injective ?_)
        refine (P.legEquiv_changeLeg N a X 0 1 _).trans ?_
        refine ((P.movedMap_legEquiv φ a X 0 v).symm.trans ?_).trans (P.movedMap_legEquiv φ a X 1 _)
        exact congrArg (P.movedMap φ a X) (P.legEquiv_changeLeg M a X 0 1 v).symm }
  map_id M := ModuleDescentDatum.Hom.ext (funext fun _ => rfl)
  map_comp f g := ModuleDescentDatum.Hom.ext (funext fun _ => rfl)

end DerivedGeometry.TuplePoints
