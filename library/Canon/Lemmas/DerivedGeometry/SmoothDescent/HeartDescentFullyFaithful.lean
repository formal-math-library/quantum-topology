import Canon.Lemmas.DerivedGeometry.SmoothDescent.HeartDescentDatum

/-!
# Systems on labelled tuples map fully faithfully to descent data

A map of descent data fixes the map of systems at every tuple through its first position, and the
commutation with the identifications shows that every other position gives the same map.

## Main results

* `DerivedGeometry.TuplePoints.exists_tupleMap`: the map at a tuple, compatible with all positions.
* `DerivedGeometry.TuplePoints.faithful_toDescent`, `DerivedGeometry.TuplePoints.full_toDescent`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace DerivedGeometry.TuplePoints

variable {k : Type u} [CommRing k] {B Y : SSet.{u + 1}} {π : B ⟶ nerve (CommAlgCat.{u} k)}
  {q : Y ⟶ B} {ι : Type (u + 1)} {u : ι → Y _⦋0⦌} (P : TuplePoints π q u)
  {M N : BaseChangeSystem P.rings}

/-- A map of systems on the image of a position. -/
theorem app_positionMap (φ : M ⟶ N) (a : LabelledTuple.{u} ι) (p : Fin (a.len + 1))
    (m : P.vertexModule M (a.label p)) :
    φ.app a (P.positionMap M a p m) = P.positionMap N a p (P.vertexMap φ (a.label p) m) :=
  φ.comm (a.position p) (P.vertexIncl M (a.label p) m)

/-- The module of a vertex is the module at the vertex. -/
theorem positionMap_vertex (M : BaseChangeSystem P.rings) (i : ι)
    (m : P.vertexModule M i) : P.positionMap M (LabelledTuple.vertex i) 0 m =
      P.vertexIncl M i m := by
  have h : (LabelledTuple.vertex i).position 0 = 𝟙 (LabelledTuple.vertex i) :=
    LabelledTuple.hom_ext fun p => Subsingleton.elim (α := Fin 1) _ _
  change M.map ((LabelledTuple.vertex i).position 0) (P.vertexIncl M i m) = _
  rw [h]
  exact M.map_id _ _

/-- An arrow carries the first position to its image. -/
theorem map_ofMap_positionMap (S : BaseChangeSystem P.rings) (b : LabelledTuple.{u} ι) {n : ℕ}
    (f : Fin (n + 1) →o Fin (b.len + 1)) (w : P.vertexModule S (b.label (f 0))) :
    S.map (b.ofMap f) (P.positionMap S ⟨n, b.label ∘ f⟩ 0 w) = P.positionMap S b (f 0) w :=
  (S.map_comp _ _ _).symm.trans (congrArg
    (fun χ : LabelledTuple.vertex (b.label (f 0)) ⟶ b =>
      S.map χ (P.vertexIncl S (b.label (f 0)) w)) (LabelledTuple.hom_ext fun _ => rfl))

variable [Fact (leftFibrations q)]

/-- The functor to descent data is faithful. -/
theorem faithful_toDescent : P.toDescent.Faithful := by
  refine ⟨fun {M N φ ψ} h => BaseChangeSystem.Hom.ext (funext fun a => ModuleCat.hom_ext
    ((P.isSemilinearBaseChange_positionMap M a 0).hom_ext fun m => ?_))⟩
  refine (P.app_positionMap φ a 0 m).trans (Eq.trans ?_ (P.app_positionMap ψ a 0 m).symm)
  exact congrArg (fun f : ModuleDescentDatum.Hom (P.descentDatum M) (P.descentDatum N) =>
    P.positionMap N a 0 (f.hom (a.label 0) m)) h

/-- A map of descent data gives a map of modules at each tuple, agreeing with it at every
position. -/
theorem exists_tupleMap (h : P.descentDatum M ⟶ P.descentDatum N) (a : LabelledTuple.{u} ι) :
    ∃ φ : M.obj a ⟶ N.obj a, ∀ (p : Fin (a.len + 1)) (m : P.vertexModule M (a.label p)),
      φ (P.positionMap M a p m) = P.positionMap N a p (h.hom (a.label p) m) := by
  let X := P.leg a
  let φ : M.obj a →ₗ[pointRing π q (P.base a)] N.obj a :=
    (P.isSemilinearBaseChange_positionMap M a 0).liftAlong (RingHom.id _)
      ((P.positionMap N a 0).compAlong (h.hom (a.label 0)).hom (RingHom.comp_id _).symm)
      (RingHom.id_comp _).symm
  refine ⟨ModuleCat.ofHom φ, fun p m => ?_⟩
  let Φ := (ModuleCat.extendScalars (P.ringHom a X)).map (ModuleCat.ofHom φ)
  let hh := fun r : Fin (a.len + 1) =>
    (ModuleCat.extendScalars (projectionMap π q u (X r))).map (h.hom (a.label r))
  have h₀ : ∀ v, Φ (P.legEquiv M a X 0 v) = P.legEquiv N a X 0 (hh 0 v) :=
    DFunLike.congr_fun ((ModuleCat.isSemilinearBaseChange_oneTmul
        (projectionMap π q u (X 0)) (P.vertexModule M (a.label 0))).hom_ext
      (g := Φ.hom.comp (P.legEquiv M a X 0).toLinearMap)
      (g' := (P.legEquiv N a X 0).toLinearMap.comp (hh 0).hom) fun w => by
        refine (congrArg Φ (P.legEquiv_oneTmul M a X 0 w)).trans ?_
        refine Eq.trans ?_ (P.legEquiv_oneTmul N a X 0 (h.hom (a.label 0) w)).symm
        exact congrArg (ModuleCat.oneTmul (P.ringHom a X) (N.obj a))
          ((P.isSemilinearBaseChange_positionMap M a 0).liftAlong_apply (RingHom.id _)
            ((P.positionMap N a 0).compAlong (h.hom (a.label 0)).hom (RingHom.comp_id _).symm)
            (RingHom.id_comp _).symm w))
  let v := (P.changeLeg M a X 0 p).symm (ModuleCat.oneTmul _ (P.vertexModule M (a.label p)) m)
  have hv : P.changeLeg M a X 0 p v =
      ModuleCat.oneTmul _ (P.vertexModule M (a.label p)) m :=
    LinearEquiv.apply_symm_apply _ _
  have hp : Φ (P.legEquiv M a X p (ModuleCat.oneTmul _ (P.vertexModule M (a.label p)) m)) =
      P.legEquiv N a X p (hh p (ModuleCat.oneTmul _ (P.vertexModule M (a.label p)) m)) := by
    rw [← hv]
    refine ((congrArg Φ (P.legEquiv_changeLeg M a X 0 p v)).trans (h₀ v)).trans ?_
    refine (P.legEquiv_changeLeg N a X 0 p (hh 0 v)).symm.trans ?_
    refine congrArg (P.legEquiv N a X p) ?_
    refine (P.changeLeg_eq_pair N a X (Fin.zero_le p) _).trans ?_
    refine Eq.trans ?_ (congrArg (hh p) (P.changeLeg_eq_pair M a X (Fin.zero_le p) v)).symm
    exact ConcreteCategory.congr_hom (h.comm (a.label 0) (a.label p) (pairPoint (X 0) (X p))) v
  have hinj : Function.Injective (ModuleCat.oneTmul (P.ringHom a X) (N.obj a)) :=
    ((ModuleCat.isSemilinearBaseChange_oneTmul _ _).bijective
      (P.ringHom_self a ▸ Function.bijective_id)).1
  refine hinj ?_
  refine Eq.trans ?_ ((hp.trans ?_))
  · exact (congrArg Φ (P.legEquiv_oneTmul M a X p m)).symm
  · exact P.legEquiv_oneTmul N a X p (h.hom (a.label p) m)

/-- The functor to descent data is full. -/
theorem full_toDescent : P.toDescent.Full := by
  refine ⟨fun {M N} h => ?_⟩
  choose φ hφ using P.exists_tupleMap h
  refine ⟨⟨φ, fun {a b} θ => ?_⟩, ModuleDescentDatum.Hom.ext (funext fun i => ?_)⟩
  · refine LabelledTuple.hom_induction (motive := fun a θ => ∀ m : M.obj a,
      φ b (M.map θ m) = N.map θ (φ a m)) (fun n f m => ?_) θ
    refine DFunLike.congr_fun ((P.isSemilinearBaseChange_positionMap M
      ⟨n, b.label ∘ f⟩ 0).hom_ext
      (g := (φ b).hom.compAlong (M.map (b.ofMap f)) (RingHom.id_comp _).symm)
      (g' := (N.map (b.ofMap f)).compAlong (φ _).hom (RingHom.comp_id _).symm) fun w => ?_) m
    refine (congrArg (φ b) (P.map_ofMap_positionMap M b f w)).trans ((hφ b (f 0) w).trans ?_)
    exact (P.map_ofMap_positionMap N b f _).symm.trans
      (congrArg (N.map (b.ofMap f)) (hφ ⟨n, b.label ∘ f⟩ 0 w).symm)
  · refine ModuleCat.hom_ext (LinearMap.ext fun m => ?_)
    exact ((congrArg (φ (LabelledTuple.vertex i)) (P.positionMap_vertex M i m)).symm.trans
      (hφ (LabelledTuple.vertex i) 0 m)).trans (P.positionMap_vertex N i _)

end DerivedGeometry.TuplePoints
