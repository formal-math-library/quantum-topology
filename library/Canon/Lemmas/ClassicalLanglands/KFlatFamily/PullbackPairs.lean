import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.DerivedProjection
import Canon.Lemmas.ClassicalLanglands.KFlatFamily.Transports

/-!
# Inverse images of tuples of K-flat complexes

The units of inverse image in every entry form a strongly coCartesian morphism of tuples over a
morphism of schemes.  It commutes with the morphisms to the entries, and with the pure tensors up
to the comparison `f^* (G ⊗ M) ⟶ f^* G ⊗ f^* M`, which is the transpose of the projection formula
map.

## Main definitions and results

* `AlgebraicGeometry.Scheme.KFlatTuple.pullbackTuple`, `isStronglyCocartesian_pullbackTuple`.
* `AlgebraicGeometry.Scheme.kFlatPullbackTensor`: the comparison on K-flat complexes.
* `AlgebraicGeometry.Scheme.KFlatTuple.pullbackTuple_slot`, `tensorHom_pullbackHom`.
-/

universe u

open CategoryTheory Opposite InfinityCat HomologicalComplex TensorProduct

noncomputable section

namespace AlgebraicGeometry.Scheme

open Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Comparison

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f]

/-- The comparison `f^* (G ⊗ M) ⟶ f^* G ⊗ f^* M` of K-flat complexes. -/
def kFlatPullbackTensor (G M : (isKFlatQuasicoherent Y).FullSubcategory) :
    (kFlatPullback f).obj ((kFlatTensor Y).obj (G, M)) ⟶
      (kFlatTensor X).obj ((kFlatPullback f).obj G, (kFlatPullback f).obj M) :=
  (isKFlatQuasicoherent X).homMk (((qcProp X).ι.mapHomologicalComplex (.up ℤ)).map
    ((pullbackTensorHom f ((ofKFlat Y).obj G)).app ((ofKFlat Y).obj M)))

/-- The comparison on the inverse image of a product of sections. -/
theorem kFlatPullbackTensor_app_tensorValue (K : Fin 2 → (isKFlatQuasicoherent Y).FullSubcategory)
    {U : Y.Opens} (p : ℤ) (v : Γ((K 0).obj.X p, U)) (q : ℤ) (w : Γ((K 1).obj.X q, U)) (n : ℤ) :
    ((kFlatPullbackTensor f (K 0) (K 1)).hom.f n).app (f ⁻¹ᵁ U)
        (pullbackSec f _ U (ComplexMultilinearMap.tensorValue (L := (K 0).obj) (M := (K 1).obj)
          ⟨p, v⟩ ⟨q, w⟩ n)) =
      ComplexMultilinearMap.tensorValue (L := ((kFlatPullback f).obj (K 0)).obj)
        (M := ((kFlatPullback f).obj (K 1)).obj)
        ⟨p, pullbackSec f _ U v⟩ ⟨q, pullbackSec f _ U w⟩ n := by
  let G := (ofKFlat Y).obj (K 0)
  let M := (ofKFlat Y).obj (K 1)
  let adj := (qcPullbackPushforwardAdjunction f).mapComplexes
  have h := (adj.homEquiv_unit _ _ _).symm.trans (Equiv.apply_symm_apply (adj.homEquiv _ _)
    ((qcTensorLeft G).map (adj.unit.app M) ≫ projectionFormulaComplexHom f G _))
  have h' := fun x => DFunLike.congr_fun (congrArg (fun α => ((α.f n).hom.app U).hom) h) x
  by_cases hpq : p + q = n
  · refine (congrArg _ (congrArg _
      (ComplexMultilinearMap.tensorValue_eq (L := (K 0).obj) (M := (K 1).obj)
        p q v w n hpq))).trans
      (Eq.trans ?_ (ComplexMultilinearMap.tensorValue_eq (L := ((kFlatPullback f).obj (K 0)).obj)
        (M := ((kFlatPullback f).obj (K 1)).obj) p q _ _ n hpq).symm)
    refine Eq.trans ?_ ((h' ((ιMapBifunctor (K 0).obj (K 1).obj (tensorFunctor Y)
      (ComplexShape.up ℤ) p q n hpq).app U (tensorProductSection _ _ U (v ⊗ₜ w)))).trans ?_)
    · rfl
    · let P' := ((qcPullback f).mapHomologicalComplex (.up ℤ)).obj M
      change ((tensorComplexMap (𝟙 _) _).f n ≫ projectionFormulaComplexX f G P' n).app U _ = _
      have e : ιMapBifunctor (((qcProp Y).ι.mapHomologicalComplex (.up ℤ)).obj G)
          (((qcProp Y).ι.mapHomologicalComplex (.up ℤ)).obj M) (tensorFunctor Y) (ComplexShape.up ℤ)
            p q n hpq ≫
          (tensorComplexMap (𝟙 (((qcProp Y).ι.mapHomologicalComplex (.up ℤ)).obj G))
            (((qcProp Y).ι.mapHomologicalComplex (.up ℤ)).map (adj.unit.app M))).f n ≫
          projectionFormulaComplexX f G P' n =
          tensorMap (𝟙 (G.X p).obj) ((pullbackPushforwardAdjunction f).unit.app (M.X q).obj) ≫
            projectionFormulaHom f (G.X p).obj (P'.X q).obj ≫
              (pushforward f).map (ιMapBifunctor
                (((qcProp X).ι.mapHomologicalComplex (.up ℤ)).obj
                  (((qcPullback f).mapHomologicalComplex (.up ℤ)).obj G))
                (((qcProp X).ι.mapHomologicalComplex (.up ℤ)).obj P') (tensorFunctor X) _ p q n
                  hpq) := by
        rw [ι_mapBifunctorMap_assoc, projectionFormulaComplexX, tensorComplexDesc,
          ι_mapBifunctorDesc, ← Category.assoc]
        refine congrArg (· ≫ _) ?_
        exact (tensorMap_comp _ _ _ _).symm.trans
          (congrArg₂ tensorMap (Category.comp_id _) (Category.id_comp _))
      refine (DFunLike.congr_fun (congrArg (fun α => (α.app U).hom) e)
        (tensorProductSection _ _ U (v ⊗ₜ w))).trans ?_
      change ((pushforward f).map _).app U ((projectionFormulaHom f _ _).app U
        ((tensorMap _ _).app U (tensorProductSection _ _ U (v ⊗ₜ w)))) = _
      refine (congrArg _ (congrArg _ (tensorMap_tensorProductSection _ _ U v w))).trans ?_
      refine (congrArg _ (projectionFormulaHom_tensorProductSection f _ _ U v
        (pullbackSec f _ U w))).trans ?_
      refine congrArg _ ?_
      exact congrArg (fun z => tensorProductSection _ _ (f ⁻¹ᵁ U) (z ⊗ₜ pullbackSec f _ U w))
        (res_self _)
  · refine (congrArg _ (congrArg _ (dif_neg hpq))).trans (Eq.trans ?_ (dif_neg hpq).symm)
    exact (congrArg _ (_root_.map_zero _)).trans (_root_.map_zero _)

end Comparison

namespace KFlatTuple

open ComplexMultilinearMap

variable {S : Scheme.{u}} {P : ObjectProperty (Over S)} {X Y : P.FullSubcategory} {n : ℕ}

/-- The units of inverse image, as a morphism of tuples. -/
def pullbackTuple (f : Y ⟶ X) (K : Fin n → (isKFlatQuasicoherent X.obj.left).FullSubcategory) :
    (⟨X, n, K⟩ : KFlatTuple P) ⟶ ⟨Y, n, fun i => (kFlatPullback f.hom.left).obj (K i)⟩ where
  base := f.hom
  index := some
  map j :=
    letI := uniqueFiber j
    toPullback f.hom.left fun a : {i : Fin n // some i = some j} => (K a.1).obj

/-- The units of inverse image are strongly coCartesian. -/
theorem isStronglyCocartesian_pullbackTuple (f : Y ⟶ X)
    (K : Fin n → (isKFlatQuasicoherent X.obj.left).FullSubcategory) :
    (proj.{u} (P := P)).IsStronglyCocartesian
      ((f.op, 𝟙 (FinPtd.of.{u + 1} n)) :
        ((op X, FinPtd.of n) : _ × FinPtd.{u + 1}) ⟶ (op Y, FinPtd.of n))
      (pullbackTuple f K) :=
  isStronglyCocartesian_of_isUniversal (pullbackTuple f K) fun j =>
    let : Unique {i : Fin n // some i = some j} := uniqueFiber j
    isUniversal_toPullback f.hom.left fun a : {i : Fin n // some i = some j} => (K a.1).obj

/-- The morphisms to the entries commute with inverse image. -/
theorem pullbackTuple_slot (f : Y ⟶ X)
    (K : Fin n → (isKFlatQuasicoherent X.obj.left).FullSubcategory) (j : Fin n) :
    pullbackTuple (P := P) f K ≫ slot (fun i => (kFlatPullback f.hom.left).obj (K i)) j =
      slot K j ≫ pullbackHom f (K j) := by
  have hs : ∀ (c : Fin n → Option (Fin 1)), c = FinPtd.rho.{u + 1} n j → ∀ k,
      Subsingleton {i : Fin n // c i = some k} := fun c hc k => by
    subst hc
    let := uniqueRhoFiber.{u} j k
    infer_instance
  let g := slot (P := P) (fun i => (kFlatPullback f.hom.left).obj (K i)) j
  have hl : (fun i => (some i).bind g.index) = FinPtd.rho.{u + 1} n j := rfl
  have hr : (fun i => ((slot (P := P) K j).index i).bind some) = FinPtd.rho.{u + 1} n j :=
    funext fun i => Option.bind_fun_some _
  refine Hom.ext' ((Category.id_comp _).trans (Category.comp_id _).symm) (hl.trans hr.symm)
    fun k U x m => heq_of_eq ?_
  refine (@comp_map_app_of_subsingleton _ _ _ _ _ (pullbackTuple f K) g k (hs _ hl k) U x m).trans
    (Eq.trans ?_ (@comp_map_app_of_subsingleton _ _ _ _ _ (slot K j) (pullbackHom f (K j)) k
      (hs _ hr k) U x m).symm)
  let := uniqueRhoFiber.{u} j k
  let : Unique {i : Fin 1 // some i = some k} := uniqueFiber k
  let : Unique {i : Fin n // some i = some j} := uniqueFiber j
  change GradedSection.component ((toPullback f.hom.left
      fun a : {i : Fin n // some i = some j} => (K a.1).obj).out U fun a => x a.1) m =
    pullbackSec f.hom.left _ U (GradedSection.component ((ComplexMultilinearMap.ofUnique
      fun a : {a : Fin n // FinPtd.rho.{u + 1} n j a = some k} => (K a.1).obj).out U
        fun a => x a.1) m)
  rw [component_out, component_out]
  rfl

/-- A composite of morphisms of tuples has no sign where the first one keeps the order of the
points. -/
theorem comp_map_app_of_forall_not_lt {A B C : KFlatTuple P} (f : A ⟶ B) (g : B ⟶ C)
    (k : Fin C.arity)
    (hπ : ∀ p q, q < p → ¬ ((fiberEquiv f.index g.index k).symm p).1 <
      ((fiberEquiv f.index g.index k).symm q).1)
    (U : A.base.obj.left.Opens) (x : ∀ i, GradedSection (A.complex i).obj U) (m : ℤ) :
    ((f ≫ g).map k).app U (fun a => x a.1) m =
      (g.map k).app (f.base.left ⁻¹ᵁ U) (fun j => (f.map j.1).out U fun a => x a.1) m :=
  (congrArg₂ (fun t y => t • y)
    (congrArg Int.negOnePow (koszulExponent_eq_zero _ _ hπ)) rfl).trans
    ((congrArg (fun t : ℤˣ => t • _) Int.negOnePow_zero).trans (one_smul _ _))

/-- The pure tensors commute with inverse image, up to the comparison. -/
theorem tensorHom_pullbackHom (f : Y ⟶ X) [QuasiCompact f.hom.left] [QuasiSeparated f.hom.left]
    (K : Fin 2 → (isKFlatQuasicoherent X.obj.left).FullSubcategory) :
    pullbackTuple (P := P) f K ≫ tensorHom (fun i => (kFlatPullback f.hom.left).obj (K i)) =
      (tensorHom K ≫ pullbackHom f ((kFlatTensor X.obj.left).obj (K 0, K 1))) ≫
        ofHoms (L := fun _ : Fin 1 => (kFlatTensor Y.obj.left).obj
            ((kFlatPullback f.hom.left).obj (K 0), (kFlatPullback f.hom.left).obj (K 1)))
          fun _ => kFlatPullbackTensor f.hom.left (K 0) (K 1) := by
  let A := tensorHom (P := P) K
  let B := pullbackHom f ((kFlatTensor X.obj.left).obj (K 0, K 1))
  let w := fun _ : Fin 1 => kFlatPullbackTensor f.hom.left (K 0) (K 1)
  let T := tensorHom (P := P) fun i => (kFlatPullback f.hom.left).obj (K i)
  refine Hom.ext' (congrArg (fun z => 𝟙 Y.obj ≫ z) (Category.comp_id f.hom)).symm
    (funext fun i => rfl) fun k U x m => heq_of_eq ?_
  let : Unique {i : Fin 1 // some i = some k} := uniqueFiber k
  have hout : ∀ a : Fin 2, ((pullbackTuple (P := P) f K).map a).out U (fun p => x p.1) =
      (⟨(x a).1, pullbackSec f.hom.left _ U (x a).2⟩ :
        GradedSection ((kFlatPullback f.hom.left).obj (K a)).obj (f.hom.left ⁻¹ᵁ U)) := fun a => by
    let : Unique {i : Fin 2 // (pullbackTuple (P := P) f K).index i = some a} := uniqueFiber a
    refine (out_eq ((pullbackTuple (P := P) f K).map a) U _ (h := Fintype.sum_unique _)).trans ?_
    exact congrArg (fun z => (⟨(x a).1, pullbackSec f.hom.left _ U z⟩ :
      GradedSection ((kFlatPullback f.hom.left).obj (K a)).obj (f.hom.left ⁻¹ᵁ U)))
      (GradedSection.component_self (x a))
  -- the side of the tuple
  refine (comp_map_app_of_forall_not_lt (pullbackTuple f K) T k (fun p q hqp hlt => ?_) U x m).trans
    (Eq.trans ?_ (comp_ofHoms_app (A ≫ B) w k U x m).symm)
  · let α := (pullbackTuple (P := P) f K).index
    have h₁ := Option.some_injective _ (fiberEquiv_symm_fst α T.index k p)
    have h₂ := Option.some_injective _ (fiberEquiv_symm_fst α T.index k q)
    rw [← Subtype.coe_lt_coe, ← h₁, ← h₂] at hlt
    exact lt_asymm hlt hqp
  refine Eq.trans ?_ (congrArg _ (comp_map_app_of_forall_not_lt A B k
    (fun p q _ hlt => hlt.ne (Subtype.ext (Subsingleton.elim (α := Fin 1) _ _))) U x m)).symm
  change tensorValue (L := ((kFlatPullback f.hom.left).obj (K 0)).obj)
      (M := ((kFlatPullback f.hom.left).obj (K 1)).obj) _ _ m =
    ((kFlatPullbackTensor f.hom.left (K 0) (K 1)).hom.f m).app (f.hom.left ⁻¹ᵁ U)
      (pullbackSec f.hom.left _ U (GradedSection.component
        (((tensorHom (P := P) K).map k).out U fun a => x a.1) m))
  rw [component_out]
  refine Eq.trans ?_ (kFlatPullbackTensor_app_tensorValue f.hom.left K (x 0).1 (x 0).2
    (x 1).1 (x 1).2 m).symm
  exact congrArg₂
    (fun s t => tensorValue (L := ((kFlatPullback f.hom.left).obj (K 0)).obj)
      (M := ((kFlatPullback f.hom.left).obj (K 1)).obj) s t m)
    (hout 0) (hout 1)

end KFlatTuple

end AlgebraicGeometry.Scheme
