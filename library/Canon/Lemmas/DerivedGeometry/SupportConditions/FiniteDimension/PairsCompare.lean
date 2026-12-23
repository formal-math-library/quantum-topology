/-
The push forwards of a stabiliser module seen from one point.
-/
import Canon.Lemmas.DerivedGeometry.SupportConditions.FiniteDimension.ExtendAlong
import Canon.Lemmas.DerivedGeometry.SupportConditions.FiniteDimension.PairsExact

/-!
# Push forwards of stabiliser modules at one point

A cartesian module `M` restricts to the stabiliser; its push forwards back to the groupoid,
evaluated at one point, are the simplices of the stabiliser over pairs of points tensored with the
value of `M` at a point extended to pairs of points, as soon as the set pushed from has a point.
-/

open CategoryTheory Limits Opposite

universe u

namespace DerivedGeometry.SupportConditions.NerveModule

open ChangeOfRings ModuleCat FintypeCat

variable {U : FintypeCat.{0} ⥤ CommRingCat.{u}} (M : NerveModule U)

/-- The restriction of a module to the stabiliser, as a module over the groupoid. -/
noncomputable abbrev stabiliserRestriction : NerveModule U :=
  (restrictAlong (stabiliserProj U)).obj (extendAlong (stabiliserProj U) M)

/-- The value at a point, extended to pairs of points. -/
noncomputable abbrev pairsFibre : ModuleCat.{u} (pointPairs U) :=
  (extendScalars (pairsPoint U (of PEmpty.{1})).hom).obj ((eval U point).obj M)

/-- The value at a point, extended to simplices of the stabiliser seen from a further point. -/
noncomputable abbrev pairsExtend (T : FintypeCat.{0}) : ModuleCat.{u} ((pairs U).obj T) :=
  (extendScalars ((pairs U).map (emptyTo T)).hom).obj (pairsFibre M)

/-- The transition maps of these extensions. -/
noncomputable def pairsExtendMap {T T' : FintypeCat.{0}} (f : T ⟶ T') :
    pairsExtend M T →+ pairsExtend M T' :=
  extendSquareAddHom (f' := (pairs U).map (emptyTo T')) (a := 𝟙 _) (b := (pairs U).map f)
    (by rw [← Functor.map_comp, emptyTo_comp, Category.id_comp])
    (ofSemilinearAddHom (AddMonoidHom.id (pairsFibre M)) fun _ _ ↦ rfl)

/-- The transition map on a pure tensor. -/
theorem pairsExtendMap_tmul {T T' : FintypeCat.{0}} (f : T ⟶ T') (a : (pairs U).obj T)
    (n : pairsFibre M) :
    pairsExtendMap M f (a ⊗ₜ[pointPairs U,((pairs U).map (emptyTo T)).hom] n) =
      ((pairs U).map f a) ⊗ₜ[pointPairs U,((pairs U).map (emptyTo T')).hom] n :=
  extendSquareAddHom_tmul _ _ a n

/-- The transition maps are those of the tensored simplices. -/
theorem pairsExtendMap_apply {T T' : FintypeCat.{0}} (f : T ⟶ T') (z : pairsExtend M T) :
    ((pairsValue U (pairsFibre M)).map f).hom z = pairsExtendMap M f z := by
  induction z using TensorProduct.induction_on with
  | zero => exact (map_zero ((pairsValue U (pairsFibre M)).map f).hom).trans (map_zero _).symm
  | add x y hx hy =>
    exact (map_add ((pairsValue U (pairsFibre M)).map f).hom x y).trans
      ((congrArg₂ (· + ·) hx hy).trans (map_add (pairsExtendMap M f) x y).symm)
  | tmul a n => exact (pairsExtendMap_tmul M f a n).symm

variable {M} (hM : IsCartesian M)

/-- The value at simplices seen from a further point, sent to the extension from that point. -/
noncomputable def cartesianToPairs (T : FintypeCat.{0}) :
    (eval U ((appendRight T).obj point)).obj M →+ pairsExtend M T :=
  (extendSquareAddHom (f' := (pairs U).map (emptyTo T)) (b := pairsProj U T)
      (a := pairsPoint U (of PEmpty.{1})) (pairsPoint_map U (emptyTo T)).symm
      ((extendRestrictScalarsAdj (pairsPoint U (of PEmpty.{1})).hom).unit.app _)).comp
    (hM.extendEquiv (inlHom point T) PUnit.unit).symm.toAddMonoidHom

/-- The map to the extension on values coming from the further point. -/
theorem cartesianToPairs_smul_transition (T : FintypeCat.{0})
    (a : U.obj ((appendRight T).obj point)) (m : (eval U point).obj M) :
    cartesianToPairs hM T (a • transition M (inlHom point T) m) =
      (pairsProj U T a) ⊗ₜ[pointPairs U,((pairs U).map (emptyTo T)).hom]
        extendUnitAddHom (pairsPoint U (of PEmpty.{1})) ((eval U point).obj M) m := by
  have h : (hM.extendEquiv (inlHom point T) PUnit.unit).symm (a • transition M (inlHom point T) m) =
      a ⊗ₜ[U.obj point,(U.map (inlHom point T)).hom] m := by
    refine (AddEquiv.symm_apply_eq _).2 ?_
    exact (liftAddHom_tmul ((restriction U (inlHom point T)).app M) a m).symm
  exact (congrArg (extendSquareAddHom (f' := (pairs U).map (emptyTo T)) (b := pairsProj U T)
      (a := pairsPoint U (of PEmpty.{1})) (pairsPoint_map U (emptyTo T)).symm
      ((extendRestrictScalarsAdj (pairsPoint U (of PEmpty.{1})).hom).unit.app _)) h).trans
    (extendSquareAddHom_tmul _ _ a m)

/-- The map to the extension is semilinear. -/
theorem cartesianToPairs_smul (T : FintypeCat.{0}) (r : U.obj ((appendRight T).obj point))
    (z : (eval U ((appendRight T).obj point)).obj M) :
    cartesianToPairs hM T (r • z) = pairsProj U T r • cartesianToPairs hM T z :=
  (congrArg (extendSquareAddHom (f' := (pairs U).map (emptyTo T)) (b := pairsProj U T)
      (a := pairsPoint U (of PEmpty.{1})) (pairsPoint_map U (emptyTo T)).symm
      ((extendRestrictScalarsAdj (pairsPoint U (of PEmpty.{1})).hom).unit.app _))
    (hM.extendEquiv_symm_smul (inlHom point T) PUnit.unit r z)).trans
    (extendSquareAddHom_smul _ _ r _)

/-- The map to the extension commutes with the transition maps. -/
theorem cartesianToPairs_transition {T T' : FintypeCat.{0}} (f : T ⟶ T')
    (z : (eval U ((appendRight T).obj point)).obj M) :
    cartesianToPairs hM T' (transition M (appendMap f point) z) =
      pairsExtendMap M f (cartesianToPairs hM T z) := by
  obtain ⟨w, rfl⟩ := (hM.extendEquiv (inlHom point T) PUnit.unit).surjective z
  refine DFunLike.congr_fun (show ((cartesianToPairs hM T').comp
      (transition M (appendMap f point))).comp
        (hM.extendEquiv (inlHom point T) PUnit.unit).toAddMonoidHom =
      ((pairsExtendMap M f).comp (cartesianToPairs hM T)).comp
        (hM.extendEquiv (inlHom point T) PUnit.unit).toAddMonoidHom from
    extendScalars_addHom_ext fun a m ↦ ?_) w
  have he : hM.extendEquiv (inlHom point T) PUnit.unit
      (a ⊗ₜ[U.obj point,(U.map (inlHom point T)).hom] m) = a • transition M (inlHom point T) m :=
    liftAddHom_tmul ((restriction U (inlHom point T)).app M) a m
  refine (congrArg (fun z ↦ cartesianToPairs hM T' (transition M (appendMap f point) z)) he).trans
    (Eq.trans ?_ ((congrArg (pairsExtendMap M f) ((congrArg (cartesianToPairs hM T) he).trans
      (cartesianToPairs_smul_transition hM T a m))).trans (pairsExtendMap_tmul M f _ _)).symm)
  refine (congrArg (cartesianToPairs hM T')
    ((toSemilinearAddHom_smul ((restriction U (appendMap f point)).app M) a _).trans
      (congrArg (fun x : (eval U ((appendRight T').obj point)).obj M ↦
        U.map (appendMap f point) a • x) (DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom
          (M.presheaf.map_comp (inlHom point T).op.op (appendMap f point).op.op))
            m).symm))).trans ?_
  refine (cartesianToPairs_smul_transition hM T' _ m).trans ?_
  exact congrArg (fun c : (pairs U).obj T' ↦ c ⊗ₜ[pointPairs U,((pairs U).map (emptyTo T')).hom]
    extendUnitAddHom (pairsPoint U (of PEmpty.{1})) ((eval U point).obj M) m)
    congr($(pairsProj_map U f) a).symm

/-- The map to the extension exhibits an extension of scalars. -/
theorem bijective_liftAddHom_cartesianToPairs (T : FintypeCat.{0}) :
    Function.Bijective (liftAddHom (f := pairsProj U T) (P := pairsExtend M T)
      (ofSemilinearAddHom (cartesianToPairs hM T) (cartesianToPairs_smul hM T))) := by
  have hk : pairsPoint U (of PEmpty.{1}) ≫ (pairs U).map (emptyTo T) = pairsPoint U T :=
    pairsPoint_map U (emptyTo T)
  let χ : (eval U point).obj M ⟶ (restrictScalars (pairsPoint U T).hom).obj (pairsExtend M T) :=
    ofSemilinearAddHom ((extendUnitAddHom ((pairs U).map (emptyTo T)) (pairsFibre M)).comp
      (extendUnitAddHom (pairsPoint U (of PEmpty.{1})) ((eval U point).obj M))) fun r m ↦ by
        refine (congrArg (extendUnitAddHom ((pairs U).map (emptyTo T)) (pairsFibre M))
          (extendUnitAddHom_smul _ _ r m)).trans ((extendUnitAddHom_smul _ _ _ _).trans ?_)
        exact congrArg (fun c : (pairs U).obj T ↦ c • (show pairsExtend M T from _))
          congr($hk r)
  have hχ : Function.Bijective (liftAddHom χ) :=
    bijective_liftAddHom_trans hk
      ((extendRestrictScalarsAdj (pairsPoint U (of PEmpty.{1})).hom).unit.app _)
      ((extendRestrictScalarsAdj ((pairs U).map (emptyTo T)).hom).unit.app _) χ (fun _ ↦ rfl)
      (bijective_liftAddHom_unit _ _) (bijective_liftAddHom_unit _ _)
  refine bijective_liftAddHom_of_comp (f := U.map (inlHom point T)) rfl
    ((restriction U (inlHom point T)).app M) _ χ (fun m ↦ ?_)
    (hM.bijective_liftAddHom (inlHom point T) PUnit.unit).surjective hχ
  refine (congrArg (cartesianToPairs hM T) (one_smul (U.obj ((appendRight T).obj point))
    (transition M (inlHom point T) m)).symm).trans
      ((cartesianToPairs_smul_transition hM T 1 m).trans ?_)
  exact congrArg (fun c : (pairs U).obj T ↦ c ⊗ₜ[pointPairs U,((pairs U).map (emptyTo T)).hom]
    extendUnitAddHom (pairsPoint U (of PEmpty.{1})) ((eval U point).obj M) m)
    (map_one (pairsProj U T).hom)

/-- The value at a set, sent to the extension seen from a further point. -/
noncomputable def valueToPairs (T : FintypeCat.{0}) : (eval U T).obj M ⟶
    (restrictScalars (U.map (inrHom point T) ≫ pairsProj U T).hom).obj (pairsExtend M T) :=
  ofSemilinearAddHom ((cartesianToPairs hM T).comp (transition M (inrHom point T))) fun r m ↦
    (congrArg (cartesianToPairs hM T)
      (toSemilinearAddHom_smul ((restriction U (inrHom point T)).app M) r m)).trans
      (cartesianToPairs_smul hM T (U.map (inrHom point T) r) _)

/-- With a point in the set, `valueToPairs` exhibits an extension of scalars. -/
theorem bijective_liftAddHom_valueToPairs {T : FintypeCat.{0}} (t : T) :
    Function.Bijective (liftAddHom (valueToPairs hM T)) :=
  bijective_liftAddHom_trans rfl ((restriction U (inrHom point T)).app M)
    (ofSemilinearAddHom (cartesianToPairs hM T) (cartesianToPairs_smul hM T))
    (valueToPairs hM T) (fun _ ↦ rfl)
    (hM.bijective_liftAddHom (inrHom point T) t) (bijective_liftAddHom_cartesianToPairs hM T)

/-- The inclusion of the stabiliser on one function. -/
theorem stabiliserToPairs_proj_apply (T : FintypeCat.{0}) (r : U.obj T) :
    (stabiliserToPairs U T).hom (((stabiliserProj U).app T).hom r) =
      (U.map (inrHom point T) ≫ pairsProj U T).hom r :=
  DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (stabiliserProj_toPairs U T)) r

/-- The value on the stabiliser, sent to the extension seen from a further point. -/
noncomputable def stabiliserValueToPairs (T : FintypeCat.{0}) :
    (eval (stabiliser U) T).obj (extendAlong (stabiliserProj U) M) ⟶
      (restrictScalars (stabiliserToPairs U T).hom).obj (pairsExtend M T) :=
  let φ : (eval U T).obj M ⟶ (restrictScalars ((stabiliserProj U).app T).hom).obj
      ((restrictScalars (stabiliserToPairs U T).hom).obj (pairsExtend M T)) :=
    ofSemilinearAddHom (f := ((stabiliserProj U).app T).hom)
      (N := (restrictScalars (stabiliserToPairs U T).hom).obj (pairsExtend M T))
      (toSemilinearAddHom (N := pairsExtend M T) (valueToPairs hM T)) fun r m ↦
      (toSemilinearAddHom_smul (valueToPairs hM T) r m).trans
        (congrArg (fun c : (pairs U).obj T ↦ HSMul.hSMul (γ := pairsExtend M T) c
          (toSemilinearAddHom (valueToPairs hM T) m))
          (stabiliserToPairs_proj_apply T r).symm)
  ((extendRestrictScalarsAdj ((stabiliserProj U).app T).hom).homEquiv _ _).symm φ

/-- The map on the stabiliser on a pure tensor. -/
theorem stabiliserValueToPairs_tmul (T : FintypeCat.{0}) (h : (stabiliser U).obj T)
    (m : (eval U T).obj M) :
    toSemilinearAddHom (stabiliserValueToPairs hM T)
        (h ⊗ₜ[U.obj T,((stabiliserProj U).app T).hom] m) =
      stabiliserToPairs U T h • toSemilinearAddHom (valueToPairs hM T) m :=
  liftAddHom_tmul (f := (stabiliserProj U).app T)
    (P := (restrictScalars (stabiliserToPairs U T).hom).obj (pairsExtend M T)) _ h m

/-- A push forward at one point, sent to the extension seen from that point. -/
noncomputable def pushValueToPairs (T : FintypeCat.{0}) :
    Extend (inrHom point T) ((eval U T).obj (stabiliserRestriction M)) →+ pairsExtend M T :=
  let φ : (eval U T).obj (stabiliserRestriction M) ⟶
      (restrictScalars (U.map (inrHom point T)).hom).obj
        ((restrictScalars (pairsProj U T).hom).obj (pairsExtend M T)) :=
    ofSemilinearAddHom (f := (U.map (inrHom point T)).hom)
      (N := (restrictScalars (pairsProj U T).hom).obj (pairsExtend M T))
      (toSemilinearAddHom (M := (eval (stabiliser U) T).obj (extendAlong (stabiliserProj U) M))
        (N := pairsExtend M T) (stabiliserValueToPairs hM T)) fun r q ↦
      (toSemilinearAddHom_smul (stabiliserValueToPairs hM T) _ q).trans
        (congrArg (fun c : (pairs U).obj T ↦ HSMul.hSMul (γ := pairsExtend M T) c
          (toSemilinearAddHom (stabiliserValueToPairs hM T) q))
          (stabiliserToPairs_proj_apply T r))
  liftAddHom φ

/-- The map of push forwards on a pure tensor. -/
theorem pushValueToPairs_tmul (T : FintypeCat.{0}) (a : U.obj ((appendRight T).obj point))
    (q : (eval U T).obj (stabiliserRestriction M)) :
    pushValueToPairs hM T (a ⊗ₜ[U.obj T,(U.map (inrHom point T)).hom] q) =
      pairsProj U T a • toSemilinearAddHom (stabiliserValueToPairs hM T) q :=
  liftAddHom_tmul (f := U.map (inrHom point T))
    (P := (restrictScalars (pairsProj U T).hom).obj (pairsExtend M T)) _ a q

/-- With a point in the set pushed from, the map of push forwards is bijective. -/
theorem bijective_pushValueToPairs {T : FintypeCat.{0}} (t : T) :
    Function.Bijective (pushValueToPairs hM T) := by
  have h₁ : Function.Bijective (liftAddHom (stabiliserValueToPairs hM T)) :=
    bijective_liftAddHom_of_comp (stabiliserProj_toPairs U T)
      ((extendRestrictScalarsAdj ((stabiliserProj U).app T).hom).unit.app ((eval U T).obj M))
      (stabiliserValueToPairs hM T) (valueToPairs hM T)
      (fun m ↦ (stabiliserValueToPairs_tmul hM T 1 m).trans
        ((congrArg (fun c : (pairs U).obj T ↦ c • toSemilinearAddHom (valueToPairs hM T) m)
          (map_one (stabiliserToPairs U T).hom)).trans (one_smul _ _)))
      (bijective_liftAddHom_unit _ _).surjective (bijective_liftAddHom_valueToPairs hM t)
  let w := isPushout_pairsProj U t
  let Q₀ := (eval (stabiliser U) T).obj (extendAlong (stabiliserProj U) M)
  let i : (restrictScalars ((stabiliserProj U).app T).hom).obj Q₀ ⟶
    (restrictScalars ((stabiliserProj U).app T).hom).obj Q₀ := 𝟙 _
  let E := extendSquareAddHom w.w i
  have hE : pushValueToPairs hM T =
      (liftAddHom (stabiliserValueToPairs hM T)).comp E :=
    extendScalars_addHom_ext fun a q ↦ (pushValueToPairs_tmul hM T a q).trans
      ((congrArg (liftAddHom (stabiliserValueToPairs hM T))
        (extendSquareAddHom_tmul w.w i a q)).trans
          (liftAddHom_tmul (stabiliserValueToPairs hM T) _ _)).symm
  rw [hE]
  exact h₁.comp (bijective_extendSquare_of_isPushout w _)

/-- The extended transition map is semilinear. -/
theorem pairsExtendMap_smul {T T' : FintypeCat.{0}} (f : T ⟶ T') (r : (pairs U).obj T)
    (z : pairsExtend M T) :
    pairsExtendMap M f (r • z) = (pairs U).map f r • pairsExtendMap M f z :=
  extendSquareAddHom_smul _ _ r z

/-- The map on values is natural. -/
theorem valueToPairs_transition {T T' : FintypeCat.{0}} (f : T ⟶ T')
    (m : (eval U T).obj M) :
    toSemilinearAddHom (valueToPairs hM T') (transition M f m) =
      pairsExtendMap M f (toSemilinearAddHom (valueToPairs hM T) m) := by
  refine Eq.trans ?_ (cartesianToPairs_transition hM f (transition M (inrHom point T) m))
  refine congrArg (cartesianToPairs hM T') ?_
  exact (DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom
    (M.presheaf.map_comp f.op.op (inrHom point T').op.op)) m).symm.trans
    (DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom
      (M.presheaf.map_comp (inrHom point T).op.op (appendMap f point).op.op)) m)

/-- The map on the stabiliser is natural. -/
theorem stabiliserValueToPairs_transition {T T' : FintypeCat.{0}} (f : T ⟶ T')
    (q : (eval U T).obj (stabiliserRestriction M)) :
    toSemilinearAddHom (stabiliserValueToPairs hM T')
        (transition (stabiliserRestriction M) f q) =
      pairsExtendMap M f (toSemilinearAddHom (stabiliserValueToPairs hM T) q) := by
  refine DFunLike.congr_fun (show (toSemilinearAddHom (stabiliserValueToPairs hM T')).comp
      (extendAlongMap (stabiliserProj U) M f) =
      (pairsExtendMap M f).comp (toSemilinearAddHom (stabiliserValueToPairs hM T)) from
    extendScalars_addHom_ext fun h m ↦ ?_) q
  refine (congrArg (toSemilinearAddHom (stabiliserValueToPairs hM T'))
    (extendAlongMap_tmul (stabiliserProj U) M f h m)).trans
    ((stabiliserValueToPairs_tmul hM T' _ _).trans (Eq.trans ?_
      ((congrArg (pairsExtendMap M f) (stabiliserValueToPairs_tmul hM T h m)).trans
        (pairsExtendMap_smul f _ _)).symm))
  exact congrArg₂ (fun (c : (pairs U).obj T') (y : pairsExtend M T') ↦ c • y)
    congr($(stabiliserToPairs_map U f) h).symm (valueToPairs_transition hM f m)

/-- The push forwards seen from a point, as a functor of the set pushed from. -/
noncomputable abbrev pushAtPoint : FintypeCat.{0} ⥤ AddCommGrpCat.{u} :=
  pushFunctor (stabiliserRestriction M) ⋙ underlying U ⋙
    (evaluation _ AddCommGrpCat.{u}).obj point

/-- The maps of push forwards are natural. -/
noncomputable def pushAtPointToPairs :
    pushAtPoint (M := M) ⟶ pairsValue U (pairsFibre M) ⋙ forget₂ _ AddCommGrpCat.{u} where
  app T := AddCommGrpCat.ofHom (pushValueToPairs hM T)
  naturality T T' f := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun z ↦ by
    refine Eq.trans ?_ (pairsExtendMap_apply M f (pushValueToPairs hM T z)).symm
    refine DFunLike.congr_fun (show (pushValueToPairs hM T').comp
        (pushMapApp f ((restriction U f).app (stabiliserRestriction M)) point) =
        (pairsExtendMap M f).comp (pushValueToPairs hM T) from
      extendScalars_addHom_ext fun a q ↦ ?_) z
    refine (congrArg (pushValueToPairs hM T')
      (pushMapApp_tmul f ((restriction U f).app (stabiliserRestriction M)) point a q)).trans
      ((pushValueToPairs_tmul hM T' _ _).trans (Eq.trans ?_
        ((congrArg (pairsExtendMap M f) (pushValueToPairs_tmul hM T a q)).trans
          (pairsExtendMap_smul f _ _)).symm))
    exact congrArg₂ (fun (c : (pairs U).obj T') (y : pairsExtend M T') ↦ c • y)
      congr($(pairsProj_map U f) a).symm (stabiliserValueToPairs_transition hM f q)

/-- From a set with a point, the maps of push forwards are invertible. -/
theorem isIso_pushAtPointToPairs {T : FintypeCat.{0}} (t : T) :
    IsIso ((pushAtPointToPairs hM).app T) :=
  (ConcreteCategory.isIso_iff_bijective _).2 (bijective_pushValueToPairs hM t)

end DerivedGeometry.SupportConditions.NerveModule
