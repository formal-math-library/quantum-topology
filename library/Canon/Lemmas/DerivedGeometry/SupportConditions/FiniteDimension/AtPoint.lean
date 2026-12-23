/-
The descent complex of a change of objects, at a point.
-/
import Canon.Lemmas.DerivedGeometry.SupportConditions.FiniteDimension.ExtendAlong
import Canon.Lemmas.DerivedGeometry.SupportConditions.FiniteDimension.MarkedNerve

/-!
# The descent complex at a point

Let `p : U ⟶ W` change the objects of a nerve and `M` be a cartesian module over `U`, extended to
`W` and restricted back to `Q`. At the point, the push forward of `Q` from a nonempty set `T` is
the extension of the value of `M` at the point to `markedNerve p` at `T`. The map from `M` becomes
the unit of that extension.
-/

open CategoryTheory Limits Opposite FintypeCat

universe u

namespace DerivedGeometry.SupportConditions.NerveModule

open ChangeOfRings ModuleCat

variable {U W : FintypeCat.{0} ⥤ CommRingCat.{u}} (p : U ⟶ W) (M : NerveModule U)

/-- A module, to its extension along a map of nerves. -/
noncomputable def extendAlongHom : M ⟶ (restrictAlong p).obj (extendAlong p M) :=
  PresheafOfModules.homMk
    { app := fun X ↦ AddCommGrpCat.ofHom (extendAlongUnit p M X.unop.unop)
      naturality := fun _ _ f ↦ AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun m ↦
        (extendAlongUnit_transition p M f.unop.unop m).symm }
    (fun X r m ↦ extendAlongUnit_smul p M X.unop.unop r m)

/-- The extension of the values on the given set to the marked nerve. -/
noncomputable abbrev markedValue (T : FintypeCat.{0}) : ModuleCat.{u} (markedObj p T) :=
  (extendScalars (markedRight p T).hom).obj (extendAlongObj p M T)

/-- The transition map on the extensions to the marked nerve. -/
noncomputable def markedValueMap {S T : FintypeCat.{0}} (f : S ⟶ T) :
    markedValue p M S →+ markedValue p M T :=
  extendSquareAddHom (f := markedRight p S) (f' := markedRight p T) (a := W.map f)
    (b := markedMap p f) (markedRight_markedMap p f) ((restriction W f).app (extendAlong p M))

/-- The push forward at the point, as the extension to the marked nerve. -/
noncomputable def toMarkedValue (T : FintypeCat.{0}) :
    Extend (inrHom point T) ((restrictScalars (p.app T).hom).obj (extendAlongObj p M T)) →+
      markedValue p M T :=
  extendSquareAddHom (isPushout_marked p T).w
    (𝟙 ((restrictScalars (p.app T).hom).obj (extendAlongObj p M T)))

/-- The comparison is bijective. -/
theorem bijective_toMarkedValue (T : FintypeCat.{0}) : Function.Bijective (toMarkedValue p M T) :=
  bijective_extendSquare_of_isPushout (isPushout_marked p T) (extendAlongObj p M T)

/-- The comparison is natural. -/
theorem toMarkedValue_naturality {S T : FintypeCat.{0}} (f : S ⟶ T)
    (z : Extend (inrHom point S) ((eval U S).obj ((restrictAlong p).obj (extendAlong p M)))) :
    toMarkedValue p M T
      (pushMapApp f ((restriction U f).app ((restrictAlong p).obj (extendAlong p M))) point z) =
      markedValueMap p M f (toMarkedValue p M S z) := by
  refine DFunLike.congr_fun (show (toMarkedValue p M T).comp
      (pushMapApp f ((restriction U f).app ((restrictAlong p).obj (extendAlong p M))) point) =
      (markedValueMap p M f).comp (toMarkedValue p M S) from
    extendScalars_addHom_ext fun a q ↦ ?_) z
  refine (congrArg (toMarkedValue p M T) (pushMapApp_tmul f _ point a q)).trans
    ((extendSquareAddHom_tmul _ _ _ _).trans (Eq.trans ?_
      ((congrArg (markedValueMap p M f) (extendSquareAddHom_tmul _ _ a q)).trans
        (extendSquareAddHom_tmul _ _ _ _)).symm))
  exact congrArg (fun c : markedObj p T ↦
      c ⊗ₜ[W.obj T,(markedRight p T).hom] transition (extendAlong p M) f q)
    congr($(markedLeft_markedMap p f) a).symm

variable {M} (hM : IsCartesian M)

/-- The unit on the given set, extended to the marked nerve. -/
noncomputable def toMarked {T : FintypeCat.{0}} (t : T) :
    (eval U ((appendRight T).obj point)).obj M →+ markedValue p M T :=
  ((toMarkedValue p M T).comp (mapExtend ((eval U T).map (extendAlongHom p M)) point)).comp
    (hM.extendEquiv (inrHom point T) t).symm.toAddMonoidHom

/-- The extended unit is semilinear. -/
theorem toMarked_smul {T : FintypeCat.{0}} (t : T) (r : U.obj ((appendRight T).obj point))
    (x : (eval U ((appendRight T).obj point)).obj M) :
    toMarked p hM t (r • x) = markedLeft p T r • toMarked p hM t x := by
  refine (congrArg (fun y ↦ toMarkedValue p M T
    (mapExtend ((eval U T).map (extendAlongHom p M)) point y))
      (hM.extendEquiv_symm_smul (inrHom point T) t r x)).trans ?_
  refine (congrArg (toMarkedValue p M T) (pushHom_smul (𝟙 T) (𝟙 _) _ _ r _)).trans ?_
  refine (extendSquareAddHom_smul _ _ _ _).trans ?_
  exact congrArg (fun c : U.obj ((appendRight T).obj point) ↦
      markedLeft p T c • toMarked p hM t x)
    (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (U.map_id _)) r)

/-- The extended unit as a map semilinear along the map to the marked nerve. -/
noncomputable def toMarkedHom {T : FintypeCat.{0}} (t : T) :
    (eval U ((appendRight T).obj point)).obj M ⟶
      (restrictScalars (markedLeft p T).hom).obj (markedValue p M T) :=
  ofSemilinearAddHom (toMarked p hM t) (toMarked_smul p hM t)

/-- The value at the point, mapped to the push forward from `T` and on to the marked nerve. -/
noncomputable def pointToMarked {T : FintypeCat.{0}} (t : T) :
    (eval U point).obj M →+ markedValue p M T :=
  (toMarkedValue p M T).comp (toPushApp hM t ((eval U T).map (extendAlongHom p M)) point)

/-- The map from the value at the point is semilinear over the objects. -/
theorem pointToMarked_smul {T : FintypeCat.{0}} (t : T) (r : U.obj point)
    (x : (eval U point).obj M) :
    pointToMarked p hM t (r • x) = markedBase p T r • pointToMarked p hM t x := by
  refine (congrArg (toMarkedValue p M T) (toPushApp_smul hM t _ point r x)).trans ?_
  exact extendSquareAddHom_smul _ _ _ _

/-- The map from the value at the point as a semilinear map. -/
noncomputable def pointToMarkedHom {T : FintypeCat.{0}} (t : T) :
    (eval U point).obj M ⟶ (restrictScalars (markedBase p T).hom).obj (markedValue p M T) :=
  ofSemilinearAddHom (pointToMarked p hM t) (pointToMarked_smul p hM t)

/-- Extending the value at the point gives the value on the marked nerve. -/
theorem bijective_liftAddHom_pointToMarked {T : FintypeCat.{0}} (t : T) :
    Function.Bijective (liftAddHom (pointToMarkedHom p hM t)) := by
  -- the composite from the values on the given set
  let χ : (eval U T).obj M ⟶
      (restrictScalars (p.app T ≫ markedRight p T).hom).obj (markedValue p M T) :=
    ofSemilinearAddHom ((extendUnitAddHom (markedRight p T) (extendAlongObj p M T)).comp
      (extendUnitAddHom (p.app T) ((eval U T).obj M))) fun r m ↦
        (congrArg (extendUnitAddHom (markedRight p T) (extendAlongObj p M T))
          (extendUnitAddHom_smul (p.app T) _ r m)).trans
          (extendUnitAddHom_smul (markedRight p T) _ _ _)
  have hχ : Function.Bijective (liftAddHom χ) :=
    bijective_liftAddHom_trans rfl ((extendRestrictScalarsAdj (p.app T).hom).unit.app _)
      ((extendRestrictScalarsAdj (markedRight p T).hom).unit.app _) χ (fun _ ↦ rfl)
      (bijective_liftAddHom_unit _ _) (bijective_liftAddHom_unit _ _)
  have hψ : Function.Bijective (liftAddHom (toMarkedHom p hM t)) := by
    refine bijective_liftAddHom_of_comp (isPushout_marked p T).w
      ((restriction U (inrHom point T)).app M) (toMarkedHom p hM t) χ (fun m ↦ ?_)
      (hM.bijective_liftAddHom (inrHom point T) t).surjective hχ
    have h : (hM.extendEquiv (inrHom point T) t).symm (transition M (inrHom point T) m) =
        (1 : U.obj ((appendRight T).obj point)) ⊗ₜ[U.obj T,(U.map (inrHom point T)).hom] m :=
      (AddEquiv.symm_apply_eq _).2 ((liftAddHom_tmul _ _ m).trans (one_smul _ _)).symm
    refine (congrArg (fun y ↦ toMarkedValue p M T
      (mapExtend ((eval U T).map (extendAlongHom p M)) point y)) h).trans ?_
    refine (congrArg (toMarkedValue p M T) (mapExtend_tmul _ point _ m)).trans
      ((extendSquareAddHom_tmul _ _ _ _).trans ?_)
    exact congrArg (fun c : markedObj p T ↦ c ⊗ₜ[W.obj T,(markedRight p T).hom]
      extendUnitAddHom (p.app T) ((eval U T).obj M) m) (map_one (markedLeft p T).hom)
  exact bijective_liftAddHom_trans rfl ((restriction U (inlHom point T)).app M)
    (toMarkedHom p hM t) (pointToMarkedHom p hM t) (fun _ ↦ rfl)
    (hM.bijective_liftAddHom (inlHom point T) PUnit.unit) hψ

/-- The maps from the value at the point are compatible with the transition maps. -/
theorem markedValueMap_pointToMarked {S T : FintypeCat.{0}} (s : S) (t : T) (f : S ⟶ T)
    (x : (eval U point).obj M) :
    markedValueMap p M f (pointToMarked p hM s x) = pointToMarked p hM t x := by
  refine (toMarkedValue_naturality p M f _).symm.trans ?_
  refine congrArg (toMarkedValue p M T) ?_
  let X : FintypeCat.{0}ᵒᵖᵒᵖ := op (op point)
  have h := toPush_pushMap hM s t f ((eval U S).map (extendAlongHom p M))
    ((eval U T).map (extendAlongHom p M))
    ((restriction U f).app ((restrictAlong p).obj (extendAlong p M)))
    (extendAlongUnit_transition p M f)
  exact DFunLike.congr_fun (congrArg (fun φ ↦ AddCommGrpCat.Hom.hom
    (((PresheafOfModules.toPresheaf _).map φ).app X)) h) x

end DerivedGeometry.SupportConditions.NerveModule
