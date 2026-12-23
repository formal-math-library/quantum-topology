/-
Cartesian modules over a groupoid nerve.
-/
import Canon.Lemmas.DerivedGeometry.SupportConditions.FiniteDimension.Descent

/-!
# Cartesian modules

A cartesian module is extended from every map of finite sets with nonempty source. Push forwards
are cartesian, and a linear map out of the value of a cartesian module at a set with a point gives
a map to the push forward.
-/

open CategoryTheory Limits Opposite FintypeCat

universe u

namespace DerivedGeometry.SupportConditions.NerveModule

open ChangeOfRings ModuleCat

variable {U : FintypeCat.{0} ⥤ CommRingCat.{u}}

/-- The linear extension of a transition map. -/
theorem baseChange_app_apply (M : NerveModule U) {S T : FintypeCat.{0}} (f : S ⟶ T)
    (z : Extend f ((eval U S).obj M)) :
    (baseChange U f).app M z = liftAddHom ((restriction U f).app M) z :=
  rfl

/-- A cartesian module is extended along every map with nonempty source. -/
theorem IsCartesian.bijective_liftAddHom {M : NerveModule U} (hM : IsCartesian M)
    {S T : FintypeCat.{0}} (f : S ⟶ T) (s : S) :
    Function.Bijective (liftAddHom ((restriction U f).app M)) := by
  have h : ∀ {R : FintypeCat.{0}} (r : R),
      Function.Bijective (liftAddHom ((restriction U (vertex r)).app M)) := fun {R} r ↦ by
    have := hM R r
    exact (ConcreteCategory.isIso_iff_bijective ((baseChange U (vertex r)).app M)).mp this
  have hv : vertex s ≫ f = vertex (f s) := FintypeCat.hom_ext _ _ fun _ ↦ rfl
  refine bijective_liftAddHom_of_comp (by rw [← U.map_comp, hv]) ((restriction U (vertex s)).app M)
    ((restriction U f).app M) ((restriction U (vertex (f s))).app M) (fun m ↦ ?_) (h s).surjective
    (h (f s))
  have := DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom
    (M.presheaf.map_comp (vertex s).op.op f.op.op)) m
  rw [← hv]
  exact this.symm

/-- The extension of a cartesian module along a map with nonempty source. -/
noncomputable def IsCartesian.extendEquiv {M : NerveModule U} (hM : IsCartesian M)
    {S T : FintypeCat.{0}} (f : S ⟶ T) (s : S) :
    Extend f ((eval U S).obj M) ≃+ (eval U T).obj M :=
  AddEquiv.ofBijective _ (hM.bijective_liftAddHom f s)

/-- The extension of a cartesian module is linear. -/
theorem IsCartesian.extendEquiv_symm_smul {M : NerveModule U} (hM : IsCartesian M)
    {S T : FintypeCat.{0}} (f : S ⟶ T) (s : S) (r : U.obj T) (x : (eval U T).obj M) :
    (hM.extendEquiv f s).symm (r • x) = r • (hM.extendEquiv f s).symm x := by
  rw [AddEquiv.symm_apply_eq]
  refine ((liftAddHom_smul ((restriction U f).app M) r _).trans ?_).symm
  exact congrArg (r • ·) ((hM.extendEquiv f s).apply_symm_apply x)

/-- The linear extensions of transition maps commute with those of squares. -/
theorem liftAddHom_pushHom (M : NerveModule U) {T T' X Y : FintypeCat.{0}} (h : T ⟶ T')
    {x : T ⟶ X} {y : T' ⟶ Y} (g : X ⟶ Y) (w : x ≫ g = h ≫ y)
    (z : Extend x ((eval U T).obj M)) :
    liftAddHom ((restriction U y).app M) (pushHom h g w ((restriction U h).app M) z) =
      transition M g (liftAddHom ((restriction U x).app M) z) := by
  refine DFunLike.congr_fun (show (liftAddHom ((restriction U y).app M)).comp
      (pushHom h g w ((restriction U h).app M)) =
      (transition M g).comp (liftAddHom ((restriction U x).app M)) from
    extendScalars_addHom_ext fun a m ↦ ?_) z
  refine (congrArg (liftAddHom ((restriction U y).app M)) (pushHom_tmul h g w _ a m)).trans
    ((liftAddHom_tmul _ (U.map g a) _).trans (Eq.trans ?_
      ((congrArg (transition M g) (liftAddHom_tmul ((restriction U x).app M) a m)).trans
        (toSemilinearAddHom_smul ((restriction U g).app M) a _)).symm))
  refine congrArg (fun p : (eval U Y).obj M ↦ U.map g a • p) ?_
  have h₁ := DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom
    (M.presheaf.map_comp h.op.op y.op.op)) m
  have h₂ := DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom
    (M.presheaf.map_comp x.op.op g.op.op)) m
  refine h₁.symm.trans (Eq.trans ?_ h₂)
  exact congrArg (fun g : T ⟶ Y ↦ M.presheaf.map g.op.op m) w.symm

section Push

variable (T : FintypeCat.{0}) (Q : ModuleCat.{u} (U.obj T))

/-- Push forwards are cartesian. -/
theorem isCartesian_push (hU : IsGroupoidNerve U) : IsCartesian (push U T Q) := by
  intro S s
  rw [ConcreteCategory.isIso_iff_bijective]
  let k : (appendRight T).obj point ⟶ (appendRight T).obj S := (appendRight T).map (vertex s)
  have hw : inrHom point T ≫ k = inrHom S T := FintypeCat.hom_ext _ _ fun _ ↦ rfl
  let ψ : Extend (inrHom point T) Q ⟶
      (restrictScalars (U.map k).hom).obj (Extend (inrHom S T) Q) :=
    ofSemilinearAddHom (pushStep Q (vertex s))
      (pushUnderMap_smul Q ((appendUnder T).map (vertex s)))
  have hψ : Function.Bijective (liftAddHom ψ) := by
    refine bijective_liftAddHom_of_comp (by rw [← U.map_comp, hw])
      ((extendRestrictScalarsAdj (U.map (inrHom point T)).hom).unit.app Q) ψ
      ((extendRestrictScalarsAdj (U.map (inrHom S T)).hom).unit.app Q) (fun q ↦ ?_) ?_ ?_
    · refine (pushStep_tmul Q (vertex s) 1 q).trans ?_
      exact congrArg (fun c : U.obj ((appendRight T).obj S) ↦
        c ⊗ₜ[U.obj T,(U.map (inrHom S T)).hom] q) (map_one (U.map k).hom)
    · exact fun w ↦ ⟨w, DFunLike.congr_fun (show liftAddHom _ = AddMonoidHom.id _ from
        extendScalars_addHom_ext fun a q ↦ (liftAddHom_tmul _ a q).trans
          (tmul_eq_smul_extendUnitAddHom (U.map (inrHom point T)) Q a q).symm) w⟩
    · rw [show liftAddHom ((extendRestrictScalarsAdj (U.map (inrHom S T)).hom).unit.app Q) =
        AddMonoidHom.id _ from extendScalars_addHom_ext fun a q ↦ (liftAddHom_tmul _ a q).trans
          (tmul_eq_smul_extendUnitAddHom (U.map (inrHom S T)) Q a q).symm]
      exact Function.bijective_id
  let E := extendSquare (hU.isPushout S T s).w
    (𝟙 ((restrictScalars (U.map (inlHom point T)).hom).obj (Extend (inrHom point T) Q)))
  have hE : Function.Bijective E :=
    bijective_extendSquare_of_isPushout (hU.isPushout S T s) (Extend (inrHom point T) Q)
  have hcomp : ∀ z, liftAddHom ((restriction U (vertex s)).app (push U T Q)) z =
      liftAddHom ψ (toSemilinearAddHom E z) := DFunLike.congr_fun
    (show liftAddHom ((restriction U (vertex s)).app (push U T Q)) =
        (liftAddHom ψ).comp (toSemilinearAddHom E) from extendScalars_addHom_ext fun a z ↦ by
      refine (liftAddHom_tmul ((restriction U (vertex s)).app (push U T Q)) a z).trans ?_
      exact ((congrArg (liftAddHom ψ) (extendSquareAddHom_tmul (hU.isPushout S T s).w
        (𝟙 ((restrictScalars (U.map (inlHom point T)).hom).obj (Extend (inrHom point T) Q))) a z)).trans
          (liftAddHom_tmul ψ (U.map (inlHom S T) a) z)).symm)
  have h₂ : Function.Bijective (fun z ↦ liftAddHom ψ (toSemilinearAddHom E z)) :=
    Function.Bijective.comp hψ hE
  exact ⟨fun y y' h ↦ h₂.1 ((hcomp y).symm.trans (h.trans (hcomp y'))),
    fun p ↦ (h₂.2 p).imp fun z hz ↦ (hcomp z).trans hz⟩

end Push

section ToPush

variable {M : NerveModule U} (hM : IsCartesian M) {T : FintypeCat.{0}} (t : T)
  {Q : ModuleCat.{u} (U.obj T)} (φ : (eval U T).obj M ⟶ Q)

/-- A linear map as a map semilinear along the identity. -/
noncomputable def semilinearOfLinear :
    (eval U T).obj M ⟶ (restrictScalars (U.map (𝟙 T)).hom).obj Q :=
  φ ≫ idSemilinear U T Q

/-- A linear map, extended to the sets with `T` added. -/
noncomputable def mapExtend (S : FintypeCat.{0}) :
    Extend (inrHom S T) ((eval U T).obj M) →+ Extend (inrHom S T) Q :=
  pushHom (𝟙 T) (𝟙 _) ((Category.comp_id _).trans (Category.id_comp _).symm)
    (semilinearOfLinear φ)

/-- The extended linear map on a pure tensor. -/
theorem mapExtend_tmul (S : FintypeCat.{0}) (a : U.obj ((appendRight T).obj S))
    (m : (eval U T).obj M) :
    mapExtend φ S (a ⊗ₜ[U.obj T,(U.map (inrHom S T)).hom] m) =
      a ⊗ₜ[U.obj T,(U.map (inrHom S T)).hom] (φ m : Q) :=
  (pushHom_tmul (𝟙 T) (𝟙 _) ((Category.comp_id _).trans (Category.id_comp _).symm)
    (semilinearOfLinear φ) a m).trans
    (congrArg (fun c : U.obj ((appendRight T).obj S) ↦
      c ⊗ₜ[U.obj T,(U.map (inrHom S T)).hom] (φ m : Q))
      (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (U.map_id _)) a))

/-- The map to a push forward, on one value. -/
noncomputable def toPushApp (S : FintypeCat.{0}) : (eval U S).obj M →+ Extend (inrHom S T) Q :=
  (mapExtend φ S).comp
      ((hM.extendEquiv (inrHom S T) t).symm.toAddMonoidHom.comp (transition M (inlHom S T)))

/-- The map to a push forward commutes with the transition maps. -/
theorem toPushApp_naturality {S S' : FintypeCat.{0}} (f : S ⟶ S') (x : (eval U S).obj M) :
    toPushApp hM t φ S' (transition M f x) = pushStep Q f (toPushApp hM t φ S x) := by
  have hw : inrHom S T ≫ (appendRight T).map f = 𝟙 T ≫ inrHom S' T :=
    FintypeCat.hom_ext _ _ fun _ ↦ rfl
  let z := (hM.extendEquiv (inrHom S T) t).symm (transition M (inlHom S T) x)
  have hz : (hM.extendEquiv (inrHom S' T) t).symm
      (transition M (inlHom S' T) (transition M f x)) =
      pushHom (𝟙 T) ((appendRight T).map f) hw ((restriction U (𝟙 T)).app M) z := by
    rw [AddEquiv.symm_apply_eq]
    refine Eq.trans ?_ (liftAddHom_pushHom M (𝟙 T) ((appendRight T).map f) hw z).symm
    refine Eq.trans ?_ (congrArg (transition M ((appendRight T).map f))
      ((hM.extendEquiv (inrHom S T) t).apply_symm_apply _)).symm
    have h₁ := DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom
      (M.presheaf.map_comp f.op.op (inlHom S' T).op.op)) x
    have h₂ := DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom
      (M.presheaf.map_comp (inlHom S T).op.op ((appendRight T).map f).op.op)) x
    exact h₁.symm.trans h₂
  refine (congrArg (mapExtend φ S') hz).trans ?_
  refine DFunLike.congr_fun (show (mapExtend φ S').comp
      (pushHom (𝟙 T) ((appendRight T).map f) hw ((restriction U (𝟙 T)).app M)) =
      (pushStep Q f).comp (mapExtend φ S) from extendScalars_addHom_ext fun a m ↦ ?_) z
  refine (congrArg (mapExtend φ S') (pushHom_tmul _ _ hw _ a m)).trans
    ((mapExtend_tmul φ S' _ _).trans (Eq.trans ?_
      ((congrArg (pushStep Q f) (mapExtend_tmul φ S a m)).trans (pushStep_tmul Q f a _)).symm))
  exact congrArg (fun q : Q ↦
      (U.map ((appendRight T).map f) a) ⊗ₜ[U.obj T,(U.map (inrHom S' T)).hom] q)
    (congrArg φ (DFunLike.congr_fun
      (congrArg AddCommGrpCat.Hom.hom (M.presheaf.map_id (op (op T)))) m))

/-- The map to a push forward is linear over the vertices. -/
theorem toPushApp_smul (S : FintypeCat.{0}) (r : U.obj S) (x : (eval U S).obj M) :
    toPushApp hM t φ S (r • x) = U.map (inlHom S T) r • toPushApp hM t φ S x := by
  refine (congrArg (fun y ↦ mapExtend φ S ((hM.extendEquiv (inrHom S T) t).symm y))
    (toSemilinearAddHom_smul ((restriction U (inlHom S T)).app M) r x)).trans ?_
  refine (congrArg (mapExtend φ S)
    (hM.extendEquiv_symm_smul (inrHom S T) t (U.map (inlHom S T) r) _)).trans ?_
  refine (pushHom_smul (𝟙 T) (𝟙 _) ((Category.comp_id _).trans (Category.id_comp _).symm)
    (semilinearOfLinear φ) _ _).trans ?_
  exact congrArg (fun c : U.obj ((appendRight T).obj S) ↦ c • toPushApp hM t φ S x)
    (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (U.map_id _)) _)

/-- A linear map out of the value of a cartesian module gives a map to the push forward. -/
noncomputable def toPush : M ⟶ push U T Q :=
  PresheafOfModules.homMk
    { app := fun X ↦ AddCommGrpCat.ofHom (toPushApp hM t φ X.unop.unop)
      naturality := fun _ _ f ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x ↦
        toPushApp_naturality hM t φ f.unop.unop x) }
    (fun X r x ↦ toPushApp_smul hM t φ X.unop.unop r x)

end ToPush

section ToPushComplex

variable {M : NerveModule U} (hM : IsCartesian M)

/-- The maps to push forwards are natural in the set of points. -/
theorem toPush_pushMap {T T' : FintypeCat.{0}} (t : T) (t' : T') (h : T ⟶ T')
    {Q : ModuleCat.{u} (U.obj T)} {Q' : ModuleCat.{u} (U.obj T')}
    (φ : (eval U T).obj M ⟶ Q) (φ' : (eval U T').obj M ⟶ Q')
    (χ : Q ⟶ (restrictScalars (U.map h).hom).obj Q')
    (hχ : ∀ m, toSemilinearAddHom χ (φ m) = φ' (transition M h m)) :
    toPush hM t φ ≫ pushMap h χ = toPush hM t' φ' := by
  refine (PresheafOfModules.toPresheaf _).map_injective (NatTrans.ext (funext fun X ↦
    AddCommGrpCat.hom_ext (AddMonoidHom.ext fun (x : (eval U X.unop.unop).obj M) ↦ ?_)))
  let S := X.unop.unop
  change pushMapApp h χ S (toPushApp hM t φ S x) = toPushApp hM t' φ' S x
  have hw : inrHom S T ≫ appendMap h S = h ≫ inrHom S T' := FintypeCat.hom_ext _ _ fun _ ↦ rfl
  let z := (hM.extendEquiv (inrHom S T) t).symm (transition M (inlHom S T) x)
  have hz : (hM.extendEquiv (inrHom S T') t').symm (transition M (inlHom S T') x) =
      pushHom h (appendMap h S) hw ((restriction U h).app M) z := by
    rw [AddEquiv.symm_apply_eq]
    refine Eq.trans ?_ (liftAddHom_pushHom M h (appendMap h S) hw z).symm
    refine Eq.trans ?_ (congrArg (transition M (appendMap h S))
      ((hM.extendEquiv (inrHom S T) t).apply_symm_apply _)).symm
    exact DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom
      (M.presheaf.map_comp (inlHom S T).op.op (appendMap h S).op.op)) x
  refine Eq.trans ?_ (congrArg (mapExtend φ' S) hz).symm
  refine DFunLike.congr_fun (show (pushMapApp h χ S).comp (mapExtend φ S) =
      (mapExtend φ' S).comp (pushHom h (appendMap h S) hw ((restriction U h).app M)) from
    extendScalars_addHom_ext fun a m ↦ ?_) z
  refine (congrArg (pushMapApp h χ S) (mapExtend_tmul φ S a m)).trans
    ((pushMapApp_tmul h χ S a (φ m)).trans (Eq.trans ?_
      ((congrArg (mapExtend φ' S) (pushHom_tmul h (appendMap h S) hw _ a m)).trans
        (mapExtend_tmul φ' S _ _)).symm))
  exact congrArg (fun q : Q' ↦ (U.map (appendMap h S) a) ⊗ₜ[U.obj T',(U.map (inrHom S T')).hom] q)
    (hχ m)

variable {Q : NerveModule U} (ψ : M ⟶ Q)

/-- A map out of a cartesian module, sent to the push forward from one point. -/
noncomputable def toPushZero : M ⟶ (pushComplex Q).X 0 :=
  toPush hM (T := of (Fin 1)) (0 : Fin 1) ((eval U (of (Fin 1))).map ψ)

/-- The two maps to the push forward from two points agree. -/
theorem toPushZero_d : toPushZero hM ψ ≫ (pushComplex Q).d 0 1 = 0 := by
  have h : ∀ i : Fin 2, toPushZero hM ψ ≫
      (pushFunctor Q).map (homMk (Fin.succAbove i) : of (Fin 1) ⟶ of (Fin 2)) =
      toPush hM (T := of (Fin 2)) (0 : Fin 2) ((eval U (of (Fin 2))).map ψ) := fun i ↦
    toPush_pushMap hM (T := of (Fin 1)) (T' := of (Fin 2)) (0 : Fin 1) (0 : Fin 2) _ _ _ _
      fun m ↦ (DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom
        (((underlying U).map ψ).naturality (homMk (Fin.succAbove i) :
          of (Fin 1) ⟶ of (Fin 2)))) m).symm
  rw [cochains_obj_d]
  refine (congrArg (toPushZero hM ψ ≫ ·) (Fin.sum_univ_two _)).trans ?_
  refine (Preadditive.comp_add _ _ _ _ _ _).trans ?_
  refine (congrArg₂ (· + ·) (Preadditive.comp_zsmul _ _ _) (Preadditive.comp_zsmul _ _ _)).trans ?_
  refine (congrArg₂ (fun p q ↦ ((-1 : ℤ) ^ ((0 : Fin 2) : ℕ) • p) + ((-1 : ℤ) ^ ((1 : Fin 2) : ℕ) • q))
    (h 0) (h 1)).trans ?_
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one]
  refine (congrArg₂ (· + ·) (one_zsmul _) (neg_one_zsmul _)).trans ?_
  exact add_neg_cancel _

/-- A map out of a cartesian module, sent to the zero cycles of the push forwards. -/
noncomputable def toPushCycles : M ⟶ (pushComplex Q).cycles 0 :=
  (pushComplex Q).liftCycles (toPushZero hM ψ) 1 (CochainComplex.next ℕ 0) (toPushZero_d hM ψ)

end ToPushComplex

end DerivedGeometry.SupportConditions.NerveModule
