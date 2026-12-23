/-
Modules pushed forward from finite sets of points of a groupoid.
-/
import Canon.Lemmas.DerivedGeometry.SupportConditions.FiniteDimension.Nerve
import Canon.Lemmas.ModuleCat.ExtendScalarsSquare

/-!
# Push forward from a finite set of points

A module `Q` over the value of a nerve at a finite set `T` gives the module `S ↦ U (S ⊕ T) ⊗ Q`
over the nerve. It is the push forward to the quotient from `Spec (U T)`. It has no cohomology in
positive degree when `T` has a point, and it varies semilinearly with `T`.
-/

open CategoryTheory Limits Opposite FintypeCat

universe u

namespace DerivedGeometry.SupportConditions.NerveModule

open ChangeOfRings ModuleCat

variable {U : FintypeCat.{0} ⥤ CommRingCat.{u}}

/-- The extension of scalars along a map of finite sets. -/
noncomputable abbrev Extend {T X : FintypeCat.{0}} (x : T ⟶ X) (Q : ModuleCat.{u} (U.obj T)) :
    ModuleCat.{u} (U.obj X) :=
  (extendScalars (U.map x).hom).obj Q

section pushHom

variable {T T' X Y : FintypeCat.{0}} (h : T ⟶ T') {x : T ⟶ X} {y : T' ⟶ Y} (g : X ⟶ Y)
  (w : x ≫ g = h ≫ y) {Q : ModuleCat.{u} (U.obj T)} {Q' : ModuleCat.{u} (U.obj T')}
  (φ : Q ⟶ (restrictScalars (U.map h).hom).obj Q')

/-- The map of extensions of scalars over a commutative square of finite sets. -/
noncomputable def pushHom : Extend x Q →+ Extend y Q' :=
  extendSquareAddHom (b := U.map g) (f' := U.map y) (by rw [← U.map_comp, w, U.map_comp]) φ

/-- The value of `pushHom` on a pure tensor. -/
theorem pushHom_tmul (a : U.obj X) (q : Q) :
    pushHom h g w φ (a ⊗ₜ[U.obj T,(U.map x).hom] q) =
      (U.map g a) ⊗ₜ[U.obj T',(U.map y).hom] toSemilinearAddHom φ q :=
  extendSquareAddHom_tmul _ φ a q

/-- `pushHom` is semilinear along the map of sets. -/
theorem pushHom_smul (a : U.obj X) (z : Extend x Q) :
    pushHom h g w φ (a • z) = U.map g a • pushHom h g w φ z :=
  extendSquareAddHom_smul _ φ a z

end pushHom

section push

variable (U) (T : FintypeCat.{0})

/-- The identity as a map semilinear along the image of the identity. -/
noncomputable def idSemilinear (Q : ModuleCat.{u} (U.obj T)) :
    Q ⟶ (restrictScalars (U.map (𝟙 T)).hom).obj Q :=
  ofSemilinearAddHom (AddMonoidHom.id Q) fun r q ↦
    congrArg (fun c : U.obj T ↦ c • q)
      (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (U.map_id T)) r).symm

variable {U T}

/-- The map of values at sets under `T`. -/
noncomputable def pushUnderMap (Q : ModuleCat.{u} (U.obj T)) {X Y : Under T} (g : X ⟶ Y) :
    Extend X.hom Q →+ Extend Y.hom Q :=
  pushHom (𝟙 T) g.right ((Under.w g).trans (Category.id_comp _).symm) (idSemilinear U T Q)

/-- The value on a pure tensor of the map of values at sets under `T`. -/
theorem pushUnderMap_tmul (Q : ModuleCat.{u} (U.obj T)) {X Y : Under T} (g : X ⟶ Y)
    (a : U.obj X.right) (q : Q) :
    pushUnderMap Q g (a ⊗ₜ[U.obj T,(U.map X.hom).hom] q) =
      (U.map g.right a) ⊗ₜ[U.obj T,(U.map Y.hom).hom] q :=
  pushHom_tmul (𝟙 T) g.right _ (idSemilinear U T Q) a q

/-- The map of values at sets under `T` is semilinear. -/
theorem pushUnderMap_smul (Q : ModuleCat.{u} (U.obj T)) {X Y : Under T} (g : X ⟶ Y)
    (c : U.obj X.right) (z : Extend X.hom Q) :
    pushUnderMap Q g (c • z) = U.map g.right c • pushUnderMap Q g z :=
  pushHom_smul (𝟙 T) g.right _ (idSemilinear U T Q) c z

/-- The identity acts as the identity. -/
theorem pushUnderMap_id (Q : ModuleCat.{u} (U.obj T)) (X : Under T) :
    pushUnderMap Q (𝟙 X) = AddMonoidHom.id (Extend X.hom Q) := by
  refine extendScalars_addHom_ext fun a q ↦ ?_
  refine (pushUnderMap_tmul Q (𝟙 X) a q).trans ?_
  exact congrArg (fun c : U.obj X.right ↦ c ⊗ₜ[U.obj T,(U.map X.hom).hom] q)
    (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (U.map_id X.right)) a)

/-- Composites act as composites. -/
theorem pushUnderMap_comp (Q : ModuleCat.{u} (U.obj T)) {X Y Z : Under T} (g : X ⟶ Y)
    (g' : Y ⟶ Z) : pushUnderMap Q (g ≫ g') = (pushUnderMap Q g').comp (pushUnderMap Q g) := by
  refine extendScalars_addHom_ext fun a q ↦ ?_
  refine (pushUnderMap_tmul Q (g ≫ g') a q).trans (Eq.trans ?_
    ((pushUnderMap_tmul Q g' (U.map g.right a) q).symm.trans
      (congrArg (pushUnderMap Q g') (pushUnderMap_tmul Q g a q).symm)))
  exact congrArg (fun c : U.obj Z.right ↦ c ⊗ₜ[U.obj T,(U.map Z.hom).hom] q)
    (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (U.map_comp g.right g'.right)) a)

/-- The map of values at sets with `T` added. -/
noncomputable def pushStep (Q : ModuleCat.{u} (U.obj T)) {S S' : FintypeCat.{0}} (f : S ⟶ S') :
    Extend (inrHom S T) Q →+ Extend (inrHom S' T) Q :=
  pushUnderMap Q ((appendUnder T).map f)

/-- The value on a pure tensor of the map of values at sets with `T` added. -/
theorem pushStep_tmul (Q : ModuleCat.{u} (U.obj T)) {S S' : FintypeCat.{0}} (f : S ⟶ S')
    (a : U.obj ((appendRight T).obj S)) (q : Q) :
    pushStep Q f (a ⊗ₜ[U.obj T,(U.map (inrHom S T)).hom] q) =
      (U.map ((appendRight T).map f) a) ⊗ₜ[U.obj T,(U.map (inrHom S' T)).hom] q :=
  pushUnderMap_tmul Q ((appendUnder T).map f) a q

variable (U T)

/-- The pushed forward module as a functor of sets under `T`. -/
noncomputable def pushUnder (Q : ModuleCat.{u} (U.obj T)) : Under T ⥤ AddCommGrpCat.{u} where
  obj X := AddCommGrpCat.of (Extend X.hom Q)
  map g := AddCommGrpCat.ofHom (pushUnderMap Q g)
  map_id X := AddCommGrpCat.hom_ext (pushUnderMap_id Q X)
  map_comp g g' := AddCommGrpCat.hom_ext (pushUnderMap_comp Q g g')

/-- The value of a push forward, as a module over the vertices. -/
noncomputable abbrev pushObj (S : FintypeCat.{0}) (Q : ModuleCat.{u} (U.obj T)) :
    ModuleCat.{u} (U.obj S) :=
  (restrictScalars (U.map (inlHom S T)).hom).obj (Extend (inrHom S T) Q)

/-- The transition map of a push forward is semilinear over the vertices. -/
theorem pushStep_inl_smul (Q : ModuleCat.{u} (U.obj T)) {S S' : FintypeCat.{0}}
    (f : S ⟶ S') (r : U.obj S) (z : Extend (inrHom S T) Q) :
    pushStep Q f (U.map (inlHom S T) r • z) =
      U.map (inlHom S' T) (U.map f r) • pushStep Q f z := by
  refine (pushUnderMap_smul Q ((appendUnder T).map f) (U.map (inlHom S T) r) z).trans ?_
  refine congrArg (fun c : U.obj ((appendRight T).obj S') ↦
    c • pushStep Q f z) ?_
  change (U.map (inlHom S T) ≫ U.map ((appendRight T).map f)) r =
    (U.map f ≫ U.map (inlHom S' T)) r
  rw [← U.map_comp, ← U.map_comp]
  rfl

/-- The push forward of a module from a finite set of points. -/
noncomputable def push (Q : ModuleCat.{u} (U.obj T)) : NerveModule U :=
  @PresheafOfModules.ofPresheaf FintypeCat.{0}ᵒᵖ _ (ringPresheaf U ⋙ forget₂ CommRingCat RingCat)
    (unopUnop _ ⋙ appendUnder T ⋙ pushUnder U T Q)
    (fun X ↦ (pushObj U T X.unop.unop Q).isModule)
    (fun _ _ f r z ↦ pushStep_inl_smul U T Q f.unop.unop r z)

/-- The underlying functor of a push forward. -/
noncomputable def underlyingPushIso (Q : ModuleCat.{u} (U.obj T)) :
    (underlying U).obj (push U T Q) ≅ appendUnder T ⋙ pushUnder U T Q :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦
    (Category.comp_id _).trans (Category.id_comp _).symm

/-- A push forward from a set with a point has no cohomology in positive degree. -/
theorem isZero_homology_cochains_push (t : T) (Q : ModuleCat.{u} (U.obj T)) {n : ℕ} (hn : 1 ≤ n) :
    IsZero (((cochains U).obj (push U T Q)).homology n) :=
  (isZero_homology_cochains_appendRight t (pushUnder U T Q) hn).of_iso
    ((HomologicalComplex.homologyFunctor AddCommGrpCat.{u} _ n).mapIso
      (FintypeCat.cochains.mapIso (underlyingPushIso U T Q)))

end push

section pushMap

variable {T T' : FintypeCat.{0}} (h : T ⟶ T') {Q : ModuleCat.{u} (U.obj T)}
  {Q' : ModuleCat.{u} (U.obj T')} (φ : Q ⟶ (restrictScalars (U.map h).hom).obj Q')

/-- Change the added set along a map. -/
def appendMap (S : FintypeCat.{0}) : (appendRight T).obj S ⟶ (appendRight T').obj S :=
  homMk (Sum.map id h)

/-- The change of points on one value. -/
noncomputable def pushMapApp (S : FintypeCat.{0}) :
    Extend (inrHom S T) Q →+ Extend (inrHom S T') Q' :=
  pushHom h (appendMap h S) (FintypeCat.hom_ext _ _ fun _ ↦ rfl) φ

/-- The change of points on a pure tensor. -/
theorem pushMapApp_tmul (S : FintypeCat.{0}) (a : U.obj ((appendRight T).obj S)) (q : Q) :
    pushMapApp h φ S (a ⊗ₜ[U.obj T,(U.map (inrHom S T)).hom] q) =
      (U.map (appendMap h S) a) ⊗ₜ[U.obj T',(U.map (inrHom S T')).hom] toSemilinearAddHom φ q :=
  pushHom_tmul h (appendMap h S) _ φ a q

/-- The change of points commutes with the transition maps. -/
theorem pushMapApp_naturality {S S' : FintypeCat.{0}} (f : S ⟶ S') :
    (pushMapApp h φ S').comp (pushStep Q f) = (pushStep Q' f).comp (pushMapApp h φ S) := by
  refine extendScalars_addHom_ext fun a q ↦ ?_
  refine (congrArg (pushMapApp h φ S') (pushStep_tmul Q f a q)).trans
    ((pushMapApp_tmul h φ S' (U.map ((appendRight T).map f) a) q).trans (Eq.trans ?_
      ((pushStep_tmul Q' f (U.map (appendMap h S) a)
        (toSemilinearAddHom φ q)).symm.trans
        (congrArg (pushStep Q' f)
          (pushMapApp_tmul h φ S a q).symm))))
  refine congrArg (fun c : U.obj ((appendRight T').obj S') ↦
    c ⊗ₜ[U.obj T',(U.map (inrHom S' T')).hom] toSemilinearAddHom φ q) ?_
  change (U.map ((appendRight T).map f) ≫ U.map (appendMap h S')) a =
    (U.map (appendMap h S) ≫ U.map ((appendRight T').map f)) a
  rw [← U.map_comp, ← U.map_comp]
  exact congrArg (fun g ↦ U.map g a) (FintypeCat.hom_ext _ _ fun x ↦ by cases x <;> rfl)

/-- The change of points is linear over the vertices. -/
theorem pushMapApp_inl_smul (S : FintypeCat.{0}) (r : U.obj S) (z : Extend (inrHom S T) Q) :
    pushMapApp h φ S (U.map (inlHom S T) r • z) =
      U.map (inlHom S T') r • pushMapApp h φ S z := by
  refine (pushHom_smul h (appendMap h S) _ φ (U.map (inlHom S T) r) z).trans ?_
  refine congrArg (fun c : U.obj ((appendRight T').obj S) ↦ c • pushMapApp h φ S z) ?_
  change (U.map (inlHom S T) ≫ U.map (appendMap h S)) r = U.map (inlHom S T') r
  rw [← U.map_comp]
  rfl

/-- A semilinear map gives a map of push forwards. -/
noncomputable def pushMap : push U T Q ⟶ push U T' Q' :=
  PresheafOfModules.homMk
    { app := fun X ↦ AddCommGrpCat.ofHom (pushMapApp h φ X.unop.unop)
      naturality := fun _ _ f ↦ AddCommGrpCat.hom_ext (pushMapApp_naturality h φ f.unop.unop) }
    (fun X r z ↦ pushMapApp_inl_smul h φ X.unop.unop r z)

end pushMap

/-- The transition map of a module over the nerve, as an additive map. -/
noncomputable def transition (Q : NerveModule U) {T T' : FintypeCat.{0}} (h : T ⟶ T') :
    (eval U T).obj Q →+ (eval U T').obj Q :=
  toSemilinearAddHom ((restriction U h).app Q)

/-- The change of points of the values of a module is the identity along the identity. -/
theorem pushMapApp_id (Q : NerveModule U) (T S : FintypeCat.{0}) :
    pushMapApp (𝟙 T) ((restriction U (𝟙 T)).app Q) S = AddMonoidHom.id _ := by
  refine extendScalars_addHom_ext fun a q ↦ ?_
  refine (pushMapApp_tmul (𝟙 T) ((restriction U (𝟙 T)).app Q) S a q).trans ?_
  refine congrArg₂ (fun (c : U.obj ((appendRight T).obj S)) (x : (eval U T).obj Q) ↦
    c ⊗ₜ[U.obj T,(U.map (inrHom S T)).hom] x) ?_ ?_
  · have h : appendMap (𝟙 T) S = 𝟙 _ := FintypeCat.hom_ext _ _ fun x ↦ by cases x <;> rfl
    rw [h, U.map_id]
    rfl
  · exact DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom (Q.presheaf.map_id (op (op T)))) q

/-- The change of points of the values of a module is multiplicative. -/
theorem pushMapApp_comp (Q : NerveModule U) {T T' T'' : FintypeCat.{0}} (h : T ⟶ T')
    (h' : T' ⟶ T'') (S : FintypeCat.{0}) :
    pushMapApp (h ≫ h') ((restriction U (h ≫ h')).app Q) S =
      (pushMapApp h' ((restriction U h').app Q) S).comp
        (pushMapApp h ((restriction U h).app Q) S) := by
  refine extendScalars_addHom_ext fun a q ↦ ?_
  refine (pushMapApp_tmul (h ≫ h') ((restriction U (h ≫ h')).app Q) S a q).trans
    (Eq.trans ?_ ((pushMapApp_tmul h' ((restriction U h').app Q) S (U.map (appendMap h S) a)
      (transition Q h q)).symm.trans
      (congrArg (pushMapApp h' ((restriction U h').app Q) S)
        (pushMapApp_tmul h ((restriction U h).app Q) S a q).symm)))
  refine congrArg₂ (fun (c : U.obj ((appendRight T'').obj S)) (x : (eval U T'').obj Q) ↦
    c ⊗ₜ[U.obj T'',(U.map (inrHom S T'')).hom] x) ?_ ?_
  · change U.map (appendMap (h ≫ h') S) a = (U.map (appendMap h S) ≫ U.map (appendMap h' S)) a
    rw [← U.map_comp]
    exact congrArg (fun g ↦ U.map g a) (FintypeCat.hom_ext _ _ fun x ↦ by cases x <;> rfl)
  · exact DFunLike.congr_fun
      (congrArg AddCommGrpCat.Hom.hom (Q.presheaf.map_comp h.op.op h'.op.op)) q

/-- Push forwards from all finite sets of the values of a module over the nerve. -/
noncomputable def pushFunctor (Q : NerveModule U) : FintypeCat.{0} ⥤ NerveModule U where
  obj T := push U T ((eval U T).obj Q)
  map h := pushMap h ((restriction U h).app Q)
  map_id T := (PresheafOfModules.toPresheaf _).map_injective <| NatTrans.ext <| funext fun X ↦
    AddCommGrpCat.hom_ext (pushMapApp_id Q T X.unop.unop)
  map_comp h h' := (PresheafOfModules.toPresheaf _).map_injective <| NatTrans.ext <|
    funext fun X ↦ AddCommGrpCat.hom_ext (pushMapApp_comp Q h h' X.unop.unop)

end DerivedGeometry.SupportConditions.NerveModule
