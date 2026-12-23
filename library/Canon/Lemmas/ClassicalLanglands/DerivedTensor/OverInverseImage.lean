import Canon.Lemmas.Algebra.Category.OppositeRingSheaf
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.FlatAdjunction
import Canon.Lemmas.ClassicalLanglands.SixOperations.DualityProjectionFlatTensor
import Canon.Lemmas.ClassicalLanglands.SixOperations.InverseImageModulesDerived
import Canon.Lemmas.ClassicalLanglands.SixOperations.StalkInverseImage

/-!
# A relative bimodule as a bimodule over the inverse image of the ring

A sheaf of `(S, f⁻¹R)`-bimodules given by actions of the sections of `R` is one given by an action
of the sheaf `f⁻¹R` along the identity. The homomorphisms out of it are the direct image of those
out of the latter, so are the derived ones, and flatness of the stalks passes to it.

## Main definitions

* `ClassicalLanglands.RelativeBimodule.overInverseImage`: the bimodule along the identity.

## Main results

* `ClassicalLanglands.RelativeBimodule.sheafHomOverInverseImageIso`,
  `ClassicalLanglands.RelativeBimodule.derivedSheafHomOverInverseImageIso`.
* `ClassicalLanglands.RelativeBimodule.inverseImageTensorIso`.
* `ClassicalLanglands.RelativeBimodule.IsStalkFlat.overInverseImage`.
-/

noncomputable section

universe w₁ w₂ w₃ u

open CategoryTheory Limits TopologicalSpace Opposite MulOpposite

/-- The derived functor of a composite whose first functor has an exact left adjoint is the
composite of the derived functors. -/
def DerivedCategory.kInjectiveDerivedCompIsoOfAdjunction {A B C : Type*} [Category* A] [Abelian A]
    [HasDerivedCategory.{w₁} A] [Category* B] [Abelian B] [HasDerivedCategory.{w₂} B] [Category* C]
    [Abelian C] [HasDerivedCategory.{w₃} C] [(Qh (C := A)).IsLeftAdjoint]
    [(Qh (C := B)).IsLeftAdjoint]
    (h : ∀ K : CochainComplex A ℤ, ∃ (I : CochainComplex A ℤ) (f : K ⟶ I),
      I.IsKInjective ∧ QuasiIso f) {L : B ⥤ A} {F : A ⥤ B} (adj : L ⊣ F) [L.Additive] [F.Additive]
    [PreservesFiniteLimits L] [PreservesFiniteColimits L] (G : B ⥤ C) [G.Additive] {H : A ⥤ C}
    [H.Additive] (e : F ⋙ G ≅ H) :
    kInjectiveDerived F ⋙ kInjectiveDerived G ≅ kInjectiveDerived H :=
  kInjectiveDerivedCompIso h F G
    (fun I hI => have := hI; adj.isKInjective_mapHomologicalComplex_obj I) e

namespace ClassicalLanglands

open DerivedTensor (ringStalk ringGerm exists_ringGerm_eq)

variable {X Y : TopCat.{u}} (f : X ⟶ Y)

section Opposite

variable (P : TopCat.Presheaf RingCat.{u} Y)

/-- A germ as a germ of the opposite rings. -/
def oppositeStalkHom (y : Y) : TopCat.Presheaf.stalk (C := RingCat.{u}) P y →+*
    (TopCat.Presheaf.stalk (C := RingCat.{u}) (P ⋙ RingCat.oppositeRing) y)ᵐᵒᵖ :=
  (colimit.desc ((OpenNhds.inclusion y).op ⋙ P)
    { pt := RingCat.of (TopCat.Presheaf.stalk (C := RingCat.{u}) (P ⋙ RingCat.oppositeRing) y)ᵐᵒᵖ
      ι :=
        { app := fun V => RingCat.ofHom
            ((RingHom.op (germHom (P ⋙ RingCat.oppositeRing) y V.unop.2)).comp
              (RingEquiv.opOp (P.obj (op V.unop.1))).toRingHom)
          naturality := fun V V' i => RingCat.hom_ext <| RingHom.ext fun r =>
            congrArg MulOpposite.op (TopCat.Presheaf.germ_res_apply (P ⋙ RingCat.oppositeRing)
              ((OpenNhds.inclusion y).map i.unop) y V'.unop.2 (MulOpposite.op r)) } }).hom

lemma oppositeStalkHom_germ {V : Opens Y} (y : Y) (hy : y ∈ V) (r : P.obj (op V)) :
    oppositeStalkHom P y (germHom P y hy r) =
      MulOpposite.op (germHom (P ⋙ RingCat.oppositeRing) y hy (MulOpposite.op r)) :=
  ConcreteCategory.congr_hom
    (colimit.ι_desc (F := (OpenNhds.inclusion y).op ⋙ P) _ (op (⟨V, hy⟩ : OpenNhds y))) r

/-- A section of `f⁻¹P` as a section of the inverse image of the opposite rings. -/
def germOpposite (U : Opens X) :
    (germSubring f P U)ᵐᵒᵖ →+* germSubring f (P ⋙ RingCat.oppositeRing) U where
  toFun s := ⟨fun x => (oppositeStalkHom P (f x.1) (s.unop.1 x)).unop, fun x hx => by
    obtain ⟨W, V, r, hxW, hU, hV, he⟩ := s.unop.2 x hx
    exact ⟨W, V, MulOpposite.op r, hxW, hU, hV, fun y hy => congrArg MulOpposite.unop
      ((congrArg (oppositeStalkHom P (f y)) (he y hy)).trans
        (oppositeStalkHom_germ P (f y) (hV hy) r))⟩⟩
  map_one' := Subtype.ext (funext fun x =>
    congrArg MulOpposite.unop (map_one (oppositeStalkHom P (f x.1))))
  map_mul' s t := Subtype.ext (funext fun x => congrArg MulOpposite.unop
    (map_mul (oppositeStalkHom P (f x.1)) (t.unop.1 x) (s.unop.1 x)))
  map_zero' := Subtype.ext (funext fun x =>
    congrArg MulOpposite.unop (map_zero (oppositeStalkHom P (f x.1))))
  map_add' s t := Subtype.ext (funext fun x => congrArg MulOpposite.unop
    (map_add (oppositeStalkHom P (f x.1)) (s.unop.1 x) (t.unop.1 x)))

lemma germOpposite_toGerms {U : Opens X} {V : Opens Y} (h : U ≤ (Opens.map f).obj V)
    (r : P.obj (op V)) :
    germOpposite f P U (MulOpposite.op (toGerms h r)) =
      toGerms (P := P ⋙ RingCat.oppositeRing) h (MulOpposite.op r) :=
  Subtype.ext (funext fun x => (congrArg MulOpposite.unop
    (oppositeStalkHom_germ P (f x.1) (h x.2) r) :))

end Opposite

/-- An action by additive maps that are linear, as an action by linear maps. -/
def linearActionHom {A C M : Type*} [Ring A] [Ring C] [AddCommGroup M] [Module C M]
    (g : A →+* AddMonoid.End M) (hg : ∀ (a : A) (c : C) (m : M), g a (c • m) = c • g a m) :
    A →+* Module.End C M where
  toFun a := { g a with map_smul' := hg a }
  map_one' := LinearMap.ext fun m => DFunLike.congr_fun (map_one g) m
  map_mul' a b := LinearMap.ext fun m => DFunLike.congr_fun (map_mul g a b) m
  map_zero' := LinearMap.ext fun m => DFunLike.congr_fun (map_zero g) m
  map_add' a b := LinearMap.ext fun m => DFunLike.congr_fun (map_add g a b) m

namespace RelativeBimodule

variable {f} {S : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}} (T : RelativeBimodule f S.obj R.obj)
  (hT : TopCat.Presheaf.IsSheaf T.carrier.presheaf)

/-- The right action, as an action of the opposite rings. -/
def rightAction : RelativeAction f (R.obj ⋙ RingCat.oppositeRing) where
  carrier := T.carrier.presheaf
  isSheaf := hT
  act {_ _} h :=
    { toFun := fun r => (T.act h r).toAddMonoidHom
      map_one' := AddMonoidHom.ext fun t => LinearMap.congr_fun (map_one (T.act h)) t
      map_mul' := fun r r' => AddMonoidHom.ext fun t =>
        LinearMap.congr_fun (map_mul (T.act h) r r') t
      map_zero' := AddMonoidHom.ext fun t => LinearMap.congr_fun (map_zero (T.act h)) t
      map_add' := fun r r' => AddMonoidHom.ext fun t =>
        LinearMap.congr_fun (map_add (T.act h) r r') t }
  act_res i h r t := T.act_map_left i h r.unop t
  act_map j h r t := T.act_map_right j h r.unop t

/-- The sections of `f⁻¹R` act by additive maps. -/
def germAddAct (U : Opens X) :
    (germSubring f R.obj U)ᵐᵒᵖ →+* AddMonoid.End (T.carrier.obj (op U)) :=
  ((T.rightAction hT).germAct U).comp (germOpposite f R.obj U)

lemma germAddAct_smul (U : Opens X) (s : (germSubring f R.obj U)ᵐᵒᵖ) (c : S.obj.obj (op U))
    (t : T.carrier.obj (op U)) : T.germAddAct hT U s (c • t) = c • T.germAddAct hT U s t :=
  (T.rightAction hT).ext_nhds fun x hx => by
    obtain ⟨W, V, r, hxW, hr⟩ := (germOpposite f R.obj U s).2 x hx
    refine ⟨W, homOfLE hr.1, hxW, ?_⟩
    refine ((T.rightAction hT).res_smul _ _ r _ hr.2.1 hr).trans ?_
    refine (congrArg _ (T.res_smul (homOfLE hr.1) c t)).trans ?_
    refine ((T.act hr.2.1 r).map_smul _ _).trans ?_
    refine Eq.trans ?_ (T.res_smul (homOfLE hr.1) c _).symm
    exact congrArg (_ • ·) ((T.rightAction hT).res_smul _ t r _ hr.2.1 hr).symm

/-- The sections of `f⁻¹R` act by linear maps. -/
def germRightAct (U : Opens X) :
    (germSubring f R.obj U)ᵐᵒᵖ →+* Module.End (S.obj.obj (op U)) (T.carrier.obj (op U)) :=
  linearActionHom (T.germAddAct hT U) (T.germAddAct_smul hT U)

lemma germRightAct_toGerms {U : Opens X} {V : Opens Y} (h : U ≤ (Opens.map f).obj V)
    (r : R.obj.obj (op V)) (t : T.carrier.obj (op U)) :
    T.germRightAct hT U (MulOpposite.op (toGerms h r)) t = T.act h (MulOpposite.op r) t :=
  (congrArg (fun s => (T.rightAction hT).smul s t) (germOpposite_toGerms f R.obj h r)).trans
    ((T.rightAction hT).smul_toGerms h (MulOpposite.op r) t)

/-- The bimodule over the inverse image of the ring, along the identity. -/
def overInverseImage : RelativeBimodule (𝟙 X) S.obj (inverseImageRing f R.obj).obj where
  carrier := T.carrier
  act {U _} h :=
    (T.germRightAct hT U).comp (RingHom.op (germRestrict f R.obj (fun _ hx => h hx)))
  act_map_left {U U' _} i h r t :=
    ((T.rightAction hT).toPresheafOfModules.map_smul i.op
      (germOpposite f R.obj U
        (MulOpposite.op (germRestrict f R.obj (fun _ hx => h hx) r))) t :)
  act_map_right _ _ _ _ := rfl

lemma overInverseImage_act_toGerms {U W : Opens X} {V : Opens Y}
    (h : U ≤ (Opens.map (𝟙 X)).obj W) (hW : W ≤ (Opens.map f).obj V) (r : R.obj.obj (op V))
    (t : T.carrier.obj (op U)) :
    (T.overInverseImage hT).act h (MulOpposite.op (toGerms hW r)) t =
      T.act (fun _ hx => hW (h hx)) (MulOpposite.op r) t :=
  T.germRightAct_toGerms hT (fun _ hx => hW (h hx)) r t

/-- A homomorphism out of the bimodule as one out of the bimodule over the inverse image. -/
def sheafHomToOverInverseImage (N : SheafOfModules.{u} S) :
    T.sheafHom.obj N ⟶ ((T.overInverseImage hT).sheafHom ⋙ inverseImagePushforward f R).obj N :=
  ⟨PresheafOfModules.homMk
    { app := fun V => AddCommGrpCat.ofHom (AddMonoidHom.mk'
        (fun φ : T.homSections N.val V.unop =>
          (show (T.overInverseImage hT).homSections N.val ((Opens.map f).obj V.unop) from
            ⟨φ.1, φ.2⟩))
        fun _ _ => rfl)
      naturality := fun _ _ _ => rfl }
    fun V r φ => (T.overInverseImage hT).homSections_ext fun U t =>
      congrArg ((φ : T.homSections N.val V.unop).1 U)
        (T.overInverseImage_act_toGerms hT U.2 le_rfl r t).symm⟩

/-- A homomorphism out of the bimodule over the inverse image as one out of the bimodule. -/
def sheafHomOfOverInverseImage (N : SheafOfModules.{u} S) :
    ((T.overInverseImage hT).sheafHom ⋙ inverseImagePushforward f R).obj N ⟶ T.sheafHom.obj N :=
  ⟨PresheafOfModules.homMk
    { app := fun V => AddCommGrpCat.ofHom (AddMonoidHom.mk'
        (fun φ : (T.overInverseImage hT).homSections N.val ((Opens.map f).obj V.unop) =>
          (show T.homSections N.val V.unop from ⟨φ.1, φ.2⟩))
        fun _ _ => rfl)
      naturality := fun _ _ _ => rfl }
    fun V r φ => T.homSections_ext fun U t =>
      congrArg ((φ : (T.overInverseImage hT).homSections N.val ((Opens.map f).obj V.unop)).1 U)
        (T.overInverseImage_act_toGerms hT U.2 le_rfl r t)⟩

/-- The homomorphisms out of the bimodule are the direct image of those out of the bimodule over
the inverse image. -/
def sheafHomOverInverseImageIso :
    T.sheafHom ≅ (T.overInverseImage hT).sheafHom ⋙ inverseImagePushforward f R :=
  NatIso.ofComponents (fun N =>
    { hom := T.sheafHomToOverInverseImage hT N
      inv := T.sheafHomOfOverInverseImage hT N
      hom_inv_id := SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun _ =>
        ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))
      inv_hom_id := SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun _ =>
        ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)) }) fun _ =>
    SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun _ =>
      ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))

/-- The tensor with the bimodule is the inverse image followed by the tensor with the bimodule over
the inverse image. -/
def inverseImageTensorIso :
    inverseImageModules f R ⋙ (T.overInverseImage hT).sheafTensorOnSheaves ≅
      T.sheafTensorOnSheaves :=
  (((inverseImageModulesAdjunction f R).comp
      (T.overInverseImage hT).sheafTensorAdjunction).ofNatIsoRight
    (T.sheafHomOverInverseImageIso hT).symm).leftAdjointUniq T.sheafTensorAdjunction

section Derived

variable [HasDerivedCategory.{w₁} (SheafOfModules.{u} S)]
  [HasDerivedCategory.{w₂} (SheafOfModules.{u} (inverseImageRing f R.obj))]
  [HasDerivedCategory.{w₃} (SheafOfModules.{u} R)]
  [(DerivedCategory.Qh (C := SheafOfModules.{u} S)).IsLeftAdjoint]
  [(DerivedCategory.Qh (C := SheafOfModules.{u} (inverseImageRing f R.obj))).IsLeftAdjoint]

/-- If the bimodule is flat over the inverse image, its derived homomorphisms are the derived
direct image of those out of the bimodule over the inverse image. -/
def derivedSheafHomOverInverseImageIso (hflat : (T.overInverseImage hT).IsStalkFlat) :
    DerivedCategory.kInjectiveDerived (T.overInverseImage hT).sheafHom ⋙
        DerivedCategory.kInjectiveDerived (inverseImagePushforward f R) ≅
      DerivedCategory.kInjectiveDerived T.sheafHom :=
  haveI := hflat.preservesFiniteLimits_sheafTensorOnSheaves
  haveI := hflat.preservesFiniteColimits_sheafTensorOnSheaves
  DerivedCategory.kInjectiveDerivedCompIsoOfAdjunction
    (exists_kInjective_resolution_sheafOfModules S)
    (L := (T.overInverseImage hT).sheafTensorOnSheaves) (F := (T.overInverseImage hT).sheafHom)
    (T.overInverseImage hT).sheafTensorAdjunction (inverseImagePushforward f R)
    (T.sheafHomOverInverseImageIso hT).symm

end Derived

/-- Flatness of the stalks is keeping injective maps. -/
theorem isStalkFlat_iff_keepsInjective :
    T.IsStalkFlat ↔ ∀ x, BalancedTensorProduct.KeepsInjective.{u}
      (ringStalk R.obj (f x)) (T.RightStalk x) := by
  refine ⟨fun h x M M' _ _ _ _ φ hφ => ?_, fun h x N N' g hg => ?_⟩
  · have e : BalancedTensorProduct.map (LinearMap.id : T.RightStalk x →ₗ[_] _) φ =
        ((T.stalkTensor x).map (ModuleCat.ofHom φ)).hom :=
      BalancedTensorProduct.addHom_ext fun _ _ => rfl
    rw [e]
    exact h x (N := ModuleCat.of _ M) (N' := ModuleCat.of _ M') (ModuleCat.ofHom φ) hφ
  · have e : ((T.stalkTensor x).map g).hom =
        BalancedTensorProduct.map (LinearMap.id : T.RightStalk x →ₗ[_] _) g.hom :=
      BalancedTensorProduct.addHom_ext fun _ _ => rfl
    rw [e]
    exact h x g.hom hg

/-- The germs of sections act on the stalks as those of the inverse image do. -/
theorem overInverseImage_op_smul (x : X) (P : ringStalk R.obj (f x)) (m : T.RightStalk x) :
    (show (T.overInverseImage hT).RightStalk x from MulOpposite.op P • m) =
      MulOpposite.op (show ringStalk (inverseImageRing f R.obj).obj ((𝟙 X : X ⟶ X) x) from
          (inverseImageStalkEquiv f R.obj x).symm P) •
        (show (T.overInverseImage hT).RightStalk x from m) := by
  obtain ⟨V, hV, r, rfl⟩ := exists_ringGerm_eq P
  obtain ⟨U, hU, t, rfl⟩ := T.exists_rightGerm_eq m
  let W : Opens X := U ⊓ (Opens.map f).obj V
  have hW : W ≤ (Opens.map f).obj V := inf_le_right
  have hx : x ∈ W := ⟨hU, hV⟩
  rw [← T.rightGerm_res (homOfLE (inf_le_left : W ≤ U)) hx t]
  refine (T.op_ringGerm_smul hV r hW hx _).trans ?_
  refine Eq.trans (congrArg _ (T.overInverseImage_act_toGerms hT (U := W) le_rfl hW r _).symm) ?_
  refine ((T.overInverseImage hT).op_ringGerm_smul (V := W) hx (toGerms hW r) (U := W) le_rfl hx
    (T.res (homOfLE (inf_le_left : W ≤ U)) t)).symm.trans ?_
  exact congrArg (fun q : ringStalk (inverseImageRing f R.obj).obj ((𝟙 X : X ⟶ X) x) =>
    MulOpposite.op q • (T.overInverseImage hT).rightGerm W x hx
      (T.res (homOfLE (inf_le_left : W ≤ U)) t))
    (inverseImageStalkEquiv_symm_germ f R.obj x hW hx r).symm

variable {T} in
/-- Flatness of the stalks passes to the bimodule over the inverse image. -/
theorem IsStalkFlat.overInverseImage (hflat : T.IsStalkFlat) :
    (T.overInverseImage hT).IsStalkFlat :=
  ((T.overInverseImage hT).isStalkFlat_iff_keepsInjective).2 fun x =>
    (T.isStalkFlat_iff_keepsInjective.1 hflat x).of_equiv
      (E := ringStalk (inverseImageRing f R.obj).obj ((𝟙 X : X ⟶ X) x))
      (M' := (T.overInverseImage hT).RightStalk x)
      (inverseImageStalkEquiv f R.obj x).symm (AddEquiv.refl (T.RightStalk x))
      (T.overInverseImage_op_smul hT x)

end RelativeBimodule

end ClassicalLanglands

end
