import Canon.ClassicalLanglands.DModule.Resolution
import Canon.Lemmas.ClassicalLanglands.SixOperations.OpenRestriction
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification

/-!
# Tensor products with relative bimodules and restriction to opens

For `f : X ⟶ Y` carrying an open `U` of `X` into an open `V` of `Y`, a relative bimodule `T`
along `f` restricts to one along `U ⟶ V`. Tensoring with it commutes with restriction: on
presheaves this is because the neighbourhoods inside `V` of the image of an open of `U` are
cofinal, and sheafification commutes with restriction.

## Main results

* `ClassicalLanglands.RelativeBimodule.restrictOpen`: the restricted bimodule.
* `ClassicalLanglands.RelativeBimodule.tensorRestrictIso`,
  `ClassicalLanglands.RelativeBimodule.sheafTensorRestrictIso`: tensor product commutes with
  restriction.
* `ClassicalLanglands.sheafificationRestrictIso`: sheafification commutes with restriction.
-/

noncomputable section

open CategoryTheory TopologicalSpace Opposite

universe u

namespace ClassicalLanglands

variable {X Y : TopCat.{u}}

section Restrict

variable (D : Opens X) (R : (Opens X)ᵒᵖ ⥤ RingCat.{u})

/-- A presheaf of rings on an open. -/
abbrev restrictRing : (Opens ((Opens.toTopCat X).obj D))ᵒᵖ ⥤ RingCat.{u} :=
  (openImage D).op ⋙ R

/-- Restriction of presheaves of modules to an open. -/
abbrev restrictPresheaf :
    PresheafOfModules.{u} R ⥤ PresheafOfModules.{u} (restrictRing D R) :=
  PresheafOfModules.pushforward (F := openImage D) (R := R) (𝟙 (restrictRing D R))

lemma openImage_obj_map_le (W : Opens X) :
    (openImage D).obj ((Opens.map D.inclusion').obj W) ≤ W :=
  (D.isOpenEmbedding.isOpenMap.adjunction.counit.app W).le

lemma openImage_le_iff {W : Opens ((Opens.toTopCat X).obj D)} {W' : Opens X} :
    (openImage D).obj W ≤ W' ↔ W ≤ (Opens.map D.inclusion').obj W' :=
  ⟨fun h x hx => h ⟨x, hx, rfl⟩, fun h => by
    rintro _ ⟨y, hy, rfl⟩
    exact h hy⟩

/-- Direct image of presheaves of modules from an open. -/
abbrev directImagePresheaf :
    PresheafOfModules.{u} (restrictRing D R) ⥤ PresheafOfModules.{u} R :=
  PresheafOfModules.pushforward (F := Opens.map D.inclusion') (R := restrictRing D R)
    (Functor.whiskerRight (NatTrans.op D.isOpenEmbedding.isOpenMap.adjunction.counit) R)

/-- Two composites of restriction maps with the same ends agree. -/
lemma map_map_eq_map_map (M : PresheafOfModules.{u} R) {W W₁ W₂ W' : (Opens X)ᵒᵖ} (a : W ⟶ W₁)
    (b : W₁ ⟶ W') (c : W ⟶ W₂) (d : W₂ ⟶ W') (x : M.obj W) :
    M.map b (M.map a x) = M.map d (M.map c x) :=
  (M.map_comp_apply a b x).symm.trans
    ((M.congr_map_apply (Subsingleton.elim _ _) x).trans (M.map_comp_apply c d x))

/-- A composite of restriction maps from an open to itself is the identity. -/
lemma map_map_eq_self (M : PresheafOfModules.{u} R) {W W' : (Opens X)ᵒᵖ} (a : W ⟶ W')
    (b : W' ⟶ W) (x : M.obj W) : M.map b (M.map a x) = x :=
  (M.map_comp_apply a b x).symm.trans
    ((M.congr_map_apply (Subsingleton.elim _ (𝟙 _)) x).trans
      (ConcreteCategory.congr_hom (M.presheaf.map_id W) x))

/-- The same for a presheaf of rings. -/
lemma map_map_eq_self_ring {W W' : (Opens X)ᵒᵖ} (a : W ⟶ W') (b : W' ⟶ W) (r : R.obj W) :
    (R.map b).hom ((R.map a).hom r) = r :=
  (ConcreteCategory.congr_hom (R.map_comp _ _) r).symm.trans
    (ConcreteCategory.congr_hom ((congrArg R.map (Subsingleton.elim _ (𝟙 _))).trans (R.map_id _)) r)

/-- The unit `M ⟶ j_* j^* M` on one open. -/
def restrictUnitApp (M : PresheafOfModules.{u} R) (W : (Opens X)ᵒᵖ) :
    M.obj W →+ ((directImagePresheaf D R).obj ((restrictPresheaf D R).obj M)).obj W :=
  AddMonoidHom.mk' (fun x => M.map (homOfLE (openImage_obj_map_le D W.unop)).op x)
    fun x y => map_add _ x y

/-- The counit `j^* j_* N ⟶ N` on one open. -/
def restrictCounitApp (N : PresheafOfModules.{u} (restrictRing D R))
    (W : (Opens ((Opens.toTopCat X).obj D))ᵒᵖ) :
    ((restrictPresheaf D R).obj ((directImagePresheaf D R).obj N)).obj W →+ N.obj W :=
  AddMonoidHom.mk'
    (fun x : N.obj (op ((Opens.map D.inclusion').obj ((openImage D).obj W.unop))) =>
      N.map (D.isOpenEmbedding.isOpenMap.adjunction.unit.app W.unop).op x)
    fun x y => map_add _ x y

lemma restrictCounitApp_smul (N : PresheafOfModules.{u} (restrictRing D R))
    (W : (Opens ((Opens.toTopCat X).obj D))ᵒᵖ) (r : (restrictRing D R).obj W)
    (x : ((restrictPresheaf D R).obj ((directImagePresheaf D R).obj N)).obj W) :
    restrictCounitApp D R N W (r • x) = r • restrictCounitApp D R N W x := by
  let x' : N.obj (op ((Opens.map D.inclusion').obj ((openImage D).obj W.unop))) := x
  let r' : R.obj (op ((openImage D).obj W.unop)) := r
  refine (N.map_smul (D.isOpenEmbedding.isOpenMap.adjunction.unit.app W.unop).op
    ((R.map
      (D.isOpenEmbedding.isOpenMap.adjunction.counit.app ((openImage D).obj W.unop)).op).hom r')
      x').trans ?_
  exact congrArg (HSMul.hSMul · (restrictCounitApp D R N W x)) (map_map_eq_self_ring R _ _ r')

/-- Restriction of presheaves of modules is left adjoint to direct image. -/
def restrictPresheafAdjunction : restrictPresheaf D R ⊣ directImagePresheaf D R where
  unit :=
    { app := fun M => PresheafOfModules.homMk
        { app := fun W => AddCommGrpCat.ofHom (restrictUnitApp D R M W)
          naturality := fun W _ _ => AddCommGrpCat.hom_ext (AddMonoidHom.ext fun (x : M.obj W) =>
            map_map_eq_map_map R M _ _ _ _ x) }
        fun W r x => M.map_smul (homOfLE (openImage_obj_map_le D W.unop)).op r x
      naturality := fun M _ φ => PresheafOfModules.hom_ext fun W => ModuleCat.hom_ext <|
        LinearMap.ext fun (x : M.obj W) =>
          (PresheafOfModules.naturality_apply φ
            (homOfLE (openImage_obj_map_le D W.unop)).op x).symm }
  counit :=
    { app := fun N => PresheafOfModules.homMk
        { app := fun W => AddCommGrpCat.ofHom (restrictCounitApp D R N W)
          naturality := fun W _ _ => AddCommGrpCat.hom_ext (AddMonoidHom.ext
            fun (x : N.obj (op ((Opens.map D.inclusion').obj ((openImage D).obj W.unop)))) =>
              map_map_eq_map_map (restrictRing D R) N _ _ _ _ x) }
        (restrictCounitApp_smul D R N)
      naturality := fun M _ φ => PresheafOfModules.hom_ext fun W => ModuleCat.hom_ext <|
        LinearMap.ext fun (x : M.obj (op ((Opens.map D.inclusion').obj
            ((openImage D).obj W.unop)))) =>
          (PresheafOfModules.naturality_apply φ
            (D.isOpenEmbedding.isOpenMap.adjunction.unit.app W.unop).op x).symm }
  left_triangle_components M := PresheafOfModules.hom_ext fun W => ModuleCat.hom_ext <|
    LinearMap.ext fun (x : M.obj (op ((openImage D).obj W.unop))) => map_map_eq_self R M
      (homOfLE (openImage_obj_map_le D ((openImage D).obj W.unop))).op
      ((openImage D).map (D.isOpenEmbedding.isOpenMap.adjunction.unit.app W.unop)).op x
  right_triangle_components N := PresheafOfModules.hom_ext fun W => ModuleCat.hom_ext <|
    LinearMap.ext fun (x : N.obj (op ((Opens.map D.inclusion').obj W.unop))) =>
      map_map_eq_self (restrictRing D R) N
        ((Opens.map D.inclusion').map (homOfLE (openImage_obj_map_le D W.unop))).op
        (D.isOpenEmbedding.isOpenMap.adjunction.unit.app ((Opens.map D.inclusion').obj W.unop)).op x

end Restrict

section Sheafification

variable (D : Opens X) (S : Sheaf (Opens.grothendieckTopology X) RingCat.{u})

/-- Restriction of presheaves of modules over a sheaf of rings to an open. -/
abbrev restrictSheafPresheaf :
    PresheafOfModules.{u} S.obj ⥤ PresheafOfModules.{u} (restrictSheafRing D S).obj :=
  restrictPresheaf D S.obj

/-- Sheafification on an open. -/
abbrev restrictSheafify :
    PresheafOfModules.{u} (restrictSheafRing D S).obj ⥤
      SheafOfModules.{u} (restrictSheafRing D S) :=
  PresheafOfModules.sheafification (𝟙 (restrictSheafRing D S).obj)

/-- Sheafification commutes with restriction to an open. -/
def sheafificationRestrictIso :
    restrictPresheaf D S.obj ⋙ restrictSheafify D S ≅
      PresheafOfModules.sheafification (𝟙 S.obj) ⋙ restrictModules D S :=
  (((restrictPresheafAdjunction D S.obj).comp (PresheafOfModules.sheafificationAdjunction
    (𝟙 (restrictSheafRing D S).obj))).ofNatIsoRight
      (G := directImageModules D S ⋙ SheafOfModules.forget S ⋙
        PresheafOfModules.restrictScalars (𝟙 S.obj))
      (NatIso.ofComponents fun _ => Iso.refl _)).leftAdjointUniq
    ((PresheafOfModules.sheafificationAdjunction (𝟙 S.obj)).comp
      (restrictModulesAdjunction D S))

end Sheafification

namespace RelativeBimodule

variable {f : X ⟶ Y} {U : Opens X} {V : Opens Y}
  {g : (Opens.toTopCat X).obj U ⟶ (Opens.toTopCat Y).obj V}
  {S : (Opens X)ᵒᵖ ⥤ RingCat.{u}} {R : (Opens Y)ᵒᵖ ⥤ RingCat.{u}}

lemma openImage_le_map (w : g ≫ V.inclusion' = U.inclusion' ≫ f)
    {U' : Opens ((Opens.toTopCat X).obj U)} {V' : Opens ((Opens.toTopCat Y).obj V)}
    (h : U' ≤ (Opens.map g).obj V') :
    (openImage U).obj U' ≤ (Opens.map f).obj ((openImage V).obj V') := by
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨g y, h hy, congr($w y)⟩

lemma le_map_of_openImage_le (w : g ≫ V.inclusion' = U.inclusion' ≫ f)
    {U' : Opens ((Opens.toTopCat X).obj U)} {W : Opens Y}
    (h : (openImage U).obj U' ≤ (Opens.map f).obj W) :
    U' ≤ (Opens.map g).obj ((Opens.map V.inclusion').obj W) := fun y hy => by
  have e : V.inclusion' (g y) = f (U.inclusion' y) := congr($w y)
  exact show V.inclusion' (g y) ∈ W from e ▸ h ⟨y, hy, rfl⟩

variable (T : RelativeBimodule f S R) (w : g ≫ V.inclusion' = U.inclusion' ≫ f)

/-- The restriction of a bimodule to opens `U ⊆ X` and `V ⊆ Y`. -/
def restrictOpen : RelativeBimodule g (restrictRing U S) (restrictRing V R) where
  carrier := (restrictPresheaf U S).obj T.carrier
  act h := T.act (openImage_le_map w h)
  act_map_left i h r t := T.act_map_left ((openImage U).map i) (openImage_le_map w h) r t
  act_map_right j h r t := T.act_map_right ((openImage V).map j) (openImage_le_map w h) r t

variable (M : PresheafOfModules.{u} R) (U' : Opens ((Opens.toTopCat X).obj U))

/-- An open of `V`, as an open of `Y` around the image. -/
abbrev nhdsImage (W : Nhds g U') : Nhds f ((openImage U).obj U') :=
  ⟨(openImage V).obj W.1, openImage_le_map w W.2⟩

/-- An open of `Y` around the image, cut down to `V`. -/
abbrev nhdsTrace (W : Nhds f ((openImage U).obj U')) : Nhds g U' :=
  ⟨(Opens.map V.inclusion').obj W.1, le_map_of_openImage_le w W.2⟩

variable {U'}

/-- The class of `t ⊗ m` in the restricted tensor product. -/
def restrictTmul (W : Nhds g U') (t : T.carrier.obj (op ((openImage U).obj U')))
    (m : M.obj (op ((openImage V).obj W.1))) :
    (T.restrictOpen w).TensorObj ((restrictPresheaf V R).obj M) U' :=
  (T.restrictOpen w).tmul (M := (restrictPresheaf V R).obj M) W t m

lemma restrictTmul_map (W W' : Nhds g U') (j : W'.1 ⟶ W.1)
    (t : T.carrier.obj (op ((openImage U).obj U'))) (m : M.obj (op ((openImage V).obj W.1))) :
    T.restrictTmul w M W' t (M.map ((openImage V).map j).op m) = T.restrictTmul w M W t m :=
  (T.restrictOpen w).tmul_map (M := (restrictPresheaf V R).obj M) W j t m

lemma restrictTmul_act (W : Nhds g U') (r : R.obj (op ((openImage V).obj W.1)))
    (t : T.carrier.obj (op ((openImage U).obj U'))) (m : M.obj (op ((openImage V).obj W.1))) :
    T.restrictTmul w M W (T.act (openImage_le_map w W.2) (MulOpposite.op r) t) m =
      T.restrictTmul w M W t (r • m) :=
  (T.restrictOpen w).act_tmul (M := (restrictPresheaf V R).obj M) W r t m

lemma restrictTmul_add (W : Nhds g U') (t : T.carrier.obj (op ((openImage U).obj U')))
    (m n : M.obj (op ((openImage V).obj W.1))) :
    T.restrictTmul w M W t (m + n) = T.restrictTmul w M W t m + T.restrictTmul w M W t n :=
  (T.restrictOpen w).tmul_add (M := (restrictPresheaf V R).obj M) W t m n

lemma add_restrictTmul (W : Nhds g U') (t t' : T.carrier.obj (op ((openImage U).obj U')))
    (m : M.obj (op ((openImage V).obj W.1))) :
    T.restrictTmul w M W (t + t') m = T.restrictTmul w M W t m + T.restrictTmul w M W t' m :=
  (T.restrictOpen w).add_tmul (M := (restrictPresheaf V R).obj M) W t t' m

lemma smul_restrictTmul (W : Nhds g U') (s : S.obj (op ((openImage U).obj U')))
    (t : T.carrier.obj (op ((openImage U).obj U'))) (m : M.obj (op ((openImage V).obj W.1))) :
    T.restrictTmul w M W (s • t) m =
      (s : (restrictRing U S).obj (op U')) • T.restrictTmul w M W t m :=
  ((T.restrictOpen w).smul_tmul (M := (restrictPresheaf V R).obj M) W s t m).symm

variable {M} in
lemma restrictTmul_ext {N : Type u} [AddCommGroup N]
    {φ ψ : (T.restrictOpen w).TensorObj ((restrictPresheaf V R).obj M) U' →+ N}
    (h : ∀ (W : Nhds g U') (t : T.carrier.obj (op ((openImage U).obj U')))
      (m : M.obj (op ((openImage V).obj W.1))),
      φ (T.restrictTmul w M W t m) = ψ (T.restrictTmul w M W t m)) : φ = ψ :=
  (T.restrictOpen w).tensor_ext fun W t m => h W t m

variable (U')

/-- `(t, m) ↦ t ⊗ m`. -/
def restrictToPairing (W : Nhds g U') : T.carrier.obj (op ((openImage U).obj U')) →+
    M.obj (op ((openImage V).obj W.1)) →+ T.TensorObj M ((openImage U).obj U') :=
  AddMonoidHom.mk' (fun t => AddMonoidHom.mk' (fun m => T.tmul (nhdsImage w U' W) t m)
      fun m n => T.tmul_add (nhdsImage w U' W) t m n)
    fun t t' => AddMonoidHom.ext fun m => T.add_tmul (nhdsImage w U' W) t t' m

/-- `(t, m) ↦ t ⊗ m|V`. -/
def restrictInvPairing (W : Nhds f ((openImage U).obj U')) :
    T.carrier.obj (op ((openImage U).obj U')) →+ M.obj (op W.1) →+
      (T.restrictOpen w).TensorObj ((restrictPresheaf V R).obj M) U' :=
  AddMonoidHom.mk' (fun t => AddMonoidHom.mk'
      (fun m => T.restrictTmul w M (nhdsTrace w U' W) t
        (M.map (homOfLE (openImage_obj_map_le V W.1)).op m))
      fun m n => (congrArg (T.restrictTmul w M (nhdsTrace w U' W) t) (map_add _ m n)).trans
        (T.restrictTmul_add w M _ t _ _))
    fun t t' => AddMonoidHom.ext fun _ => T.add_restrictTmul w M (nhdsTrace w U' W) t t' _

/-- `t ⊗ m ↦ t ⊗ m`, from the restricted tensor product. -/
def tensorRestrictTo :
    (T.restrictOpen w).TensorObj ((restrictPresheaf V R).obj M) U' →+
      T.TensorObj M ((openImage U).obj U') :=
  ((T.restrictOpen w).lift (M := (restrictPresheaf V R).obj M)
    (N := T.TensorObj M ((openImage U).obj U'))
    (A := S.obj (op ((openImage U).obj U'))) (RingHom.id (S.obj (op ((openImage U).obj U'))))
    (T.restrictToPairing w M U')
    (fun W s t m => (T.smul_tmul (nhdsImage w U' W) s t m).symm)
    (fun W r t m => T.act_tmul (nhdsImage w U' W) r t m)
    (fun W W' j t m => (T.tmul_map (nhdsImage w U' W) (V' := nhdsImage w U' W')
      ((openImage V).map j) t m).symm)).toAddMonoidHom

lemma tensorRestrictTo_tmul (W : Nhds g U') (t : T.carrier.obj (op ((openImage U).obj U')))
    (m : M.obj (op ((openImage V).obj W.1))) :
    T.tensorRestrictTo w M U' (T.restrictTmul w M W t m) = T.tmul (nhdsImage w U' W) t m := by
  unfold tensorRestrictTo restrictTmul
  refine (congrFun (LinearMap.toAddMonoidHom_coe _) _).trans ?_
  exact ((T.restrictOpen w).lift_tmul (M := (restrictPresheaf V R).obj M)
    (N := T.TensorObj M ((openImage U).obj U')) (A := S.obj (op ((openImage U).obj U'))) _
    (T.restrictToPairing w M U') _ _ _ W t m).trans rfl

/-- `t ⊗ m ↦ t ⊗ m|V`, into the restricted tensor product. -/
def tensorRestrictInv :
    T.TensorObj M ((openImage U).obj U') →+
      (T.restrictOpen w).TensorObj ((restrictPresheaf V R).obj M) U' :=
  (T.lift (N := (T.restrictOpen w).TensorObj ((restrictPresheaf V R).obj M) U')
    (A := (restrictRing U S).obj (op U')) (RingHom.id _)
    (T.restrictInvPairing w M U')
    (fun W s t _ => T.smul_restrictTmul w M (nhdsTrace w U' W) s t _)
    (fun W r t m => (congrArg (fun x => T.restrictTmul w M (nhdsTrace w U' W) x _)
      (T.act_map_right (homOfLE (openImage_obj_map_le V W.1))
        (openImage_le_map w (nhdsTrace w U' W).2) r t).symm).trans
        ((T.restrictTmul_act w M (nhdsTrace w U' W) _ t _).trans
          (congrArg (T.restrictTmul w M (nhdsTrace w U' W) t) (M.map_smul _ r m).symm)))
    (fun W W' j t m => (T.restrictTmul_map w M (nhdsTrace w U' W) (nhdsTrace w U' W')
      ((Opens.map V.inclusion').map j) t _).symm.trans
        (congrArg (T.restrictTmul w M (nhdsTrace w U' W') t)
          (map_map_eq_map_map R M _ _ _ _ m)))).toAddMonoidHom

lemma tensorRestrictInv_tmul (W : Nhds f ((openImage U).obj U'))
    (t : T.carrier.obj (op ((openImage U).obj U'))) (m : M.obj (op W.1)) :
    T.tensorRestrictInv w M U' (T.tmul W t m) = T.restrictTmul w M (nhdsTrace w U' W) t
      (M.map (homOfLE (openImage_obj_map_le V W.1)).op m) := by
  unfold tensorRestrictInv
  refine (congrFun (LinearMap.toAddMonoidHom_coe _) _).trans ?_
  exact (T.lift_tmul (N := (T.restrictOpen w).TensorObj ((restrictPresheaf V R).obj M) U')
    (A := (restrictRing U S).obj (op U')) _ (T.restrictInvPairing w M U') _ _ _ W t m).trans rfl

lemma tensorRestrictInv_to (x : (T.restrictOpen w).TensorObj ((restrictPresheaf V R).obj M) U') :
    T.tensorRestrictInv w M U' (T.tensorRestrictTo w M U' x) = x :=
  DFunLike.congr_fun (T.restrictTmul_ext w
    (φ := (T.tensorRestrictInv w M U').comp (T.tensorRestrictTo w M U'))
    (ψ := AddMonoidHom.id _) fun W t m => by
      refine (congrArg (T.tensorRestrictInv w M U') (T.tensorRestrictTo_tmul w M U' W t m)).trans
        ((T.tensorRestrictInv_tmul w M U' (nhdsImage w U' W) t m).trans ?_)
      have e : (Opens.map V.inclusion').obj ((openImage V).obj W.1) ≤ W.1 := fun y hy => by
        obtain ⟨z, hz, hzy⟩ := hy
        exact V.isOpenEmbedding.injective hzy ▸ hz
      exact (congrArg (T.restrictTmul w M (nhdsTrace w U' (nhdsImage w U' W)) t)
        (M.congr_map_apply (Subsingleton.elim _ ((openImage V).map (homOfLE e)).op) m)).trans
        (T.restrictTmul_map w M W (nhdsTrace w U' (nhdsImage w U' W)) (homOfLE e) t m)) x

lemma tensorRestrictTo_inv (x : T.TensorObj M ((openImage U).obj U')) :
    T.tensorRestrictTo w M U' (T.tensorRestrictInv w M U' x) = x :=
  DFunLike.congr_fun (T.tensor_ext
    (φ := (T.tensorRestrictTo w M U').comp (T.tensorRestrictInv w M U'))
    (ψ := AddMonoidHom.id _) fun W t m =>
      (congrArg (T.tensorRestrictTo w M U') (T.tensorRestrictInv_tmul w M U' W t m)).trans
        ((T.tensorRestrictTo_tmul w M U' _ t _).trans
          (T.tmul_map W (V' := nhdsImage w U' (nhdsTrace w U' W))
            (homOfLE (openImage_obj_map_le V W.1)) t m))) x

lemma tensorRestrictTo_smul (s : (restrictRing U S).obj (op U'))
    (x : (T.restrictOpen w).TensorObj ((restrictPresheaf V R).obj M) U') :
    T.tensorRestrictTo w M U' (s • x) =
      (s : S.obj (op ((openImage U).obj U'))) • T.tensorRestrictTo w M U' x :=
  DFunLike.congr_fun (T.restrictTmul_ext w
    (φ := (T.tensorRestrictTo w M U').comp (DistribSMul.toAddMonoidHom _ s))
    (ψ := (DistribSMul.toAddMonoidHom _ (s : S.obj (op ((openImage U).obj U')))).comp
      (T.tensorRestrictTo w M U')) fun W t m =>
      (congrArg (T.tensorRestrictTo w M U') (T.smul_restrictTmul w M W s t m).symm).trans
        ((T.tensorRestrictTo_tmul w M U' W _ m).trans
          ((T.smul_tmul (nhdsImage w U' W) _ t m).symm.trans
            (congrArg (fun y => (s : S.obj (op ((openImage U).obj U'))) • y)
              (T.tensorRestrictTo_tmul w M U' W t m).symm)))) x

/-- The comparison is bijective. -/
def tensorRestrictEquiv :
    ((T.restrictOpen w).tensorObj ((restrictPresheaf V R).obj M)).obj (op U') ≃ₗ[
      (restrictRing U S).obj (op U')]
      ((restrictPresheaf U S).obj (T.tensorObj M)).obj (op U') where
  toFun := T.tensorRestrictTo w M U'
  invFun := T.tensorRestrictInv w M U'
  left_inv := T.tensorRestrictInv_to w M U'
  right_inv := T.tensorRestrictTo_inv w M U'
  map_add' x y := map_add (T.tensorRestrictTo w M U') x y
  map_smul' s x := T.tensorRestrictTo_smul w M U' s x

lemma tensorRestrictTo_restrict {U₁ U₂ : Opens ((Opens.toTopCat X).obj U)} (i : U₂ ⟶ U₁)
    (x : (T.restrictOpen w).TensorObj ((restrictPresheaf V R).obj M) U₁) :
    T.tensorRestrictTo w M U₂ ((T.restrictOpen w).restrict i x) =
      T.restrict ((openImage U).map i) (T.tensorRestrictTo w M U₁ x) :=
  DFunLike.congr_fun (T.restrictTmul_ext w
    (φ := (T.tensorRestrictTo w M U₂).comp ((T.restrictOpen w).restrict i).toAddMonoidHom)
    (ψ := (T.restrict ((openImage U).map i)).toAddMonoidHom.comp (T.tensorRestrictTo w M U₁))
    fun W t m =>
      (congrArg (T.tensorRestrictTo w M U₂)
        ((T.restrictOpen w).restrict_tmul (M := (restrictPresheaf V R).obj M) i W t m)).trans
        ((T.tensorRestrictTo_tmul w M U₂ (nhdsMap i W) (T.res ((openImage U).map i) t) m).trans
          ((T.restrict_tmul ((openImage U).map i) (nhdsImage w U₁ W) t m).symm.trans
            (congrArg (T.restrict ((openImage U).map i))
              (T.tensorRestrictTo_tmul w M U₁ W t m).symm)))) x

lemma tensorRestrictTo_map {M N : PresheafOfModules.{u} R} (φ : M ⟶ N)
    (x : (T.restrictOpen w).TensorObj ((restrictPresheaf V R).obj M) U') :
    T.tensorRestrictTo w N U'
        ((T.restrictOpen w).tensorMapApp ((restrictPresheaf V R).map φ) U' x) =
      T.tensorMapApp φ ((openImage U).obj U') (T.tensorRestrictTo w M U' x) :=
  DFunLike.congr_fun (T.restrictTmul_ext w
    (φ := (T.tensorRestrictTo w N U').comp
      ((T.restrictOpen w).tensorMapApp ((restrictPresheaf V R).map φ) U').toAddMonoidHom)
    (ψ := (T.tensorMapApp φ ((openImage U).obj U')).toAddMonoidHom.comp
      (T.tensorRestrictTo w M U')) fun W t m =>
      (congrArg (T.tensorRestrictTo w N U')
        ((T.restrictOpen w).tensorMapApp_tmul ((restrictPresheaf V R).map φ) W t m)).trans
        ((T.tensorRestrictTo_tmul w N U' W t (φ.app _ m)).trans
          ((T.tensorMapApp_tmul φ (nhdsImage w U' W) t m).symm.trans
            (congrArg (T.tensorMapApp φ ((openImage U).obj U'))
              (T.tensorRestrictTo_tmul w M U' W t m).symm)))) x

/-- Tensor product commutes with restriction, on presheaves. -/
def tensorRestrictIso :
    restrictPresheaf V R ⋙ (T.restrictOpen w).tensor ≅ T.tensor ⋙ restrictPresheaf U S :=
  NatIso.ofComponents
    (fun M => PresheafOfModules.isoMk (fun U' => (T.tensorRestrictEquiv w M U'.unop).toModuleIso)
      fun _ _ i => ModuleCat.hom_ext (LinearMap.ext fun x =>
        T.tensorRestrictTo_restrict w M i.unop x))
    fun {_ _} φ => (PresheafOfModules.toPresheaf _).map_injective <| NatTrans.ext <|
      funext fun U' => AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x =>
        T.tensorRestrictTo_map w U'.unop φ x)

end RelativeBimodule

namespace RelativeBimodule

variable {f : X ⟶ Y} {U : Opens X} {V : Opens Y}
  {g : (Opens.toTopCat X).obj U ⟶ (Opens.toTopCat Y).obj V}
  {S : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  (T : RelativeBimodule f S.obj R.obj) (w : g ≫ V.inclusion' = U.inclusion' ≫ f)

/-- The restriction of a bimodule over sheaves of rings. -/
abbrev restrictSheafOpen :
    RelativeBimodule g (restrictSheafRing U S).obj (restrictSheafRing V R).obj :=
  T.restrictOpen w

/-- Two squares of functors with a common side, put together. -/
abbrev pasteSquares {C₁ C₂ C₃ D₁ D₂ D₃ : Type*} [Category* C₁] [Category* C₂] [Category* C₃]
    [Category* D₁] [Category* D₂] [Category* D₃] {F₁ : C₁ ⥤ C₂} {F₂ : C₂ ⥤ C₃} {G₁ : D₁ ⥤ D₂}
    {G₂ : D₂ ⥤ D₃} {P₁ : C₁ ⥤ D₁} {P₂ : C₂ ⥤ D₂} {P₃ : C₃ ⥤ D₃} (a : P₁ ⋙ G₁ ≅ F₁ ⋙ P₂)
    (b : P₂ ⋙ G₂ ≅ F₂ ⋙ P₃) : P₁ ⋙ G₁ ⋙ G₂ ≅ (F₁ ⋙ F₂) ⋙ P₃ :=
  Functor.isoWhiskerRight a G₂ ≪≫ Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft F₁ b ≪≫
    (Functor.associator _ _ _).symm

/-- Tensor product followed by sheafification commutes with restriction. -/
def sheafTensorRestrictIso :
    restrictSheafPresheaf V R ⋙ (T.restrictSheafOpen w).sheafTensor ≅
      T.sheafTensor ⋙ restrictModules U S :=
  pasteSquares (T.tensorRestrictIso w) (sheafificationRestrictIso U S)

end RelativeBimodule

end ClassicalLanglands
