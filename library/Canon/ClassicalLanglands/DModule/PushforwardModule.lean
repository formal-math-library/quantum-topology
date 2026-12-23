import Canon.ClassicalLanglands.DModule.DirectImage
import Canon.ClassicalLanglands.DModule.Linear
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.Augmentation

/-!
# The pushforward of D-modules along a closed immersion

For a map `f : X ⟶ Y` of smooth schemes over a field of characteristic zero the functor
`M ↦ f_•(D_{Y←X} ⊗_{D_X} M)` of sheaves of left D-modules, without derived functors. For a closed
immersion, and more generally for an affine immersion, it is exact and is the direct image.

## Main definitions

* `ClassicalLanglands.pushforwardDModule`: the functor, additive and linear over the field.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry

namespace ClassicalLanglands

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] (f : X ⟶ Y)

attribute [local instance] sectionsAlgebra

/-- A constant as a section of `f⁻¹D_Y`. -/
def constantGerms (c : k) (U : X.left.Opens) :
    (inverseImageRing f.left.base (differentialOperatorSheaf Y).obj).obj.obj (op U) :=
  toGerms (f := f.left.base) (V := (⊤ : Opens Y.left)) (fun _ _ => trivial)
    (constantOperator Y (op ⊤) c)

omit [CharZero k] [Smooth X.hom] [Smooth Y.hom] in
theorem toGerms_constantOperator {U : X.left.Opens} {V : Y.left.Opens} (h : U ≤ f.left ⁻¹ᵁ V)
    (c : k) :
    toGerms (f := f.left.base) (P := (differentialOperatorSheaf Y).obj) h
      (constantOperator Y (op V) c) = constantGerms f c U :=
  Subtype.ext (funext fun x => by
    change germHom (differentialOperatorSheaf Y).obj (f.left.base x.1) (h x.2)
      (constantOperator Y (op V) c) = _
    rw [← map_constantOperator (homOfLE (le_top : V ≤ ⊤)).op c]
    exact TopCat.Presheaf.germ_res_apply' _ _ _ _ _)

omit [CharZero k] [Smooth X.hom] [Smooth Y.hom] in
/-- The constants are central in `f⁻¹D_Y`. -/
theorem constantGerms_comm (c : k) {U : X.left.Opens}
    (s : (inverseImageRing f.left.base (differentialOperatorSheaf Y).obj).obj.obj (op U)) :
    constantGerms f c U * s = s * constantGerms f c U :=
  Subtype.ext (funext fun x => by
    obtain ⟨W, V, r, hxW, hU, hV, he⟩ := s.2 x.1 x.2
    have hc := congrArg (fun t : germSubring f.left.base (differentialOperatorSheaf Y).obj W =>
      t.1 ⟨x.1, hxW⟩) (toGerms_constantOperator f hV c)
    change (constantGerms f c U).1 x * s.1 x = s.1 x * (constantGerms f c U).1 x
    rw [show s.1 x = _ from he x.1 hxW,
      show (constantGerms f c U).1 x = germHom (differentialOperatorSheaf Y).obj (f.left.base x.1)
        (hV hxW) (constantOperator Y (op V) c) from hc.symm, ← map_mul, ← map_mul,
      constantOperator_comm])

/-- Multiplication by a constant on a presheaf of `f⁻¹D_Y`-modules. -/
def constantScale (c : k)
    (N : PresheafOfModules.{u} (inverseImageRing f.left.base (differentialOperatorSheaf Y).obj).obj) :
    N ⟶ N :=
  PresheafOfModules.homMk
    { app := fun U => AddCommGrpCat.ofHom
        (DistribSMul.toAddMonoidHom (N.obj U) (constantGerms f c U.unop))
      naturality := fun U V i => AddCommGrpCat.hom_ext (AddMonoidHom.ext fun (s : N.obj U) =>
        (PresheafOfModules.map_smul N i (constantGerms f c U.unop) s).symm) }
    fun U r (s : N.obj U) => by
      change constantGerms f c U.unop • r • s = r • constantGerms f c U.unop • s
      exact (mul_smul _ _ _).symm.trans ((congrArg (· • s) (constantGerms_comm f c r)).trans
        (mul_smul _ _ _))

/-- The right action on the transfer bimodule is the right action on operators of forms. -/
theorem transferBimoduleLeft_act {U V : TopologicalSpace.Opens X.left.toTopCat}
    (h : U ≤ (Opens.map (𝟙 X.left.toTopCat)).obj V)
    (Q : (differentialOperatorSheaf X).obj.obj (op V))
    (φ : (formRelativeAction f).toPresheafOfModules.obj (op U)) :
    (transferBimoduleLeft f).act (V := V) h (MulOpposite.op Q) φ =
      (formRightAction f (V := V) h (MulOpposite.op Q)
        (φ : (formRelativeAction f).carrier.obj (op U)) :
          (formRelativeAction f).carrier.obj (op U)) := by
  unfold transferBimoduleLeft
  rfl

/-- A constant acts on operators of forms from the right as on the left. -/
theorem formRightAction_constant {U V : TopologicalSpace.Opens X.left.toTopCat}
    (h : U ≤ (Opens.map (𝟙 X.left.toTopCat)).obj V) (c : k)
    (φ : (formSetting f).operators U) :
    formPostcompose f (transposeOn (U := U) (V := V) h
        (algebraMap k (differentialOperatorsOn X V) c)) φ =
      formPrecompose f (V₀ := ⊤) (fun _ _ => trivial)
        (algebraMap k (differentialOperatorsOn Y ⊤) c) φ := by
  refine OperatorSetting.operators_ext fun p η => ?_
  have hX : (transpose X V (algebraMap k (differentialOperatorsOn X V) c)).unop.1
      ⟨p.1.2, p.2.1.trans h⟩ = algebraMap k _ c := by
    rw [AlgHom.commutes]
    rfl
  have hY : (transpose Y ⊤ (algebraMap k (differentialOperatorsOn Y ⊤) c)).unop.1
        ⟨p.1.1 ⊓ ⊤, inf_le_right⟩ = algebraMap k _ c := by
    rw [AlgHom.commutes]
    rfl
  let η' : (formSetting f).M (p.1.1 ⊓ ⊤) := (formSetting f).resM inf_le_left η
  have hs : φ.1 (OperatorSetting.shrink (V₀ := ⊤) (fun _ _ => trivial) p) η' = φ.1 p η :=
    OperatorSetting.apply_shrink (V₀ := ⊤) φ (fun _ _ => trivial) p η (fun _ => rfl)
  refine Eq.trans (LinearMap.congr_fun hX (φ.1 p η)) (Eq.symm ?_)
  exact (congrArg (φ.1 (OperatorSetting.shrink (V₀ := ⊤) (fun _ _ => trivial) p))
    (LinearMap.congr_fun hY η')).trans
      (((φ.1 (OperatorSetting.shrink (V₀ := ⊤) (fun _ _ => trivial) p)).map_smul c η').trans
        (congrArg (fun t => c • t) hs))

omit [CharZero k] [Smooth X.hom] [Smooth Y.hom] in
/-- Germs act on the modules of a relative action by its action of germs. -/
theorem smul_eq_smul {A B : TopCat.{u}} {g : A ⟶ B} {P : (Opens B)ᵒᵖ ⥤ RingCat.{u}}
    (T : RelativeAction g P) {U : Opens A} (r : (inverseImageRing g P).obj.obj (op U))
    (t : T.toPresheafOfModules.obj (op U)) :
    r • t = (T.smul r (t : T.carrier.obj (op U)) : T.carrier.obj (op U)) :=
  rfl

/-- The left action of a section on operators of forms. -/
theorem formRelativeAction_act {U : TopologicalSpace.Opens X.left.toTopCat}
    {V : TopologicalSpace.Opens Y.left.toTopCat} (h : U ≤ (Opens.map f.left.base).obj V)
    (r : differentialOperatorsOn Y V) (φ : (formSetting f).operators U) :
    (formRelativeAction f).act (V := V) h r φ = formPrecompose f (V₀ := V) h r φ := by
  unfold formRelativeAction
  rfl

/-- The right action of an operator on operators of forms is composition with its transpose. -/
theorem formRightAction_apply {U V : TopologicalSpace.Opens X.left.toTopCat}
    (h : U ≤ (Opens.map (𝟙 X.left.toTopCat)).obj V)
    (Q : ((differentialOperatorSheaf X).obj.obj (op V))ᵐᵒᵖ)
    (φ : (formRelativeAction f).carrier.obj (op U)) :
    formRightAction f (V := V) h Q φ = formPostcompose f (transposeOn h Q.unop) φ := by
  unfold formRightAction
  rfl

/-- The two constants act alike on the transfer bimodule. -/
theorem transferAct_constantOperator {U V : TopologicalSpace.Opens X.left.toTopCat}
    (h : U ≤ (Opens.map (𝟙 X.left.toTopCat)).obj V) (c : k)
    (φ : (formRelativeAction f).toPresheafOfModules.obj (op U)) :
    (transferBimoduleLeft f).act (V := V) h (MulOpposite.op (constantOperator X (op V) c)) φ =
      constantGerms f c U • φ := by
  refine Eq.trans ?_ ((smul_eq_smul (formRelativeAction f) (constantGerms f c U) φ).trans
    ((formRelativeAction f).smul_toGerms (V := (⊤ : Opens Y.left)) (fun _ _ => trivial)
      (algebraMap k (differentialOperatorsOn Y ⊤) c) φ)).symm
  refine (transferBimoduleLeft_act f h _ φ).trans ?_
  refine Eq.trans ?_ (formRelativeAction_act f _ _ _).symm
  refine (formRightAction_apply f h _ φ).trans ?_
  rw [MulOpposite.unop_op,
    show constantOperator X (op V) c = algebraMap k (differentialOperatorsOn X V) c from rfl]
  apply formRightAction_constant

/-- On `D_{Y←X} ⊗ M` a constant times a map of D-modules is the map followed by the constant. -/
theorem tensorMap_constantSmul {M N : SheafOfModules.{u} (differentialOperatorSheaf X)} (c : k)
    (g : M ⟶ N) :
    (transferBimoduleLeft f).tensorMap (c • g).val =
      (transferBimoduleLeft f).tensorMap g.val ≫
        constantScale f c ((transferBimoduleLeft f).tensorObj N.val) :=
  (PresheafOfModules.toPresheaf _).map_injective <| NatTrans.ext <| funext fun U =>
    AddCommGrpCat.hom_ext ((transferBimoduleLeft f).tensor_ext fun V t m => by
      change (transferBimoduleLeft f).tensorMapApp (c • g).val U.unop
          ((transferBimoduleLeft f).tmul V t m) =
        constantGerms f c U.unop • (transferBimoduleLeft f).tensorMapApp g.val U.unop
          ((transferBimoduleLeft f).tmul V t m)
      rw [RelativeBimodule.tensorMapApp_tmul, RelativeBimodule.tensorMapApp_tmul]
      refine ((transferBimoduleLeft f).act_tmul V (constantOperator X (op V.1) c) t _).symm.trans ?_
      refine (congrArg (fun t' => (transferBimoduleLeft f).tmul V t' _)
        (transferAct_constantOperator f V.2 c t)).trans ?_
      exact ((transferBimoduleLeft f).smul_tmul V (constantGerms f c U.unop) t _).symm)

omit [CharZero k] [Smooth X.hom] [Smooth Y.hom] in
/-- Sheafification commutes with the multiplication by a constant. -/
theorem sheafification_map_constantScale (c : k)
    (N : PresheafOfModules.{u} (inverseImageRing f.left.base (differentialOperatorSheaf Y).obj).obj) :
    ((PresheafOfModules.sheafification
      (𝟙 (inverseImageRing f.left.base (differentialOperatorSheaf Y).obj).obj)).map
        (constantScale f c N)).val =
      constantScale f c ((PresheafOfModules.sheafification
        (𝟙 (inverseImageRing f.left.base (differentialOperatorSheaf Y).obj).obj)).obj N).val := by
  let adj := PresheafOfModules.sheafificationAdjunction.{u}
    (𝟙 (inverseImageRing f.left.base (differentialOperatorSheaf Y).obj).obj)
  let B := (PresheafOfModules.sheafification
    (𝟙 (inverseImageRing f.left.base (differentialOperatorSheaf Y).obj).obj)).obj N
  refine congrArg SheafOfModules.Hom.val (a₂ := (⟨constantScale f c B.val⟩ : B ⟶ B)) ?_
  apply (adj.homEquiv N B).injective
  rw [adj.homEquiv_unit, adj.homEquiv_unit]
  refine (adj.unit.naturality (constantScale f c N)).symm.trans ?_
  refine (PresheafOfModules.toPresheaf _).map_injective <| NatTrans.ext <| funext fun U =>
    AddCommGrpCat.hom_ext (AddMonoidHom.ext fun (s : N.obj U) => ?_)
  exact ((adj.unit.app N).app U).hom.map_smul _ s

/-- The pushforward `f_•(D_{Y←X} ⊗_{D_X} M)` of sheaves of left D-modules along a map of smooth
schemes, underived.  The schemes are smooth over any field of characteristic zero and need neither
be separated nor of finite type; a standard treatment has smooth varieties over the complex numbers.

Original citation: Hotta, Takeuchi, Tanisaki, D-Modules, Perverse Sheaves, and Representation Theory.
See more: Mustaţă, D-modules and singularities, Section 6.1; Schapira, An introduction to D-modules,
Definition 2.2.4; Chen, Geometric Representation Theory I, Lecture 11, Construction 6.1
Convention: it is the direct image in degree zero for affine immersions, in particular closed ones, where it is exact; for other maps it is only the underived composite, a stated default. -/
def pushforwardDModule :
    SheafOfModules.{u} (differentialOperatorSheaf X) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf Y) :=
  (transferBimoduleLeft f).sheafTensorOnSheaves ⋙ pushforwardModules f

instance : (pushforwardDModule f).Additive := by
  have : (transferBimoduleLeft f).sheafTensorOnSheaves.Additive := inferInstance
  have : (pushforwardModules f).Additive := inferInstance
  unfold pushforwardDModule
  infer_instance

instance : (pushforwardDModule f).Linear k where
  map_smul {M N} g c := by
    apply SheafOfModules.hom_ext
    refine PresheafOfModules.hom_ext fun V => ModuleCat.hom_ext (LinearMap.ext fun s => ?_)
    have key : ((transferBimoduleLeft f).sheafTensorOnSheaves.map (c • g)).val =
        ((transferBimoduleLeft f).sheafTensorOnSheaves.map g).val ≫
          constantScale f c ((transferBimoduleLeft f).sheafTensorOnSheaves.obj N).val := by
      refine (congrArg (fun q => ((PresheafOfModules.sheafification (𝟙 _)).map q).val)
        (tensorMap_constantSmul f c g)).trans ?_
      rw [Functor.map_comp]
      exact congrArg (((PresheafOfModules.sheafification (𝟙 _)).map
        ((transferBimoduleLeft f).tensorMap g.val)).val ≫ ·)
          (sheafification_map_constantScale f c _)
    refine (congrArg (fun q => (q.app (op ((Opens.map f.left.base).obj V.unop))).hom s) key).trans ?_
    let y : ((transferBimoduleLeft f).sheafTensorOnSheaves.obj N).val.obj
        (op ((Opens.map f.left.base).obj V.unop)) :=
      (((transferBimoduleLeft f).sheafTensorOnSheaves.map g).val.app _).hom s
    exact congrArg
      (fun a : (inverseImageRing f.left.base (differentialOperatorSheaf Y).obj).obj.obj
        (op ((Opens.map f.left.base).obj V.unop)) => a • y)
      (toGerms_constantOperator f le_rfl c).symm

end ClassicalLanglands

end
