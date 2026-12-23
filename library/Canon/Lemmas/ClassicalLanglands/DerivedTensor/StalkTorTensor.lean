import Canon.Algebra.MonoidAlgebra.GroupRing
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.StalkTorModule
import Canon.Lemmas.LanglandsStatement.ExtensionByZero.StalkExact
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.Topology.Sheaves.Sheafify

/-!
# The stalks of a tensor product with a relative bimodule

For a bimodule `T` along `f : X ⟶ Y` and a point `x`, the stalk of `R` at `f x` acts from the
right on the stalk of `T` at `x`, and the stalk at `x` of `T ⊗_{f⁻¹R} f⁻¹M` is the balanced tensor
product of the stalk of `T` with the stalk of `M` at `f x`, naturally in `M`. This tensor product
is left adjoint to the group of homomorphisms out of the stalk of `T`.

## Main results

* `ClassicalLanglands.RelativeBimodule.stalkTensor`, `ClassicalLanglands.RelativeBimodule.stalkTensorAdjunction`.
* `ClassicalLanglands.RelativeBimodule.stalkTensorIso`, and `sheafTensorStalkIso` after
  sheafification.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite
open TensorProduct

universe u

namespace ClassicalLanglands.RelativeBimodule

open DerivedTensor (ringStalk ringGerm stalkObj moduleGerm moduleStalk stalkDesc)

variable {X Y : TopCat.{u}} {f : X ⟶ Y} {S : (Opens X)ᵒᵖ ⥤ RingCat.{u}}
  {R : (Opens Y)ᵒᵖ ⥤ RingCat.{u}} (T : RelativeBimodule f S R) {x : X}

/-- The stalk of the bimodule, with the right action of the stalk of `R` at the image point. -/
def RightStalk (T : RelativeBimodule f S R) (x : X) : Type u :=
  ↑(TopCat.Presheaf.stalk T.carrier.presheaf x)

instance : AddCommGroup (T.RightStalk x) :=
  inferInstanceAs (AddCommGroup ↑(TopCat.Presheaf.stalk T.carrier.presheaf x))

/-- The germ of a section of the bimodule. -/
def rightGerm (U : Opens X) (x : X) (hx : x ∈ U) : T.carrier.obj (op U) →+ T.RightStalk x :=
  (TopCat.Presheaf.germ T.carrier.presheaf U x hx).hom

lemma rightGerm_res {U U' : Opens X} (i : U' ⟶ U) (hx : x ∈ U') (t : T.carrier.obj (op U)) :
    T.rightGerm U' x hx (T.res i t) = T.rightGerm U x (i.le hx) t :=
  TopCat.Presheaf.germ_res_apply T.carrier.presheaf i x hx t

lemma exists_rightGerm_eq (z : T.RightStalk x) :
    ∃ (U : Opens X) (hx : x ∈ U) (t : T.carrier.obj (op U)), T.rightGerm U x hx t = z :=
  TopCat.Presheaf.exists_germ_eq T.carrier.presheaf z

lemma rightStalk_ext {A : Type*} [AddCommGroup A] {φ ψ : T.RightStalk x →+ A}
    (h : ∀ (U : Opens X) (hx : x ∈ U) (t : T.carrier.obj (op U)),
      φ (T.rightGerm U x hx t) = ψ (T.rightGerm U x hx t)) : φ = ψ :=
  DerivedTensor.stalk_addHom_ext h

/-- The action of one section, from `T(U)` to the stalk. -/
def actGerm {V : Opens Y} (hV : f x ∈ V) (r : R.obj (op V)) (U : Opens X) (hx : x ∈ U) :
    T.carrier.obj (op U) →+ T.RightStalk x :=
  (T.rightGerm (U ⊓ (Opens.map f).obj V) x ⟨hx, hV⟩).comp
    ((T.act (inf_le_right : U ⊓ (Opens.map f).obj V ≤ (Opens.map f).obj V)
      (MulOpposite.op r)).toAddMonoidHom.comp (T.res (homOfLE inf_le_left)))

/-- The germ of `t r` does not depend on the open it is formed on. -/
lemma actGerm_eq {V : Opens Y} (hV : f x ∈ V) (r : R.obj (op V)) {U W : Opens X} (i : W ⟶ U)
    (hW : W ≤ (Opens.map f).obj V) (hx : x ∈ W) (t : T.carrier.obj (op U)) :
    T.actGerm hV r U (i.le hx) t =
      T.rightGerm W x hx (T.act hW (MulOpposite.op r) (T.res i t)) := by
  have h : W ≤ U ⊓ (Opens.map f).obj V := le_inf i.le hW
  refine (T.rightGerm_res (homOfLE h) hx _).symm.trans (congrArg (T.rightGerm W x hx) ?_)
  refine (T.res_act (homOfLE h) inf_le_right r _).trans ?_
  rw [← T.res_comp]
  rfl

/-- The endomorphism of the stalk given by one section. -/
def actEndo {V : Opens Y} (hV : f x ∈ V) (r : R.obj (op V)) : AddMonoid.End (T.RightStalk x) :=
  stalkDesc (P := T.carrier.presheaf) (T.actGerm hV r) fun U U' hx hx' h t => by
    let W : Opens X := U' ⊓ (Opens.map f).obj V
    refine (T.actGerm_eq hV r (homOfLE (inf_le_left : W ≤ U')) inf_le_right ⟨hx', hV⟩ _).trans ?_
    refine Eq.trans ?_ (T.actGerm_eq hV r (homOfLE ((inf_le_left : W ≤ U').trans h)) inf_le_right
      ⟨hx', hV⟩ t).symm
    exact congrArg (fun z => T.rightGerm W x ⟨hx', hV⟩ (T.act inf_le_right (MulOpposite.op r) z))
      (T.res_comp _ _ t).symm

lemma actEndo_germ {V : Opens Y} (hV : f x ∈ V) (r : R.obj (op V)) {U W : Opens X} (i : W ⟶ U)
    (hW : W ≤ (Opens.map f).obj V) (hx : x ∈ W) (t : T.carrier.obj (op U)) :
    T.actEndo hV r (T.rightGerm U x (i.le hx) t) =
      T.rightGerm W x hx (T.act hW (MulOpposite.op r) (T.res i t)) :=
  (DerivedTensor.stalkDesc_germ (P := T.carrier.presheaf) _ _ U _ t).trans
    (T.actGerm_eq hV r i hW hx t)

lemma actEndo_germ_self {V : Opens Y} (hV : f x ∈ V) (r : R.obj (op V)) {U : Opens X}
    (hU : U ≤ (Opens.map f).obj V) (hx : x ∈ U) (t : T.carrier.obj (op U)) :
    T.actEndo hV r (T.rightGerm U x hx t) =
      T.rightGerm U x hx (T.act hU (MulOpposite.op r) t) := by
  refine (T.actEndo_germ hV r (𝟙 U) hU hx t).trans ?_
  rw [T.res_id]

/-- Two endomorphisms of the stalk agree if they do on the germs over opens mapping into `V`. -/
lemma endo_ext {V : Opens Y} (hV : f x ∈ V) {φ ψ : AddMonoid.End (T.RightStalk x)}
    (h : ∀ (U : Opens X) (_ : U ≤ (Opens.map f).obj V) (hx : x ∈ U) (t : T.carrier.obj (op U)),
      φ (T.rightGerm U x hx t) = ψ (T.rightGerm U x hx t)) : φ = ψ :=
  T.rightStalk_ext fun U hx t => by
    let W : Opens X := U ⊓ (Opens.map f).obj V
    rw [← T.rightGerm_res (homOfLE (inf_le_left : W ≤ U)) (show x ∈ W from ⟨hx, hV⟩) t]
    exact h W inf_le_right ⟨hx, hV⟩ _

/-- The sections near `f x` acting on the stalk. -/
def sectionAction (V : Opens Y) (hV : f x ∈ V) :
    R.obj (op V) →+* (AddMonoid.End (T.RightStalk x))ᵐᵒᵖ where
  toFun r := MulOpposite.op (T.actEndo hV r)
  map_one' := congrArg MulOpposite.op (T.endo_ext hV fun U hU hx t => by
    rw [T.actEndo_germ_self hV 1 hU hx t, MulOpposite.op_one, map_one]
    rfl)
  map_mul' r r' := (congrArg MulOpposite.op (T.endo_ext hV fun U hU hx t => by
    change T.actEndo hV (r * r') _ = T.actEndo hV r' (T.actEndo hV r _)
    rw [T.actEndo_germ_self hV _ hU hx t, T.actEndo_germ_self hV r hU hx t,
      T.actEndo_germ_self hV r' hU hx, MulOpposite.op_mul, map_mul]
    rfl)).trans (MulOpposite.op_mul _ _)
  map_zero' := congrArg MulOpposite.op (T.endo_ext hV fun U hU hx t => by
    rw [T.actEndo_germ_self hV 0 hU hx t, MulOpposite.op_zero, map_zero, LinearMap.zero_apply,
      map_zero]
    rfl)
  map_add' r r' := (congrArg MulOpposite.op (T.endo_ext hV fun U hU hx t => by
    change T.actEndo hV (r + r') _ = T.actEndo hV r _ + T.actEndo hV r' _
    rw [T.actEndo_germ_self hV _ hU hx t, T.actEndo_germ_self hV r hU hx t,
      T.actEndo_germ_self hV r' hU hx t, MulOpposite.op_add, map_add, LinearMap.add_apply,
      map_add])).trans (MulOpposite.op_add _ _)

/-- The stalk of `R` acting on the stalk of the bimodule. -/
def stalkAction (x : X) : ringStalk R (f x) →+* (AddMonoid.End (T.RightStalk x))ᵐᵒᵖ :=
  (colimit.desc ((OpenNhds.inclusion (f x)).op ⋙ R)
    { pt := RingCat.of (AddMonoid.End (T.RightStalk x))ᵐᵒᵖ
      ι :=
        { app := fun V => RingCat.ofHom (T.sectionAction V.unop.1 V.unop.2)
          naturality := fun V V' i => RingCat.hom_ext (RingHom.ext fun r =>
            congrArg MulOpposite.op (T.endo_ext V'.unop.2 fun U hU hx t => by
              let j : V'.unop.1 ⟶ V.unop.1 := (OpenNhds.inclusion (f x)).map i.unop
              change T.actEndo V'.unop.2 ((R.map j.op).hom r) _ = T.actEndo V.unop.2 r _
              refine (T.actEndo_germ_self _ _ hU hx t).trans (Eq.trans ?_ (T.actEndo_germ_self
                (V := V.unop.1) V.unop.2 r (hU.trans ((Opens.map f).map j).le) hx t).symm)
              exact congrArg (T.rightGerm U x hx) (T.act_map_right j hU r t))) } }).hom

lemma stalkAction_germ (V : Opens Y) (hV : f x ∈ V) (r : R.obj (op V)) :
    T.stalkAction x (ringGerm R (f x) V hV r) = MulOpposite.op (T.actEndo hV r) := by
  unfold stalkAction DerivedTensor.ringGerm TopCat.Presheaf.germ
  exact ConcreteCategory.congr_hom
    (colimit.ι_desc (F := (OpenNhds.inclusion (f x)).op ⋙ R) _ (op ⟨V, hV⟩)) r

instance rightStalkModule : Module (ringStalk R (f x))ᵐᵒᵖ (T.RightStalk x) :=
  Module.compHom _ ((RingEquiv.opOp (AddMonoid.End (T.RightStalk x))).symm.toRingHom.comp
    (RingHom.op (T.stalkAction x)))

lemma op_ringGerm_smul {V : Opens Y} (hV : f x ∈ V) (r : R.obj (op V)) {U : Opens X}
    (hU : U ≤ (Opens.map f).obj V) (hx : x ∈ U) (t : T.carrier.obj (op U)) :
    MulOpposite.op (ringGerm R (f x) V hV r) • T.rightGerm U x hx t =
      T.rightGerm U x hx (T.act hU (MulOpposite.op r) t) := by
  change (T.stalkAction x (ringGerm R (f x) V hV r)).unop (T.rightGerm U x hx t) = _
  rw [T.stalkAction_germ]
  exact T.actEndo_germ_self hV r hU hx t

section Functor

variable (x) in
/-- The balanced tensor product with the stalk. -/
abbrev StalkTensorObj (N : Type u) [AddCommGroup N] [Module (ringStalk R (f x)) N] : Type u :=
  BalancedTensorProduct (ringStalk R (f x)) (T.RightStalk x) N

/-- The elementary tensor, biadditively. -/
def stalkTmul {N : Type u} [AddCommGroup N] [Module (ringStalk R (f x)) N] :
    T.RightStalk x →+ N →+ T.StalkTensorObj x N :=
  AddMonoidHom.mk'
    (fun t => AddMonoidHom.mk' (fun n => BalancedTensorProduct.tmul _ t n) fun m n => by
      simp [BalancedTensorProduct.tmul, TensorProduct.tmul_add])
    fun t t' => AddMonoidHom.ext fun n => by
      simp [BalancedTensorProduct.tmul, TensorProduct.add_tmul]

variable {N : Type u} [AddCommGroup N] [Module (ringStalk R (f x)) N]

lemma stalkTmul_smul (t : T.RightStalk x) (r : ringStalk R (f x)) (n : N) :
    T.stalkTmul (MulOpposite.op r • t) n = T.stalkTmul t (r • n) :=
  (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨(t, r, n), rfl⟩)

/-- The additive map out of the balanced tensor product given by a balanced pairing. -/
abbrev stalkTensorLift {A : Type u} [AddCommGroup A] (φ : T.RightStalk x →+ N →+ A)
    (hφ : ∀ t (r : ringStalk R (f x)) n, φ (MulOpposite.op r • t) n = φ t (r • n)) :
    T.StalkTensorObj x N →+ A :=
  BalancedTensorProduct.lift φ hφ

lemma stalkTensor_ext {A : Type*} [AddCommGroup A] {φ ψ : T.StalkTensorObj x N →+ A}
    (h : ∀ t n, φ (T.stalkTmul t n) = ψ (T.stalkTmul t n)) : φ = ψ := by
  ext z
  obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ z
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]
  | tmul t n => exact h t n
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]

variable (x) in
/-- `N ↦ T_x ⊗_{R_{f x}} N`. -/
def stalkTensor : ModuleCat.{u} (ringStalk R (f x)) ⥤ AddCommGrpCat.{u} where
  obj N := AddCommGrpCat.of (T.StalkTensorObj x N)
  map {N N'} g := AddCommGrpCat.ofHom (T.stalkTensorLift
    (AddMonoidHom.mk' (fun t => (T.stalkTmul t).comp g.hom.toAddMonoidHom) fun t t' =>
      AddMonoidHom.ext fun n => DFunLike.congr_fun (map_add T.stalkTmul t t') (g.hom n))
    fun t r n => (T.stalkTmul_smul t r (g.hom n)).trans
      (congrArg (T.stalkTmul t) (g.hom.map_smul r n).symm))
  map_id N := AddCommGrpCat.hom_ext (T.stalkTensor_ext fun _ _ => rfl)
  map_comp g g' := AddCommGrpCat.hom_ext (T.stalkTensor_ext fun _ _ => rfl)

lemma stalkTensor_map_tmul {N N' : ModuleCat.{u} (ringStalk R (f x))} (g : N ⟶ N')
    (t : T.RightStalk x) (n : N) :
    (T.stalkTensor x).map g (T.stalkTmul t n) = T.stalkTmul t (g.hom n) :=
  rfl

/-- A scalar acts on homomorphisms out of the stalk by the right action. -/
def homAction (x : X) (A : Type u) [AddCommGroup A] :
    ringStalk R (f x) →+* AddMonoid.End (T.RightStalk x →+ A) where
  toFun r := AddMonoidHom.mk' (fun φ => φ.comp (DistribSMul.toAddMonoidHom _ (MulOpposite.op r)))
    fun φ ψ => rfl
  map_one' := AddMonoidHom.ext fun φ => AddMonoidHom.ext fun t =>
    congrArg φ (one_smul (ringStalk R (f x))ᵐᵒᵖ t)
  map_mul' r r' := AddMonoidHom.ext fun φ => AddMonoidHom.ext fun t =>
    congrArg φ (mul_smul (MulOpposite.op r') (MulOpposite.op r) t)
  map_zero' := AddMonoidHom.ext fun φ => AddMonoidHom.ext fun t =>
    (congrArg φ (zero_smul (ringStalk R (f x))ᵐᵒᵖ t)).trans (map_zero φ)
  map_add' r r' := AddMonoidHom.ext fun φ => AddMonoidHom.ext fun t =>
    (congrArg φ (add_smul (MulOpposite.op r) (MulOpposite.op r') t)).trans (map_add φ _ _)

/-- The group of homomorphisms out of the stalk, as a module over the stalk of `R`. -/
def HomFromStalk (T : RelativeBimodule f S R) (x : X) (A : AddCommGrpCat.{u}) : Type u :=
  T.RightStalk x →+ A

instance (A : AddCommGrpCat.{u}) : AddCommGroup (T.HomFromStalk x A) :=
  inferInstanceAs (AddCommGroup (T.RightStalk x →+ A))

instance (A : AddCommGrpCat.{u}) : Module (ringStalk R (f x)) (T.HomFromStalk x A) :=
  Module.compHom (T.RightStalk x →+ A) (T.homAction x A)

variable (x) in
/-- `A ↦ Hom(T_x, A)`. -/
def stalkHom : AddCommGrpCat.{u} ⥤ ModuleCat.{u} (ringStalk R (f x)) where
  obj A := ModuleCat.of _ (T.HomFromStalk x A)
  map {A B} g := ModuleCat.ofHom (X := T.HomFromStalk x A) (Y := T.HomFromStalk x B)
    { toFun := fun φ => g.hom.comp (show T.RightStalk x →+ A from φ)
      map_add' := fun φ ψ => AddMonoidHom.ext fun t => map_add g.hom
        ((show T.RightStalk x →+ A from φ) t) ((show T.RightStalk x →+ A from ψ) t)
      map_smul' := fun _ _ => rfl }

variable (x) in
/-- The balanced tensor product with the stalk is left adjoint to homomorphisms out of it. -/
def stalkTensorAdjunction : T.stalkTensor x ⊣ T.stalkHom x :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun N A =>
        { toFun := fun φ => ModuleCat.ofHom (X := N) (Y := T.HomFromStalk x A)
            { toFun := fun n => AddMonoidHom.mk' (fun t => φ.hom (T.stalkTmul t n)) fun t t' => by
                rw [map_add, AddMonoidHom.add_apply]
                exact map_add φ.hom _ _
              map_add' := fun n n' => AddMonoidHom.ext fun t =>
                (congrArg φ.hom (map_add (T.stalkTmul t) n n')).trans (map_add φ.hom _ _)
              map_smul' := fun r n => AddMonoidHom.ext fun t =>
                congrArg φ.hom (T.stalkTmul_smul t r n).symm }
          invFun := fun ψ => AddCommGrpCat.ofHom (T.stalkTensorLift
            (AddMonoidHom.flip (AddMonoidHom.mk'
              (fun n : N => (show T.RightStalk x →+ A from ψ.hom n))
              fun n n' => ψ.hom.map_add n n'))
            fun t r n => (DFunLike.congr_fun
              (show (show T.RightStalk x →+ A from ψ.hom (r • n)) =
                T.homAction x A r (show T.RightStalk x →+ A from ψ.hom n) from
                ψ.hom.map_smul r n) t).symm)
          left_inv := fun φ => AddCommGrpCat.hom_ext (T.stalkTensor_ext fun _ _ => rfl)
          right_inv := fun ψ => ModuleCat.hom_ext (LinearMap.ext fun n =>
            AddMonoidHom.ext fun t => rfl) }
      homEquiv_naturality_left_symm := fun g ψ =>
        AddCommGrpCat.hom_ext (T.stalkTensor_ext fun _ _ => rfl)
      homEquiv_naturality_right := fun φ g => ModuleCat.hom_ext (LinearMap.ext fun n =>
        AddMonoidHom.ext fun t => rfl) }

instance : (T.stalkTensor x).IsLeftAdjoint := (T.stalkTensorAdjunction x).isLeftAdjoint

instance : (T.stalkTensor x).Additive where
  map_add {N N' g g'} := AddCommGrpCat.hom_ext (T.stalkTensor_ext fun t n => by
    exact map_add (T.stalkTmul t) (g.hom n) (g'.hom n))

end Functor

section Iso

attribute [local instance] Classical.decEq

/-- The additive map out of `(T ⊗ M)(U)` given by a balanced family of biadditive maps that is
invariant under restriction. -/
def addLift {M : PresheafOfModules.{u} R} {U : Opens X} {A : Type u} [AddCommGroup A]
    (φ : ∀ V : Nhds f U, T.carrier.obj (op U) →+ M.obj (op V.1) →+ A)
    (hR : ∀ V r t m, φ V (T.act V.2 (MulOpposite.op r) t) m = φ V t (r • m))
    (hV : ∀ (V V' : Nhds f U) (j : V'.1 ⟶ V.1) t m, φ V t m = φ V' t (M.map j.op m)) :
    T.TensorObj M U →+ A :=
  let g₀ : ∀ V : Nhds f U, T.carrier.obj (op U) ⊗[ℤ] M.obj (op V.1) →+ A := fun V =>
    TensorProduct.liftAddHom (φ V) fun z t m => by
      rw [map_zsmul, map_zsmul, AddMonoidHom.smul_apply]
  let g : T.TensorGen M U →+ A := DirectSum.toAddMonoid g₀
  have hg : ∀ (V : Nhds f U) t m, g (T.gen M V t m) = φ V t m := fun V t m => by
    change DirectSum.toAddMonoid g₀ (DirectSum.of _ V _) = _
    rw [DirectSum.toAddMonoid_of]
    rfl
  have hs : ∀ (s : S.obj (op U)) (V : Nhds f U) t m,
      s • T.gen M V t m = T.gen M V (s • t) m := fun s V t m => by
    rw [RelativeBimodule.gen, RelativeBimodule.gen, ← map_smul, TensorProduct.smul_tmul']
  have hker : ∀ z ∈ T.tensorRel M U, ∀ s : S.obj (op U), g (s • z) = 0 := fun z hz => by
    induction hz using Submodule.span_induction with
    | mem z hz =>
      intro s
      rcases hz with ⟨V, r, t, m, rfl⟩ | ⟨V, V', j, t, m, rfl⟩
      · rw [smul_sub, hs, hs, map_sub, sub_eq_zero, hg, hg, ← map_smul, hR]
      · rw [smul_sub, map_sub, sub_eq_zero]
        exact (congrArg g (hs s V t m)).trans ((hg V _ m).trans ((hV V V' j _ m).trans
          ((hg V' _ _).symm.trans (congrArg g (hs s V' t _).symm))))
    | zero => intro s; rw [smul_zero, map_zero]
    | add a b _ _ ha hb => intro s; rw [smul_add, map_add, ha, hb, add_zero]
    | smul c a _ ha => intro s; rw [smul_smul, ha]
  QuotientAddGroup.lift (T.tensorRel M U).toAddSubgroup g fun z hz => by simpa using hker z hz 1

lemma addLift_tmul {M : PresheafOfModules.{u} R} {U : Opens X} {A : Type u} [AddCommGroup A]
    (φ : ∀ V : Nhds f U, T.carrier.obj (op U) →+ M.obj (op V.1) →+ A) (hR hV) (V : Nhds f U)
    (t : T.carrier.obj (op U)) (m : M.obj (op V.1)) :
    T.addLift φ hR hV (T.tmul V t m) = φ V t m := by
  refine (DirectSum.toAddMonoid_of
    (β := fun V : Nhds f U => T.carrier.obj (op U) ⊗[ℤ] M.obj (op V.1))
    (fun V => TensorProduct.liftAddHom (φ V) fun z t m => by
      rw [map_zsmul, map_zsmul, AddMonoidHom.smul_apply]) V (t ⊗ₜ[ℤ] m)).trans rfl

variable (M : PresheafOfModules.{u} R)

/-- `t ⊗ m ↦ t_x ⊗ m_{f x}` on the sections over one open. -/
def sectionToStalk (U : Opens X) (hx : x ∈ U) :
    T.TensorObj M U →+ T.StalkTensorObj x (stalkObj M (f x)) :=
  T.addLift
    (fun V => AddMonoidHom.mk'
      (fun t => (T.stalkTmul (T.rightGerm U x hx t)).comp (moduleGerm M V.1 (f x) (V.2 hx)))
      fun t t' => AddMonoidHom.ext fun m => by
        simp only [map_add, AddMonoidHom.add_apply, AddMonoidHom.comp_apply])
    (fun V r t m => by
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.comp_apply]
      refine Eq.trans ?_ (congrArg (T.stalkTmul (T.rightGerm U x hx t))
        (DerivedTensor.moduleGerm_smul (M := M) (show f x ∈ V.1 from V.2 hx) r m)).symm
      refine Eq.trans ?_ (T.stalkTmul_smul _ _ _)
      exact congrArg (fun z => T.stalkTmul z (moduleGerm M V.1 (f x) (V.2 hx) m))
        (T.op_ringGerm_smul (V.2 hx) r V.2 hx t).symm)
    fun V V' j t m => congrArg (T.stalkTmul (T.rightGerm U x hx t))
      (DerivedTensor.moduleGerm_res (M := M) j.le (V'.2 hx) m).symm

lemma sectionToStalk_tmul (U : Opens X) (hx : x ∈ U) (V : Nhds f U) (t : T.carrier.obj (op U))
    (m : M.obj (op V.1)) :
    T.sectionToStalk M U hx (T.tmul V t m) =
      T.stalkTmul (T.rightGerm U x hx t) (moduleGerm M V.1 (f x) (V.2 hx) m) :=
  T.addLift_tmul _ _ _ V t m

variable (x) in
/-- The map from the stalk of `T ⊗ M` to the tensor product of the stalks. -/
def toStalkTensor :
    ↑(TopCat.Presheaf.stalk (T.tensor.obj M).presheaf x) →+
      T.StalkTensorObj x (stalkObj M (f x)) :=
  stalkDesc (P := (T.tensor.obj M).presheaf) (T.sectionToStalk M)
    fun U U' hx hx' h z => DFunLike.congr_fun (T.tensor_ext
      (φ := (T.sectionToStalk M U' hx').comp (T.restrict (M := M) (homOfLE h)).toAddMonoidHom)
      (ψ := T.sectionToStalk M U hx) fun V t m => by
        rw [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, T.restrict_tmul,
          T.sectionToStalk_tmul, T.sectionToStalk_tmul, T.rightGerm_res]) z

/-- The germ in the stalk of `T ⊗ M` of a section. -/
def tensorGerm (U : Opens X) (x : X) (hx : x ∈ U) :
    T.TensorObj M U →+ ↑(TopCat.Presheaf.stalk (T.tensor.obj M).presheaf x) :=
  (TopCat.Presheaf.germ (T.tensor.obj M).presheaf U x hx).hom

lemma tensorGerm_res {U U' : Opens X} (i : U' ⟶ U) (hx : x ∈ U') (z : T.TensorObj M U) :
    T.tensorGerm M U' x hx (T.restrict i z) = T.tensorGerm M U x (i.le hx) z :=
  TopCat.Presheaf.germ_res_apply (T.tensor.obj M).presheaf i x hx z

/-- `t ↦ (t ⊗ m)_x` on the sections over one open, for a section `m` near `f x`. -/
def pairGerm {V : Opens Y} (hV : f x ∈ V) (U : Opens X) (hx : x ∈ U) :
    M.obj (op V) →+ T.carrier.obj (op U) →+
      ↑(TopCat.Presheaf.stalk (T.tensor.obj M).presheaf x) :=
  let W : Opens X := U ⊓ (Opens.map f).obj V
  AddMonoidHom.mk'
    (fun m => (T.tensorGerm M W x ⟨hx, hV⟩).comp (AddMonoidHom.mk'
      (fun t => T.tmul (M := M) (⟨V, inf_le_right⟩ : Nhds f W) (T.res (homOfLE inf_le_left) t) m)
      fun t t' => by
        rw [map_add]
        exact T.add_tmul (M := M) (⟨V, inf_le_right⟩ : Nhds f W) _ _ m))
    fun m m' => AddMonoidHom.ext fun t =>
      (congrArg (T.tensorGerm M W x ⟨hx, hV⟩)
        (T.tmul_add (M := M) (⟨V, inf_le_right⟩ : Nhds f W)
          (T.res (homOfLE inf_le_left) t) m m')).trans
        (map_add (T.tensorGerm M W x ⟨hx, hV⟩) _ _)

lemma pairGerm_eq {V : Opens Y} (hV : f x ∈ V) {U W : Opens X} (i : W ⟶ U) (V' : Nhds f W)
    (j : V'.1 ⟶ V) (hx : x ∈ W) (m : M.obj (op V)) (t : T.carrier.obj (op U)) :
    T.pairGerm M hV U (i.le hx) m t =
      T.tensorGerm M W x hx (T.tmul V' (T.res i t) (M.map j.op m)) := by
  have h : W ≤ U ⊓ (Opens.map f).obj V :=
    le_inf i.le (V'.2.trans ((Opens.map f).map j).le)
  change T.tensorGerm M (U ⊓ (Opens.map f).obj V) x _
    (T.tmul (M := M) ⟨V, inf_le_right⟩ (T.res (homOfLE inf_le_left) t) m) = _
  refine (T.tensorGerm_res M (homOfLE h) hx _).symm.trans (congrArg (T.tensorGerm M W x hx) ?_)
  rw [T.restrict_tmul, ← T.res_comp]
  exact (T.tmul_map (nhdsMap (homOfLE h) ⟨V, inf_le_right⟩) (V' := V') j _ m).symm

/-- `m ↦ (t ↦ (t ⊗ m)_x)` for a section `m` near `f x`. -/
def pairStalk (V : Opens Y) (hV : f x ∈ V) :
    M.obj (op V) →+ T.RightStalk x →+
      ↑(TopCat.Presheaf.stalk (T.tensor.obj M).presheaf x) :=
  AddMonoidHom.mk'
    (fun m => stalkDesc (P := T.carrier.presheaf) (fun U hx => T.pairGerm M hV U hx m)
      fun U U' hx hx' h t => by
        let W : Opens X := U' ⊓ (Opens.map f).obj V
        refine (T.pairGerm_eq M hV (homOfLE (inf_le_left : W ≤ U')) ⟨V, inf_le_right⟩ (𝟙 V)
          ⟨hx', hV⟩ m _).trans ?_
        refine Eq.trans ?_ (T.pairGerm_eq M hV (homOfLE ((inf_le_left : W ≤ U').trans h))
          ⟨V, inf_le_right⟩ (𝟙 V) ⟨hx', hV⟩ m t).symm
        exact congrArg (fun z => T.tensorGerm M W x ⟨hx', hV⟩
          (T.tmul ⟨V, inf_le_right⟩ z (M.map (𝟙 V).op m))) (T.res_comp _ _ t).symm)
    fun m m' => T.rightStalk_ext fun U hx t => by
      refine (DerivedTensor.stalkDesc_germ (P := T.carrier.presheaf) _ _ U hx t).trans ?_
      refine (DFunLike.congr_fun (map_add (T.pairGerm M hV U hx) m m') t).trans ?_
      refine Eq.trans ?_ (AddMonoidHom.add_apply _ _ _).symm
      exact congrArg₂ (fun a b : ↑(TopCat.Presheaf.stalk (T.tensor.obj M).presheaf x) => a + b)
        (DerivedTensor.stalkDesc_germ (P := T.carrier.presheaf)
          (fun U hx => T.pairGerm M hV U hx m) _ U hx t).symm
        (DerivedTensor.stalkDesc_germ (P := T.carrier.presheaf)
          (fun U hx => T.pairGerm M hV U hx m') _ U hx t).symm

lemma pairStalk_germ {V : Opens Y} (hV : f x ∈ V) {U W : Opens X} (i : W ⟶ U) (V' : Nhds f W)
    (j : V'.1 ⟶ V) (hx : x ∈ W) (m : M.obj (op V)) (t : T.carrier.obj (op U)) :
    T.pairStalk M V hV m (T.rightGerm U x (i.le hx) t) =
      T.tensorGerm M W x hx (T.tmul V' (T.res i t) (M.map j.op m)) :=
  (DerivedTensor.stalkDesc_germ (P := T.carrier.presheaf) _ _ U _ t).trans
    (T.pairGerm_eq M hV i V' j hx m t)

variable (x) in
/-- The pairing of the stalks into the stalk of `T ⊗ M`. -/
def stalkPairing :
    stalkObj M (f x) →+ T.RightStalk x →+
      ↑(TopCat.Presheaf.stalk (T.tensor.obj M).presheaf x) :=
  stalkDesc (P := M.presheaf) (T.pairStalk M) fun V V' hV hV' h m =>
    T.rightStalk_ext fun U hx t => by
      let W : Opens X := U ⊓ (Opens.map f).obj V'
      refine (T.pairStalk_germ M hV' (homOfLE (inf_le_left : W ≤ U)) ⟨V', inf_le_right⟩ (𝟙 V')
        ⟨hx, hV'⟩ _ t).trans ?_
      refine Eq.trans ?_ (T.pairStalk_germ M hV (homOfLE (inf_le_left : W ≤ U)) ⟨V', inf_le_right⟩
        (homOfLE h) ⟨hx, hV'⟩ m t).symm
      exact congrArg (fun z => T.tensorGerm M W x ⟨hx, hV'⟩
          (T.tmul ⟨V', inf_le_right⟩ (T.res (homOfLE inf_le_left) t) z))
        (M.map_comp_apply (homOfLE h).op (𝟙 V').op m).symm

lemma stalkPairing_germ {V : Opens Y} (hV : f x ∈ V) {U W : Opens X} (i : W ⟶ U) (V' : Nhds f W)
    (j : V'.1 ⟶ V) (hx : x ∈ W) (m : M.obj (op V)) (t : T.carrier.obj (op U)) :
    T.stalkPairing x M (moduleGerm M V (f x) hV m) (T.rightGerm U x (i.le hx) t) =
      T.tensorGerm M W x hx (T.tmul V' (T.res i t) (M.map j.op m)) :=
  (DFunLike.congr_fun (DerivedTensor.stalkDesc_germ (P := M.presheaf) _ _ V hV m) _).trans
    (T.pairStalk_germ M hV i V' j hx m t)

lemma map_id_apply {V : Opens Y} (m : M.obj (op V)) : M.map (𝟙 V).op m = m :=
  ConcreteCategory.congr_hom (M.presheaf.map_id (op V)) m

lemma stalkPairing_balanced (t : T.RightStalk x) (r : ringStalk R (f x)) (n : stalkObj M (f x)) :
    T.stalkPairing x M n (MulOpposite.op r • t) = T.stalkPairing x M (r • n) t := by
  obtain ⟨V, hV, r, m, rfl, rfl⟩ := DerivedTensor.exists_germ_pair r n
  obtain ⟨U, hx, t, rfl⟩ := T.exists_rightGerm_eq t
  let W : Opens X := U ⊓ (Opens.map f).obj V
  have hW : W ≤ (Opens.map f).obj V := inf_le_right
  have hxW : x ∈ W := ⟨hx, hV⟩
  rw [← T.rightGerm_res (homOfLE (inf_le_left : W ≤ U)) hxW t, T.op_ringGerm_smul hV r hW hxW,
    ← DerivedTensor.moduleGerm_smul]
  refine (T.stalkPairing_germ M hV (𝟙 W) ⟨V, hW⟩ (𝟙 V) hxW m _).trans ?_
  refine Eq.trans ?_ (T.stalkPairing_germ M hV (𝟙 W) ⟨V, hW⟩ (𝟙 V) hxW _ _).symm
  rw [T.res_id, T.res_id, map_id_apply, map_id_apply]
  exact congrArg (T.tensorGerm M W x hxW) (T.act_tmul ⟨V, hW⟩ r _ m)

variable (x) in
/-- The map from the tensor product of the stalks to the stalk of `T ⊗ M`. -/
def ofStalkTensor :
    T.StalkTensorObj x (stalkObj M (f x)) →+
      ↑(TopCat.Presheaf.stalk (T.tensor.obj M).presheaf x) :=
  T.stalkTensorLift (AddMonoidHom.flip (T.stalkPairing x M)) (T.stalkPairing_balanced M)

variable (x) in
/-- The stalk of `T ⊗ M` is the tensor product of the stalks. -/
def stalkTensorEquiv :
    ↑(TopCat.Presheaf.stalk (T.tensor.obj M).presheaf x) ≃+
      T.StalkTensorObj x (stalkObj M (f x)) :=
  AddMonoidHom.toAddEquiv (T.toStalkTensor x M) (T.ofStalkTensor x M)
    (DerivedTensor.stalk_addHom_ext fun U hx z => DFunLike.congr_fun (T.tensor_ext
      (φ := ((T.ofStalkTensor x M).comp (T.toStalkTensor x M)).comp (T.tensorGerm M U x hx))
      (ψ := T.tensorGerm M U x hx) fun V t m => by
        change T.ofStalkTensor x M (T.toStalkTensor x M (T.tensorGerm M U x hx _)) = _
        refine (congrArg (T.ofStalkTensor x M) ((DerivedTensor.stalkDesc_germ _ _ U hx _).trans
          (T.sectionToStalk_tmul M U hx V t m))).trans ?_
        refine (T.stalkPairing_germ M (V.2 hx) (𝟙 U) V (𝟙 V.1) hx m t).trans ?_
        rw [T.res_id, map_id_apply]) z)
    (T.stalkTensor_ext fun t n => by
      obtain ⟨V, hV, m, rfl⟩ := DerivedTensor.exists_moduleGerm_eq n
      obtain ⟨U, hx, t, rfl⟩ := T.exists_rightGerm_eq t
      let W : Opens X := U ⊓ (Opens.map f).obj V
      have hxW : x ∈ W := ⟨hx, hV⟩
      refine (congrArg (T.toStalkTensor x M) (T.stalkPairing_germ M hV
        (homOfLE (inf_le_left : W ≤ U)) ⟨V, inf_le_right⟩ (𝟙 V) hxW m t)).trans ?_
      refine (DerivedTensor.stalkDesc_germ _ _ W hxW _).trans ?_
      refine (T.sectionToStalk_tmul M W hxW _ _ _).trans ?_
      rw [T.rightGerm_res, map_id_apply]
      rfl)

lemma stalkTensorEquiv_germ (U : Opens X) (hx : x ∈ U) (V : Nhds f U)
    (t : T.carrier.obj (op U)) (m : M.obj (op V.1)) :
    T.stalkTensorEquiv x M (T.tensorGerm M U x hx (T.tmul V t m)) =
      T.stalkTmul (T.rightGerm U x hx t) (moduleGerm M V.1 (f x) (V.2 hx) m) :=
  (DerivedTensor.stalkDesc_germ (P := (T.tensor.obj M).presheaf) _ _ U hx _).trans
    (T.sectionToStalk_tmul M U hx V t m)

variable (x) in
/-- The stalk of `T ⊗ M` is the tensor product of the stalks, naturally in `M`. -/
def stalkTensorIso :
    T.tensor ⋙ PresheafOfModules.toPresheaf S ⋙ TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x ≅
      moduleStalk R (f x) ⋙ T.stalkTensor x :=
  NatIso.ofComponents (fun M => (T.stalkTensorEquiv x M).toAddCommGrpIso) fun {M M'} g =>
    AddCommGrpCat.hom_ext (DerivedTensor.stalk_addHom_ext fun U hx z => DFunLike.congr_fun
      (T.tensor_ext
        (φ := (((T.stalkTensorEquiv x M').toAddMonoidHom.comp
          ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
            ((PresheafOfModules.toPresheaf S).map (T.tensor.map g))).hom).comp
              (T.tensorGerm M U x hx)))
        (ψ := (((T.stalkTensor x).map ((moduleStalk R (f x)).map g)).hom.comp
          (T.stalkTensorEquiv x M).toAddMonoidHom).comp (T.tensorGerm M U x hx)) fun V t m => by
        change T.stalkTensorEquiv x M' (((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
            ((PresheafOfModules.toPresheaf S).map (T.tensor.map g))).hom (T.tensorGerm M U x hx _)) =
          (T.stalkTensor x).map ((moduleStalk R (f x)).map g)
            (T.stalkTensorEquiv x M (T.tensorGerm M U x hx _))
        refine Eq.trans ?_ (congrArg ((T.stalkTensor x).map ((moduleStalk R (f x)).map g))
          (T.stalkTensorEquiv_germ M U hx V t m)).symm
        refine Eq.trans ?_ (congrArg (T.stalkTmul (T.rightGerm U x hx t))
          (DerivedTensor.moduleStalk_map_germ g (V.2 hx) m).symm)
        refine (congrArg (T.stalkTensorEquiv x M') ?_).trans
          (T.stalkTensorEquiv_germ M' U hx V t (g.app (op V.1) m))
        refine (TopCat.Presheaf.stalkFunctor_map_germ_apply U x hx _ _).trans ?_
        exact congrArg (T.tensorGerm M' U x hx) (T.tensorMapApp_tmul g V t m)) z)

end Iso

section Sheaf

variable {S : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}

/-- Sheafification does not change stalks. -/
def sheafificationStalkIso (x : X) :
    PresheafOfModules.sheafification.{u} (𝟙 S.obj) ⋙ SheafOfModules.stalkAb S x ≅
      PresheafOfModules.toPresheaf S.obj ⋙ TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x :=
  (NatIso.ofComponents
    (fun P : PresheafOfModules.{u} S.obj =>
      @asIso _ _ _ _ ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
          (CategoryTheory.toSheafify (Opens.grothendieckTopology X) P.presheaf))
        (TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x AddCommGrpCat.{u} P.presheaf))
    fun g => by
      refine ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map_comp _ _).symm.trans (Eq.trans ?_
        ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map_comp _ _))
      exact congrArg _ (CategoryTheory.toSheafify_naturality _
        ((PresheafOfModules.toPresheaf S.obj).map g))).symm

/-- The stalk of the sheafified tensor product is the tensor product of the stalks. -/
def sheafTensorStalkIso {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
    (T : RelativeBimodule f S.obj R.obj) (x : X) :
    T.sheafTensor ⋙ SheafOfModules.stalkAb S x ≅
      moduleStalk R.obj (f x) ⋙ T.stalkTensor x :=
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (sheafificationStalkIso x) ≪≫
    T.stalkTensorIso x

end Sheaf

end ClassicalLanglands.RelativeBimodule
