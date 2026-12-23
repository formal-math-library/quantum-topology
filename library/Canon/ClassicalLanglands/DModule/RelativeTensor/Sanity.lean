import Canon.Lemmas.ClassicalLanglands.DerivedTensor.StalkTorTensor
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.TensorHom
import Canon.Lemmas.SatakeTheory.DModuleFoundations.PresheafInverseImage
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pullback
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
import Mathlib.Algebra.Category.Ring.Instances
import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Tests for relative bimodules and their tensor product

The actions in a relative bimodule are one right action of the presheaf inverse image `f⁻¹R`, and
every such action gives a bimodule.  The stalk of `T ⊗ M` at `x` is the tensor product of the stalks
over the stalk of `R` at `f x`.  Along a map of rings `f⁻¹R → S` the tensor product with `S` is the
inverse image of presheaves of modules and, after sheafification, of sheaves of modules.

A presheaf of rings, acting on itself from both sides, is a bimodule over the identity map, and
tensoring with it gives every module back, compatibly with restriction and with maps. When the
opens containing `f(U)` have a least member, the sections over it generate the tensor product.
The zero ring acts on zero modules only.
-/

namespace ClassicalLanglands.RelativeTensorTests

noncomputable section

universe u

open CategoryTheory TopologicalSpace Opposite RelativeBimodule SatakeTheory

section InverseImage

variable {X Y : TopCat.{u}} {f : X ⟶ Y} {S : (Opens X)ᵒᵖ ⥤ RingCat.{u}}
  {R : (Opens Y)ᵒᵖ ⥤ RingCat.{u}}

/-- The right actions of the `R(V)` are one right action of the presheaf inverse image of `R`, by
maps that commute with restriction. -/
theorem existsUnique_action (T : RelativeBimodule f S R) :
    ∃! μ : ∀ U : Opens X, ((inverseImage f R).obj (op U))ᵐᵒᵖ →+*
        Module.End (S.obj (op U)) (T.carrier.obj (op U)),
      (∀ (U : Opens X) (V : Opens Y) (h : U ≤ (Opens.map f).obj V) (r : R.obj (op V)),
        μ U (MulOpposite.op (toInverseImage f R h r)) = T.act h (MulOpposite.op r)) ∧
      ∀ (U U' : Opens X) (h : U' ≤ U) (b : (inverseImage f R).obj (op U))
        (t : T.carrier.obj (op U)), T.carrier.map (homOfLE h).op (μ U (MulOpposite.op b) t) =
          μ U' (MulOpposite.op ((inverseImage f R).map (homOfLE h).op b))
            (T.carrier.map (homOfLE h).op t) := by
  choose ν hν _ using fun U : Opens X => existsUnique_ringHom (f := f) (A := R) (U := U)
    (fun V h => (RingHom.op (T.act h)).comp (RingEquiv.opOp (R.obj (op V))).toRingHom)
    fun V V' hV h r => congrArg MulOpposite.op
      (LinearMap.ext fun t => T.act_map_right (homOfLE hV) h r t)
  have hμ : ∀ (U : Opens X) (V : Opens Y) (h : U ≤ (Opens.map f).obj V) (r : R.obj (op V)),
      (ν U (toInverseImage f R h r)).unop = T.act h (MulOpposite.op r) := fun U V h r =>
    congrArg MulOpposite.unop (hν U V h r)
  refine ⟨fun U => (RingEquiv.opOp _).symm.toRingHom.comp (RingHom.op (ν U)),
    ⟨hμ, fun U U' h b t => ?_⟩, fun μ hμ' => funext fun U => RingHom.ext fun b => ?_⟩
  · obtain ⟨V, hV, r, rfl⟩ := exists_toInverseImage_eq b
    refine (congrArg (fun φ : Module.End (S.obj (op U)) (T.carrier.obj (op U)) =>
      T.carrier.map (homOfLE h).op (φ t)) (hμ U V hV r)).trans ?_
    refine (T.act_map_left (homOfLE h) hV r t).trans (congrArg (fun φ : Module.End
      (S.obj (op U')) (T.carrier.obj (op U')) => φ (T.carrier.map (homOfLE h).op t)) ?_)
    exact ((congrArg (fun c => (ν U' c).unop) (map_toInverseImage h hV r)).trans
      (hμ U' V (h.trans hV) r)).symm
  · obtain ⟨V, h, r, hr⟩ := exists_toInverseImage_eq b.unop
    obtain rfl : MulOpposite.op (toInverseImage f R h r) = b := congrArg MulOpposite.op hr
    exact (hμ'.1 U V h r).trans (hμ U V h r).symm

/-- A right action of the presheaf inverse image on a presheaf of modules gives a bimodule. -/
def ofAction (P : PresheafOfModules.{u} S)
    (μ : ∀ U : Opens X, ((inverseImage f R).obj (op U))ᵐᵒᵖ →+*
      Module.End (S.obj (op U)) (P.obj (op U)))
    (hμ : ∀ (U U' : Opens X) (h : U' ≤ U) (b : (inverseImage f R).obj (op U)) (t : P.obj (op U)),
      P.map (homOfLE h).op (μ U (MulOpposite.op b) t) =
        μ U' (MulOpposite.op ((inverseImage f R).map (homOfLE h).op b))
          (P.map (homOfLE h).op t)) : RelativeBimodule f S R where
  carrier := P
  act {U _} h := (μ U).comp (RingHom.op (toInverseImage f R h))
  act_map_left i h r t := (hμ _ _ i.le _ t).trans
    (congrArg (fun b => μ _ (MulOpposite.op b) _) (map_toInverseImage i.le h r))
  act_map_right j h r t :=
    congrArg (fun b => μ _ (MulOpposite.op b) t) (toInverseImage_map j.le h r)

end InverseImage

section Map

variable {X Y : TopCat.{u}} {f : X ⟶ Y} {S : (Opens X)ᵒᵖ ⥤ RingCat.{u}}
  {R : (Opens Y)ᵒᵖ ⥤ RingCat.{u}} (T : RelativeBimodule f S R) {U : Opens X}

/-- If the scalars over some `V` with `U ⊆ f⁻¹V` form the zero ring, so do the sections over `U`. -/
theorem subsingleton_of_act {V : Opens Y} (h : U ≤ (Opens.map f).obj V)
    [Subsingleton (R.obj (op V))] : Subsingleton (T.carrier.obj (op U)) := by
  refine ⟨fun t t' => ?_⟩
  have e : (1 : Module.End (S.obj (op U)) (T.carrier.obj (op U))) = 0 :=
    (T.act h).map_one.symm.trans ((congrArg (T.act h) (Subsingleton.elim _ _)).trans
      (T.act h).map_zero)
  calc t = (1 : Module.End (S.obj (op U)) (T.carrier.obj (op U))) t := rfl
    _ = (1 : Module.End (S.obj (op U)) (T.carrier.obj (op U))) t' := by rw [e]; rfl
    _ = t' := rfl

/-- The tensor product with a module all of whose sections vanish vanishes. -/
theorem tensor_subsingleton {X Y : TopCat.{u}} (f : X ⟶ Y) (S : (Opens X)ᵒᵖ ⥤ RingCat.{u})
    (R : (Opens Y)ᵒᵖ ⥤ RingCat.{u}) (T : RelativeBimodule f S R) (M : PresheafOfModules.{u} R)
    (h : ∀ V : Opens Y, Subsingleton (M.obj (op V))) (U : Opens X) :
    Subsingleton ((T.tensor.obj M).obj (op U)) := by
  have e : AddMonoidHom.id (T.TensorObj M U) = 0 := T.tensor_ext fun V t m => by
    have := h V.1
    change T.tmul V t m = 0
    rw [Subsingleton.elim m 0]
    exact (AddMonoidHom.mk' (T.tmul V t) (T.tmul_add V t)).map_zero
  exact ⟨fun x y => (DFunLike.congr_fun e x).trans (DFunLike.congr_fun e y).symm⟩

/-- When a least open `V` has `U ⊆ f⁻¹V`, its sections generate `(T ⊗ M)(U)`. -/
theorem tensor_generated_of_least (M : PresheafOfModules.{u} R) (V : Nhds f U)
    (hV : ∀ V' : Nhds f U, V.1 ≤ V'.1) {N : Type u} [AddCommGroup N]
    (φ : (T.tensor.obj M).obj (op U) →+ N)
    (h : ∀ (t : T.carrier.obj (op U)) (m : M.obj (op V.1)), φ (T.tmul V t m) = 0) : φ = 0 :=
  T.tensor_ext fun V' t m =>
    (congrArg φ (T.tmul_map V' (homOfLE (hV V')) t m).symm).trans (h t _)

end Map

section Unit

variable {X : TopCat.{u}} (R : (Opens X)ᵒᵖ ⥤ RingCat.{u})

/-- A presheaf of rings acting on itself from both sides, over the identity map. -/
def regular : RelativeBimodule (𝟙 X) R R where
  carrier := PresheafOfModules.unit R
  act {U V} h := (RingEquiv.moduleEndSelf (R.obj (op U))).toRingHom.comp
    (RingHom.op (R.map (homOfLE (show U ≤ V from h)).op).hom)
  act_map_left {U U' V} i h r t := by
    change (R.map i.op).hom ((show R.obj (op U) from t) * (R.map _).hom r) =
      (R.map i.op).hom t * (R.map _).hom r
    rw [map_mul]
    congr 1
    rw [← RingCat.comp_apply, ← R.map_comp]
    rfl
  act_map_right {U V V'} j h r t := by
    change (show R.obj (op U) from t) * (R.map _).hom ((R.map j.op).hom r) =
      (show R.obj (op U) from t) * (R.map _).hom r
    rw [← RingCat.comp_apply, ← R.map_comp]
    rfl

/-- Scalars act on the regular bimodule from the right. -/
theorem regular_act {U V : Opens X} (h : U ≤ (Opens.map (𝟙 X)).obj V) (r : R.obj (op V))
    (t : R.obj (op U)) :
    (regular R).act h (MulOpposite.op r) t = t * (R.map (homOfLE (show U ≤ V from h)).op).hom r :=
  rfl

variable {R} {M M' : PresheafOfModules.{u} R} (U : Opens X)

/-- `U` as one of the opens containing it. -/
def self : Nhds (𝟙 X) U := ⟨U, le_rfl⟩

/-- `m ↦ 1 ⊗ m`. -/
def oneTmul (m : M.obj (op U)) : ((regular R).tensor.obj M).obj (op U) :=
  (regular R).tmul (self U) (1 : R.obj (op U)) m

/-- `(t, m) ↦ t • m|U`. -/
def pairing (V : Nhds (𝟙 X) U) : R.obj (op U) →+ M.obj (op V.1) →+ M.obj (op U) :=
  AddMonoidHom.mk' (fun t => AddMonoidHom.mk'
      (fun m => t • (M.map (homOfLE (show U ≤ V.1 from V.2)).op m : M.obj (op U)))
      fun m n => by rw [map_add]; exact smul_add t _ _)
    fun t t' => AddMonoidHom.ext fun m => add_smul t t' _

/-- Tensoring with the regular bimodule gives the module back. -/
theorem oneTmul_bijective : Function.Bijective (oneTmul (M := M) U) := by
  have hid : ∀ m : M.obj (op U), M.map (homOfLE (le_refl U)).op m = m := fun m => by
    change M.presheaf.map (𝟙 (op U)) m = m
    rw [CategoryTheory.Functor.map_id]
    rfl
  let back := (regular R).lift (N := M.obj (op U)) (U := U) (RingHom.id _) (pairing U)
    (fun V s t m => mul_smul s (show R.obj (op U) from t) _)
    (fun V r t m => by
      let i := (homOfLE (show U ≤ V.1 from V.2)).op
      change ((show R.obj (op U) from t) * (R.map i).hom r) • (M.map i m : M.obj (op U)) =
        (show R.obj (op U) from t) • (M.map i (r • m) : M.obj (op U))
      rw [mul_smul]
      exact congrArg _ (M.map_smul i r m).symm)
    (fun V V' j t m => congrArg ((show R.obj (op U) from t) • ·)
      (M.map_comp_apply j.op (homOfLE (show U ≤ V'.1 from V'.2)).op m))
  have hback : ∀ m, back (oneTmul U m) = m := fun m =>
    ((regular R).lift_tmul _ _ _ _ _ (self U) (1 : R.obj (op U)) m).trans
      ((one_smul _ _).trans (hid m))
  let fwd : M.obj (op U) →+ ((regular R).tensor.obj M).obj (op U) :=
    AddMonoidHom.mk' (oneTmul U) fun m n => (regular R).tmul_add (self U) _ m n
  have e : fwd.comp back.toAddMonoidHom = AddMonoidHom.id _ :=
      (regular R).tensor_ext fun V t m => by
    let m' : M.obj (op U) := M.map (homOfLE (show U ≤ V.1 from V.2)).op m
    have hb : back ((regular R).tmul V t m) = (show R.obj (op U) from t) • m' :=
      (regular R).lift_tmul (N := M.obj (op U)) (RingHom.id _) (pairing U) _ _ _ V t m
    refine (congrArg (oneTmul (M := M) U) hb).trans ?_
    refine ((regular R).act_tmul (self U) (show R.obj (op U) from t)
      (1 : R.obj (op U)) m').symm.trans ?_
    refine Eq.trans ?_ ((regular R).tmul_map V (V' := self U) (homOfLE (show U ≤ V.1 from V.2)) t m)
    refine congrArg (fun s => (regular R).tmul (self U) s m') ?_
    change (1 : R.obj (op U)) * (R.map (𝟙 (op U))).hom t = t
    rw [CategoryTheory.Functor.map_id, one_mul]
    rfl
  exact ⟨fun m n h => (hback m).symm.trans ((congrArg back h).trans (hback n)),
    fun x => ⟨back x, DFunLike.congr_fun e x⟩⟩

/-- The comparison commutes with restriction. -/
theorem oneTmul_restrict {U' : Opens X} (i : U' ⟶ U) (m : M.obj (op U)) :
    ((regular R).tensor.obj M).map i.op (oneTmul U m) =
      oneTmul U' (M.map i.op m : M.obj (op U')) := by
  refine ((regular R).restrict_tmul i (self U) (1 : R.obj (op U)) m).trans ?_
  refine Eq.trans ?_ ((regular R).tmul_map (nhdsMap i (self U)) (V' := self U') i _ m).symm
  exact congrArg (fun s => (regular R).tmul (nhdsMap i (self U)) s m) (R.map i.op).hom.map_one

/-- The comparison commutes with maps of modules. -/
theorem oneTmul_natural (φ : M ⟶ M') (m : M.obj (op U)) :
    ((regular R).tensor.map φ).app (op U) (oneTmul U m) = oneTmul U (φ.app (op U) m) :=
  (regular R).tensorMapApp_tmul φ (self U) (1 : R.obj (op U)) m

end Unit

section AlongMap

variable {X Y : TopCat.{u}} {f : X ⟶ Y} {S : (Opens X)ᵒᵖ ⥤ RingCat.{u}}
  {R : (Opens Y)ᵒᵖ ⥤ RingCat.{u}} (φ : R ⟶ (Opens.map f).op ⋙ S)

/-- The image over `U ⊆ f⁻¹V` of a scalar over `V`. -/
def scalar {U : Opens X} {V : Opens Y} (h : U ≤ (Opens.map f).obj V) :
    R.obj (op V) →+* S.obj (op U) := (φ.app (op V) ≫ S.map (homOfLE h).op).hom

theorem map_scalar {U U' : Opens X} {V : Opens Y} (i : U' ⟶ U) (h : U ≤ (Opens.map f).obj V)
    (r : R.obj (op V)) : (S.map i.op).hom (scalar φ h r) = scalar φ (i.le.trans h) r := by
  change ((φ.app (op V) ≫ S.map (homOfLE h).op) ≫ S.map i.op).hom r = _
  rw [Category.assoc, ← S.map_comp]
  rfl

theorem scalar_map {U : Opens X} {V V' : Opens Y} (j : V' ⟶ V) (h : U ≤ (Opens.map f).obj V')
    (r : R.obj (op V)) :
    scalar φ h ((R.map j.op).hom r) = scalar φ (h.trans ((Opens.map f).map j).le) r := by
  change (R.map j.op ≫ φ.app (op V') ≫ S.map (homOfLE h).op).hom r = _
  rw [φ.naturality_assoc, scalar]
  change (φ.app (op V) ≫ S.map ((Opens.map f).map j).op ≫ S.map (homOfLE h).op).hom r = _
  rw [← S.map_comp]
  rfl

/-- The rings on the source, as a bimodule along a map of rings `f⁻¹R → S`. -/
def alongMap : RelativeBimodule f S R where
  carrier := PresheafOfModules.unit S
  act {U _} h := (RingEquiv.moduleEndSelf (S.obj (op U))).toRingHom.comp (RingHom.op (scalar φ h))
  act_map_left {U _ _} i h r t :=
    (map_mul (S.map i.op).hom (show S.obj (op U) from t) (scalar φ h r)).trans
      (congrArg ((S.map i.op).hom t * ·) (map_scalar φ i h r))
  act_map_right {U _ _} j h r t :=
    congrArg ((show S.obj (op U) from t) * ·) (scalar_map φ j h r)

variable (N : PresheafOfModules.{u} S)

/-- A compatible family of maps out of the rings is given by its value at one. -/
theorem family_apply {V : Opens Y} (ψ : (alongMap φ).homSections N V) (U : Inside f V)
    (t : S.obj (op U.1)) : ψ.1 U t =
      t • (N.map (homOfLE U.2).op (ψ.1 ⟨(Opens.map f).obj V, le_rfl⟩ (1 : S.obj _)) :
        N.obj (op U.1)) := by
  let one : S.obj (op ((Opens.map f).obj V)) := 1
  have ht : t = t * (S.map (homOfLE U.2).op).hom one := by rw [map_one, mul_one]
  exact (congrArg (ψ.1 U) ht).trans (((ψ.1 U).map_smul t ((S.map (homOfLE U.2).op).hom one)).trans
    (congrArg (fun n : N.obj (op U.1) => t • n) (ψ.2 ⟨_, le_rfl⟩ U (homOfLE U.2) one)))

/-- The value at one of a map out of the rings. -/
def evalOne : (alongMap φ).homObj N ⟶ (PresheafOfModules.pushforward φ).obj N :=
  PresheafOfModules.homMk
    { app := fun V => AddCommGrpCat.ofHom (AddMonoidHom.mk'
        (fun ψ : (alongMap φ).homSections N V.unop =>
          ψ.1 ⟨(Opens.map f).obj V.unop, le_rfl⟩ (1 : S.obj _)) fun _ _ => rfl)
      naturality := fun V V' j => AddCommGrpCat.hom_ext (AddMonoidHom.ext fun ψ =>
        (congrArg (ψ.1 ⟨(Opens.map f).obj V'.unop, _⟩) (map_one (S.map _).hom).symm).trans
          (ψ.2 ⟨(Opens.map f).obj V.unop, le_rfl⟩ ⟨(Opens.map f).obj V'.unop, _⟩
            ((Opens.map f).map j.unop) (1 : S.obj _))) }
    fun V r (ψ : (alongMap φ).homSections N V.unop) => by
      let s : S.obj (op ((Opens.map f).obj V.unop)) := (φ.app V).hom r
      have hs : scalar φ (le_refl ((Opens.map f).obj V.unop)) r = s := by
        change (S.map (𝟙 _)).hom s = s
        rw [S.map_id]
        rfl
      have e : (1 : S.obj (op ((Opens.map f).obj V.unop))) * scalar φ le_rfl r =
          s * (1 : S.obj (op ((Opens.map f).obj V.unop))) := by rw [hs, one_mul, mul_one]
      exact (congrArg (ψ.1 ⟨_, le_rfl⟩) e).trans ((ψ.1 ⟨_, le_rfl⟩).map_smul s _)

/-- The family of maps out of the rings with a given value at one. -/
def toFamily {V : Opens Y} (n : N.obj (op ((Opens.map f).obj V))) :
    (alongMap φ).homSections N V :=
  ⟨fun U => LinearMap.toSpanSingleton (S.obj (op U.1)) (N.obj (op U.1))
      (N.map (homOfLE U.2).op n), fun U U' i t => by
    refine Eq.trans ?_ (N.map_smul i.op (show S.obj (op U.1) from t)
      (N.map (homOfLE U.2).op n : N.obj (op U.1))).symm
    exact congrArg (fun m => (show S.obj (op U'.1) from (S.map i.op).hom t) • (m : N.obj (op U'.1)))
      (N.map_comp_apply (homOfLE U.2).op i.op n)⟩

theorem isIso_evalOne : IsIso (evalOne φ N) := by
  have : ∀ V, IsIso (((PresheafOfModules.toPresheaf R).map (evalOne φ N)).app V) := fun V => by
    rw [ConcreteCategory.isIso_iff_bijective]
    refine ⟨fun ψ ψ' h => RelativeBimodule.homSections_ext _ fun U t => ?_, fun n =>
      ⟨toFamily φ N n, ?_⟩⟩
    · exact (family_apply φ N ψ U t).trans ((congrArg (fun n => (show S.obj (op U.1) from t) •
        (N.map (homOfLE U.2).op n : N.obj (op U.1))) h).trans (family_apply φ N ψ' U t).symm)
    · let m : N.obj (op ((Opens.map f).obj V.unop)) := n
      let m' : N.obj (op ((Opens.map f).obj V.unop)) := N.map (𝟙 _) m
      exact (one_smul (S.obj (op ((Opens.map f).obj V.unop))) m').trans
        (congrArg (fun g => g.hom m) (N.presheaf.map_id _))
  have : IsIso ((PresheafOfModules.toPresheaf R).map (evalOne φ N)) := NatIso.isIso_of_isIso_app _
  exact isIso_of_reflects_iso _ (PresheafOfModules.toPresheaf R)

/-- Maps out of the rings are the direct image. -/
def homIso : (alongMap φ).hom ≅ PresheafOfModules.pushforward φ :=
  NatIso.ofComponents (fun N => @asIso _ _ _ _ (evalOne φ N) (isIso_evalOne φ N)) fun _ => rfl

/-- Along a map of rings the tensor product with the rings on the source is the inverse image. -/
theorem nonempty_tensor_iso_pullback :
    Nonempty ((alongMap φ).tensor ≅ PresheafOfModules.pullback φ) :=
  ⟨((alongMap φ).tensorAdjunction.ofNatIsoRight (homIso φ)).leftAdjointUniq
    (PresheafOfModules.pullbackPushforwardAdjunction φ)⟩

end AlongMap

section Sheaf

variable {X Y : TopCat.{u}} {f : X ⟶ Y} {S : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  (φ : R ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat.{u} _ _).obj S)


instance : (PresheafOfModules.pushforward.{u} φ.hom).IsRightAdjoint :=
  Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
    (PresheafOfModules.pullbackObjIsDefined_eq_top _)

/-- On sheaves, after sheafification, it is the inverse image of sheaves of modules. -/
theorem nonempty_sheafification_tensor_iso_pullback :
    Nonempty (SheafOfModules.forget R ⋙ (alongMap (S := S.obj) φ.hom).tensor ⋙
        PresheafOfModules.sheafification (R₀ := S.obj) (𝟙 S.obj) ≅
      SheafOfModules.pullback.{u} φ) := by
  obtain ⟨e⟩ := nonempty_tensor_iso_pullback (S := S.obj) φ.hom
  exact ⟨Functor.isoWhiskerLeft (SheafOfModules.forget R) (Functor.isoWhiskerRight e _) ≪≫
    (SheafOfModules.pullbackIso φ).symm⟩

end Sheaf

section Stalk

open DerivedTensor (ringStalk stalkObj moduleGerm)

variable {X Y : TopCat.{u}} {f : X ⟶ Y} {S : (Opens X)ᵒᵖ ⥤ RingCat.{u}}
  {R : (Opens Y)ᵒᵖ ⥤ RingCat.{u}}

/-- The stalk of `T ⊗ M` at `x` is the tensor product of the stalk of `T` at `x` with the stalk of
`M` at `f x` over the stalk of `R` at `f x`. -/
theorem exists_stalk_equiv (T : RelativeBimodule f S R) (M : PresheafOfModules.{u} R) (x : X) :
    ∃ e : ↑(TopCat.Presheaf.stalk (T.tensor.obj M).presheaf x) ≃+
        BalancedTensorProduct (ringStalk R (f x)) (T.RightStalk x) (stalkObj M (f x)),
      ∀ (U : Opens X) (hx : x ∈ U) (V : Nhds f U) (t : T.carrier.obj (op U))
        (m : M.obj (op V.1)),
        e (T.tensorGerm M U x hx (T.tmul V t m)) =
          BalancedTensorProduct.tmul _ (T.rightGerm U x hx t) (moduleGerm M V.1 (f x) (V.2 hx) m) :=
  ⟨T.stalkTensorEquiv x M, fun U hx V t m => T.stalkTensorEquiv_germ M U hx V t m⟩

end Stalk

end

end ClassicalLanglands.RelativeTensorTests
