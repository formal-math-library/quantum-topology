import Canon.ClassicalLanglands.DModule.Resolution
import Mathlib.Algebra.Module.Equiv.Defs

/-!
# Tensor products of bimodules with induced modules

For a bimodule `T` over `R` and `α : k → R`, tensoring an induced module `R ⊗_k M` with `T` is
tensoring `M` with `T` over `k`.
-/

noncomputable section

open CategoryTheory TopologicalSpace Opposite

universe u

namespace ClassicalLanglands.DerivedTensor

open RelativeBimodule (Nhds)

variable {X Y : TopCat.{u}} {k : Type u} [CommRing k] {f : X ⟶ Y}
  {S : (Opens X)ᵒᵖ ⥤ RingCat.{u}} {R : (Opens Y)ᵒᵖ ⥤ RingCat.{u}} (α : constRing Y k ⟶ R)
  (T : RelativeBimodule f S R)

/-- A bimodule over `R`, with `k` acting through `α`. -/
def restrictAct : RelativeBimodule f S (constRing Y k) where
  carrier := T.carrier
  act {U V} h := (T.act h).comp (RingHom.op (α.app (op V)).hom)
  act_map_left i h c t := T.act_map_left i h _ t
  act_map_right {U V V'} j h c t := by
    change T.act h (MulOpposite.op ((α.app (op V')).hom c)) t = _
    rw [← map_scalar α j c]
    exact T.act_map_right j h _ t

variable (M : PresheafOfModules.{u} R) {U U' : Opens X}

/-- The sections over `U` of `T ⊗_k M`. -/
abbrev RestrictedTensor (U : Opens X) : Type u :=
  (restrictAct α T).TensorObj ((PresheafOfModules.restrictScalars α).obj M) U

/-- The sections over `V` of `R ⊗_k M`. -/
abbrev InducedObj (V : Opens Y) : Type u :=
  (scalarBimodule α).TensorObj ((PresheafOfModules.restrictScalars α).obj M) V

/-- The class of `t ⊗ m` in `T ⊗_k M`. -/
def resTmul (V : Nhds f U) (t : T.carrier.obj (op U)) (m : M.obj (op V.1)) :
    RestrictedTensor α T M U :=
  (restrictAct α T).tmul (M := (PresheafOfModules.restrictScalars α).obj M) V t m

lemma resTmul_add (V : Nhds f U) (t : T.carrier.obj (op U)) (m n : M.obj (op V.1)) :
    resTmul α T M V t (m + n) = resTmul α T M V t m + resTmul α T M V t n :=
  (restrictAct α T).tmul_add (M := (PresheafOfModules.restrictScalars α).obj M) V t m n

lemma add_resTmul (V : Nhds f U) (t t' : T.carrier.obj (op U)) (m : M.obj (op V.1)) :
    resTmul α T M V (t + t') m = resTmul α T M V t m + resTmul α T M V t' m :=
  (restrictAct α T).add_tmul (M := (PresheafOfModules.restrictScalars α).obj M) V t t' m

lemma smul_resTmul (V : Nhds f U) (s : S.obj (op U)) (t : T.carrier.obj (op U))
    (m : M.obj (op V.1)) : s • resTmul α T M V t m = resTmul α T M V (s • t) m :=
  (restrictAct α T).smul_tmul (M := (PresheafOfModules.restrictScalars α).obj M) V s t m

/-- The class of `1 ⊗ m` in `R ⊗_k M`. -/
def oneTmul {V W : Opens Y} (h : V ≤ W) (m : M.obj (op W)) : InducedObj α M V :=
  inducedTmul α M h 1 m

lemma oneTmul_add {V W : Opens Y} (h : V ≤ W) (m n : M.obj (op W)) :
    oneTmul α M h (m + n) = oneTmul α M h m + oneTmul α M h n :=
  (scalarBimodule α).tmul_add (M := (PresheafOfModules.restrictScalars α).obj M) (⟨W, h⟩ : Nhds (𝟙 Y) V) (1 : R.obj (op V)) m n

lemma smul_oneTmul {V W : Opens Y} (h : V ≤ W) (r : R.obj (op V)) (m : M.obj (op W)) :
    r • oneTmul α M h m = inducedTmul α M h r m :=
  ((scalarBimodule α).smul_tmul (M := (PresheafOfModules.restrictScalars α).obj M) (⟨W, h⟩ : Nhds (𝟙 Y) V) r (1 : R.obj (op V)) m).trans
    (congrArg (fun r => inducedTmul α M h r m) (mul_one r))

lemma scalar_oneTmul {V W : Opens Y} (h : V ≤ W) (c : k) (m : M.obj (op W)) :
    inducedTmul α M h ((α.app (op V)).hom c) m = oneTmul α M h ((α.app (op W)).hom c • m) :=
  (congrArg (fun r => inducedTmul α M h r m) (one_mul ((α.app (op V)).hom c)).symm).trans
    ((scalarBimodule α).act_tmul (M := (PresheafOfModules.restrictScalars α).obj M) (⟨W, h⟩ : Nhds (𝟙 Y) V) c (1 : R.obj (op V)) m)

lemma oneTmul_map {V W W' : Opens Y} (h : V ≤ W') (j : W' ⟶ W) (m : M.obj (op W)) :
    oneTmul α M h (M.map j.op m) = oneTmul α M (h.trans j.le) m :=
  (scalarBimodule α).tmul_map (M := (PresheafOfModules.restrictScalars α).obj M) (⟨W, h.trans j.le⟩ : Nhds (𝟙 Y) V) (V' := ⟨W', h⟩) j _ m

lemma restrict_oneTmul {V V' W : Opens Y} (i : V' ⟶ V) (h : V ≤ W) (m : M.obj (op W)) :
    (scalarBimodule α).restrict i (oneTmul α M h m) = oneTmul α M (i.le.trans h) m :=
  (restrict_inducedTmul α M i h 1 m).trans (congrArg (fun r => inducedTmul α M _ r m) (map_one _))

/-- The class of `t ⊗ y` in `T ⊗_R (R ⊗_k M)`. -/
def indTmul (V : Nhds f U) (t : T.carrier.obj (op U)) (y : InducedObj α M V.1) :
    T.TensorObj ((induced α).obj M) U :=
  T.tmul (M := (induced α).obj M) V t y

lemma indTmul_add (V : Nhds f U) (t : T.carrier.obj (op U)) (y z : InducedObj α M V.1) :
    indTmul α T M V t (y + z) = indTmul α T M V t y + indTmul α T M V t z :=
  T.tmul_add (M := (induced α).obj M) V t y z

lemma indTmul_act (V : Nhds f U) (r : R.obj (op V.1)) (t : T.carrier.obj (op U))
    (y : InducedObj α M V.1) :
    indTmul α T M V (T.act V.2 (MulOpposite.op r) t) y = indTmul α T M V t (r • y) :=
  T.act_tmul (M := (induced α).obj M) V r t y

lemma indTmul_restrict (V V' : Nhds f U) (j : V'.1 ⟶ V.1) (t : T.carrier.obj (op U))
    (y : InducedObj α M V.1) :
    indTmul α T M V' t ((scalarBimodule α).restrict j y) = indTmul α T M V t y :=
  T.tmul_map (M := (induced α).obj M) V j t y

lemma restrict_resTmul (i : U' ⟶ U) (V : Nhds f U) (t : T.carrier.obj (op U))
    (m : M.obj (op V.1)) :
    (restrictAct α T).restrict i (resTmul α T M V t m) =
      resTmul α T M (RelativeBimodule.nhdsMap i V) (T.res i t) m :=
  (restrictAct α T).restrict_tmul (M := (PresheafOfModules.restrictScalars α).obj M) i V t m

lemma restrict_indTmul (i : U' ⟶ U) (V : Nhds f U) (t : T.carrier.obj (op U))
    (y : InducedObj α M V.1) :
    T.restrict i (indTmul α T M V t y) =
      indTmul α T M (RelativeBimodule.nhdsMap i V) (T.res i t) y :=
  T.restrict_tmul (M := (induced α).obj M) i V t y

lemma tensorMapApp_indTmul {M M' : PresheafOfModules.{u} R} (φ : M ⟶ M') (V : Nhds f U)
    (t : T.carrier.obj (op U)) (m : M.obj (op V.1)) :
    T.tensorMapApp ((induced α).map φ) U (indTmul α T M V t (oneTmul α M le_rfl m)) =
      indTmul α T M' V t (oneTmul α M' le_rfl (φ.app _ m)) :=
  (T.tensorMapApp_tmul ((induced α).map φ) V t _).trans
    (congrArg (T.tmul (M := (induced α).obj M') V t) (map_inducedTmul α φ le_rfl 1 m))

variable (U)

/-- `t ⊗ m ↦ t ⊗ (1 ⊗ m)`. -/
def toTensorInduced :
    RestrictedTensor α T M U →ₗ[S.obj (op U)] T.TensorObj ((induced α).obj M) U :=
  (restrictAct α T).lift (RingHom.id _)
    (fun V => AddMonoidHom.mk' (fun t => AddMonoidHom.mk'
        (fun (m : M.obj (op V.1)) => indTmul α T M V t (oneTmul α M le_rfl m))
        fun _ _ => (congrArg (indTmul α T M V t) (oneTmul_add α M le_rfl _ _)).trans
          (indTmul_add α T M V t _ _))
      fun t t' => AddMonoidHom.ext fun m => T.add_tmul (M := (induced α).obj M) V t t' _)
    (fun V s t m => (T.smul_tmul (M := (induced α).obj M) V s t _).symm)
    (fun V c t m => (indTmul_act α T M V ((α.app (op V.1)).hom c) t _).trans
      (congrArg (indTmul α T M V t) ((smul_oneTmul α M le_rfl _ m).trans
        (scalar_oneTmul α M le_rfl c m))))
    (fun V V' j t m => (indTmul_restrict α T M V V' j t _).symm.trans
      (congrArg (indTmul α T M V' t) ((restrict_oneTmul α M j le_rfl m).trans
        (oneTmul_map α M le_rfl j m).symm)))

lemma toTensorInduced_tmul (V : Nhds f U) (t : T.carrier.obj (op U)) (m : M.obj (op V.1)) :
    toTensorInduced α T M U (resTmul α T M V t m) = indTmul α T M V t (oneTmul α M le_rfl m) :=
  (restrictAct α T).lift_tmul (M := (PresheafOfModules.restrictScalars α).obj M) _ _ _ _ _ V t m

variable {U}

/-- Precomposition with the right action. -/
def actPrecomp (V : Nhds f U) :
    R.obj (op V.1) →+* AddMonoid.End (T.carrier.obj (op U) →+ RestrictedTensor α T M U) where
  toFun s := AddMonoidHom.mk'
    (fun g => g.comp (T.act V.2 (MulOpposite.op s)).toAddMonoidHom) fun _ _ => rfl
  map_one' := by
    refine AddMonoidHom.ext fun g => AddMonoidHom.ext fun t => ?_
    change g (T.act V.2 1 t) = g t
    rw [map_one]; rfl
  map_mul' s s' := by
    refine AddMonoidHom.ext fun g => AddMonoidHom.ext fun t => ?_
    change g (T.act V.2 (MulOpposite.op s' * MulOpposite.op s) t) = _
    rw [map_mul]; rfl
  map_zero' := by
    refine AddMonoidHom.ext fun g => AddMonoidHom.ext fun t => ?_
    change g (T.act V.2 0 t) = _
    rw [map_zero]; exact g.map_zero
  map_add' s s' := by
    refine AddMonoidHom.ext fun g => AddMonoidHom.ext fun t => ?_
    change g (T.act V.2 (MulOpposite.op s + MulOpposite.op s') t) = _
    rw [map_add, LinearMap.add_apply, map_add]; rfl

/-- An open containing `V`, as one whose preimage contains `U`. -/
abbrev nhdsUp (V : Nhds f U) {W : Opens Y} (h : V.1 ≤ W) : Nhds f U :=
  ⟨W, V.2.trans ((Opens.map f).map (homOfLE h)).le⟩

/-- `(r, m) ↦ (t ↦ t r ⊗ m)`. -/
def pairing (V : Nhds f U) {W : Opens Y} (h : V.1 ≤ W) :
    R.obj (op V.1) →+ M.obj (op W) →+ T.carrier.obj (op U) →+ RestrictedTensor α T M U :=
  AddMonoidHom.mk' (fun r => AddMonoidHom.mk'
      (fun m => AddMonoidHom.mk'
        (fun t => resTmul α T M (nhdsUp V h) (T.act V.2 (MulOpposite.op r) t) m)
        fun t t' => by rw [map_add, add_resTmul])
      fun m n => AddMonoidHom.ext fun t => resTmul_add α T M (nhdsUp V h) _ m n)
    fun r r' => AddMonoidHom.ext fun m => AddMonoidHom.ext fun t => by
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, MulOpposite.op_add, map_add,
        LinearMap.add_apply, add_resTmul]

lemma pairing_apply (V : Nhds f U) {W : Opens Y} (h : V.1 ≤ W) (r : R.obj (op V.1))
    (m : M.obj (op W)) (t : T.carrier.obj (op U)) :
    pairing α T M V h r m t = resTmul α T M (nhdsUp V h) (T.act V.2 (MulOpposite.op r) t) m := rfl

lemma pairing_mul (V : Nhds f U) {W : Opens Y} (h : V.1 ≤ W) (s r : R.obj (op V.1))
    (m : M.obj (op W)) :
    pairing α T M V h (s * r) m = actPrecomp α T M V s • pairing α T M V h r m :=
  AddMonoidHom.ext fun t => by
    change pairing α T M V h (s * r) m t = pairing α T M V h r m (T.act V.2 (MulOpposite.op s) t)
    rw [pairing_apply, pairing_apply, MulOpposite.op_mul, map_mul]
    rfl

lemma pairing_scalar (V : Nhds f U) {W : Opens Y} (h : V.1 ≤ W) (r : R.obj (op V.1)) (c : k)
    (m : M.obj (op W)) :
    pairing α T M V h (r * (α.app (op V.1)).hom c) m =
      pairing α T M V h r ((α.app (op W)).hom c • m) :=
  AddMonoidHom.ext fun t => by
    rw [pairing_apply, pairing_apply, MulOpposite.op_mul, map_mul]
    refine Eq.trans ?_ ((restrictAct α T).act_tmul (M := (PresheafOfModules.restrictScalars α).obj M) (nhdsUp V h) c _ m)
    exact congrArg (fun x => resTmul α T M (nhdsUp V h) x m)
      ((restrictAct α T).act_map_right (homOfLE h) V.2 c _)

lemma pairing_map (V : Nhds f U) {W W' : Opens Y} (h : V.1 ≤ W') (j : W' ⟶ W)
    (r : R.obj (op V.1)) (m : M.obj (op W)) :
    pairing α T M V (h.trans j.le) r m = pairing α T M V h r (M.map j.op m) :=
  AddMonoidHom.ext fun _ =>
    ((restrictAct α T).tmul_map (M := (PresheafOfModules.restrictScalars α).obj M) (nhdsUp V (h.trans j.le)) (V' := nhdsUp V h) j _ m).symm

/-- `(r ⊗ m, t) ↦ t r ⊗ m`. -/
def inducedPairing (V : Nhds f U) :
    InducedObj α M V.1 →ₛₗ[actPrecomp α T M V]
      (T.carrier.obj (op U) →+ RestrictedTensor α T M U) :=
  (scalarBimodule α).lift (actPrecomp α T M V) (fun W => pairing α T M V (W := W.1) W.2)
    (fun W s r m => pairing_mul α T M V W.2 s r m)
    (fun W c r m => pairing_scalar α T M V W.2 r c m)
    (fun _ W' j r m => pairing_map α T M V W'.2 j r m)

lemma inducedPairing_tmul (V : Nhds f U) {W : Opens Y} (h : V.1 ≤ W) (r : R.obj (op V.1))
    (m : M.obj (op W)) :
    inducedPairing α T M V (inducedTmul α M h r m) = pairing α T M V h r m :=
  (scalarBimodule α).lift_tmul (M := (PresheafOfModules.restrictScalars α).obj M) _ _ _ _ _ ⟨W, h⟩ r m

lemma inducedPairing_smul_left (V : Nhds f U) (s : S.obj (op U)) (t : T.carrier.obj (op U))
    (y : InducedObj α M V.1) :
    inducedPairing α T M V y (s • t) = s • inducedPairing α T M V y t :=
  DFunLike.congr_fun (inducedTmul_ext α
    (φ := (AddMonoidHom.eval (s • t)).comp (inducedPairing α T M V).toAddMonoidHom)
    (ψ := (DistribSMul.toAddMonoidHom _ s).comp
      ((AddMonoidHom.eval t).comp (inducedPairing α T M V).toAddMonoidHom))
    fun W h r m => by
      change inducedPairing α T M V (inducedTmul α M h r m) (s • t) =
        s • inducedPairing α T M V (inducedTmul α M h r m) t
      rw [inducedPairing_tmul, pairing_apply, pairing_apply, map_smul, smul_resTmul]) y

lemma inducedPairing_restrict (V V' : Nhds f U) (j : V'.1 ⟶ V.1) (t : T.carrier.obj (op U))
    (y : InducedObj α M V.1) :
    inducedPairing α T M V' ((scalarBimodule α).restrict j y) t = inducedPairing α T M V y t :=
  DFunLike.congr_fun (inducedTmul_ext α
    (φ := ((AddMonoidHom.eval t).comp (inducedPairing α T M V').toAddMonoidHom).comp
        ((scalarBimodule α).restrict j).toAddMonoidHom)
    (ψ := (AddMonoidHom.eval t).comp (inducedPairing α T M V).toAddMonoidHom)
    fun W h r m => by
      change inducedPairing α T M V' ((scalarBimodule α).restrict j (inducedTmul α M h r m)) t =
        inducedPairing α T M V (inducedTmul α M h r m) t
      rw [restrict_inducedTmul, inducedPairing_tmul, inducedPairing_tmul, pairing_apply,
        pairing_apply, T.act_map_right]) y

variable (U)

/-- `t ⊗ (r ⊗ m) ↦ t r ⊗ m`. -/
def ofTensorInduced :
    T.TensorObj ((induced α).obj M) U →ₗ[S.obj (op U)] RestrictedTensor α T M U :=
  T.lift (RingHom.id _)
    (fun V => AddMonoidHom.mk' (fun t => AddMonoidHom.mk'
        (fun y : InducedObj α M V.1 => inducedPairing α T M V y t)
        fun y y' => DFunLike.congr_fun (map_add (inducedPairing α T M V) y y') t)
      fun t t' => AddMonoidHom.ext fun y => map_add (inducedPairing α T M V y) t t')
    (fun V s t y => inducedPairing_smul_left α T M V s t y)
    (fun V r t y => (DFunLike.congr_fun ((inducedPairing α T M V).map_smulₛₗ r y) t).symm)
    (fun V V' j t y => (inducedPairing_restrict α T M V V' j t y).symm)

lemma ofTensorInduced_tmul (V : Nhds f U) (t : T.carrier.obj (op U)) (y : InducedObj α M V.1) :
    ofTensorInduced α T M U (indTmul α T M V t y) = inducedPairing α T M V y t :=
  T.lift_tmul (M := (induced α).obj M) _ _ _ _ _ V t y

lemma ofTensorInduced_toTensorInduced (x : RestrictedTensor α T M U) :
    ofTensorInduced α T M U (toTensorInduced α T M U x) = x :=
  DFunLike.congr_fun ((restrictAct α T).tensor_ext
    (φ := (ofTensorInduced α T M U).toAddMonoidHom.comp (toTensorInduced α T M U).toAddMonoidHom)
    (ψ := AddMonoidHom.id _) fun V (t : T.carrier.obj (op U)) (m : M.obj (op V.1)) => by
      change ofTensorInduced α T M U (toTensorInduced α T M U (resTmul α T M V t m)) =
        resTmul α T M V t m
      rw [toTensorInduced_tmul, ofTensorInduced_tmul, oneTmul, inducedPairing_tmul, pairing_apply,
        MulOpposite.op_one, map_one]
      rfl) x

lemma toTensorInduced_ofTensorInduced (x : T.TensorObj ((induced α).obj M) U) :
    toTensorInduced α T M U (ofTensorInduced α T M U x) = x :=
  DFunLike.congr_fun (T.tensor_ext
    (φ := (toTensorInduced α T M U).toAddMonoidHom.comp (ofTensorInduced α T M U).toAddMonoidHom)
    (ψ := AddMonoidHom.id _) fun V t (y : InducedObj α M V.1) => by
      change toTensorInduced α T M U (ofTensorInduced α T M U (indTmul α T M V t y)) =
        indTmul α T M V t y
      rw [ofTensorInduced_tmul]
      exact DFunLike.congr_fun (inducedTmul_ext α
        (φ := (toTensorInduced α T M U).toAddMonoidHom.comp
          ((AddMonoidHom.eval t).comp (inducedPairing α T M V).toAddMonoidHom))
        (ψ := AddMonoidHom.mk' (indTmul α T M V t) (indTmul_add α T M V t))
        fun W h r m => by
          change toTensorInduced α T M U (inducedPairing α T M V (inducedTmul α M h r m) t) =
            indTmul α T M V t (inducedTmul α M h r m)
          rw [inducedPairing_tmul, pairing_apply, toTensorInduced_tmul,
            ← indTmul_restrict α T M (nhdsUp V h) V (homOfLE h), restrict_oneTmul, indTmul_act,
            smul_oneTmul]) y) x

/-- `(T ⊗_k M)(U) ≃ (T ⊗_R (R ⊗_k M))(U)`. -/
def tensorInducedEquiv :
    RestrictedTensor α T M U ≃ₗ[S.obj (op U)] T.TensorObj ((induced α).obj M) U :=
  { toTensorInduced α T M U with
    invFun := ofTensorInduced α T M U
    left_inv := ofTensorInduced_toTensorInduced α T M U
    right_inv := toTensorInduced_ofTensorInduced α T M U }

variable {U}

lemma toTensorInduced_restrict (i : U' ⟶ U) (x : RestrictedTensor α T M U) :
    toTensorInduced α T M U' ((restrictAct α T).restrict i x) =
      T.restrict i (toTensorInduced α T M U x) :=
  DFunLike.congr_fun ((restrictAct α T).tensor_ext
    (φ := (toTensorInduced α T M U').toAddMonoidHom.comp ((restrictAct α T).restrict i).toAddMonoidHom)
    (ψ := (T.restrict i).toAddMonoidHom.comp (toTensorInduced α T M U).toAddMonoidHom)
    fun V (t : T.carrier.obj (op U)) (m : M.obj (op V.1)) => by
      change toTensorInduced α T M U' ((restrictAct α T).restrict i (resTmul α T M V t m)) =
        T.restrict i (toTensorInduced α T M U (resTmul α T M V t m))
      rw [toTensorInduced_tmul, restrict_resTmul, restrict_indTmul]
      exact toTensorInduced_tmul α T M U' (RelativeBimodule.nhdsMap i V) (T.res i t) m) x

lemma toTensorInduced_map {M M' : PresheafOfModules.{u} R} (φ : M ⟶ M') (U : Opens X)
    (x : RestrictedTensor α T M U) :
    toTensorInduced α T M' U
        ((restrictAct α T).tensorMapApp ((PresheafOfModules.restrictScalars α).map φ) U x) =
      T.tensorMapApp ((induced α).map φ) U (toTensorInduced α T M U x) :=
  DFunLike.congr_fun ((restrictAct α T).tensor_ext
    (φ := (toTensorInduced α T M' U).toAddMonoidHom.comp
      ((restrictAct α T).tensorMapApp ((PresheafOfModules.restrictScalars α).map φ) U).toAddMonoidHom)
    (ψ := (T.tensorMapApp ((induced α).map φ) U).toAddMonoidHom.comp
      (toTensorInduced α T M U).toAddMonoidHom) fun V (t : T.carrier.obj (op U)) (m : M.obj (op V.1)) => by
      change toTensorInduced α T M' U ((restrictAct α T).tensorMapApp
          ((PresheafOfModules.restrictScalars α).map φ) U (resTmul α T M V t m)) =
        T.tensorMapApp ((induced α).map φ) U (toTensorInduced α T M U (resTmul α T M V t m))
      rw [toTensorInduced_tmul]
      refine (congrArg (toTensorInduced α T M' U) ((restrictAct α T).tensorMapApp_tmul
        ((PresheafOfModules.restrictScalars α).map φ) V t m)).trans ?_
      refine (toTensorInduced_tmul α T M' U V t _).trans ?_
      exact (tensorMapApp_indTmul α T φ V t m).symm) x

/-- `T ⊗_R (R ⊗_k -)` is `T ⊗_k -`. -/
def tensorInducedIso :
    PresheafOfModules.restrictScalars α ⋙ (restrictAct α T).tensor ≅ induced α ⋙ T.tensor :=
  NatIso.ofComponents
    (fun M => PresheafOfModules.isoMk (fun U => (tensorInducedEquiv α T M U.unop).toModuleIso)
      fun _ _ i => ModuleCat.hom_ext (LinearMap.ext fun x => toTensorInduced_restrict α T M i.unop x))
    fun φ => (PresheafOfModules.toPresheaf S).map_injective <| NatTrans.ext <| funext fun U =>
      AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x => toTensorInduced_map α T φ U.unop x)

end ClassicalLanglands.DerivedTensor
