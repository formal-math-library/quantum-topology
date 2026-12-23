import Canon.Lemmas.ClassicalLanglands.DerivedTensor.TensorHom
import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# The composite of two relative bimodules

For relative bimodules `T` along `f : X ⟶ Y` and `T'` along `g : Y ⟶ Z`, the tensor product
`T ⊗_{f⁻¹R} f⁻¹T'` is a relative bimodule along `f ≫ g`, and tensoring with it is tensoring first
with `T'` and then with `T`. Both are left adjoint to `Hom(T', Hom(T, -))`, which gives the
associativity isomorphism.

## Main results

* `ClassicalLanglands.RelativeBimodule.compTensorIso`: associativity of the relative tensor
  product.
-/

noncomputable section

open CategoryTheory TopologicalSpace Opposite Limits

universe u

namespace ClassicalLanglands.RelativeBimodule

variable {X Y Z : TopCat.{u}} {f : X ⟶ Y} {g : Y ⟶ Z} {S : (Opens X)ᵒᵖ ⥤ RingCat.{u}}
  {R : (Opens Y)ᵒᵖ ⥤ RingCat.{u}} {Q : (Opens Z)ᵒᵖ ⥤ RingCat.{u}}
  (T : RelativeBimodule f S R) (T' : RelativeBimodule g R Q)

section Action

variable {U : Opens X} {W : Opens Z} (h : U ≤ (Opens.map (f ≫ g)).obj W)

/-- The part of a neighbourhood of the image of `U` lying over `W`. -/
abbrev nhdsOver (V : Nhds f U) : Nhds f U :=
  ⟨V.1 ⊓ (Opens.map g).obj W, fun _ hx => ⟨V.2 hx, h hx⟩⟩

/-- The right action of `q ∈ Q(W)` on `(T ⊗ T')(U)`. -/
def compActFun (q : Q.obj (op W)) :
    T.TensorObj T'.carrier U →ₗ[S.obj (op U)] T.TensorObj T'.carrier U :=
  T.lift (RingHom.id _)
    (fun V => AddMonoidHom.mk'
      (fun t => AddMonoidHom.mk'
        (fun s : T'.carrier.obj (op V.1) => T.tmul (nhdsOver h V) t
          (T'.act (U := (nhdsOver h V).1) inf_le_right (MulOpposite.op q)
            (T'.res (homOfLE inf_le_left) s)))
        fun s s' => by rw [map_add, map_add, T.tmul_add])
      fun t t' => by ext s; exact T.add_tmul _ _ _ _)
    (fun V a t s => (T.smul_tmul _ a t _).symm)
    (fun V r t s => by
      simp only [AddMonoidHom.mk'_apply]
      rw [T'.res_smul, LinearMap.map_smul, ← T.act_tmul, T.act_map_right])
    (fun V V' j t s => by
      simp only [AddMonoidHom.mk'_apply]
      have e : T'.res (homOfLE (inf_le_left : (nhdsOver h V').1 ≤ V'.1)) (T'.res j s) =
          T'.res (homOfLE (inf_le_inf_right _ j.le) :
              (nhdsOver h V').1 ⟶ (nhdsOver h V).1) (T'.res (homOfLE inf_le_left) s) := by
        rw [← T'.res_comp, ← T'.res_comp]
        rfl
      change _ = T.tmul (nhdsOver h V') t (T'.act (U := (nhdsOver h V').1) _ _
        (T'.res (homOfLE inf_le_left) (T'.res j s)))
      rw [e]
      exact ((congrArg (T.tmul (nhdsOver h V') t)
        (T'.res_act (homOfLE (inf_le_inf_right _ j.le)) inf_le_right q
          (T'.res (homOfLE inf_le_left) s)).symm).trans
        (T.tmul_map (nhdsOver h V) (V' := nhdsOver h V') _ t _)).symm)

lemma compActFun_tmul (q : Q.obj (op W)) (V : Nhds f U) (t : T.carrier.obj (op U))
    (s : T'.carrier.obj (op V.1)) :
    T.compActFun T' h q (T.tmul V t s) = T.tmul (nhdsOver h V) t
      (T'.act (U := (nhdsOver h V).1) inf_le_right (MulOpposite.op q)
        (T'.res (homOfLE inf_le_left) s)) :=
  T.lift_tmul _ _ _ _ _ V t s

/-- On a neighbourhood over `W` the action is the action on the second factor. -/
lemma compActFun_tmul' (q : Q.obj (op W)) (V : Nhds f U) (hV : V.1 ≤ (Opens.map g).obj W)
    (t : T.carrier.obj (op U)) (s : T'.carrier.obj (op V.1)) :
    T.compActFun T' h q (T.tmul V t s) = T.tmul V t (T'.act hV (MulOpposite.op q) s) := by
  rw [compActFun_tmul, ← T'.res_act _ hV]
  exact T.tmul_map V (V' := nhdsOver h V) (homOfLE inf_le_left) t _

/-- The right action of `Q(W)` on `(T ⊗ T')(U)`. -/
def compAct : (Q.obj (op W))ᵐᵒᵖ →+* Module.End (S.obj (op U)) (T.TensorObj T'.carrier U) where
  toFun q := T.compActFun T' h q.unop
  map_one' := LinearMap.toAddMonoidHom_injective <| T.tensor_ext fun V t s => by
    change T.compActFun T' h _ (T.tmul V t s) = T.tmul V t s
    rw [compActFun_tmul, MulOpposite.unop_one, MulOpposite.op_one, map_one, Module.End.one_apply]
    exact T.tmul_map V (V' := nhdsOver h V) (homOfLE inf_le_left) t s
  map_mul' p q := LinearMap.toAddMonoidHom_injective <| T.tensor_ext fun V t s => by
    change T.compActFun T' h _ (T.tmul V t s) =
      T.compActFun T' h p.unop (T.compActFun T' h q.unop (T.tmul V t s))
    rw [compActFun_tmul, compActFun_tmul, T.compActFun_tmul' T' h _ _ inf_le_right,
      MulOpposite.op_unop, map_mul, Module.End.mul_apply, MulOpposite.op_unop,
      MulOpposite.op_unop]
  map_zero' := LinearMap.toAddMonoidHom_injective <| T.tensor_ext fun V t s => by
    change T.compActFun T' h _ (T.tmul V t s) = 0
    rw [compActFun_tmul, MulOpposite.unop_zero, MulOpposite.op_zero, map_zero,
      LinearMap.zero_apply]
    exact (AddMonoidHom.mk' (fun y => T.tmul (nhdsOver h V) t y) fun a b =>
      T.tmul_add (nhdsOver h V) t a b).map_zero
  map_add' p q := LinearMap.toAddMonoidHom_injective <| T.tensor_ext fun V t s => by
    change T.compActFun T' h _ (T.tmul V t s) =
      T.compActFun T' h p.unop (T.tmul V t s) + T.compActFun T' h q.unop (T.tmul V t s)
    simp only [compActFun_tmul, MulOpposite.op_unop]
    rw [map_add, LinearMap.add_apply, T.tmul_add]

end Action

/-- The composite bimodule `T ⊗_{f⁻¹R} f⁻¹T'` along `f ≫ g`. -/
def comp : RelativeBimodule (f ≫ g) S Q where
  carrier := T.tensorObj T'.carrier
  act h := T.compAct T' h
  act_map_left {U U' W} i h q x :=
    DFunLike.congr_fun (T.tensor_ext
      (φ := (T.restrict i).toAddMonoidHom.comp (T.compActFun T' h q).toAddMonoidHom)
      (ψ := (T.compActFun T' (i.le.trans h) q).toAddMonoidHom.comp
        (T.restrict i).toAddMonoidHom) fun V t s => by
          simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, compActFun_tmul,
            restrict_tmul]) x
  act_map_right {U W W'} j h q x :=
    DFunLike.congr_fun (T.tensor_ext
      (φ := (T.compActFun T' h ((Q.map j.op).hom q)).toAddMonoidHom)
      (ψ := (T.compActFun T' (h.trans ((Opens.map (f ≫ g)).map j).le) q).toAddMonoidHom)
      fun V t s => by
        simp only [LinearMap.toAddMonoidHom_coe, compActFun_tmul]
        have hle : (nhdsOver h V).1 ≤ (nhdsOver (h.trans ((Opens.map (f ≫ g)).map j).le) V).1 :=
          inf_le_inf_left _ ((Opens.map g).map j).le
        refine Eq.trans ?_ (T.tmul_map (nhdsOver (h.trans ((Opens.map (f ≫ g)).map j).le) V)
          (V' := nhdsOver h V) (homOfLE hle) t _)
        refine congrArg _ ?_
        change _ = T'.res (homOfLE hle) _
        rw [T'.res_act, ← T'.res_comp, T'.act_map_right]
        rfl) x

variable {N : PresheafOfModules.{u} S} {W : Opens Z}

/-- The value at `t`, of the value at `s`, of a section of `Hom(T', Hom(T, N))`. -/
def value (φ : T'.homSections (T.homObj N) W) {U : Opens X} {V : Opens Y}
    (hV : V ≤ (Opens.map g).obj W) (hU : U ≤ (Opens.map f).obj V) (s : T'.carrier.obj (op V))
    (t : T.carrier.obj (op U)) : N.obj (op U) :=
  (φ.1 ⟨V, hV⟩ s : T.homSections N V).1 ⟨U, hU⟩ t

variable (φ φ' : T'.homSections (T.homObj N) W) {U U' : Opens X} {V V' : Opens Y}
  (hV : V ≤ (Opens.map g).obj W) (hU : U ≤ (Opens.map f).obj V)

lemma value_add_left (s s' : T'.carrier.obj (op V)) (t : T.carrier.obj (op U)) :
    T.value T' φ hV hU (s + s') t = T.value T' φ hV hU s t + T.value T' φ hV hU s' t := by
  unfold value
  rw [map_add]
  rfl

lemma value_add_right (s : T'.carrier.obj (op V)) (t t' : T.carrier.obj (op U)) :
    T.value T' φ hV hU s (t + t') = T.value T' φ hV hU s t + T.value T' φ hV hU s t' :=
  LinearMap.map_add ((φ.1 ⟨V, hV⟩ s : T.homSections N V).1 ⟨U, hU⟩) t t'

lemma value_smul_right (a : S.obj (op U)) (s : T'.carrier.obj (op V)) (t : T.carrier.obj (op U)) :
    T.value T' φ hV hU s (a • t) = a • T.value T' φ hV hU s t :=
  LinearMap.map_smul ((φ.1 ⟨V, hV⟩ s : T.homSections N V).1 ⟨U, hU⟩) a t

lemma value_smul_left (r : R.obj (op V)) (s : T'.carrier.obj (op V))
    (t : T.carrier.obj (op U)) :
    T.value T' φ hV hU (r • s) t = T.value T' φ hV hU s (T.act hU (MulOpposite.op r) t) := by
  unfold value
  rw [map_smul]
  rfl

lemma value_res_left (j : V' ⟶ V) (hU' : U ≤ (Opens.map f).obj V')
    (s : T'.carrier.obj (op V)) (t : T.carrier.obj (op U)) :
    T.value T' φ (j.le.trans hV) hU' (T'.res j s) t = T.value T' φ hV hU s t := by
  unfold value
  rw [φ.2 ⟨V, hV⟩ ⟨V', j.le.trans hV⟩ j s]
  rfl

lemma value_res_right (i : U' ⟶ U) (s : T'.carrier.obj (op V)) (t : T.carrier.obj (op U)) :
    T.value T' φ hV (i.le.trans hU) s (T.res i t) = N.map i.op (T.value T' φ hV hU s t) :=
  (φ.1 ⟨V, hV⟩ s : T.homSections N V).2 ⟨U, hU⟩ ⟨U', i.le.trans hU⟩ i t

variable {hV hU}

/-- A section of `Hom(T', Hom(T, N))` as a section of `Hom(T ⊗ T', N)`, on one open. -/
def joinApp (U : Inside (f ≫ g) W) :
    T.TensorObj T'.carrier U.1 →ₗ[S.obj (op U.1)] N.obj (op U.1) :=
  T.lift (RingHom.id _)
    (fun V => AddMonoidHom.mk'
      (fun t => AddMonoidHom.mk'
        (fun s : T'.carrier.obj (op V.1) =>
          T.value T' φ (V := (nhdsOver U.2 V).1) inf_le_right (nhdsOver U.2 V).2
            (T'.res (homOfLE inf_le_left) s) t)
        fun s s' => by rw [map_add, value_add_left])
      fun t t' => by ext s; exact T.value_add_right T' φ _ _ _ t t')
    (fun V a t s => T.value_smul_right T' φ _ _ a _ t)
    (fun V r t s => by
      simp only [AddMonoidHom.mk'_apply]
      rw [T'.res_smul, value_smul_left, T.act_map_right])
    (fun V V' j t s => by
      simp only [AddMonoidHom.mk'_apply]
      change _ = T.value T' φ _ _ (T'.res (homOfLE inf_le_left) (T'.res j s)) t
      have e : T'.res (homOfLE (inf_le_left : (nhdsOver U.2 V').1 ≤ V'.1)) (T'.res j s) =
          T'.res (homOfLE (inf_le_inf_right _ j.le) :
              (nhdsOver U.2 V').1 ⟶ (nhdsOver U.2 V).1) (T'.res (homOfLE inf_le_left) s) := by
        rw [← T'.res_comp, ← T'.res_comp]
        rfl
      rw [e]
      exact (T.value_res_left T' φ (hV := inf_le_right) (hU := (nhdsOver U.2 V).2) _ _ _ t).symm)

lemma joinApp_tmul (U : Inside (f ≫ g) W) (V : Nhds f U.1) (t : T.carrier.obj (op U.1))
    (s : T'.carrier.obj (op V.1)) :
    T.joinApp T' φ U (T.tmul V t s) =
      T.value T' φ (V := (nhdsOver U.2 V).1) inf_le_right (nhdsOver U.2 V).2
        (T'.res (homOfLE inf_le_left) s) t :=
  T.lift_tmul _ _ _ _ _ V t s

/-- A section of `Hom(T', Hom(T, N))` as a section of `Hom(T ⊗ T', N)`. -/
def join : (T.comp T').homSections N W :=
  ⟨T.joinApp T' φ, fun U U' i x =>
    DFunLike.congr_fun (T.tensor_ext
      (φ := (T.joinApp T' φ U').toAddMonoidHom.comp (T.restrict i).toAddMonoidHom)
      (ψ := (N.map i.op).hom.toAddMonoidHom.comp (T.joinApp T' φ U).toAddMonoidHom)
      fun V t s => by
        change T.joinApp T' φ U' (T.restrict i (T.tmul V t s)) =
          N.map i.op (T.joinApp T' φ U (T.tmul V t s))
        rw [restrict_tmul, joinApp_tmul, joinApp_tmul]
        exact T.value_res_right T' φ (hV := inf_le_right) (hU := (nhdsOver U.2 V).2) i _ t) x⟩

/-- The value on `s` and `t` of a section of `Hom(T ⊗ T', N)`. -/
def splitValue (ψ : (T.comp T').homSections N W) (V : Inside g W) (s : T'.carrier.obj (op V.1)) :
    T.homSections N V.1 :=
  ⟨fun U =>
    { toFun := fun t => ψ.1 ⟨U.1, U.2.trans ((Opens.map f).map (homOfLE V.2)).le⟩
        (T.tmul (⟨V.1, U.2⟩ : Nhds f U.1) t s)
      map_add' := fun t t' => by rw [T.add_tmul]; exact map_add _ _ _
      map_smul' := fun a t => by rw [← T.smul_tmul]; exact LinearMap.map_smul _ a _ },
    fun (U U' : Inside f V.1) (i : U'.1 ⟶ U.1) (t : T.carrier.obj (op U.1)) => by
      refine (congrArg (ψ.1 ⟨U'.1, U'.2.trans ((Opens.map f).map (homOfLE V.2)).le⟩)
        (T.restrict_tmul i ⟨V.1, U.2⟩ t s).symm).trans ?_
      exact ψ.2 ⟨U.1, U.2.trans ((Opens.map f).map (homOfLE V.2)).le⟩
        ⟨U'.1, U'.2.trans ((Opens.map f).map (homOfLE V.2)).le⟩ i (T.tmul (⟨V.1, U.2⟩ : Nhds f U.1) t s)⟩

lemma splitValue_apply (ψ : (T.comp T').homSections N W) (V : Inside g W)
    (s : T'.carrier.obj (op V.1)) (U : Inside f V.1) (t : T.carrier.obj (op U.1)) :
    (T.splitValue T' ψ V s).1 U t = ψ.1 ⟨U.1, U.2.trans ((Opens.map f).map (homOfLE V.2)).le⟩
      (T.tmul (⟨V.1, U.2⟩ : Nhds f U.1) t s) := rfl

/-- A section of `Hom(T ⊗ T', N)` as a section of `Hom(T', Hom(T, N))`. -/
def split (ψ : (T.comp T').homSections N W) : T'.homSections (T.homObj N) W :=
  ⟨fun V =>
    { toFun := fun s => T.splitValue T' ψ V s
      map_add' := fun s s' => T.homSections_ext fun U t => by
        rw [splitValue_apply, T.tmul_add]
        exact map_add _ _ _
      map_smul' := fun r s => T.homSections_ext fun U t => by
        rw [splitValue_apply]
        exact congrArg _ (T.act_tmul ⟨V.1, U.2⟩ r t s).symm },
    fun V V' j s => T.homSections_ext fun U t =>
      congrArg _ (T.tmul_map ⟨V.1, U.2.trans ((Opens.map f).map j).le⟩
        (V' := ⟨V'.1, U.2⟩) j t s)⟩

lemma value_split (ψ : (T.comp T').homSections N W) (s : T'.carrier.obj (op V))
    (t : T.carrier.obj (op U)) :
    T.value T' (T.split T' ψ) hV hU s t =
      ψ.1 ⟨U, hU.trans ((Opens.map f).map (homOfLE hV)).le⟩ (T.tmul (⟨V, hU⟩ : Nhds f U) t s) :=
  rfl

lemma join_add : T.join T' (φ + φ') = T.join T' φ + T.join T' φ' :=
  (T.comp T').homSections_ext fun U x =>
    DFunLike.congr_fun (T.tensor_ext (φ := (T.joinApp T' (φ + φ') U).toAddMonoidHom)
      (ψ := (T.joinApp T' φ U).toAddMonoidHom + (T.joinApp T' φ' U).toAddMonoidHom)
      fun V t s => by
        simp only [AddMonoidHom.add_apply, LinearMap.toAddMonoidHom_coe, joinApp_tmul]
        rfl) x

lemma split_join : T.split T' (T.join T' φ) = φ :=
  T'.homSections_ext fun V s => T.homSections_ext fun U t => by
    change T.joinApp T' φ ⟨U.1, U.2.trans ((Opens.map f).map (homOfLE V.2)).le⟩
      (T.tmul (⟨V.1, U.2⟩ : Nhds f U.1) t s) = T.value T' φ V.2 U.2 s t
    rw [joinApp_tmul]
    exact T.value_res_left T' φ (hV := V.2) (hU := U.2) (homOfLE inf_le_left) _ s t

lemma join_split (ψ : (T.comp T').homSections N W) : T.join T' (T.split T' ψ) = ψ :=
  (T.comp T').homSections_ext fun U x =>
    DFunLike.congr_fun (T.tensor_ext (φ := (T.joinApp T' (T.split T' ψ) U).toAddMonoidHom)
      (ψ := (ψ.1 U).toAddMonoidHom) fun V t s => by
        refine (T.joinApp_tmul T' _ U V t s).trans ((T.value_split T' ψ _ t).trans ?_)
        exact congrArg (ψ.1 U) (T.tmul_map V (V' := nhdsOver U.2 V) (homOfLE inf_le_left) t s)) x

/-- `Hom(T', Hom(T, N)) = Hom(T ⊗ T', N)` on sections. -/
def joinEquiv : T'.homSections (T.homObj N) W ≃+ (T.comp T').homSections N W where
  toFun := T.join T'
  invFun := T.split T'
  left_inv := T.split_join T'
  right_inv := T.join_split T'
  map_add' := T.join_add T'

lemma join_smul (q : Q.obj (op W)) : T.join T' (q • φ) = q • T.join T' φ :=
  (T.comp T').homSections_ext fun U x =>
    DFunLike.congr_fun (T.tensor_ext (φ := (T.joinApp T' (q • φ) U).toAddMonoidHom)
      (ψ := (T.joinApp T' φ U).toAddMonoidHom.comp (T.compActFun T' U.2 q).toAddMonoidHom)
      fun V t s => by
        simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, compActFun_tmul,
          joinApp_tmul]
        change T.value T' φ inf_le_right (nhdsOver U.2 V).2
          (T'.act _ (MulOpposite.op q) (T'.res (homOfLE inf_le_left) s)) t = _
        exact (T.value_res_left T' φ (hV := inf_le_right) (hU := (nhdsOver U.2 V).2)
          _ _ _ t).symm) x

lemma join_homRestrict {W' : Opens Z} (j : W' ⟶ W) :
    T.join T' (T'.homRestrict (T.homObj N) j φ) = (T.comp T').homRestrict N j (T.join T' φ) :=
  (T.comp T').homSections_ext fun U x =>
    DFunLike.congr_fun (T.tensor_ext
      (φ := (T.joinApp T' (T'.homRestrict (T.homObj N) j φ) U).toAddMonoidHom)
      (ψ := (T.joinApp T' φ
        ⟨U.1, U.2.trans ((Opens.map (f ≫ g)).map j).le⟩).toAddMonoidHom) fun V t s => by
      simp only [LinearMap.toAddMonoidHom_coe, joinApp_tmul]
      have hle : (nhdsOver U.2 V).1 ≤
          (nhdsOver (U.2.trans ((Opens.map (f ≫ g)).map j).le) V).1 :=
        inf_le_inf_left _ ((Opens.map g).map j).le
      refine Eq.trans ?_ (T.value_res_left T' φ (hV := inf_le_right)
        (hU := (nhdsOver (U.2.trans ((Opens.map (f ≫ g)).map j).le) V).2)
        (homOfLE hle) (nhdsOver U.2 V).2 _ t)
      rw [← T'.res_comp]
      rfl) x

lemma join_homMap {N' : PresheafOfModules.{u} S} (a : N ⟶ N') :
    T.join T' ((T'.homMap (T.homMap a)).app (op W) φ : T'.homSections (T.homObj N') W) =
      ((T.comp T').homMap a).app (op W) (T.join T' φ) :=
  (T.comp T').homSections_ext fun U x => DFunLike.congr_fun (T.tensor_ext
    (φ := (T.joinApp T' ((T'.homMap (T.homMap a)).app (op W) φ :
      T'.homSections (T.homObj N') W) U).toAddMonoidHom)
    (ψ := (a.app (op U.1)).hom.toAddMonoidHom.comp (T.joinApp T' φ U).toAddMonoidHom)
    fun V t s => by
      simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe]
      refine (T.joinApp_tmul T' _ U V t s).trans ?_
      refine Eq.trans ?_ (congrArg (a.app (op U.1)).hom (T.joinApp_tmul T' φ U V t s).symm)
      rfl) x

/-- `Hom(T', Hom(T, -)) ≅ Hom(T ⊗ T', -)`. -/
def homHomIso : T.hom ⋙ T'.hom ≅ (T.comp T').hom :=
  NatIso.ofComponents
    (fun N => PresheafOfModules.isoMk
      (fun W => LinearEquiv.toModuleIso
        { T.joinEquiv T' (N := N) (W := W.unop) with
          map_smul' := fun q φ => T.join_smul T' φ q })
      fun _ _ j => ModuleCat.hom_ext (LinearMap.ext fun φ => T.join_homRestrict T' φ j.unop))
    fun a => (PresheafOfModules.toPresheaf Q).map_injective <| NatTrans.ext <|
      funext fun _ => AddCommGrpCat.hom_ext (AddMonoidHom.ext fun φ => T.join_homMap T' φ a)

/-- **Associativity**: tensoring with the composite bimodule is tensoring first with `T'`, then
with `T`. -/
def compTensorIso : T'.tensor ⋙ T.tensor ≅ (T.comp T').tensor :=
  ((T'.tensorAdjunction.comp T.tensorAdjunction).ofNatIsoRight (T.homHomIso T')).leftAdjointUniq
    (T.comp T').tensorAdjunction

end ClassicalLanglands.RelativeBimodule
