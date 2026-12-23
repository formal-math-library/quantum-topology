import Canon.Lemmas.ClassicalLanglands.DerivedTensor.StalkTorTensor
import Canon.Lemmas.ClassicalLanglands.SixOperations.Exchange
import Canon.Lemmas.ClassicalLanglands.SixOperations.TransferTorTensor
import Mathlib.Topology.Sheaves.Stalks

/-!
# The exchange map on stalks

Let `f : X ⟶ Y` induce the topology of `X` and let a map of bimodules along identity maps over `f`
be bijective on stalks at a point `x`, the map of rings being surjective there. Then the exchange
map `T ⊗ f_* M ⟶ f_* (T' ⊗ M)` is bijective on stalks at `f x`: it is the map of balanced tensor
products of the stalks given by the stalk maps.

## Main results

* `ClassicalLanglands.RelativeBimodule.bijective_stalk_exchange`
-/

noncomputable section

open CategoryTheory TopologicalSpace Opposite

universe u

namespace BalancedTensorProduct

/-- The map of balanced tensor products over a surjection of rings given by bijective semilinear
maps of the factors is bijective. -/
theorem bijective_of_semilinear {A A' : Type*} [Ring A] [Ring A'] {M N M' N' : Type*}
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup M'] [AddCommGroup N'] [Module Aᵐᵒᵖ M]
    [Module A N] [Module A'ᵐᵒᵖ M'] [Module A' N'] {σ : A →+* A'} (hσ : Function.Surjective σ)
    {u : M →+ M'} {v : N →+ N'} (hu : ∀ a m, u (MulOpposite.op a • m) = MulOpposite.op (σ a) • u m)
    (hv : ∀ a n, v (a • n) = σ a • v n) (hu' : Function.Bijective u) (hv' : Function.Bijective v)
    (F : BalancedTensorProduct A M N →+ BalancedTensorProduct A' M' N')
    (hF : ∀ m n, F (tmul A m n) = tmul A' (u m) (v n)) : Function.Bijective F := by
  let eu := AddEquiv.ofBijective u hu'
  let ev := AddEquiv.ofBijective v hv'
  let G : BalancedTensorProduct A' M' N' →+ BalancedTensorProduct A M N :=
    lift (AddMonoidHom.mk' (fun m => (tmulHom A M N (eu.symm m)).comp ev.symm.toAddMonoidHom)
      fun m m' => by rw [map_add, map_add, AddMonoidHom.add_comp])
      fun m a' n => by
        obtain ⟨a, rfl⟩ := hσ a'
        have h₁ : eu.symm (MulOpposite.op (σ a) • m) = MulOpposite.op a • eu.symm m :=
          eu.symm_apply_eq.2 ((congrArg _ (eu.apply_symm_apply m).symm).trans
            (hu a (eu.symm m)).symm)
        have h₂ : ev.symm (σ a • n) = a • ev.symm n :=
          ev.symm_apply_eq.2 ((congrArg _ (ev.apply_symm_apply n).symm).trans
            (hv a (ev.symm n)).symm)
        show tmulHom A M N (eu.symm _) (ev.symm n) = tmulHom A M N (eu.symm m) (ev.symm _)
        rw [h₁, h₂]
        exact tmulHom_balanced _ _ _
  have hG : ∀ m n, G (tmul A' m n) = tmul A (eu.symm m) (ev.symm n) := fun m n => rfl
  refine (F.toAddEquiv G (addHom_ext fun m n => ?_) (addHom_ext fun m n => ?_)).bijective
  · show G (F (tmul A m n)) = tmul A m n
    rw [hF, hG]
    exact congrArg₂ (tmul A) (eu.symm_apply_apply m) (ev.symm_apply_apply n)
  · show F (G (tmul A' m n)) = tmul A' m n
    rw [hG, hF]
    exact congrArg₂ (tmul A') (eu.apply_symm_apply m) (ev.apply_symm_apply n)

end BalancedTensorProduct

namespace ClassicalLanglands.RelativeBimodule

open DerivedTensor (ringStalk ringGerm stalkObj moduleGerm exists_ringGerm_eq stalkDesc)

variable {X Y : TopCat.{u}} {f : X ⟶ Y}
  {S R : (Opens Y)ᵒᵖ ⥤ RingCat.{u}} {S' R' : (Opens X)ᵒᵖ ⥤ RingCat.{u}}
  (φ : R ⟶ (Opens.map f).op ⋙ R') {ψ : S ⟶ (Opens.map f).op ⋙ S'}
  {w : f ≫ 𝟙 Y = 𝟙 X ≫ f} {T : RelativeBimodule (𝟙 Y) S R} {T' : RelativeBimodule (𝟙 X) S' R'}

/-- The map of the stalks of the rings at `f x` and at `x`. -/
def scalarStalk (x : X) : ringStalk R ((𝟙 Y : Y ⟶ Y) (f x)) →+*
    ringStalk R' ((𝟙 X : X ⟶ X) x) :=
  ((TopCat.Presheaf.stalkFunctor RingCat.{u} (f x)).map φ ≫
    TopCat.Presheaf.stalkPushforward RingCat.{u} f R' x).hom

lemma scalarStalk_germ {x : X} {V : Opens Y} (hV : f x ∈ V) (r : R.obj (op V)) :
    scalarStalk φ x (ringGerm R ((𝟙 Y : Y ⟶ Y) (f x)) V hV r) =
      ringGerm R' ((𝟙 X : X ⟶ X) x) ((Opens.map f).obj V) hV ((φ.app (op V)).hom r) := by
  refine (congrArg (TopCat.Presheaf.stalkPushforward RingCat.{u} f R' x).hom
    (TopCat.Presheaf.stalkFunctor_map_germ_apply (C := RingCat.{u}) V (f x) hV φ r)).trans ?_
  exact ConcreteCategory.congr_hom
    (TopCat.Presheaf.stalkPushforward_germ RingCat.{u} f R' V x hV) _

variable {φ} (θ : SquareHom φ ψ w T T')

/-- The map of the stalks of the bimodules at `f x` and at `x`. -/
def SquareHom.stalkMap (x : X) : T.RightStalk (x := f x) →+ T'.RightStalk (x := x) :=
  stalkDesc (P := T.carrier.presheaf)
    (fun U hU => (T'.rightGerm ((Opens.map f).obj U) x hU).comp (θ.app U))
    fun U U' _ hU' h t => (congrArg (T'.rightGerm ((Opens.map f).obj U') x hU')
      (θ.app_res (homOfLE h) t)).trans
        (T'.rightGerm_res ((Opens.map f).map (homOfLE h)) hU' (θ.app U t))

lemma SquareHom.stalkMap_germ {x : X} {U : Opens Y} (hU : f x ∈ U) (t : T.carrier.obj (op U)) :
    θ.stalkMap x (T.rightGerm U (f x) hU t) =
      T'.rightGerm ((Opens.map f).obj U) x hU (θ.app U t) :=
  DerivedTensor.stalkDesc_germ (P := T.carrier.presheaf) _ _ U hU t

lemma SquareHom.stalkMap_smul {x : X} (r : ringStalk R ((𝟙 Y : Y ⟶ Y) (f x)))
    (t : T.RightStalk (x := f x)) :
    θ.stalkMap x (MulOpposite.op r • t) = MulOpposite.op (scalarStalk φ x r) • θ.stalkMap x t := by
  obtain ⟨V, hV, r, rfl⟩ := exists_ringGerm_eq (y := (𝟙 Y : Y ⟶ Y) (f x)) r
  obtain ⟨U, hU, t, rfl⟩ := T.exists_rightGerm_eq t
  let W : Opens Y := U ⊓ V
  have hW : f x ∈ W := ⟨hU, hV⟩
  rw [← T.rightGerm_res (homOfLE (inf_le_left : W ≤ U)) hW t]
  refine (congrArg (θ.stalkMap x) (T.op_ringGerm_smul hV r (U := W) (fun _ h => h.2) hW _)).trans
    ((θ.stalkMap_germ hW _).trans ?_)
  refine Eq.trans ?_ (congrArg₂ (fun (a : ringStalk R' ((𝟙 X : X ⟶ X) x))
    (b : T'.RightStalk (x := x)) => MulOpposite.op a • b) (scalarStalk_germ φ hV r).symm
    (θ.stalkMap_germ hW _).symm)
  refine Eq.trans ?_ (T'.op_ringGerm_smul (show (𝟙 X) x ∈ (Opens.map f).obj V from hV)
    ((φ.app (op V)).hom r) (U := (Opens.map f).obj W) (fun _ h => h.2) hW _).symm
  exact congrArg (T'.rightGerm ((Opens.map f).obj W) x hW)
    (θ.app_act (U := W) ⟨V, inf_le_right⟩ r _)

variable (φ) in
/-- The stalk of the direct image of a module at `f x`, in the stalk at `x`. -/
def pushStalk (M : PresheafOfModules.{u} R') (x : X) :
    stalkObj ((PresheafOfModules.pushforward φ).obj M) ((𝟙 Y : Y ⟶ Y) (f x)) →+
      stalkObj M ((𝟙 X : X ⟶ X) x) :=
  (TopCat.Presheaf.stalkPushforward AddCommGrpCat.{u} f M.presheaf x).hom

lemma pushStalk_germ (M : PresheafOfModules.{u} R') {x : X} {V : Opens Y} (hV : f x ∈ V)
    (m : ((PresheafOfModules.pushforward φ).obj M).obj (op V)) :
    pushStalk φ M x
        (moduleGerm ((PresheafOfModules.pushforward φ).obj M) V ((𝟙 Y : Y ⟶ Y) (f x)) hV m) =
      moduleGerm M ((Opens.map f).obj V) ((𝟙 X : X ⟶ X) x) hV
        (show M.obj (op ((Opens.map f).obj V)) from m) :=
  ConcreteCategory.congr_hom
    (TopCat.Presheaf.stalkPushforward_germ AddCommGrpCat.{u} f M.presheaf V x hV) m

lemma pushStalk_smul (M : PresheafOfModules.{u} R') {x : X}
    (r : ringStalk R ((𝟙 Y : Y ⟶ Y) (f x)))
    (m : stalkObj ((PresheafOfModules.pushforward φ).obj M) ((𝟙 Y : Y ⟶ Y) (f x))) :
    pushStalk φ M x (r • m) = scalarStalk φ x r • pushStalk φ M x m := by
  obtain ⟨V, hV, r, m, rfl, rfl⟩ := DerivedTensor.exists_germ_pair r m
  refine (congrArg (pushStalk φ M x) (DerivedTensor.moduleGerm_smul
    (M := (PresheafOfModules.pushforward φ).obj M) hV r m).symm).trans
      ((pushStalk_germ M hV _).trans ?_)
  refine Eq.trans ?_ (congrArg₂ (fun (a : ringStalk R' ((𝟙 X : X ⟶ X) x))
    (b : stalkObj M ((𝟙 X : X ⟶ X) x)) => a • b) (scalarStalk_germ φ hV r).symm
    (pushStalk_germ M hV m).symm)
  exact DerivedTensor.moduleGerm_smul (M := M) (show x ∈ (Opens.map f).obj V from hV)
    ((φ.app (op V)).hom r) (show M.obj (op ((Opens.map f).obj V)) from m)

lemma bijective_pushStalk (hf : Topology.IsInducing f) (M : PresheafOfModules.{u} R') (x : X) :
    Function.Bijective (pushStalk φ M x) :=
  (ConcreteCategory.isIso_iff_bijective _).1
    (TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing AddCommGrpCat.{u} hf
      M.presheaf x)

/-- The map of balanced tensor products of the stalks. -/
def stalkExchange (M : PresheafOfModules.{u} R') (x : X) :
    T.StalkTensorObj (x := f x)
      (stalkObj ((PresheafOfModules.pushforward φ).obj M) ((𝟙 Y : Y ⟶ Y) (f x))) →+
      T'.StalkTensorObj (x := x) (stalkObj M ((𝟙 X : X ⟶ X) x)) :=
  T.stalkTensorLift
    (AddMonoidHom.mk' (fun t => (T'.stalkTmul (θ.stalkMap x t)).comp (pushStalk φ M x))
      fun t t' => by rw [map_add, map_add, AddMonoidHom.add_comp])
    fun t r n => by
      change T'.stalkTmul (θ.stalkMap x (MulOpposite.op r • t)) (pushStalk φ M x n) =
        T'.stalkTmul (θ.stalkMap x t) (pushStalk φ M x (r • n))
      rw [θ.stalkMap_smul, pushStalk_smul]
      exact T'.stalkTmul_smul _ _ _

/-- The map of balanced tensor products is bijective if the stalk maps are. -/
theorem bijective_stalkExchange (hf : Topology.IsInducing f) (M : PresheafOfModules.{u} R')
    (x : X) (hR : Function.Surjective (scalarStalk φ x))
    (hT : Function.Bijective (θ.stalkMap x)) :
    Function.Bijective (stalkExchange θ M x) :=
  BalancedTensorProduct.bijective_of_semilinear hR (fun r t => θ.stalkMap_smul r t)
    (fun r n => pushStalk_smul M r n) hT (bijective_pushStalk hf M x) (stalkExchange θ M x)
    fun _ _ => rfl

/-- The exchange map on the stalks at `f x`, followed by the identification of the stalk of a
direct image, is the map of balanced tensor products. -/
theorem stalkTensorEquiv_exchange (M : PresheafOfModules.{u} R') (x : X)
    (z : ↑(TopCat.Presheaf.stalk
      (T.tensor.obj ((PresheafOfModules.pushforward φ).obj M)).presheaf (f x))) :
    T'.stalkTensorEquiv x M
        (TopCat.Presheaf.stalkPushforward AddCommGrpCat.{u} f (T'.tensor.obj M).presheaf x
          ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (f x)).map
            ((PresheafOfModules.toPresheaf S).map ((exchange θ).app M)) z)) =
      stalkExchange θ M x
        (T.stalkTensorEquiv (f x) ((PresheafOfModules.pushforward φ).obj M) z) := by
  obtain ⟨U, hU, z, rfl⟩ := TopCat.Presheaf.exists_germ_eq
    (T.tensor.obj ((PresheafOfModules.pushforward φ).obj M)).presheaf z
  refine DFunLike.congr_fun (T.tensor_ext
    (φ := ((T'.stalkTensorEquiv x M).toAddMonoidHom.comp
      (((TopCat.Presheaf.stalkPushforward AddCommGrpCat.{u} f
          (T'.tensor.obj M).presheaf x).hom).comp
        ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (f x)).map
          ((PresheafOfModules.toPresheaf S).map ((exchange θ).app M))).hom)).comp
      (T.tensorGerm ((PresheafOfModules.pushforward φ).obj M) U (f x) hU))
    (ψ := ((stalkExchange θ M x).comp
      (T.stalkTensorEquiv (f x) ((PresheafOfModules.pushforward φ).obj M)).toAddMonoidHom).comp
      (T.tensorGerm ((PresheafOfModules.pushforward φ).obj M) U (f x) hU))
    fun V t m => ?_) z
  refine Eq.trans ?_ (congrArg (stalkExchange θ M x)
    (T.stalkTensorEquiv_germ ((PresheafOfModules.pushforward φ).obj M) U hU V t m)).symm
  refine Eq.trans ?_ (congrArg₂ (fun a b => T'.stalkTmul a b) (θ.stalkMap_germ hU t)
    (pushStalk_germ M (V.2 hU) m)).symm
  refine Eq.trans (congrArg (T'.stalkTensorEquiv x M) ?_)
    (T'.stalkTensorEquiv_germ M ((Opens.map f).obj U) hU (nhdsPreimage w V) (θ.app U t)
      (show M.obj (op ((Opens.map f).obj V.1)) from m))
  refine (congrArg (TopCat.Presheaf.stalkPushforward AddCommGrpCat.{u} f
    (T'.tensor.obj M).presheaf x).hom
      (TopCat.Presheaf.stalkFunctor_map_germ_apply U (f x) hU _ _)).trans ?_
  refine (ConcreteCategory.congr_hom (TopCat.Presheaf.stalkPushforward_germ AddCommGrpCat.{u} f
    (T'.tensor.obj M).presheaf U x hU) _).trans ?_
  exact congrArg (T'.tensorGerm M ((Opens.map f).obj U) x hU) (exchangeApp_tmul θ M V t m)

/-- **The exchange map is bijective on stalks at points of an embedding.** -/
theorem bijective_stalk_exchange (hf : Topology.IsInducing f) (M : PresheafOfModules.{u} R')
    (x : X) (hR : Function.Surjective (scalarStalk φ x))
    (hT : Function.Bijective (θ.stalkMap x)) :
    Function.Bijective ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (f x)).map
      ((PresheafOfModules.toPresheaf S).map ((exchange θ).app M))) := by
  have hP := (ConcreteCategory.isIso_iff_bijective _).1
    (TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing AddCommGrpCat.{u} hf
      (T'.tensor.obj M).presheaf x)
  have h := (bijective_stalkExchange θ hf M x hR hT).comp
    (T.stalkTensorEquiv (f x) ((PresheafOfModules.pushforward φ).obj M)).bijective
  have e := funext (stalkTensorEquiv_exchange θ M x)
  refine ((Function.Bijective.of_comp_iff'
    ((T'.stalkTensorEquiv x M).bijective.comp hP) _).1 ?_)
  exact (congrArg Function.Bijective e).mpr h

end ClassicalLanglands.RelativeBimodule
