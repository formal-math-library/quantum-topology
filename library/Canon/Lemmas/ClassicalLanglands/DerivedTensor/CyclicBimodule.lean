import Canon.Lemmas.ClassicalLanglands.DerivedTensor.Augmentation
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.TensorHomSheaf
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Bimodules free of rank one over the ring acting from the left

Let `σ : R → f_*S` be a map of sheaves of rings. A relative bimodule `T` is the regular one twisted
by `σ` if it has sections `e` over all opens, compatible with restriction, on which `S` acts
freely and transitively and `R` through `σ`. Then `Hom_S(T, -)` is the pushforward along `σ`, so
tensoring with `T` is any left adjoint of the pushforward.

## Main results

* `ClassicalLanglands.RelativeBimodule.IsCyclicOn.sheafHomIso`
* `ClassicalLanglands.RelativeBimodule.IsCyclicOn.sheafTensorIso`
-/

noncomputable section

open CategoryTheory TopologicalSpace Opposite

universe u

namespace ClassicalLanglands.RelativeBimodule

variable {X Y : TopCat.{u}} {f : X ⟶ Y} {S : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}} (T : RelativeBimodule f S.obj R.obj)
  (σ : R ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat.{u}
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj S)
  (e : ∀ U : Opens X, T.carrier.obj (op U))

/-- The value of `σ` on one open. -/
abbrev ringHomAt (V : Opens Y) : R.obj.obj (op V) →+* S.obj.obj (op ((Opens.map f).obj V)) :=
  (σ.hom.app (op V)).hom

/-- The sections `e` trivialise `T` as a left `S`-module and the right action is through `σ`. -/
structure IsCyclicOn : Prop where
  res {U U' : Opens X} (i : U' ⟶ U) : T.res i (e U) = e U'
  bijective (U : Opens X) : Function.Bijective fun s : S.obj.obj (op U) => s • e U
  act {U : Opens X} {V : Opens Y} (h : U ≤ (Opens.map f).obj V) (r : R.obj.obj (op V)) :
    T.act h (MulOpposite.op r) (e U) =
      (S.obj.map (homOfLE h).op).hom (ringHomAt σ V r) • e U

namespace IsCyclicOn

variable {T σ e} (h : T.IsCyclicOn σ e)

/-- The coefficient of a section of `T`. -/
def coord (U : Opens X) : T.carrier.obj (op U) ≃ₗ[S.obj.obj (op U)] S.obj.obj (op U) :=
  (LinearEquiv.ofBijective (LinearMap.toSpanSingleton _ _ (e U)) (h.bijective U)).symm

lemma coord_smul_self (U : Opens X) (t : T.carrier.obj (op U)) : h.coord U t • e U = t :=
  (LinearEquiv.ofBijective (LinearMap.toSpanSingleton _ _ (e U)) (h.bijective U)).apply_symm_apply t

lemma coord_self (U : Opens X) : h.coord U (e U) = 1 :=
  (h.bijective U).1 ((h.coord_smul_self U (e U)).trans (one_smul _ _).symm)

lemma coord_res {U U' : Opens X} (i : U' ⟶ U) (t : T.carrier.obj (op U)) :
    h.coord U' (T.res i t) = (S.obj.map i.op).hom (h.coord U t) := by
  refine (h.bijective U').1 ((h.coord_smul_self U' _).trans ?_)
  conv_lhs => rw [← h.coord_smul_self U t, T.res_smul, h.res]

variable (N : SheafOfModules.{u} S) (V : Opens Y)

/-- The family of maps out of `T` with value `n` at the sections `e`. -/
def family (n : N.val.obj (op ((Opens.map f).obj V))) : T.homSections N.val V :=
  ⟨fun U => (LinearMap.toSpanSingleton _ _ (sectionRestrict N.val (U := U.1) (V := (Opens.map f).obj V) U.2 n)).comp
      (h.coord U.1).toLinearMap, fun U U' i t => by
    change h.coord U'.1 (T.res i t) • sectionRestrict N.val U'.2 n =
      sectionRestrict N.val i.le (h.coord U.1 t • sectionRestrict N.val U.2 n)
    rw [h.coord_res, sectionRestrict_smul, sectionRestrict_comp]
    rfl⟩

lemma family_self (n : N.val.obj (op ((Opens.map f).obj V))) :
    (h.family N V n).1 ⟨_, le_rfl⟩ (e _) = n := by
  change h.coord ((Opens.map f).obj V) (e _) •
    sectionRestrict N.val (U := (Opens.map f).obj V) (V := (Opens.map f).obj V) le_rfl n = n
  rw [h.coord_self, one_smul]
  change N.val.presheaf.map (𝟙 _) n = n
  rw [CategoryTheory.Functor.map_id]
  rfl

lemma family_eval (φ : T.homSections N.val V) : h.family N V (φ.1 ⟨_, le_rfl⟩ (e _)) = φ := by
  refine T.homSections_ext fun U t => ?_
  change h.coord U.1 t • sectionRestrict N.val U.2 (φ.1 ⟨_, le_rfl⟩ (e _)) = φ.1 U t
  rw [show sectionRestrict N.val U.2 (φ.1 ⟨_, le_rfl⟩ (e _)) = φ.1 U (e U.1) from
    (φ.2 ⟨_, le_rfl⟩ U (homOfLE U.2) (e _)).symm.trans (congrArg (φ.1 U) (h.res _))]
  exact (LinearMap.map_smul (φ.1 U) _ _).symm.trans (congrArg _ (h.coord_smul_self U.1 t))

/-- A compatible family of maps out of `T` over `V` is its value on `f⁻¹V`. -/
def homSectionsEquiv : T.homSections N.val V ≃+ N.val.obj (op ((Opens.map f).obj V)) where
  toFun φ := φ.1 ⟨_, le_rfl⟩ (e _)
  invFun := h.family N V
  left_inv := h.family_eval N V
  right_inv := h.family_self N V
  map_add' _ _ := rfl

lemma homSectionsEquiv_smul (r : R.obj.obj (op V)) (φ : T.homSections N.val V) :
    h.homSectionsEquiv N V (r • φ) = ringHomAt σ V r • h.homSectionsEquiv N V φ := by
  change φ.1 ⟨_, le_rfl⟩ (T.act le_rfl (MulOpposite.op r) (e _)) = _
  rw [h.act le_rfl r]
  exact (LinearMap.map_smul (φ.1 ⟨_, le_rfl⟩) _ _).trans
    (congrArg (· • _) (DFunLike.congr_fun (congrArg RingCat.Hom.hom (S.obj.map_id _)) _))

lemma homSectionsEquiv_restrict {V' : Opens Y} (j : V' ⟶ V) (φ : T.homSections N.val V) :
    h.homSectionsEquiv N V' (T.homRestrict N.val j φ) =
      N.val.map ((Opens.map f).map j).op (h.homSectionsEquiv N V φ) :=
  (congrArg (φ.1 ⟨_, ((Opens.map f).map j).le⟩) (h.res ((Opens.map f).map j)).symm).trans
    (φ.2 ⟨_, le_rfl⟩ ⟨_, ((Opens.map f).map j).le⟩ ((Opens.map f).map j) (e _))

lemma homSectionsEquiv_map {N' : SheafOfModules.{u} S} (g : N ⟶ N') (V : Opens Y)
    (φ : T.homSections N.val V) :
    h.homSectionsEquiv N' V ((T.homMap g.val).app (op V) φ) =
      g.val.app (op ((Opens.map f).obj V)) (h.homSectionsEquiv N V φ) := rfl

/-- The same over `R`, acting on the target through `σ`. -/
def homSectionsLinearEquiv :
    (T.homObj N.val).obj (op V) ≃ₗ[R.obj.obj (op V)]
      ((SheafOfModules.pushforward.{u} σ).obj N).val.obj (op V) where
  toAddEquiv := h.homSectionsEquiv N V
  map_smul' := h.homSectionsEquiv_smul N V

/-- `Hom_S(T, N)` is the pushforward of `N` along `σ`. -/
def homObjIso : T.homObj N.val ≅ ((SheafOfModules.pushforward.{u} σ).obj N).val :=
  PresheafOfModules.isoMk
    (fun V => (h.homSectionsLinearEquiv N V.unop).toModuleIso)
    fun _ _ j => ModuleCat.hom_ext (LinearMap.ext fun φ =>
      h.homSectionsEquiv_restrict N _ j.unop φ)

/-- **`Hom_S(T, -)` is the pushforward along `σ`.** -/
def sheafHomIso : T.sheafHom ≅ SheafOfModules.pushforward.{u} σ :=
  NatIso.ofComponents
    (fun N => (SheafOfModules.fullyFaithfulForget R).preimageIso (h.homObjIso N))
    fun {N N'} g => by ext V φ; exact h.homSectionsEquiv_map N g V.unop φ

/-- **Tensoring with `T` is any left adjoint of the pushforward along `σ`.** -/
def sheafTensorIso {L : SheafOfModules.{u} R ⥤ SheafOfModules.{u} S}
    (adj : L ⊣ SheafOfModules.pushforward.{u} σ) : T.sheafTensorOnSheaves ≅ L :=
  (T.sheafTensorAdjunction.ofNatIsoRight h.sheafHomIso).leftAdjointUniq adj

end IsCyclicOn

end ClassicalLanglands.RelativeBimodule
