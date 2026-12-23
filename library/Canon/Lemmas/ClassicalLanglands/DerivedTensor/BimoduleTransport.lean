/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.BimoduleIso
import Canon.Lemmas.ClassicalLanglands.SixOperations.TensorSectionMap

/-!
# Bimodules on isomorphic presheaves

A presheaf of groups isomorphic to the one underlying a relative bimodule carries the structure of
an isomorphic bimodule.

## Main definitions

* `ClassicalLanglands.RelativeBimodule.transport`

## Main results

* `ClassicalLanglands.RelativeBimodule.IsoOn.sheafTensorIso_tmul`: the isomorphism of tensor
  products given by one of bimodules takes `t ⊗ m` to `e t ⊗ m`.
-/

noncomputable section

open CategoryTheory TopologicalSpace Opposite

universe u

namespace ClassicalLanglands.RelativeBimodule

variable {X Y : TopCat.{u}} {f : X ⟶ Y}

section Transport

variable {S : (Opens X)ᵒᵖ ⥤ RingCat.{u}} {R : (Opens Y)ᵒᵖ ⥤ RingCat.{u}}
  (T : RelativeBimodule f S R) {P : (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{u}}
  (e : ∀ U : Opens X, P.obj (op U) ≃+ T.carrier.obj (op U))
  (he : ∀ {U U' : Opens X} (i : U' ⟶ U) (x : P.obj (op U)),
    e U' (P.map i.op x) = T.res i (e U x))

/-- A presheaf of groups with the structure of an isomorphic bimodule. -/
def transport : RelativeBimodule f S R where
  carrier := @PresheafOfModules.ofPresheaf _ _ S P (fun U => (e U.unop).module (S.obj U))
    fun U U' i s x => (e U'.unop).injective <| (he i.unop _).trans <| by
      refine (congrArg (T.res i.unop) ((e U.unop).apply_symm_apply _)).trans ?_
      refine (T.res_smul i.unop s _).trans (Eq.trans ?_ ((e U'.unop).apply_symm_apply _).symm)
      exact congrArg _ (he i.unop x).symm
  act {U _} h :=
    letI := (e U).module (S.obj (op U))
    ((e U).linearEquiv (S.obj (op U))).symm.conjRingEquiv.toRingHom.comp (T.act h)
  act_map_left {U U' _} i h r x := (e U').injective <| (he i _).trans <| by
    refine (congrArg (T.res i) ((e U).apply_symm_apply _)).trans ?_
    refine (T.res_act i h r _).trans (Eq.trans ?_ ((e U').apply_symm_apply _).symm)
    exact congrArg _ (he i x).symm
  act_map_right {U _ _} j h r x := congrArg (e U).symm (T.act_map_right j h r (e U x))

/-- It is isomorphic to that bimodule. -/
def transportIso : IsoOn (T.transport e he) T ⊤ where
  app U _ := e U
  app_res i _ x := he i x
  app_smul _ _ _ := (e _).apply_symm_apply _
  app_act _ _ _ _ _ := (e _).apply_symm_apply _

end Transport

/-- The isomorphism of tensor products given by one of bimodules takes `t ⊗ m` to `e t ⊗ m`. -/
theorem IsoOn.sheafTensorIso_tmul {S : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
    {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}} {T T' : RelativeBimodule f S.obj R.obj}
    (e : IsoOn T T' ⊤) (M : SheafOfModules.{u} R) {U : Opens X} (W : Nhds f U)
    (t : T.carrier.obj (op U)) (m : M.val.obj (op W.1)) :
    (e.sheafTensorIso.hom.app M.val).val.app (op U) (T.tensorSection M U (T.tmul W t m)) =
      T'.tensorSection M U (T'.tmul W (e.app U le_top t) m) :=
  (congrArg (fun φ => φ.app (op U) (T.tmul W t m))
    ((PresheafOfModules.sheafificationAdjunction (𝟙 S.obj)).unit.naturality
      (e.tensorIso.hom.app M.val))).symm.trans
        (congrArg (T'.tensorSection M U) (e.tensorApp_tmul M.val W t m))

end ClassicalLanglands.RelativeBimodule

end
