import Canon.Lemmas.ClassicalLanglands.DerivedTensor.StalkFlat
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.StalkTor
import Canon.Lemmas.ClassicalLanglands.SixOperations.BimoduleConstants
import Canon.Lemmas.ClassicalLanglands.SixOperations.EmbeddingLift
import Canon.Lemmas.LanglandsStatement.Semipurity.OpenDirectImage

/-!
# Tensoring with a section of the bimodule

For a module `M` over `A ⊗ A` a section `t` of `T` over `U` gives, on the opens inside `U`, the
map `m ↦ t ⊗ m` into `T ⊗ M`, the tensor product taken for the second action. It commutes with
the first action, is natural in `M`, and turns the second action into the right action on `t`.

## Main definitions

* `ClassicalLanglands.CommutingAction.map_sheafHom_act`
* `ClassicalLanglands.RelativeBimodule.tensorSection`
-/

noncomputable section

open CategoryTheory TopologicalSpace Opposite SheafOfModules LanglandsStatement

universe u

namespace ClassicalLanglands

variable {X : TopCat.{u}} {S R P : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {T : RelativeBimodule (𝟙 X) S.obj R.obj}

/-- An action carried to homomorphisms out of a bimodule acts on the values. -/
theorem CommutingAction.map_sheafHom_act {N : SheafOfModules.{u} S} (a : CommutingAction P N)
    (V : Opens X) (p : P.obj.obj (op V)) (ψ : T.homSections N.val V)
    (U : RelativeBimodule.Inside (𝟙 X) V) (t : T.carrier.obj (op U.1)) :
    (show T.homSections N.val V from (a.map T.isLocalAlong_sheafHom).act V p ψ).1 U t =
      a.act U.1 (P.obj.map (homOfLE U.2).op p) (ψ.1 U t) := by
  have e : (((extendFromOpenUnit V S).app N).val.app (op U.1)
        ((show T.homSections N.val V from (a.map T.isLocalAlong_sheafHom).act V p ψ).1 U t) :
        ((extendFromOpen V S).obj N).val.obj (op U.1)) =
      (a.extendEnd p).val.app (op U.1) (((extendFromOpenUnit V S).app N).val.app (op U.1)
        (ψ.1 U t)) :=
    congrArg (fun χ : T.homSections ((extendFromOpen V S).obj N).val V => χ.1 U t)
      (a.unitEquiv_mapEnd T.isLocalAlong_sheafHom (U := V) (V := V) (le_refl V) p ψ)
  refine (bijective_extendFromOpenUnit_app (M := N) (show U.1 ≤ V from U.2)).1 (e.trans ?_)
  change a.act (V ⊓ U.1) _ (resHom N inf_le_right (ψ.1 U t)) =
    resHom N inf_le_right (a.act U.1 _ (ψ.1 U t))
  refine Eq.trans ?_ (a.map_act (inf_le_right : V ⊓ U.1 ≤ U.1) _ _).symm
  exact congrArg (fun q => a.act (V ⊓ U.1) q (resHom N inf_le_right (ψ.1 U t)))
    (CommutingAction.map_map_apply U.2 inf_le_right p).symm

/-- An action carried to homomorphisms out of a bimodule acts on the values over the whole open. -/
theorem CommutingAction.map_sheafHom_act_self {N : SheafOfModules.{u} S} (a : CommutingAction P N)
    (V : Opens X) (p : P.obj.obj (op V)) (ψ : T.homSections N.val V) (t : T.carrier.obj (op V)) :
    (show T.homSections N.val V from (a.map T.isLocalAlong_sheafHom).act V p ψ).1
      ⟨V, le_refl V⟩ t = a.act V p (ψ.1 ⟨V, le_refl V⟩ t) :=
  (a.map_sheafHom_act V p ψ ⟨V, le_refl V⟩ t).trans
    (congrArg (fun q => a.act V q (ψ.1 ⟨V, le_refl V⟩ t))
      ((congrArg (fun g => P.obj.map g p) (Subsingleton.elim _ (𝟙 (op V)))).trans
        (ConcreteCategory.congr_hom (P.obj.map_id (op V)) p)))

/-- The unit of an adjunction commutes with an action. -/
theorem CommutingAction.isHom_unit {Θ : SheafOfModules.{u} R ⥤ SheafOfModules.{u} S}
    {G : SheafOfModules.{u} S ⥤ SheafOfModules.{u} R} [Θ.Additive] [G.Additive]
    (hΘ : IsLocalAlong (𝟙 X) Θ) (hG : IsLocalAlong (𝟙 X) G) (adj : Θ ⊣ G) {N : SheafOfModules.{u} R}
    (a : CommutingAction P N) : a.IsHom ((a.map hΘ).map hG) (adj.unit.app N) :=
  adj.homEquiv_id N ▸
    (a.isHom_homEquiv_iff hΘ hG adj (a.map hΘ) (𝟙 _)).2 (CommutingAction.isHom_id _)

variable (T) in
/-- The unit of tensoring, at a section of the bimodule. -/
def RelativeBimodule.tensorValue (N : SheafOfModules.{u} R) {U : Opens X}
    (t : T.carrier.obj (op U)) :
    N.val.obj (op U) →+ (T.sheafTensorOnSheaves.obj N).val.obj (op U) :=
  AddMonoidHom.mk' (fun x => (show T.homSections (T.sheafTensorOnSheaves.obj N).val U from
      (T.sheafTensorAdjunction.unit.app N).val.app (op U) x).1 ⟨U, le_refl U⟩ t)
    fun x y => congrArg (fun ψ : T.homSections (T.sheafTensorOnSheaves.obj N).val U =>
      ψ.1 ⟨U, le_refl U⟩ t) (map_add ((T.sheafTensorAdjunction.unit.app N).val.app (op U)).hom x y)

namespace RelativeBimodule

variable {N N' : SheafOfModules.{u} R} {U U' : Opens X}

theorem tensorValue_add (t t' : T.carrier.obj (op U)) (x : N.val.obj (op U)) :
    T.tensorValue N (t + t') x = T.tensorValue N t x + T.tensorValue N t' x :=
  map_add ((show T.homSections (T.sheafTensorOnSheaves.obj N).val U from
    (T.sheafTensorAdjunction.unit.app N).val.app (op U) x).1 ⟨U, le_refl U⟩) t t'

theorem tensorValue_smul (s : S.obj.obj (op U)) (t : T.carrier.obj (op U))
    (x : N.val.obj (op U)) : T.tensorValue N (s • t) x = s • T.tensorValue N t x :=
  ((show T.homSections (T.sheafTensorOnSheaves.obj N).val U from
    (T.sheafTensorAdjunction.unit.app N).val.app (op U) x).1 ⟨U, le_refl U⟩).map_smul s t

theorem tensorValue_act (r : R.obj.obj (op U)) (t : T.carrier.obj (op U))
    (x : N.val.obj (op U)) :
    T.tensorValue N t (r • x) = T.tensorValue N
      (T.act (U := U) (V := U) (le_refl U) (MulOpposite.op r) t) x :=
  congrArg (fun ψ : T.homSections (T.sheafTensorOnSheaves.obj N).val U => ψ.1 ⟨U, le_refl U⟩ t)
    (((T.sheafTensorAdjunction.unit.app N).val.app (op U)).hom.map_smul r x)

theorem resHom_tensorValue (i : U' ≤ U) (t : T.carrier.obj (op U)) (x : N.val.obj (op U)) :
    resHom (T.sheafTensorOnSheaves.obj N) i (T.tensorValue N t x) =
      T.tensorValue N (T.res (homOfLE i) t) (resHom N i x) := by
  refine ((show T.homSections (T.sheafTensorOnSheaves.obj N).val U from
    (T.sheafTensorAdjunction.unit.app N).val.app (op U) x).2 ⟨U, le_refl U⟩ ⟨U', i⟩
      (homOfLE i) t).symm.trans ?_
  exact (congrArg (fun ψ : T.homSections (T.sheafTensorOnSheaves.obj N).val U' =>
    ψ.1 ⟨U', le_refl U'⟩ (T.res (homOfLE i) t)) (PresheafOfModules.naturality_apply
      (T.sheafTensorAdjunction.unit.app N).val (homOfLE i).op x)).symm

theorem map_tensorValue (g : N ⟶ N') (t : T.carrier.obj (op U)) (x : N.val.obj (op U)) :
    (T.sheafTensorOnSheaves.map g).val.app (op U) (T.tensorValue N t x) =
      T.tensorValue N' t (g.val.app (op U) x) :=
  (congrArg (fun φ => (show T.homSections (T.sheafTensorOnSheaves.obj N').val U from
    φ.val.app (op U) x).1 ⟨U, le_refl U⟩ t) (T.sheafTensorAdjunction.unit.naturality g)).symm

/-- An action carried to the tensor product acts on the second factor. -/
theorem tensorValue_action (a : CommutingAction P N) (p : P.obj.obj (op U))
    (t : T.carrier.obj (op U)) (x : N.val.obj (op U)) :
    T.tensorValue N t (a.act U p x) =
      (a.map T.isLocalAlong_sheafTensorOnSheaves).act U p (T.tensorValue N t x) := by
  refine (congrArg (fun ψ : T.homSections (T.sheafTensorOnSheaves.obj N).val U =>
    ψ.1 ⟨U, le_refl U⟩ t) (a.isHom_unit T.isLocalAlong_sheafTensorOnSheaves T.isLocalAlong_sheafHom
      T.sheafTensorAdjunction U p x)).trans ?_
  exact (a.map T.isLocalAlong_sheafTensorOnSheaves).map_sheafHom_act_self (T := T) U p
    ((T.sheafTensorAdjunction.unit.app N).val.app (op U) x) t

end RelativeBimodule

end ClassicalLanglands

end
