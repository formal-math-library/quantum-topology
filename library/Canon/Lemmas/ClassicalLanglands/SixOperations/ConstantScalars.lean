import Canon.Lemmas.ClassicalLanglands.SixOperations.PairRing

/-!
# Multiplication by constants

Central constants in a sheaf of rings multiply every sheaf of modules over it. When a functor
local along a map takes these multiplications to those of the constants of its target, the actions
on its values of a commuting action have the constants again.

## Main definitions

* `ClassicalLanglands.CentralConstants.scalarEnd`: multiplication by a constant.
* `ClassicalLanglands.CentralConstants.Preserved`: a functor takes them to each other.
* `ClassicalLanglands.CommutingAction.HasConstants.map`,
  `ClassicalLanglands.CommutingAction.HasConstants.pullback`.
-/

noncomputable section

open CategoryTheory TopologicalSpace Opposite

universe u

namespace ClassicalLanglands

variable {X Y : TopCat.{u}} {f : X ⟶ Y} {K : Type u} [CommRing K]
  {S P : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  {S' : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}

namespace CentralConstants

variable (α : CentralConstants K S) (α' : CentralConstants K S')

/-- The germs of a constant are the constant. -/
theorem toGerms_toRingHom {U : Opens X} {V : Opens Y} (h : U ≤ (Opens.map f).obj V) (c : K) :
    (toGerms h (α.toRingHom V c) : (inverseImageRing f S.obj).obj.obj (op U)) =
      (α.pullback f).toRingHom U c :=
  Subtype.ext (funext fun y => (congrArg _ (α.map (homOfLE (le_top : V ≤ ⊤)) c).symm).trans
    (TopCat.Presheaf.germ_res_apply S.obj (homOfLE le_top) (f y.1) (h y.2) _))

/-- Multiplication by a constant. -/
def scalarEnd (c : K) (N : SheafOfModules.{u} S) : N ⟶ N :=
  homOfApp (fun U => DistribSMul.toAddMonoidHom (N.val.obj (op U)) (α.toRingHom U c))
    (fun {U U'} h x => by
      change α.toRingHom U' c • resHom N h x = resHom N h (α.toRingHom U c • x)
      rw [resHom_smul, α.map (homOfLE h)])
    fun U r x => by
      change α.toRingHom U c • r • x = r • α.toRingHom U c • x
      rw [smul_smul, smul_smul, α.comm]

theorem scalarEnd_app (c : K) (N : SheafOfModules.{u} S) (U : Opens Y) (x : N.val.obj (op U)) :
    (α.scalarEnd c N).val.app (op U) x = α.toRingHom U c • x :=
  rfl

theorem scalarEnd_comp (c : K) {N M : SheafOfModules.{u} S} (g : N ⟶ M) :
    α.scalarEnd c N ≫ g = g ≫ α.scalarEnd c M :=
  SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun U => ModuleCat.hom_ext <|
    LinearMap.ext fun x => (g.val.app U).hom.map_smul (α.toRingHom U.unop c) x

/-- A functor takes multiplications by constants to the same. -/
def Preserved (Θ : SheafOfModules.{u} S ⥤ SheafOfModules.{u} S') : Prop :=
  ∀ (c : K) (N : SheafOfModules.{u} S), Θ.map (α.scalarEnd c N) = α'.scalarEnd c (Θ.obj N)

variable {α α'}

/-- A composite of such functors is one. -/
theorem Preserved.comp {W : TopCat.{u}} {S'' : Sheaf (Opens.grothendieckTopology W) RingCat.{u}}
    {α'' : CentralConstants K S''} {Θ : SheafOfModules.{u} S ⥤ SheafOfModules.{u} S'}
    {Θ' : SheafOfModules.{u} S' ⥤ SheafOfModules.{u} S''} (h : α.Preserved α' Θ)
    (h' : α'.Preserved α'' Θ') : α.Preserved α'' (Θ ⋙ Θ') :=
  fun c N => (congrArg Θ'.map (h c N)).trans (h' c _)

/-- A right adjoint of such a functor is one. -/
theorem Preserved.rightAdjoint {Θ : SheafOfModules.{u} S ⥤ SheafOfModules.{u} S'}
    {G : SheafOfModules.{u} S' ⥤ SheafOfModules.{u} S} (h : α.Preserved α' Θ) (adj : Θ ⊣ G) :
    α'.Preserved α G := fun c M => by
  refine (adj.homEquiv _ _).symm.injective ?_
  rw [adj.homEquiv_counit, adj.homEquiv_counit, adj.counit_naturality, h]
  exact (α'.scalarEnd_comp c (adj.counit.app M)).symm

/-- A left adjoint of such a functor is one. -/
theorem Preserved.leftAdjoint {G : SheafOfModules.{u} S' ⥤ SheafOfModules.{u} S}
    {Θ : SheafOfModules.{u} S ⥤ SheafOfModules.{u} S'} (h : α'.Preserved α G) (adj : Θ ⊣ G) :
    α.Preserved α' Θ := fun c N => by
  refine (adj.homEquiv _ _).injective ?_
  rw [adj.homEquiv_unit, adj.homEquiv_unit, adj.unit_naturality, h]
  exact α.scalarEnd_comp c (adj.unit.app N)

end CentralConstants

namespace CommutingAction

variable {α : CentralConstants K S} {α' : CentralConstants K S'} {β : CentralConstants K P}
  {N : SheafOfModules.{u} S} {a : CommutingAction P N}
  {Θ : SheafOfModules.{u} S ⥤ SheafOfModules.{u} S'} (hΘ : IsLocalAlong f Θ)

/-- The constants act on the values of a functor as constants. -/
theorem HasConstants.mapEnd_constant (ha : a.HasConstants α.toRingHom β.toRingHom)
    (hp : α.Preserved α' Θ) {U : Opens X} {V : Opens Y} (h : U ≤ (Opens.map f).obj V) (c : K)
    (x : (Θ.obj N).val.obj (op U)) :
    a.mapEnd hΘ h (β.toRingHom V c) x = α'.toRingHom U c • x := by
  have e : a.extendEnd (β.toRingHom V c) = α.scalarEnd c ((extendFromOpen V S).obj N) :=
    extendFromOpen_hom_ext fun W (y : N.val.obj (op (V ⊓ W))) => by
      refine (congrArg (fun q => a.act (V ⊓ W) q y) (β.map (homOfLE inf_le_left) c)).trans ?_
      refine (ha (V ⊓ W) c y).trans ?_
      exact congrArg (fun r => r • y) (α.map (homOfLE (inf_le_right : V ⊓ W ≤ W)) c).symm
  refine (hΘ.unitEquiv h N).injective ?_
  refine (a.unitEquiv_mapEnd hΘ h _ x).trans ?_
  rw [e, hp, map_smul]
  rfl

/-- The action along the identity has the constants again. -/
theorem HasConstants.map {S₁ : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
    {α₁ : CentralConstants K S₁} {Θ₁ : SheafOfModules.{u} S ⥤ SheafOfModules.{u} S₁}
    [Θ₁.Additive] (hΘ₁ : IsLocalAlong (𝟙 Y) Θ₁) (ha : a.HasConstants α.toRingHom β.toRingHom)
    (hp : α.Preserved α₁ Θ₁) : (a.map hΘ₁).HasConstants α₁.toRingHom β.toRingHom :=
  fun V c x => ha.mapEnd_constant hΘ₁ hp (U := V) (V := V) (le_refl V) c x

/-- The action of the inverse image has the constants again. -/
theorem HasConstants.pullback [Θ.Additive] (ha : a.HasConstants α.toRingHom β.toRingHom)
    (hp : α.Preserved α' Θ) :
    (a.pullback hΘ).HasConstants α'.toRingHom (β.pullback f).toRingHom :=
  fun U c x => (a.pullback_act_toGerms hΘ (U := U) (V := ⊤) (fun _ _ => trivial) _ x).trans
    (ha.mapEnd_constant hΘ hp _ c x)

end CommutingAction

end ClassicalLanglands

end
