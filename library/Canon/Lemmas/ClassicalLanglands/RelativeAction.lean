/-
Compatible actions of a presheaf of rings are modules over its inverse image.
-/
import Canon.ClassicalLanglands.DModule.GermAction
import Mathlib.Algebra.Category.ModuleCat.Sheaf

/-!
# Modules over the inverse image of a presheaf of rings

Let `f : X ⟶ Y` be a continuous map and `P` a presheaf of rings on `Y`.  A sheaf of modules over the
sheaf of rings `f⁻¹P` is the same thing as a sheaf of abelian groups on whose sections over `U` the
rings `P(V)`, `U ⊆ f⁻¹V`, act compatibly with restriction.

## Main definitions

* `ClassicalLanglands.RelativeAction.toSheafOfModules`: the sheaf of modules of a compatible action.

## Main results

* `ClassicalLanglands.RelativeAction.bijective_toSheafOfModules`: every sheaf of modules over `f⁻¹P`
  comes from exactly one compatible action.
-/

noncomputable section

open CategoryTheory TopologicalSpace Opposite

universe u

namespace ClassicalLanglands.RelativeAction

variable {X Y : TopCat.{u}} {f : X ⟶ Y} {P : TopCat.Presheaf RingCat.{u} Y}

/-- The sheaf of modules over `f⁻¹P` of a compatible action. -/
def toSheafOfModules (T : RelativeAction f P) : SheafOfModules.{u} (inverseImageRing f P) :=
  ⟨T.toPresheafOfModules, T.isSheaf⟩

/-- The action of the rings `P(V)` on a sheaf of modules over `f⁻¹P`. -/
def ofSheafOfModules (M : SheafOfModules.{u} (inverseImageRing f P)) : RelativeAction f P where
  carrier := M.val.presheaf
  isSheaf := M.isSheaf
  act {U _} h :=
    (Module.toAddMonoidEnd ((inverseImageRing f P).obj.obj (op U)) (M.val.obj (op U))).comp
      (toGerms h)
  act_res i h r t := M.val.map_smul i.op (toGerms h r) t
  act_map {U _ _} j h r t := congrArg (fun s : (inverseImageRing f P).obj.obj (op U) =>
      s • (show M.val.obj (op U) from t))
    (Subtype.ext (funext fun x => TopCat.Presheaf.germ_res_apply P j _ (h x.2) r))

theorem ofSheafOfModules_toSheafOfModules (T : RelativeAction f P) :
    ofSheafOfModules T.toSheafOfModules = T := by
  have h : @(ofSheafOfModules T.toSheafOfModules).act = @T.act := by
    funext U V h
    exact RingHom.ext fun r => AddMonoidHom.ext fun t => T.smul_toGerms h r t
  cases T
  simp only [ofSheafOfModules] at h ⊢
  congr 1

/-- The germs of the rings `P(V)` act as the sections of `f⁻¹P`. -/
theorem smul_ofSheafOfModules (M : SheafOfModules.{u} (inverseImageRing f P)) {U : Opens X}
    (s : (inverseImageRing f P).obj.obj (op U)) (t : M.val.obj (op U)) :
    (ofSheafOfModules M).smul (show germSubring f P U from s) t = s • t := by
  refine (ofSheafOfModules M).ext_nhds fun x hx => ?_
  obtain ⟨W, V, r, hxW, hr⟩ := (show germSubring f P U from s).2 x hx
  refine ⟨W, homOfLE hr.1, hxW, ?_⟩
  refine ((ofSheafOfModules M).res_smul _ t r (homOfLE hr.1) hr.2.1 hr).trans ?_
  refine Eq.trans ?_ (M.val.map_smul (homOfLE hr.1).op s t).symm
  exact congrArg (fun s' : (inverseImageRing f P).obj.obj (op W) =>
    s' • (show M.val.obj (op W) from M.val.map (homOfLE hr.1).op t))
    (Subtype.ext (funext fun y => (hr.2.2 y.1 y.2).symm))

/-- A presheaf of modules is determined by its presheaf of abelian groups with the scalar
multiplications. -/
theorem ofPresheaf_presheaf_eq {C : Type*} [Category* C] {R : Cᵒᵖ ⥤ RingCat.{u}}
    (M : PresheafOfModules.{u} R) {m : ∀ U, Module (R.obj U) (M.presheaf.obj U)}
    (hm : m = fun U => inferInstanceAs (Module (R.obj U) (M.obj U)))
    (h : ∀ ⦃U V : Cᵒᵖ⦄ (i : U ⟶ V) (r : R.obj U) (t : M.presheaf.obj U),
      letI := m U; letI := m V; M.presheaf.map i (r • t) = R.map i r • M.presheaf.map i t) :
    @PresheafOfModules.ofPresheaf _ _ R M.presheaf m h = M := by
  subst hm
  rfl

theorem toSheafOfModules_ofSheafOfModules (M : SheafOfModules.{u} (inverseImageRing f P)) :
    (ofSheafOfModules M).toSheafOfModules = M := by
  have h : (ofSheafOfModules M).toPresheafOfModules = M.val :=
    ofPresheaf_presheaf_eq M.val (m := (ofSheafOfModules M).germModule)
      (funext fun U => Module.ext' _ _ (smul_ofSheafOfModules M (U := U.unop))) _
  cases M
  simp only [toSheafOfModules] at h ⊢
  congr 1

/-- **Every sheaf of modules over `f⁻¹P` comes from exactly one compatible action** of the rings
`P(V)`. -/
theorem bijective_toSheafOfModules : Function.Bijective
    (toSheafOfModules : RelativeAction f P → SheafOfModules.{u} (inverseImageRing f P)) :=
  Function.bijective_iff_has_inverse.2
    ⟨ofSheafOfModules, ofSheafOfModules_toSheafOfModules, toSheafOfModules_ofSheafOfModules⟩

end ClassicalLanglands.RelativeAction
