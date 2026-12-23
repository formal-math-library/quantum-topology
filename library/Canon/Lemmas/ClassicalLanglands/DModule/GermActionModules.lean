import Canon.Lemmas.ClassicalLanglands.RelativeAction

/-!
# The linear maps over the inverse image of a presheaf of rings

For a continuous map `f : X ⟶ Y` and a presheaf of rings `P` on `Y`, the sheaves of modules over
`f⁻¹P` are the sheaves of abelian groups on `X` with compatible actions of the rings `P(V)`. The
linear maps between them are the maps of the sheaves of abelian groups commuting with the actions.

## Main definitions

* `ClassicalLanglands.RelativeAction.homEquiv`: the linear maps are the maps commuting with the
  actions.

## Main results

* `ClassicalLanglands.RelativeAction.existsUnique_toPresheafOfModules_eq`: a presheaf of modules
  over `f⁻¹P` whose sections form a sheaf comes from exactly one compatible action.
-/

noncomputable section

open CategoryTheory TopologicalSpace Opposite

universe u

namespace ClassicalLanglands.RelativeAction

variable {X Y : TopCat.{u}} {f : X ⟶ Y} {P : TopCat.Presheaf RingCat.{u} Y}

/-- A presheaf of modules over `f⁻¹P` whose sections form a sheaf comes from exactly one compatible
action. -/
theorem existsUnique_toPresheafOfModules_eq (M : PresheafOfModules.{u} (inverseImageRing f P).obj)
    (hM : TopCat.Presheaf.IsSheaf M.presheaf) :
    ∃! T : RelativeAction f P, T.toPresheafOfModules = M := by
  obtain ⟨T, hT, hu⟩ := bijective_toSheafOfModules.existsUnique ⟨M, hM⟩
  exact ⟨T, congrArg SheafOfModules.val hT,
    fun T' hT' => hu T' ((SheafOfModules.mk.injEq ..).mpr hT')⟩

variable {T T' : RelativeAction f P}

/-- A map commuting with the actions is linear over `f⁻¹P`. -/
lemma map_smul_of_map_act (φ : T.carrier ⟶ T'.carrier)
    (hφ : ∀ {U : Opens X} {V : Opens Y} (h : U ≤ (Opens.map f).obj V) (r : P.obj (op V))
      (t : T.carrier.obj (op U)), φ.app (op U) (T.act h r t) = T'.act h r (φ.app (op U) t))
    {U : Opens X} (s : germSubring f P U) (t : T.carrier.obj (op U)) :
    φ.app (op U) (T.smul s t) = T'.smul s (φ.app (op U) t) :=
  T'.ext_nhds fun x hx => by
    obtain ⟨W, V, r, hxW, hr⟩ := s.2 x hx
    refine ⟨W, homOfLE hr.1, hxW, ?_⟩
    rw [T'.res_smul s _ r _ hr.2.1 hr, ← NatTrans.naturality_apply, ← NatTrans.naturality_apply,
      T.res_smul s _ r _ hr.2.1 hr, hφ]

/-- The linear maps between the sheaves of modules of two actions are the maps of the sheaves of
abelian groups commuting with the actions. -/
def homEquiv : (T.toSheafOfModules ⟶ T'.toSheafOfModules) ≃
    {φ : T.carrier ⟶ T'.carrier //
      ∀ {U : Opens X} {V : Opens Y} (h : U ≤ (Opens.map f).obj V) (r : P.obj (op V))
        (t : T.carrier.obj (op U)), φ.app (op U) (T.act h r t) = T'.act h r (φ.app (op U) t)} where
  toFun φ := ⟨(PresheafOfModules.toPresheaf _).map φ.val, fun {U V} h r t => by
    rw [← T.smul_toGerms, ← T'.smul_toGerms]
    exact (φ.val.app (op U)).hom.map_smul (toGerms h r) t⟩
  invFun φ := ⟨PresheafOfModules.homMk φ.1 fun _ => map_smul_of_map_act φ.1 φ.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

end ClassicalLanglands.RelativeAction

end
