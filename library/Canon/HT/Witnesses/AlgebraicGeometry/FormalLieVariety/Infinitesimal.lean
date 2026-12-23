import Canon.AlgebraicGeometry.FormalLieVariety.Infinitesimal
import Mathlib.AlgebraicGeometry.AffineSpace

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry

noncomputable section

namespace HT.Witnesses.AlgebraicGeometry.FormalLieVariety.Infinitesimal

variable {X : Scheme.{u}}

/-- `Γ(T, O_T) ≃ Γ(X, t_* O_T)`: a global function `r` goes to its restrictions `r|_{t⁻¹U}`. -/
def sectionsPushforwardEquiv {T : Scheme.{u}} (t : T ⟶ X) :
    Γ(T, ⊤) ≃ ((Scheme.Modules.pushforward t).obj (SheafOfModules.unit T.ringCatSheaf)).sections
    where
  toFun r := ⟨fun U => (T.presheaf.map (homOfLE le_top : t ⁻¹ᵁ U.unop ⟶ ⊤).op r :
      Γ(T, t ⁻¹ᵁ U.unop)), fun {U V} f => by
    change T.presheaf.map _ (T.presheaf.map _ r) = _
    rw [← CommRingCat.comp_apply, ← Functor.map_comp]
    rfl⟩
  invFun s := (s.val (op ⊤) : Γ(T, ⊤))
  left_inv r := by
    change T.presheaf.map (homOfLE le_top).op r = r
    rw [show (homOfLE le_top : (⊤ : T.Opens) ⟶ ⊤) = 𝟙 _ from Subsingleton.elim _ _,
      op_id, CategoryTheory.Functor.map_id, CommRingCat.id_apply]
  right_inv s := by
    ext U
    exact s.property (homOfLE le_top).op

/-- `Γ(T, O_T) ≃ Hom(O_X, t_* O_T)`: a global function `r` goes to `1 ↦ r`. -/
def unitHomPushforwardEquiv {T : Scheme.{u}} (t : T ⟶ X) :
    Γ(T, ⊤) ≃ (SheafOfModules.unit X.ringCatSheaf ⟶
      (Scheme.Modules.pushforward t).obj (SheafOfModules.unit T.ringCatSheaf)) :=
  (sectionsPushforwardEquiv t).trans (SheafOfModules.unitHomEquiv _).symm

theorem unitHomPushforwardEquiv_app_top {T : Scheme.{u}} (t : T ⟶ X) (r : Γ(T, ⊤)) :
    (unitHomPushforwardEquiv t r).val.app (op ⊤) (1 : Γ(X, ⊤)) = r := by
  refine (SheafOfModules.unitHomEquiv_apply_coe _ _ (op ⊤)).symm.trans ?_
  rw [unitHomPushforwardEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]
  change T.presheaf.map (homOfLE le_top).op r = r
  rw [show (homOfLE le_top : (⊤ : T.Opens) ⟶ ⊤) = 𝟙 _ from Subsingleton.elim _ _,
    op_id, CategoryTheory.Functor.map_id, CommRingCat.id_apply]

/-- Maps out of `O_X` agree when they agree on `1 ∈ Γ(X, O_X)`. -/
theorem unit_hom_ext {M : X.Modules} {f g : SheafOfModules.unit X.ringCatSheaf ⟶ M}
    (h : f.val.app (op ⊤) (1 : Γ(X, ⊤)) = g.val.app (op ⊤) (1 : Γ(X, ⊤))) : f = g := by
  apply M.unitHomEquiv.injective
  ext U
  rw [← (M.unitHomEquiv f).property (homOfLE le_top).op,
    ← (M.unitHomEquiv g).property (homOfLE le_top).op]
  exact congrArg _ h

/-- `𝔸¹_X(T) ≃ Hom(O_X, t_* O_T)` over `t : T → X`: a point `v` goes to `1 ↦ v^* x`. -/
def affineLineHomEquiv {T : Scheme.{u}} (t : T ⟶ X) :
    {v : T ⟶ 𝔸(PUnit.{u + 1}; X) // v ≫ 𝔸(PUnit.{u + 1}; X) ↘ X = t} ≃
      (SheafOfModules.unit X.ringCatSheaf ⟶
        (Scheme.Modules.pushforward t).obj (SheafOfModules.unit T.ringCatSheaf)) :=
  letI : T.Over X := ⟨t⟩
  ((Equiv.subtypeEquivRight (q := fun v => v.IsOver X) fun _ => ⟨fun h => ⟨h⟩, fun h => h.1⟩).trans
    (AffineSpace.homOverEquiv X)).trans
    ((Equiv.funUnique PUnit _).trans (unitHomPushforwardEquiv t))

theorem affineLineHomEquiv_app_top {T : Scheme.{u}} (t : T ⟶ X)
    (v : {v : T ⟶ 𝔸(PUnit.{u + 1}; X) // v ≫ 𝔸(PUnit.{u + 1}; X) ↘ X = t}) :
    (affineLineHomEquiv t v).val.app (op ⊤) (1 : Γ(X, ⊤)) =
      v.1.appTop (AffineSpace.coord X PUnit.unit) :=
  unitHomPushforwardEquiv_app_top t _

/-- `V(O_X) = 𝔸¹_X`: the total space of the structure sheaf is the affine line over `X`. -/
def totalSpaceUnit (X : Scheme.{u}) :
    Scheme.Modules.TotalSpace (SheafOfModules.unit X.ringCatSheaf) where
  scheme := 𝔸(PUnit.{u + 1}; X)
  π := 𝔸(PUnit.{u + 1}; X) ↘ X
  isAffineHom := inferInstance
  homEquiv := affineLineHomEquiv
  homEquiv_comp {T T'} g t v := by
    apply unit_hom_ext
    refine (affineLineHomEquiv_app_top _ _).trans ?_
    change _ = g.appTop ((affineLineHomEquiv t v).val.app (op ⊤) (1 : Γ(X, ⊤)))
    rw [affineLineHomEquiv_app_top, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]

/-- The affine line `𝔸¹_ℤ → Spec ℤ` as the total space `V(O)` of the structure sheaf of `Spec ℤ`:
its `T`-points are the global functions on `T` (Goerss, *Quasi-coherent sheaves on the moduli
stack of formal groups*, p. 23: `V(F) = Spec_X Sym(F)`, here `Sym(O) = O[x]`). -/
def totalSpaceUnitSpecInt :
    Scheme.Modules.TotalSpace (SheafOfModules.unit (Spec (.of ℤ)).ringCatSheaf) :=
  totalSpaceUnit _

end HT.Witnesses.AlgebraicGeometry.FormalLieVariety.Infinitesimal
