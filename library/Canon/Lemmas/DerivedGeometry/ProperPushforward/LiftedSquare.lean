import Mathlib.CategoryTheory.NatIso
import Mathlib.CategoryTheory.ObjectProperty.Basic

/-!
# Squares of functors over a square

Let `Ψ` map a square of functors to another one, both commuting up to isomorphism, and let a third
square be mapped to the second one.  If `Ψ` is bijective on the morphisms in question, the third
square is mapped to the first one, compatibly with the isomorphisms of the squares.

## Main results

* `ProperPushforward.exists_lift_iso`: the isomorphisms at the sides of the squares.
* `ProperPushforward.lift_comp_eq`: their compatibility with those of the squares.
-/

namespace ProperPushforward

open CategoryTheory

variable {A D IA ID QA QD : Type*} [Category* A] [Category* D] [Category* IA] [Category* ID]
  [Category* QA] [Category* QD] {jA : A ⥤ IA} {jD : D ⥤ ID} {ΨA : IA ⥤ QA} {ΨD : ID ⥤ QD}
  {iA : A ⥤ QA} {iD : D ⥤ QD} (ψA : jA ⋙ ΨA ≅ iA) (ψD : jD ⋙ ΨD ≅ iD) {F : A ⥤ D} {IF : IA ⥤ ID}
  {QF : QA ⥤ QD} (θF : ΨA ⋙ QF ≅ IF ⋙ ΨD) (rF : iA ⋙ QF ≅ F ⋙ iD)
  {K : ObjectProperty ID} (hK : ∀ x y, K y → Function.Bijective (ΨD.map : (x ⟶ y) → _))

include hK in
/-- Functors `F` and `IF` over one functor `QF` are identified along `j` when `ΨD` is bijective on
morphisms to the values of the two composites. -/
theorem exists_lift_iso (h₁ : ∀ a, K (IF.obj (jA.obj a))) (h₂ : ∀ a, K (jD.obj (F.obj a))) :
    ∃ e : jA ⋙ IF ≅ F ⋙ jD, ∀ a, ΨD.map (e.hom.app a) = θF.inv.app (jA.obj a) ≫
      QF.map (ψA.hom.app a) ≫ rF.hom.app a ≫ ψD.inv.app (F.obj a) := by
  let κ (a : A) : ΨD.obj (IF.obj (jA.obj a)) ≅ ΨD.obj (jD.obj (F.obj a)) :=
    (θF.app (jA.obj a)).symm ≪≫ QF.mapIso (ψA.app a) ≪≫ rF.app a ≪≫ (ψD.app (F.obj a)).symm
  choose e he using fun a => (hK _ _ (h₂ a)).2 (κ a).hom
  choose e' he' using fun a => (hK _ _ (h₁ a)).2 (κ a).inv
  let i (a : A) : IF.obj (jA.obj a) ≅ jD.obj (F.obj a) :=
    ⟨e a, e' a, (hK _ _ (h₁ a)).1 (by rw [ΨD.map_comp, he, he', (κ a).hom_inv_id, ΨD.map_id]),
      (hK _ _ (h₂ a)).1 (by rw [ΨD.map_comp, he, he', (κ a).inv_hom_id, ΨD.map_id])⟩
  refine ⟨NatIso.ofComponents i fun {a a'} f => (hK _ _ (h₂ a')).1 ?_, fun a => he a⟩
  have h₃ := θF.inv.naturality (jA.map f)
  have h₄ := congrArg QF.map (ψA.hom.naturality f)
  have h₅ := rF.hom.naturality f
  have h₆ := ψD.inv.naturality (F.map f)
  simp only [Functor.comp_obj, Functor.comp_map, Functor.map_comp] at h₃ h₄ h₅ h₆
  simp only [i, κ, he, Functor.map_comp, Functor.comp_map, Functor.comp_obj, Iso.trans_hom,
    Iso.symm_hom, Iso.app_inv, Iso.app_hom, Functor.mapIso_hom, Category.assoc, ← h₆]
  rw [← reassoc_of% h₅, ← reassoc_of% h₄, ← reassoc_of% h₃]

variable {B C IB IC QB QC : Type*} [Category* B] [Category* C] [Category* IB] [Category* IC]
  [Category* QB] [Category* QC] {jB : B ⥤ IB} {jC : C ⥤ IC} {ΨB : IB ⥤ QB} {ΨC : IC ⥤ QC}
  {iB : B ⥤ QB} {iC : C ⥤ QC} (ψB : jB ⋙ ΨB ≅ iB) (ψC : jC ⋙ ΨC ≅ iC) {P : B ⥤ A} {IP : IB ⥤ IA}
  {QP : QB ⥤ QA} (θP : ΨB ⋙ QP ≅ IP ⋙ ΨA) (rP : iB ⋙ QP ≅ P ⋙ iA) {F' : B ⥤ C} {IF' : IB ⥤ IC}
  {QF' : QB ⥤ QC} (θF' : ΨB ⋙ QF' ≅ IF' ⋙ ΨC) (rF' : iB ⋙ QF' ≅ F' ⋙ iC) {G : C ⥤ D}
  {IG : IC ⥤ ID} {QG : QC ⥤ QD} (θG : ΨC ⋙ QG ≅ IG ⋙ ΨD) (rG : iC ⋙ QG ≅ G ⋙ iD)
  {β₀ : P ⋙ F ≅ F' ⋙ G} {α : IP ⋙ IF ≅ IF' ⋙ IG} {β : QP ⋙ QF ≅ QF' ⋙ QG}
  {eP : jB ⋙ IP ≅ P ⋙ jA} {eF : jA ⋙ IF ≅ F ⋙ jD} {eF' : jB ⋙ IF' ≅ F' ⋙ jC}
  {eG : jC ⋙ IG ≅ G ⋙ jD}

include hK in
/-- The identifications along `j` are compatible with the isomorphisms of the squares when those
along `Ψ` and along the composites are. -/
theorem lift_comp_eq (hD : ∀ d, K (jD.obj d))
    (hP : ∀ b, ΨA.map (eP.hom.app b) = θP.inv.app (jB.obj b) ≫ QP.map (ψB.hom.app b) ≫
      rP.hom.app b ≫ ψA.inv.app (P.obj b))
    (hF : ∀ a, ΨD.map (eF.hom.app a) = θF.inv.app (jA.obj a) ≫ QF.map (ψA.hom.app a) ≫
      rF.hom.app a ≫ ψD.inv.app (F.obj a))
    (hF' : ∀ b, ΨC.map (eF'.hom.app b) = θF'.inv.app (jB.obj b) ≫ QF'.map (ψB.hom.app b) ≫
      rF'.hom.app b ≫ ψC.inv.app (F'.obj b))
    (hG : ∀ c, ΨD.map (eG.hom.app c) = θG.inv.app (jC.obj c) ≫ QG.map (ψC.hom.app c) ≫
      rG.hom.app c ≫ ψD.inv.app (G.obj c))
    (hΨ : ∀ y, QF.map (θP.hom.app y) ≫ θF.hom.app (IP.obj y) ≫ ΨD.map (α.hom.app y) =
      β.hom.app (ΨB.obj y) ≫ QG.map (θF'.hom.app y) ≫ θG.hom.app (IF'.obj y))
    (hr : ∀ b, rF.inv.app (P.obj b) ≫ QF.map (rP.inv.app b) ≫ β.hom.app (iB.obj b) ≫
      QG.map (rF'.hom.app b) ≫ rG.hom.app (F'.obj b) = iD.map (β₀.hom.app b)) (b : B) :
    IF.map (eP.hom.app b) ≫ eF.hom.app (P.obj b) ≫ jD.map (β₀.hom.app b) =
      α.hom.app (jB.obj b) ≫ IG.map (eF'.hom.app b) ≫ eG.hom.app (F'.obj b) := by
  refine (hK _ _ (hD _)).1 ?_
  have n₁ := θF.inv.naturality (eP.hom.app b)
  have n₂ := θG.inv.naturality (eF'.hom.app b)
  have n₃ := ψD.inv.naturality (β₀.hom.app b)
  have n₄ := β.hom.naturality (ψB.hom.app b)
  have c₁ := (QF.mapIso (ψA.app (P.obj b))).inv_hom_id
  have c₂ := (QG.mapIso (ψC.app (F'.obj b))).inv_hom_id
  have c₃ := (QF.mapIso (θP.app (jB.obj b))).inv_hom_id
  have c₄ := (QG.mapIso (θF'.app (jB.obj b))).inv_hom_id
  have c₅ := (QF.mapIso (rP.app b)).hom_inv_id
  simp only [Functor.comp_obj, Functor.comp_map, Functor.mapIso_inv, Functor.mapIso_hom,
    Iso.app_inv, Iso.app_hom] at n₁ n₂ n₃ n₄ c₁ c₂ c₃ c₄ c₅
  have key : θF.inv.app (IP.obj (jB.obj b)) ≫ QF.map (θP.inv.app (jB.obj b)) ≫
      β.hom.app (ΨB.obj (jB.obj b)) = ΨD.map (α.hom.app (jB.obj b)) ≫
        θG.inv.app (IF'.obj (jB.obj b)) ≫ QG.map (θF'.inv.app (jB.obj b)) := by
    rw [← cancel_mono (QG.map (θF'.hom.app (jB.obj b)) ≫ θG.hom.app (IF'.obj (jB.obj b)))]
    simp [← hΨ, reassoc_of% c₃, reassoc_of% c₄]
  simp only [Functor.map_comp, hF, hG, Functor.comp_obj, Category.assoc]
  rw [reassoc_of% n₁, reassoc_of% n₂, hP, hF', ← n₃]
  simp only [Functor.map_comp, Category.assoc, Functor.comp_obj]
  rw [reassoc_of% c₁, reassoc_of% c₂, ← hr b]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc, Functor.comp_obj]
  rw [reassoc_of% c₅, reassoc_of% n₄, reassoc_of% key]

end ProperPushforward
