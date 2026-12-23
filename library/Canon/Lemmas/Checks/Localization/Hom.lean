import Mathlib.CategoryTheory.Localization.Opposite
import Mathlib.CategoryTheory.Yoneda

/-!
# Morphisms of a localisation as elements of a presheaf

Let `L` be a localisation of a category at a class `W` of morphisms, `w : b ⟶ b'` in `W` and `P` a
presheaf of sets that turns `W` into bijections.  Suppose that an element `z` of `P` at `b'`
generates `P`, and that two morphisms to `b'` with the same value at `z` have the same image under
`L`.  Then the morphisms from `L a` to `L b` are the elements of `P` at `a`.

In homotopy theory `b'` is a fibrant model of `b` and `P` sends `a` to the components of a mapping
space from `a` to `b`.

## Main results

* `Checks.LocalizedHom.exists_equiv`
-/

universe t v₁ v₂ u₁ u₂

open CategoryTheory Opposite

namespace Checks.LocalizedHom

variable {C : Type u₁} [Category.{v₁} C] {C' : Type u₂} [Category.{v₂} C'] (L : C ⥤ C')
  (W : MorphismProperty C) [L.IsLocalization W]

/-- **Morphisms of a localisation as elements of a presheaf.**  The bijection is natural in the
source, and the image of a morphism `f : a ⟶ b` goes to the value of `f ≫ w` at the generator. -/
theorem exists_equiv {P : Cᵒᵖ ⥤ Type t} (hP : W.op.IsInvertedBy P) {b b' : C} (w : b ⟶ b')
    (hw : W w) (z : P.obj (op b'))
    (hz : ∀ {a : C} (x : P.obj (op a)), ∃ f : a ⟶ b', P.map f.op z = x)
    (hL : ∀ {a : C} (f g : a ⟶ b'), P.map f.op z = P.map g.op z → L.map f = L.map g) :
    ∃ e : ∀ a, (L.obj a ⟶ L.obj b) ≃ P.obj (op a),
      (∀ {a : C} (f : a ⟶ b), e a (L.map f) = P.map (f ≫ w).op z) ∧
        ∀ {a a' : C} (g : a ⟶ a') (m : L.obj a' ⟶ L.obj b),
          e a (L.map g ≫ m) = P.map g.op (e a' m) := by
  have : IsIso (L.map w) := Localization.inverts L W w hw
  let P' : Cᵒᵖ ⥤ Type (max t v₂) := P ⋙ uliftFunctor.{v₂}
  have hP' : W.op.IsInvertedBy P' := fun _ _ f hf => by
    have := hP f hf
    exact inferInstanceAs (IsIso (uliftFunctor.{v₂}.map (P.map f)))
  let H : C'ᵒᵖ ⥤ Type (max t v₂) := Localization.lift P' hP' L.op
  let ε : L.op ⋙ H ≅ P' := Localization.fac P' hP' L.op
  let Y : C'ᵒᵖ ⥤ Type (max t v₂) := yoneda.obj (L.obj b) ⋙ uliftFunctor.{t}
  -- the candidate inverse, first on `C`
  have hr : ∀ {a : C} (f : a ⟶ b') (x : P.obj (op a)), P.map f.op z = x →
      L.map (hz x).choose = L.map f := fun f x hx => hL _ _ ((hz x).choose_spec.trans hx.symm)
  let r : P' ⟶ L.op ⋙ Y :=
    { app := fun a => ↾fun x => ⟨L.map (hz x.down).choose ≫ inv (L.map w)⟩
      naturality := fun a a' g => by
        ext x
        refine ULift.ext _ _ ?_
        change L.map (hz (P.map g x.down)).choose ≫ inv (L.map w) =
          L.map g.unop ≫ L.map (hz x.down).choose ≫ inv (L.map w)
        rw [hr (g.unop ≫ (hz x.down).choose) _ ?_, L.map_comp, Category.assoc]
        rw [op_comp, Quiver.Hom.op_unop, P.map_comp_apply, (hz x.down).choose_spec] }
  let R : H ⟶ Y := Localization.liftNatTrans L.op W.op P' (L.op ⋙ Y) H Y r
  have hR : ∀ {a : C} (y : P'.obj (op a)),
      R.app (op (L.obj a)) (ε.inv.app (op a) y) = r.app (op a) y := fun {a} y => by
    have h := congrArg (fun t => t (ε.inv.app (op a) y))
      (congrArg ConcreteCategory.hom
        (Localization.liftNatTrans_app L.op W.op P' (L.op ⋙ Y) H Y r (op a)))
    refine h.trans ?_
    refine (congrArg (fun t => r.app (op a) t) ?_ : _)
    exact ε.inv_hom_id_app_apply (op a) y
  let x₀ : H.obj (op (L.obj b)) := ε.inv.app (op b) ⟨P.map w.op z⟩
  have hmap : ∀ {a a' : C} (g : a ⟶ a') (y : P'.obj (op a')),
      H.map (L.map g).op (ε.inv.app (op a') y) = ε.inv.app (op a) (P'.map g.op y) :=
    fun g y => (NatTrans.naturality_apply ε.inv g.op y).symm
  have hx₀ : ∀ {a : C} (f : a ⟶ b'),
      H.map (L.map f ≫ inv (L.map w)).op x₀ = ε.inv.app (op a) ⟨P.map f.op z⟩ := fun {a} f => by
    have h : H.map (inv (L.map w)).op x₀ = ε.inv.app (op b') ⟨z⟩ := by
      have h' : x₀ = H.map (L.map w).op (ε.inv.app (op b') ⟨z⟩) := (hmap w ⟨z⟩).symm
      rw [h', ← H.map_comp_apply, ← op_comp, IsIso.inv_hom_id, op_id, H.map_id_apply]
    rw [op_comp, H.map_comp_apply, h]
    exact hmap f ⟨z⟩
  let E : ∀ a, (L.obj a ⟶ L.obj b) → P.obj (op a) := fun a m =>
    (ε.hom.app (op a) (H.map m.op x₀)).down
  have hE : ∀ a, Function.Bijective (E a) := fun a => by
    refine ⟨fun m m' h => ?_, fun x => ?_⟩
    · have h' : H.map m.op x₀ = H.map m'.op x₀ :=
        (ε.hom_inv_id_app_apply (op a) _).symm.trans ((congrArg (ε.inv.app (op a))
          (ULift.down_injective h)).trans (ε.hom_inv_id_app_apply (op a) _))
      have key : ∀ m : L.obj a ⟶ L.obj b, R.app (op (L.obj a)) (H.map m.op x₀) = ⟨m⟩ := fun m => by
        refine (NatTrans.naturality_apply R m.op x₀).trans
          ((congrArg (Y.map m.op) (hR ⟨P.map w.op z⟩)).trans (ULift.ext _ _ ?_))
        change m ≫ L.map (hz (P.map w.op z)).choose ≫ inv (L.map w) = m
        rw [hr w _ rfl, IsIso.hom_inv_id, Category.comp_id]
      exact ULift.up_injective ((key m).symm.trans ((congrArg _ h').trans (key m')))
    · obtain ⟨f, rfl⟩ := hz x
      refine ⟨L.map f ≫ inv (L.map w), ?_⟩
      change (ε.hom.app (op a) (H.map _ x₀)).down = _
      rw [hx₀]
      exact congrArg ULift.down (ε.inv_hom_id_app_apply (op a) _)
  refine ⟨fun a => Equiv.ofBijective (E a) (hE a), fun {a} f => ?_, fun {a a'} g m => ?_⟩
  · change (ε.hom.app (op a) (H.map (L.map f).op x₀)).down = _
    rw [hmap f ⟨P.map w.op z⟩, op_comp, P.map_comp_apply]
    exact congrArg ULift.down (ε.inv_hom_id_app_apply (op a) _)
  · change (ε.hom.app (op a) (H.map (L.map g ≫ m).op x₀)).down = _
    rw [op_comp, H.map_comp_apply]
    exact congrArg ULift.down (NatTrans.naturality_apply ε.hom g.op (H.map m.op x₀))

end Checks.LocalizedHom
