/-
A module category with a transitive family of detecting objects is indecomposable.
-/
import Canon.CategoryTheory.Monoidal.Action.Indecomposable
import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms

/-!
# Transitive module categories are indecomposable

Let `C` act on `M` and let `S` be a family of objects of `M` which detects zero objects, whose
only idempotent endomorphisms are the trivial ones, and which the action permutes
transitively. If the action carries zero objects to zero objects, `M` is not equivalent as a
module category to a sum of two nonzero ones.

* `CategoryTheory.MonoidalCategory.isIndecomposableModuleCategory_of_connected`: the same when
  the family is only connected by non-zero morphisms out of the translates.
* `CategoryTheory.MonoidalCategory.isIndecomposableModuleCategory_of_transitive`.
-/

universe v₁ u₁ v₂ u₂ v₃ u₃

namespace CategoryTheory

open Limits MonoidalCategory MonoidalLeftAction

/-- A retract of a zero object is a zero object. -/
theorem isZero_of_comp_eq_id {D : Type u₁} [Category.{v₁} D] {X Z : D} (hZ : IsZero Z)
    (i : X ⟶ Z) (r : Z ⟶ X) (h : i ≫ r = 𝟙 X) : IsZero X :=
  IsZero.of_iso hZ ⟨i, r, h, hZ.eq_of_src _ _⟩

/-- An equivalence of categories without further structure carries zero objects to zero
objects. -/
theorem isZero_map_of_isEquivalence {D : Type u₁} [Category.{v₁} D] {E : Type u₂}
    [Category.{v₂} E] (F : D ⥤ E) [F.IsEquivalence] {X : D} (hX : IsZero X) :
    IsZero (F.obj X) :=
  ⟨fun Y => ⟨@Equiv.unique _ _ (hX.unique_to _).some
      (F.asEquivalence.toAdjunction.homEquiv X Y)⟩,
    fun Y => ⟨@Equiv.unique _ _ (hX.unique_from _).some
      (F.asEquivalence.symm.toAdjunction.homEquiv Y X).symm⟩⟩

/-- The first component of a zero object of a product category is a zero object. -/
theorem isZero_fst {D : Type u₁} [Category.{v₁} D] {E : Type u₂} [Category.{v₂} E]
    {X : D × E} (hX : IsZero X) : IsZero X.1 :=
  ⟨fun Y => ⟨⟨⟨(hX.to_ (Y, X.2)).1⟩, fun f =>
      congrArg _root_.Prod.fst (hX.eq_of_src ((f, 𝟙 X.2) : X ⟶ (Y, X.2)) (hX.to_ _))⟩⟩,
    fun Y => ⟨⟨⟨(hX.from_ (Y, X.2)).1⟩, fun f =>
      congrArg _root_.Prod.fst (hX.eq_of_tgt ((f, 𝟙 X.2) : (Y, X.2) ⟶ X) (hX.from_ _))⟩⟩⟩

/-- The second component of a zero object of a product category is a zero object. -/
theorem isZero_snd {D : Type u₁} [Category.{v₁} D] {E : Type u₂} [Category.{v₂} E]
    {X : D × E} (hX : IsZero X) : IsZero X.2 :=
  ⟨fun Y => ⟨⟨⟨(hX.to_ (X.1, Y)).2⟩, fun f =>
      congrArg _root_.Prod.snd (hX.eq_of_src ((𝟙 X.1, f) : X ⟶ (X.1, Y)) (hX.to_ _))⟩⟩,
    fun Y => ⟨⟨⟨(hX.from_ (X.1, Y)).2⟩, fun f =>
      congrArg _root_.Prod.snd (hX.eq_of_tgt ((𝟙 X.1, f) : (X.1, Y) ⟶ X) (hX.from_ _))⟩⟩⟩

namespace MonoidalCategory

/-- A module category with a family of objects which detects zero objects, has no idempotent
endomorphisms but `0` and `1` and is connected by non-zero morphisms `c ⊙ₗ S i ⟶ S j` is
indecomposable. -/
theorem isIndecomposableModuleCategory_of_connected {C : Type u₁} [Category.{v₁} C]
    [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M] [MonoidalLeftAction C M]
    [HasZeroMorphisms M] {J : Type u₃} [Nonempty J] (S : J → M) (z : M) (hz : IsZero z)
    (hS : ∀ j, 𝟙 (S j) ≠ 0)
    (hidem : ∀ (j) (p : S j ⟶ S j), p ≫ p = p → p = 0 ∨ p = 𝟙 (S j))
    (hdetect : ∀ m : M, (∀ (j) (f : S j ⟶ m), f = 0) → IsZero m)
    (hact : ∀ (c : C), IsZero (c ⊙ₗ z))
    (hconn : ∀ i j,
      Relation.ReflTransGen (fun a b => ∃ (c : C) (f : c ⊙ₗ S a ⟶ S b), f ≠ 0) i j) :
    IsIndecomposableModuleCategory C M := by
  refine ⟨fun h => hS (Classical.arbitrary J) ((h _).eq_of_src _ _), ?_⟩
  intro M₁ M₂ _ _ _ _ F _ _
  have hFz := isZero_map_of_isEquivalence F hz
  have hz₁ := isZero_fst hFz
  have hz₂ := isZero_snd hFz
  -- each member of the family lies in one of the two summands
  have hsplit : ∀ j, IsZero (F.obj (S j)).1 ∨ IsZero (F.obj (S j)).2 := by
    intro j
    let e : F.obj (S j) ⟶ F.obj (S j) := (𝟙 _, hz₂.from_ _ ≫ hz₂.to_ _)
    have he : e ≫ e = e := Prod.hom_ext (Category.comp_id _) (by
      change (hz₂.from_ _ ≫ hz₂.to_ _) ≫ hz₂.from_ _ ≫ hz₂.to_ _ =
        hz₂.from_ (F.obj (S j)).2 ≫ hz₂.to_ _
      rw [Category.assoc, ← Category.assoc (hz₂.to_ _),
        hz₂.eq_of_src (hz₂.to_ _ ≫ hz₂.from_ _) (𝟙 _), Category.id_comp])
    have hp : F.preimage e ≫ F.preimage e = F.preimage e :=
      F.map_injective (by simp only [Functor.map_comp, Functor.map_preimage, he])
    rcases hidem j _ hp with h0 | h1
    · left
      have h : e = F.map (hz.from_ (S j)) ≫ F.map (hz.to_ (S j)) := by
        rw [← F.map_comp, hz.eq_of_src (hz.to_ (S j)) 0, comp_zero, ← h0, F.map_preimage]
      exact isZero_of_comp_eq_id hz₁ (F.map (hz.from_ (S j))).1 (F.map (hz.to_ (S j))).1
        (congrArg _root_.Prod.fst h).symm
    · right
      have h : e = 𝟙 _ := by rw [← F.map_preimage e, h1, F.map_id]
      exact isZero_of_comp_eq_id hz₂ _ _ (congrArg _root_.Prod.snd h)
  -- the side is the same for all of them
  have hmove₁ : ∀ i j, IsZero (F.obj (S i)).1 → IsZero (F.obj (S j)).1 := by
    intro i j hi
    induction hconn i j with
    | refl => exact hi
    | @tail a b _ hab ha =>
      obtain ⟨c, f, hf⟩ := hab
      have hcz : IsZero (c ⊙ₗ (F.obj z).1) :=
        isZero_fst ((isZero_map_of_isEquivalence F (hact c)).of_iso
          (Functor.LeftLinear.μₗIso F c z))
      have hca : IsZero (c ⊙ₗ (F.obj (S a)).1) :=
        hcz.of_iso ((MonoidalLeftAction.actionLeft M₁ c).mapIso (ha.iso hz₁))
      let Φ := Functor.LeftLinear.μₗIso F c (S a)
      have hsrc : IsZero (F.obj (c ⊙ₗ S a)).1 :=
        hca.of_iso ⟨Φ.inv.1, Φ.hom.1, congrArg _root_.Prod.fst Φ.inv_hom_id,
          congrArg _root_.Prod.fst Φ.hom_inv_id⟩
      refine (hsplit b).resolve_right fun hb => hf (F.map_injective ?_)
      exact Prod.hom_ext (hsrc.eq_of_src _ _) (hb.eq_of_tgt _ _)
  obtain j₀ := Classical.arbitrary J
  by_cases h₀ : IsZero (F.obj (S j₀)).1
  · refine Or.inl fun m => ?_
    let e := F.objObjPreimageIso (m, (F.obj z).2)
    have hP : IsZero (F.objPreimage (m, (F.obj z).2)) :=
      hdetect _ fun j f => F.map_injective ((cancel_mono e.hom).1
        (Prod.hom_ext ((hmove₁ j₀ j h₀).eq_of_src _ _) (hz₂.eq_of_tgt _ _)))
    exact isZero_fst ((isZero_map_of_isEquivalence F hP).of_iso e.symm)
  · refine Or.inr fun m => ?_
    have h₂ : ∀ j, IsZero (F.obj (S j)).2 := fun j =>
      (hsplit j).resolve_left fun hj => h₀ (hmove₁ j j₀ hj)
    let e := F.objObjPreimageIso ((F.obj z).1, m)
    have hP : IsZero (F.objPreimage ((F.obj z).1, m)) :=
      hdetect _ fun j f => F.map_injective ((cancel_mono e.hom).1
        (Prod.hom_ext (hz₁.eq_of_tgt _ _) ((h₂ j).eq_of_src _ _)))
    exact isZero_snd ((isZero_map_of_isEquivalence F hP).of_iso e.symm)

/-- A module category with a transitive family of objects which detects zero objects and has
no idempotent endomorphisms but `0` and `1` is indecomposable. -/
theorem isIndecomposableModuleCategory_of_transitive {C : Type u₁} [Category.{v₁} C]
    [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M] [MonoidalLeftAction C M]
    [HasZeroMorphisms M] {J : Type u₃} [Nonempty J] (S : J → M) (z : M) (hz : IsZero z)
    (hS : ∀ j, 𝟙 (S j) ≠ 0)
    (hidem : ∀ (j) (p : S j ⟶ S j), p ≫ p = p → p = 0 ∨ p = 𝟙 (S j))
    (hdetect : ∀ m : M, (∀ (j) (f : S j ⟶ m), f = 0) → IsZero m)
    (hact : ∀ (c : C), IsZero (c ⊙ₗ z))
    (htrans : ∀ i j, ∃ c : C, Nonempty (c ⊙ₗ S i ≅ S j)) :
    IsIndecomposableModuleCategory C M :=
  isIndecomposableModuleCategory_of_connected S z hz hS hidem hdetect hact fun i j => by
    obtain ⟨c, ⟨φ⟩⟩ := htrans i j
    refine .single ⟨c, φ.hom, fun h => hS j ?_⟩
    rw [← φ.inv_hom_id, h, comp_zero]

end MonoidalCategory

end CategoryTheory
