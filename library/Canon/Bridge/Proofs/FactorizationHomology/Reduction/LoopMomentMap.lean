/-
The moment map of a monodromy from an evaluation.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Endgame.Algebra
import Canon.Bridge.Proofs.FactorizationHomology.GluingAlgebra.CoendDictionary
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MomentMap

/-!
# The moment map of a monodromy

An algebra with an evaluation at an object which makes it the internal endomorphisms, and a map
from the coend algebra evaluating to the contracted monodromy, give the moment map of the
monodromy.

* `FactorizationHomology.Bridge.exists_loopMomentMap`
-/

universe v u u'

open CategoryTheory MonoidalCategory MonoidalRightAction MonObj

noncomputable section

namespace FactorizationHomology.Bridge

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A]
  {M : Type u'} [Category.{v} M] [MonoidalRightAction A M] {O : M}
  [(actionLeft A O).IsLeftAdjoint] (L : ∀ a b : A, (O ⊙ᵣ a) ⊙ᵣ b ≅ (O ⊙ᵣ a) ⊙ᵣ b)
  (F : BraidedCategory.CoendAlgebra A)

/-- A map into an algebra evaluating to the contracted monodromy becomes, along an isomorphism
with the internal endomorphisms, the only moment map of the monodromy, if an automorphism of the
action functor realises that monodromy. -/
theorem exists_loopMomentMap [∀ X : A, (tensorLeft X).IsLeftAdjoint]
    (B : Mon A)
    (ev : O ⊙ᵣ B.X ⟶ O) (hbij : ∀ c : A, Function.Bijective fun g : c ⟶ B.X => O ⊴ᵣ g ≫ ev)
    (hone : O ⊴ᵣ η[B.X] ≫ ev = (ρᵣ O).hom)
    (hmul : O ⊴ᵣ μ[B.X] ≫ ev = (αᵣ O B.X B.X).hom ≫ ev ⊵ᵣ B.X ≫ ev) (f : F.toMon ⟶ B)
    (hf : ∀ (V : A) [HasRightDual V], O ⊴ᵣ (F.ι V ≫ f.hom) ≫ ev =
      (αᵣ O (Vᘁ : A) V).hom ≫ (L (Vᘁ : A) V).hom ≫ (αᵣ O (Vᘁ : A) V).inv ≫
        O ⊴ᵣ ε_ V (Vᘁ : A) ≫ (ρᵣ O).hom)
    (hΓ : ∃ Γ : ∀ (m : M) (a : A), m ⊙ᵣ a ≅ m ⊙ᵣ a,
      (∀ {m m' : M} {a a' : A} (f : m ⟶ m') (g : a ⟶ a'),
        (f ⊙ᵣₘ g) ≫ (Γ m' a').hom = (Γ m a).hom ≫ (f ⊙ᵣₘ g)) ∧
      ∀ (V : A) [HasRightDual V],
        (Γ O (Vᘁ : A)).hom ⊵ᵣ V ≫ (αᵣ O (Vᘁ : A) V).inv ≫
            O ⊴ᵣ ε_ V (Vᘁ : A) ≫ (ρᵣ O).hom =
          (L (Vᘁ : A) V).hom ≫ (αᵣ O (Vᘁ : A) V).inv ≫ O ⊴ᵣ ε_ V (Vᘁ : A) ≫ (ρᵣ O).hom) :
    ∃ φ : B ≅ internalEnd O, ∀ momentMap : F.toMon ⟶ internalEnd O,
      (∃ G : ∀ (m : M) (a : A), m ⊙ᵣ a ≅ m ⊙ᵣ a,
        (∀ (V : A) [HasRightDual V],
          (G O (Vᘁ : A)).hom ⊵ᵣ V ≫ (αᵣ O (Vᘁ : A) V).inv ≫
              O ⊴ᵣ ε_ V (Vᘁ : A) ≫ (ρᵣ O).hom =
            (L (Vᘁ : A) V).hom ≫ (αᵣ O (Vᘁ : A) V).inv ≫
              O ⊴ᵣ ε_ V (Vᘁ : A) ≫ (ρᵣ O).hom) ∧
          IsMomentMap F O G momentMap.hom) ↔
        momentMap = f ≫ φ.hom := by
  obtain ⟨φ, hφ⟩ := exists_iso_internalEnd O B ev hbij hone hmul
  have hev : ∀ {c : A} (g : c ⟶ B.X),
      O ⊴ᵣ (g ≫ φ.inv.hom) ≫ internalHomEv O O = O ⊴ᵣ g ≫ ev := fun {c} g => by
    rw [← hφ]
    refine (actionHomRight_comp_assoc O _ _ _).symm.trans (congrArg (O ⊴ᵣ · ≫ ev) ?_)
    rw [Category.assoc, ← Mon.comp_hom', φ.inv_hom_id]
    exact Category.comp_id g
  have h : ∀ (V : A) [HasRightDual V],
      O ⊴ᵣ (F.ι V ≫ (f ≫ φ.inv).hom) ≫ internalHomEv O O =
        O ⊴ᵣ (F.ι V ≫ f.hom) ≫ ev := fun V _ => by
    rw [← hev]
    exact congrArg (O ⊴ᵣ · ≫ _) (Category.assoc _ _ _).symm
  refine ⟨φ.symm, fun g => ⟨fun hg => ?_, ?_⟩⟩
  · refine Mon.Hom.ext ((coendToOther F).isUniversal.hom_ext fun V _ =>
      internalHomEv_ext O ?_)
    obtain ⟨Γ', hag, -, hρ⟩ := hg
    exact (hρ V).trans ((congrArg ((αᵣ O (Vᘁ : A) V).hom ≫ ·) (hag V)).trans
      ((hf V).symm.trans (h V).symm))
  · rintro rfl
    obtain ⟨Γ, hnat, hag⟩ := hΓ
    exact ⟨Γ, fun V _ => hag V, hnat, fun V _ =>
      (h V).trans ((hf V).trans (congrArg ((αᵣ O (Vᘁ : A) V).hom ≫ ·) (hag V).symm))⟩

end FactorizationHomology.Bridge
