/-
A twisted braiding breaks the balance law.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Pseudomonoid
import Canon.Lemmas.BordismPresentation.Generators.TwistedTriangle

/-!
# A twisted braiding breaks the balance law

If the balance law holds for a braiding and for the braiding followed by a 2-cell `θ` on the
identity of the target, then the square of `θ` is the identity: the double braiding absorbs `θ`
twice and the multiplication has a section up to isomorphism.

## Main results

* `BordismPresentation.GeneratorsWitnesses.sq_eq_id_of_balanceLaw`: the statement above.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace BordismPresentation.GeneratorsWitnesses

variable {B : Type u} [Bicategory.{w, v} B] {A : B} {θ : 𝟙 A ⟶ 𝟙 A} {S : TensorAssociator B}
  {U : TensorUnit S} {m : S.tensorObj A A ⟶ A} {u : U.unit ⟶ A} {β : Braiding S} {σ : Syllepsis β}
  {c c' : m ≅ β.bApp A A ≫ m} {t : 𝟙 A ≅ 𝟙 A}

/-- **A twisted braiding breaks the balance law**, unless the twist is an involution. -/
theorem sq_eq_id_of_balanceLaw (l : S.tensorHom u (𝟙 A) ≫ m ≅ U.lApp A)
    (hc : c'.hom = c.hom ≫ twistAt θ (β.bApp A A ≫ m))
    (h : BalancedPseudomonoid.BalanceLaw σ m c t)
    (h' : BalancedPseudomonoid.BalanceLaw σ m c' t) : θ ≫ θ = 𝟙 (𝟙 A) := by
  unfold BalancedPseudomonoid.BalanceLaw at h h'
  have e : (BalancedPseudomonoid.doubleBraid σ m c').hom =
      (BalancedPseudomonoid.doubleBraid σ m c).hom := by
    have := h'.symm.trans h
    simpa [cancel_epi] using this
  have e' : (BalancedPseudomonoid.doubleBraid σ m c').hom =
      (BalancedPseudomonoid.doubleBraid σ m c).hom ≫ twistAt θ m ≫ twistAt θ m := by
    simp only [BalancedPseudomonoid.doubleBraid, Iso.trans_hom, whiskerLeftIso_hom, hc,
      Category.assoc, whiskerLeft_comp, ← twistAt_comp, Iso.symm_hom, whiskerRightIso_hom]
    simp only [← reassoc_of% (twistAt_naturality (θ := θ) (β.bApp A A ◁ c.hom))]
    have hM := twistAt_naturality (θ := θ) ((α_ (β.bApp A A) (β.bApp A A) m).inv ≫
      (σ.fullTwistIso A A).hom ▷ m ≫ (λ_ m).hom)
    rw [← hM]
    simp only [Category.assoc]
    rw [← reassoc_of% hM]
  have hm : twistAt θ m ≫ twistAt θ m = 𝟙 m :=
    (cancel_epi (BalancedPseudomonoid.doubleBraid σ m c).hom).1
      ((e'.symm.trans e).trans (Category.comp_id _).symm)
  have k : (U.leftUnitor.inv.app A ≫ S.tensorHom u (𝟙 A)) ≫ m ≅ 𝟙 A :=
    α_ _ _ _ ≪≫ whiskerLeftIso _ l ≪≫ sectionIso U.leftUnitor A
  have h₄ : m ◁ (θ ≫ θ) = m ◁ 𝟙 (𝟙 A) := by
    simp only [twistAt, Category.assoc] at hm
    simpa [Iso.inv_comp_eq, ← cancel_mono (ρ_ m).hom, whiskerLeft_comp] using hm
  exact whiskerLeft_cancel_of_retract k h₄

end BordismPresentation.GeneratorsWitnesses
