/-
The relative composite of two bimodules as a coequaliser.
-/
import Canon.CategoryTheory.Bicategory.IdempotentCompletion

/-!
# The relative composite as a coequaliser

A relative composite of two bimodules over a separable monad splits an idempotent, which is made
with a section of the multiplication.  It is the same as a coequaliser of the two actions of the
monad in the middle whose projection is a map of bimodules, and so it does not depend on the
section.

## Main results

* `CategoryTheory.Bicategory.MonadBimod.exists_relativeComposite_iff_isColimit`
-/

universe w v u

namespace CategoryTheory.Bicategory.MonadBimod

open Limits

variable {B : Type u} [Bicategory.{w, v} B] {a b c : B} {p : a ⟶ a} [MonObj p] {q : b ⟶ b}
  [MonObj q] {r : c ⟶ c} [MonObj r] {M : MonadBimod p q} {N : MonadBimod q r} {K : MonadBimod p r}

/-- **A relative composite is a coequaliser of the two actions of the monad in the middle**, the
projection being a map of bimodules. -/
theorem exists_relativeComposite_iff_isColimit (Δ : SeparabilitySection q)
    (f : M.composite N ⟶ K) :
    (∃ C : RelativeComposite Δ M N K, C.π = f.hom) ↔
      ∃ h : ((α_ M.X q N.X).inv ≫ M.actCod ▷ N.X) ≫ f.hom = M.X ◁ N.actDom ≫ f.hom,
        Nonempty (IsColimit (Cofork.ofπ f.hom h)) := by
  constructor
  · obtain ⟨g, hd, hc⟩ := f
    rintro ⟨C, rfl⟩
    refine ⟨by rw [Category.assoc, C.balanced], ⟨Cofork.IsColimit.mk' _ fun s => ?_⟩⟩
    have hs := s.condition
    rw [Category.assoc] at hs
    have hι : C.π ≫ C.ι ≫ s.π = s.π := by
      rw [reassoc_of% C.π_ι]
      exact relIdem_comp_eq_self _ _ _ _ hs
    exact ⟨C.ι ≫ s.π, hι, fun {m} hm => C.cancel_π (Eq.trans hm hι.symm)⟩
  · rintro ⟨h, ⟨hK⟩⟩
    have he : ((α_ M.X q N.X).inv ≫ M.actCod ▷ N.X) ≫ relIdem Δ M.toMonadLMod N.toMonadRMod =
        M.X ◁ N.actDom ≫ relIdem Δ M.toMonadLMod N.toMonadRMod := by
      rw [Category.assoc]
      exact relIdem_coequalizes Δ M.toMonadLMod N.toMonadRMod
    let ι : K.X ⟶ M.X ≫ N.X := hK.desc (Cofork.ofπ _ he)
    have hι : f.hom ≫ ι = relIdem Δ M.toMonadLMod N.toMonadRMod :=
      hK.fac (Cofork.ofπ _ he) WalkingParallelPair.one
    have hπ : ι ≫ f.hom = 𝟙 K.X := Cofork.IsColimit.hom_ext hK <| by
      change f.hom ≫ ι ≫ f.hom = f.hom ≫ 𝟙 K.X
      rw [reassoc_of% hι, Category.comp_id]
      refine relIdem_comp_eq_self _ _ _ _ ?_
      rw [← h, Category.assoc]
    have hd := f.commDom
    have hc := f.commCod
    change ((α_ p M.X N.X).inv ≫ M.actDom ▷ N.X) ≫ f.hom = p ◁ f.hom ≫ K.actDom at hd
    change ((α_ M.X N.X r).hom ≫ M.X ◁ N.actCod) ≫ f.hom = f.hom ▷ r ≫ K.actCod at hc
    rw [Category.assoc] at hd hc
    exact ⟨{ π := f.hom
             ι := ι
             ι_π := hπ
             π_ι := hι
             actDom_eq := by
               rw [hd, ← whiskerLeft_comp_assoc, hπ, whiskerLeft_id, Category.id_comp]
             actCod_eq := by
               rw [hc, ← comp_whiskerRight_assoc, hπ, id_whiskerRight, Category.id_comp] }, rfl⟩

end CategoryTheory.Bicategory.MonadBimod
