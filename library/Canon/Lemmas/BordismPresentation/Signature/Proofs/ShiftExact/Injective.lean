/-
Shifts of sentences are determined by their values.
-/
import Canon.Lemmas.BordismPresentation.Signature.Proofs.ShiftExact.Tensor
import Canon.Lemmas.BordismPresentation.Signature.ShiftExact.Congruence
import Canon.Lemmas.BordismPresentation.Signature.ShiftExact.Horizontal

/-!
# Shifts are determined by their values

Shifts of sentences lie over the classes of identities, which are tame, so horizontal composites
and tensor products of them are determined up to loops of the seam: a comparison is one-to-one on
the shifts of all sentences as soon as it is on those of the words.

## Main results

* `BordismPresentation.Signature.injOn_sentenceShifts`: from words to sentences.
-/

open scoped CategoryTheory.Prod
open CategoryTheory Bicategory Set

noncomputable section

universe w v u₁

namespace BordismPresentation.Signature

open BordismB BordismB.CSig Planar

variable {P : SymmetricMonoidalPresentation.{0}}
  {B : Bordism.ComponentwiseSignatureBordismBicategory} {ψ : P.Model B.toSymMonBicat}
  {N : SymMonBicat.{w, v, u₁}} {φ : P.Model N} {π : ModelComparison φ ψ}
  (hφ : IsParagraphFull φ) {L : ∀ x : P.gen₀, Set (𝟙 (φ.obj x) ⟶ 𝟙 (φ.obj x))}
include hφ

/-- **A comparison is one-to-one on shifts of sentences** if it is on shifts of words. -/
theorem injOn_sentenceShifts (hdet : ∀ A A', WeightsDetermine A A')
    (hloc : ∀ A A', GluingLocality A A') (hhloc : ∀ A A' A'', HorizontalGluingLocality A A' A'')
    (hL : IsLoopFamily φ L) (hover : LoopsOverId π L) (hreal : RealisesLoops π L)
    (hword : ∀ ⦃a b : FreeMonoidalCategory P.gen₀⦄ (w : BinaryWord₁ P.gen₁ a b),
      InjOn π.map (sentenceShifts φ L (.word w))) :
    ∀ ⦃a b : FreeMonoidalCategory P.gen₀⦄ (f : BinarySentence P.gen₁ a b),
      InjOn π.map (sentenceShifts φ L f)
  | _, _, .word w => hword w
  | a, c, @BinarySentence.comp _ _ _ b _ f g => by
    rintro _ ⟨y, hy, x, hx, rfl⟩ _ ⟨y', hy', x', hx', rfl⟩ h
    dsimp only at h ⊢
    rw [π.map_hcomp hφ, π.map_hcomp hφ] at h
    have ox := sameClass_shift hφ hover g x hx
    have oy := sameClass_shift hφ hover f y hy
    have hT : @TameClass P B ψ a c (f.comp g) (f.comp g)
        (π.map x ▷ ψ.sentence f ≫ ψ.sentence g ◁ π.map y) := by
      refine tameClass_over (α := 𝟙 _) ?_ (tameClass_of_isIso _ inferInstance)
      exact ((sameClass_hcomp ox oy).trans
        (congrArg (fun α => (B.hom₂ α).bordismClass) hcomp_id)).symm
    obtain ⟨z, hz, hx₁, hy₁⟩ := hcomp_unique_sameClass hdet hloc hhloc hreal _ _ _ _ hT
      (ox.trans (sameClass_shift hφ hover g x' hx').symm)
      (oy.trans (sameClass_shift hφ hover f y' hy').symm) h
    rw [← π.map_comp hφ] at hx₁ hy₁
    rw [injOn_sentenceShifts hdet hloc hhloc hL hover hreal hword g hx'
        (comp_mem_sentenceShifts hL g x hx _ (outLoop_mem hL g z hz)) hx₁,
      injOn_sentenceShifts hdet hloc hhloc hL hover hreal hword f hy
        (comp_mem_sentenceShifts hL f _ (inLoop_mem hL f z hz) y' hy') hy₁]
    simp [outLoop_whiskerRight]
    exact (Category.assoc _ _ _).symm
  | _, _, .tensor f g => by
    rintro _ ⟨x, hx, y, hy, rfl⟩ _ ⟨x', hx', y', hy', rfl⟩ h
    dsimp only at h ⊢
    rw [π.map_tensor hφ, π.map_tensor hφ] at h
    have ox := sameClass_shift hφ hover f x hx
    have oy := sameClass_shift hφ hover g y hy
    have hT : @TameClass P B ψ _ _ (f.tensor g) (f.tensor g)
        (tensorMap₂ B.toSymMonBicat.monoidal.tensor (π.map x) (π.map y)) := by
      refine tameClass_over (α := 𝟙 _) ?_ (tameClass_of_isIso _ inferInstance)
      exact ((sameClass_tensor ox oy).trans
        (congrArg (fun α => (B.hom₂ α).bordismClass) (tensorMap₂_id _ _ _))).symm
    obtain ⟨hx₁, hy₁⟩ := tensor_unique_of_weights (ψ := ψ) hdet (f := f) (g := f) (f' := g)
      (g' := g) (π.map x) (π.map x') (π.map y) (π.map y') hT
      (ox.trans (sameClass_shift hφ hover f x' hx').symm)
      (oy.trans (sameClass_shift hφ hover g y' hy').symm) h
    rw [injOn_sentenceShifts hdet hloc hhloc hL hover hreal hword f hx hx' hx₁,
      injOn_sentenceShifts hdet hloc hhloc hL hover hreal hword g hy hy' hy₁]

end BordismPresentation.Signature
