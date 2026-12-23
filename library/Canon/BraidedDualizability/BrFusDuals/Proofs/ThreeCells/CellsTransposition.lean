/-
Transposing a 3-morphism along an adjunction of its source.
-/
import Canon.BraidedDualizability.Base.Proofs.Associator
import Canon.BraidedDualizability.BimoduleAdjunction.Proofs.LeftZigzag
import Canon.BraidedDualizability.BrFus.Proofs.Closure.Existence
import Canon.BraidedDualizability.BrFusAdjoints.Proofs.BimoduleData
import Canon.BraidedDualizability.BrFusAdjoints.Proofs.Membership
import Canon.Lemmas.BraidedDualizability.TwoCells.AssociatorNaturality
import Canon.Lemmas.BraidedDualizability.TwoCells.InducedCongr
import Canon.Lemmas.PrTensor.InducedFunctorExistence
import Canon.Lemmas.TensorCat.AssociatorBasic
import Canon.Lemmas.TensorCat.InducedFunctorBasic
import Canon.Lemmas.TensorCat.InducedFunctorComp

/-!
# Transposition of 3-morphisms

For `f : M ⟶ N` between 2-morphisms from `C` to `D` let `g : 1_C ⟶ N ⊠ M*` be the unit of
`M ⊣ M*` followed by the functor induced by `f`. Then `f` is the functor induced by `g` on the
first factor, an associativity equivalence and the functor induced by the counit on the second.

* `BraidedDualizability.ThreeCells.exists_transposition`: the factorisation in `BrFus`.
-/

universe w v u

namespace BraidedDualizability.ThreeCells

open CategoryTheory MonoidalCategory PrTensor

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

open TensorCat (BalancedFunctor BimoduleFunctor BimoduleCategory IsInducedFunctor)

section Units

variable {k : Type w} [Field k]
variable {A B C : Type u} [Category.{v} A] [MonoidalCategory A] [Category.{v} B]
  [MonoidalCategory B] [Category.{v} C] [MonoidalCategory C]
variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction A M] [MonoidalRightAction B M] [BimoduleCategory A B M]
variable {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction B N] [MonoidalRightAction C N] [BimoduleCategory B C N]
variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
  [MonoidalLeftAction A P] [MonoidalRightAction C P] [BimoduleCategory A C P]
variable {M' : Type u} [Category.{v} M'] [Preadditive M'] [Linear k M']
  [MonoidalLeftAction A M'] [MonoidalRightAction B M'] [BimoduleCategory A B M']
variable {N' : Type u} [Category.{v} N'] [Preadditive N'] [Linear k N']
  [MonoidalLeftAction B N'] [MonoidalRightAction C N'] [BimoduleCategory B C N']
variable {P' : Type u} [Category.{v} P'] [Preadditive P'] [Linear k P']
  [MonoidalLeftAction A P'] [MonoidalRightAction C P'] [BimoduleCategory A C P']
variable {b : BalancedFunctor k B M N P}
  [∀ n : N, Functor.LeftLinear (b.functor.flip.obj n) A]
  [∀ m : M, Functor.RightLinear (b.functor.obj m) C]
  {b' : BalancedFunctor k B M' N' P'}
  [∀ n : N', Functor.LeftLinear (b'.functor.flip.obj n) A]
  [∀ m : M', Functor.RightLinear (b'.functor.obj m) C]
  {F : BimoduleFunctor k A B M M'} {G : BimoduleFunctor k B C N N'}
  {H : BimoduleFunctor k A C P P'}

/-- An identity after `F` and one before `G` may be dropped. -/
theorem isInducedFunctor_of_comp_id
    (h : IsInducedFunctor b b' (F.comp (BimoduleFunctor.id k A B M'))
      ((BimoduleFunctor.id k B C N).comp G) H) : IsInducedFunctor b b' F G H := by
  obtain ⟨e, hn, hb, hl, hr⟩ := h
  exact ⟨e, fun f g => by simpa using hn f g, fun m β n => by simpa using hb m β n,
    fun a m n => (hl a m n).trans (by simp; rfl),
    fun m n c => (hr m n c).trans (by simp; rfl)⟩

/-- An identity before `F` and one after `G` may be dropped. -/
theorem isInducedFunctor_of_id_comp
    (h : IsInducedFunctor b b' ((BimoduleFunctor.id k A B M).comp F)
      (G.comp (BimoduleFunctor.id k B C N')) H) : IsInducedFunctor b b' F G H := by
  obtain ⟨e, hn, hb, hl, hr⟩ := h
  exact ⟨e, fun f g => by simpa using hn f g, fun m β n => by simpa using hb m β n,
    fun a m n => (hl a m n).trans (by simp; rfl),
    fun m n c => (hr m n c).trans (by simp; rfl)⟩

variable {b₁ : BalancedFunctor k B M' N P'}
  [∀ n : N, Functor.LeftLinear (b₁.functor.flip.obj n) A]
  [∀ m : M', Functor.RightLinear (b₁.functor.obj m) C]

/-- Two identities on the second factor may be replaced by one. -/
theorem isInducedFunctor_of_id_comp_id
    (h : IsInducedFunctor b b₁ F
      ((BimoduleFunctor.id k B C N).comp (BimoduleFunctor.id k B C N)) H) :
    IsInducedFunctor b b₁ F (BimoduleFunctor.id k B C N) H := by
  obtain ⟨e, hn, hb, hl, hr⟩ := h
  exact ⟨e, fun f g => by simpa using hn f g, fun m β n => by simpa using hb m β n,
    fun a m n => (hl a m n).trans (by simp; rfl),
    fun m n c => (hr m n c).trans (by simp)⟩

end Units

variable {k : Type u} [Field k]

/-- In `BrFus` every 3-morphism is a transpose: it is isomorphic to the functor induced by one
out of the identity 2-morphism, an equivalence and a functor induced by one into it. -/
theorem exists_transposition [CharZero k] {S : SubBrTens k} (hS : S.IsBrFus) {X Y : S.Obj}
    {C D : S.One X Y} {M N : S.Two C D} (f : S.Three M N) :
    ∃ (Q : S.Two C C) (g : S.Three ⟨CenteredBimod.regular C.1, S.two_regular C.2⟩ Q)
      (U : S.Two D D) (ε : S.Three U ⟨CenteredBimod.regular D.1, S.two_regular D.2⟩)
      (P R : S.Two C D) (cP : CenteredBimod.Composite Q.1 M.1 P.1)
      (cR : CenteredBimod.Composite N.1 U.1 R.1) (h₁ : S.Three M P)
      (a : Bicategory.Equivalence P.1 R.1) (h₂ : S.Three R N),
      CenteredBimod.IsInducedFunctor (CenteredBimod.Composite.ofLeftAction M.1) cP g.1 (𝟙 M.1)
          h₁.1 ∧
        S.three a.hom ∧ S.three a.inv ∧
          CenteredBimod.IsInducedFunctor cR (CenteredBimod.Composite.ofRightAction N.1) (𝟙 N.1)
              ε.1 h₂.1 ∧
            Nonempty (h₁.1 ≫ a.hom ≫ h₂.1 ≅ f.1) := by
  obtain ⟨-, M', d, hMM', hU, hη, hε⟩ := BimoduleAdjoints.exists_data_two hS M
  obtain ⟨Q, hQ, ⟨cQ⟩⟩ := Closure.exists_two_composite S N.1 M'.1 N.2 M'.2
  obtain ⟨P₀, hP₀, ⟨cP₀⟩⟩ := Closure.exists_two_composite S d.MN M.1 hMM' M.2
  obtain ⟨P, hP, ⟨cP⟩⟩ := Closure.exists_two_composite S Q M.1 hQ M.2
  obtain ⟨R₀, hR₀, ⟨cR₀⟩⟩ := Closure.exists_two_composite S M.1 d.NM M.2 hU
  obtain ⟨R, hR, ⟨cR⟩⟩ := Closure.exists_two_composite S N.1 d.NM N.2 hU
  obtain ⟨a₀, ha₀⟩ := exists_centeredAssociator d.compMN cP₀ d.compNM cR₀
  obtain ⟨a, ha⟩ := exists_centeredAssociator cQ cP d.compNM cR
  obtain ⟨φ, hφ⟩ := PrTensorLemmas.exists_isInducedFunctor d.compMN cQ f.1 (𝟙 M'.1)
  obtain ⟨ψ, hψ⟩ := PrTensorLemmas.exists_isInducedFunctor cP₀ cP φ (𝟙 M.1)
  obtain ⟨χ, hχ⟩ := PrTensorLemmas.exists_isInducedFunctor cR₀ cR f.1 (𝟙 d.NM)
  obtain ⟨k₁, hk₁⟩ := PrTensorLemmas.exists_isInducedFunctor
    (CenteredBimod.Composite.ofLeftAction M.1) cP₀ d.unit (𝟙 M.1)
  obtain ⟨k₂, hk₂⟩ := PrTensorLemmas.exists_isInducedFunctor cR₀
    (CenteredBimod.Composite.ofRightAction M.1) (𝟙 M.1) d.counit
  obtain ⟨h₂, hh₂⟩ := PrTensorLemmas.exists_isInducedFunctor cR
    (CenteredBimod.Composite.ofRightAction N.1) (𝟙 N.1) d.counit
  have hh₁ : CenteredBimod.IsInducedFunctor (CenteredBimod.Composite.ofLeftAction M.1) cP
      (d.unit ≫ φ) (𝟙 M.1) (k₁ ≫ ψ) :=
    isInducedFunctor_of_id_comp_id (hk₁.comp hψ)
  have hf : IsInducedFunctor (CenteredBimod.Composite.ofRightAction M.1).toComposite.functor
      (CenteredBimod.Composite.ofRightAction N.1).toComposite.functor f.1.toHom.toBimoduleFunctor
      (𝟙 (CenteredBimod.regular D.1) : CenteredBimod.Hom _ _).toHom.toBimoduleFunctor
      f.1.toHom.toBimoduleFunctor :=
    TensorCat.isInducedFunctor_ofRightAction
      M.1.toBimodCatB.rightAction_bilinear.isRightExactBilinear
      N.1.toBimodCatB.rightAction_bilinear.isRightExactBilinear f.1.toHom.toBimoduleFunctor
  obtain ⟨z, hz⟩ := d.left_triangle
  obtain ⟨i₀⟩ := nonempty_left_zigzag z hz cP₀ cR₀ hk₁ ha₀ hk₂
  obtain ⟨i₁⟩ := TwoCells.nonempty_iso_associator_naturality d.compMN cP₀ d.compNM cR₀
    cQ cP d.compNM cR ha₀ ha hφ hψ (isInducedFunctor_id_centered d.compNM) hχ
  obtain ⟨i₂⟩ := PrTensorLemmas.nonempty_iso_of_isInducedFunctor cR₀
    (CenteredBimod.Composite.ofRightAction N.1) (H := χ ≫ h₂) (H' := k₂ ≫ f.1)
    (isInducedFunctor_of_comp_id (hχ.comp hh₂)) (isInducedFunctor_of_id_comp (hk₂.comp hf))
  obtain ⟨hac, hai⟩ := three_of_equivalence hS (M := ⟨P, hP⟩) (N := ⟨R, hR⟩) a
  refine ⟨⟨Q, hQ⟩, ⟨d.unit ≫ φ, S.three_comp hη (S.three_induced d.compMN cQ hφ f.2
      (S.three_id M'.2))⟩, ⟨d.NM, hU⟩, ⟨d.counit, hε⟩, ⟨P, hP⟩, ⟨R, hR⟩, cP, cR,
    ⟨k₁ ≫ ψ, S.three_induced _ cP hh₁ (S.three_comp hη (S.three_induced d.compMN cQ hφ f.2
      (S.three_id M'.2))) (S.three_id M.2)⟩, a,
    ⟨h₂, S.three_induced cR _ hh₂ (S.three_id N.2) hε⟩, hh₁, hac, hai, hh₂, ⟨?_⟩⟩
  exact Bicategory.associator k₁ ψ (a.hom ≫ h₂) ≪≫
    Bicategory.whiskerLeftIso k₁ ((Bicategory.associator ψ a.hom h₂).symm ≪≫
      Bicategory.whiskerRightIso i₁ h₂ ≪≫ Bicategory.associator a₀.hom χ h₂ ≪≫
        Bicategory.whiskerLeftIso a₀.hom i₂ ≪≫ (Bicategory.associator a₀.hom k₂ f.1).symm) ≪≫
      (Bicategory.associator k₁ (a₀.hom ≫ k₂) f.1).symm ≪≫
        Bicategory.whiskerRightIso i₀ f.1 ≪≫ Bicategory.leftUnitor f.1

end BraidedDualizability.ThreeCells
