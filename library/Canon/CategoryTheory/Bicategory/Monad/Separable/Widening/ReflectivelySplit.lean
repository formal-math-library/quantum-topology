import Canon.CategoryTheory.Bicategory.Monad.Separable
import Mathlib.CategoryTheory.Bicategory.SingleObj
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Basic
import Mathlib.CategoryTheory.Monoidal.Types.Basic

universe w v u

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory.MonadSeparable.WideningReflectivelySplit

open TypeCat

noncomputable def natMon : Mon Type := MonTypeEquivalenceMon.inverse.obj (MonCat.of ℕ)

abbrev natMonad : MonoidalSingleObj.star Type ⟶ MonoidalSingleObj.star Type := natMon.X

noncomputable instance natMonadMonObj : MonObj natMonad := natMon.mon

theorem isIdempotentMonad_of_isReflectivelySplit {B : Type u} [Bicategory.{w, v} B] {a : B}
    (p : a ⟶ a) [MonObj p] (h : IsReflectivelySplit p) : IsIdempotentMonad p := by
  obtain ⟨b, l, r, S, hS⟩ := h
  have : IsIso S.adj.counit := hS
  have : IsIso (S.ψ.hom ▷ (l ≫ r) ≫ p ◁ S.ψ.hom ≫ monadMul p) := by
    rw [← S.mul_ψ]; infer_instance
  have : IsIso (p ◁ S.ψ.hom ≫ monadMul p) := IsIso.of_isIso_comp_left (S.ψ.hom ▷ (l ≫ r)) _
  exact IsIso.of_isIso_comp_left (p ◁ S.ψ.hom) (monadMul p)

theorem natMonad_not_isReflectivelySplit_not_isIdempotentMonad :
    ¬ IsReflectivelySplit natMonad ∧ ¬ IsIdempotentMonad natMonad := by
  have hI : ¬ IsIdempotentMonad natMonad := by
    intro h
    let m : (ℕ × ℕ : Type) ⟶ (ℕ : Type) := monadMul natMonad
    have : IsIso m := h
    have e : m ≫ inv m = 𝟙 _ := IsIso.hom_inv_id m
    have h₁ : inv m (m ((0 : ℕ), (1 : ℕ))) = ((0 : ℕ), (1 : ℕ)) := types_congr_hom e _
    have h₂ : inv m (m ((1 : ℕ), (0 : ℕ))) = ((1 : ℕ), (0 : ℕ)) := types_congr_hom e _
    have hm : m ((0 : ℕ), (1 : ℕ)) = m ((1 : ℕ), (0 : ℕ)) := rfl
    have key : ((0 : ℕ), (1 : ℕ)) = ((1 : ℕ), (0 : ℕ)) := by rw [← h₁, ← h₂, hm]
    exact absurd (congrArg _root_.Prod.fst key) (by decide)
  exact ⟨fun h => hI (isIdempotentMonad_of_isReflectivelySplit _ h), hI⟩

end CategoryTheory.Bicategory.MonadSeparable.WideningReflectivelySplit
