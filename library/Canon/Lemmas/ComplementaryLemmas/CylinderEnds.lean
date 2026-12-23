/-
The ends of a cylinder whose projection splits them.
-/
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# The ends of a cylinder

If a cylinder has a projection that splits an end, and preserves monomorphisms, then the end of
`I ⊗ K` is the part of `I ⊗ K` in the end of `I ⊗ L`, for a monomorphism `K ⟶ L`.
-/

universe v u

open CategoryTheory Limits

namespace ComplementaryLemmas

/-- The part of `I ⊗ K` in an end of `I ⊗ L` is the end of `I ⊗ K`, for a monomorphism `K ⟶ L` that
the cylinder preserves, if a projection splits the end. -/
theorem isPullback_of_section {C : Type u} [Category.{v} C] {I : C ⥤ C} {i : 𝟭 C ⟶ I} {σ : I ⟶ 𝟭 C}
    (hi : i ≫ σ = 𝟙 _) {K L : C} (j : K ⟶ L) (hj : Mono j) (hj' : Mono (I.map j)) :
    IsPullback j (i.app K) (i.app L) (I.map j) := by
  have hσ (X : C) : i.app X ≫ σ.app X = 𝟙 X := NatTrans.congr_app hi X
  have hs (s : PullbackCone (i.app L) (I.map j)) : (s.snd ≫ σ.app K) ≫ j = s.fst := by
    have e := s.condition =≫ σ.app L
    rw [Category.assoc, hσ, Category.assoc, σ.naturality j] at e
    simpa using e.symm
  refine ⟨⟨i.naturality j⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => s.snd ≫ σ.app K) hs
    (fun s => ?_) fun s m h₁ h₂ => (cancel_mono j).1 (h₁.trans (hs s).symm)⟩⟩
  rw [← cancel_mono (I.map j), Category.assoc, ← i.naturality j, ← s.condition]
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ i.app L) (hs s))

end ComplementaryLemmas
