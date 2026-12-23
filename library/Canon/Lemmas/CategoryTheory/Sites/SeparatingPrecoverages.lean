/-
Precoverages that satisfy all but one of the axioms of a Grothendieck pretopology.
-/
import Mathlib.CategoryTheory.Limits.Lattice
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
import Mathlib.CategoryTheory.Sites.Precoverage

/-!
# Precoverages separating the axioms of a Grothendieck pretopology

Three precoverages, each failing exactly one of the conditions "fibre products of coverings
exist", "base changes of coverings are coverings" and "composites of coverings are coverings",
and containing the isomorphisms:

* `CategoryTheory.Precoverage.allOverTrue`, on the chain `false ≤ true`: every family covers
  `true`, and a family covers `false` when it contains an isomorphism.  It is not stable under
  base change.
* `CategoryTheory.Precoverage.notAllArrows`, on the chain `false ≤ true`: a family is a covering
  unless it consists of all the morphisms into `true`.  It is not stable under composition.
* the precoverage `⊤` on the category with two parallel morphisms, in which every family is a
  covering.  The two parallel morphisms have no fibre product.
-/

namespace CategoryTheory

namespace Precoverage

open Limits

/-- On the chain `false ≤ true`, the precoverage in which every family covers `true`, and a family
covers `false` when it contains an isomorphism. -/
def allOverTrue : Precoverage Bool :=
  ⟨fun X => {R | X = true ∨ ∃ (Y : Bool) (f : Y ⟶ X), R f ∧ IsIso f}⟩

/-- The family of a single isomorphism is a covering for the precoverage `allOverTrue`. -/
theorem singleton_mem_allOverTrue ⦃X Y : Bool⦄ (f : Y ⟶ X) [IsIso f] :
    Presieve.singleton f ∈ allOverTrue X :=
  Or.inr ⟨Y, f, Presieve.singleton_self f, inferInstance⟩

/-- The precoverage `allOverTrue` is stable under composition. -/
theorem allOverTrue_isStableUnderComposition : allOverTrue.IsStableUnderComposition := ⟨by
  intro ι S X f hf σ Y g hg
  rcases hf with rfl | ⟨W, k, ⟨i⟩, hk⟩
  · exact Or.inl rfl
  · rcases hg i with h | ⟨V, l, ⟨j⟩, hl⟩
    · exact Or.inl (le_antisymm le_top (h ▸ (f i).le))
    · exact Or.inr ⟨_, _, Presieve.ofArrows.mk (⟨i, j⟩ : Σ i, σ i), inferInstance⟩⟩

/-- The precoverage `allOverTrue` is not stable under base change. -/
theorem not_allOverTrue_isStableUnderBaseChange : ¬ allOverTrue.IsStableUnderBaseChange := by
  intro h
  have h' := Precoverage.mem_coverings_of_isPullback (J := allOverTrue)
    (fun i : PEmpty.{1} => (i.elim : i.elim ⟶ true)) (Or.inl rfl)
    (homOfLE (Bool.false_le true)) (fun i : PEmpty.{1} => (i.elim : i.elim ⟶ false))
    (fun i => i.elim) (fun i => i.elim)
  rcases h' with h' | ⟨_, _, ⟨i⟩, _⟩
  · exact Bool.false_ne_true h'
  · exact i.elim

/-- On the chain `false ≤ true`, the precoverage in which a family is a covering unless it
consists of all the morphisms into `true`. -/
def notAllArrows : Precoverage Bool :=
  ⟨fun X => {R | ¬ (X = true ∧ R = ⊤)}⟩

/-- The family of a single isomorphism is a covering for the precoverage `notAllArrows`. -/
theorem singleton_mem_notAllArrows ⦃X Y : Bool⦄ (f : Y ⟶ X) [IsIso f] :
    Presieve.singleton f ∈ notAllArrows X := by
  rintro ⟨rfl, hR⟩
  have h : Presieve.singleton f (homOfLE (Bool.false_le true)) := hR ▸ trivial
  cases h
  exact absurd (inv (homOfLE (Bool.false_le true))).le (by decide)

/-- The precoverage `notAllArrows` is stable under base change. -/
theorem notAllArrows_isStableUnderBaseChange : notAllArrows.IsStableUnderBaseChange := ⟨by
  rintro ι S X f hR Y g P p₁ p₂ h ⟨rfl, hP⟩
  obtain rfl : S = true := top_le_iff.1 g.le
  refine hR ⟨rfl, ?_⟩
  have key : ∀ ⦃W : Bool⦄ (k : W ⟶ true) (j : ι), W = X j → Presieve.ofArrows X f k := by
    rintro W k j rfl
    rw [Subsingleton.elim k (f j)]
    exact Presieve.ofArrows.mk j
  funext W k
  refine eq_true ?_
  have hk : Presieve.ofArrows P p₁ k := hP ▸ trivial
  obtain ⟨j⟩ := hk
  exact key _ j (le_antisymm (p₂ j).le
    ((h j).lift (homOfLE le_top) (𝟙 (X j)) (Subsingleton.elim _ _)).le)⟩

/-- The precoverage `notAllArrows` is not stable under composition. -/
theorem not_notAllArrows_isStableUnderComposition : ¬ notAllArrows.IsStableUnderComposition := by
  intro h
  have hne : ∀ (ι : Type) (X : Bool) (k : X ⟶ true),
      Presieve.ofArrows (fun _ : ι => X) (fun _ => k) ∈ notAllArrows true := by
    rintro ι (_ | _) k ⟨-, hR⟩
    · have h : Presieve.ofArrows (fun _ : ι => false) (fun _ => k) (𝟙 true) := hR ▸ trivial
      cases h
    · have h : Presieve.ofArrows (fun _ : ι => true) (fun _ => k)
        (homOfLE (Bool.false_le true)) := hR ▸ trivial
      cases h
  have h' := Precoverage.comp_mem_coverings (J := notAllArrows)
    (fun _ : Bool => 𝟙 true) (hne Bool true (𝟙 true)) (σ := fun _ => PUnit.{1})
    (Y := fun i _ => i) (fun i _ => homOfLE le_top) (fun i => hne PUnit i _)
  refine h' ⟨rfl, ?_⟩
  funext W k
  refine eq_true ?_
  rw [Subsingleton.elim k (homOfLE le_top ≫ 𝟙 true)]
  exact Presieve.ofArrows.mk (Y := fun p : Σ _ : Bool, PUnit.{1} => p.1)
    (f := fun _ => homOfLE le_top ≫ 𝟙 true) ⟨W, ⟨⟩⟩

/-- The two parallel morphisms of the category `WalkingParallelPair` have no fibre product, so
the precoverage in which every family is a covering does not have fibre products. -/
theorem not_hasPullbacks_top_walkingParallelPair :
    ¬ (⊤ : Precoverage WalkingParallelPair).HasPullbacks := by
  intro h
  have key : ∀ (P : WalkingParallelPair) (a b : P ⟶ WalkingParallelPair.zero),
      a ≫ WalkingParallelPairHom.right ≠ b ≫ WalkingParallelPairHom.left := by
    intro P a b w
    cases a
    cases b
    cases w
  have h1 := h.hasPullbacks_of_mem (R := ⊤)
    (WalkingParallelPairHom.left : WalkingParallelPair.zero ⟶ WalkingParallelPair.one) trivial
  have h2 := h1.hasPullback
    (h := (WalkingParallelPairHom.right : WalkingParallelPair.zero ⟶ WalkingParallelPair.one))
    trivial
  exact key _ _ _ pullback.condition

end Precoverage

end CategoryTheory
