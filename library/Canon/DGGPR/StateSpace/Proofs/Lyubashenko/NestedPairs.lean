import Canon.BraidRep.AtPair
import Canon.Lyubashenko.HandleOperators
import Canon.Lyubashenko.Proofs.MappingClass.NestedHandles

/-!
# Two adjacent factors in the two nestings

An automorphism of two adjacent factors of the tensor power nested to the right is, in the power
nested to the left, the automorphism of the last two of the first factors, beside the others.  For
the twist of the inner strands of two factors of the coend this is the twist about the curve that
joins two handles.

## Main definitions

* `StatementNotions.DGGPR.lastPair`: an automorphism of the last two factors.

## Main results

* `StatementNotions.DGGPR.intertwines_atPair`: two adjacent factors in the two nestings.
* `StatementNotions.DGGPR.joiningAt_eq`: the joining curves.
-/

universe w v u

namespace StatementNotions.DGGPR

open Lyubashenko.MappingClass CategoryTheory MonoidalCategory BraidRep TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {F : C}

section Pair

variable (J : F ⊗ F ≅ F ⊗ F)

/-- An automorphism of two factors, on the last two of the power nested to the left. -/
def lastPair : ∀ n, (End (leftPow F n))ˣ
  | 0 => 1
  | 1 => 1
  | n + 2 => carry (α_ (leftPow F n) F F).symm (onRight (leftPow F n) (F ⊗ F) (unitOfIso J))

/-- The first two factors in the power nested to the left. -/
theorem intertwines_prependIso_pair_zero : ∀ n,
    Intertwines (F ◁ (prependIso F n).hom ≫ (prependIso F (n + 1)).hom)
      (carry (α_ F F (leftPow F n)) (onLeft (F ⊗ F) (leftPow F n) (unitOfIso J)))
      (tower (lastPair J) 2 (n + 2))
  | 0 => by
    rw [tower_self]
    change (F ◁ ((ρ_ F).hom ≫ (λ_ F).inv) ≫ (α_ F (𝟙_ C) F).inv ≫ ((ρ_ F).hom ≫ (λ_ F).inv) ▷ F) ≫
        (α_ (𝟙_ C) F F).hom ≫ 𝟙_ C ◁ J.hom ≫ (α_ (𝟙_ C) F F).inv =
      ((α_ F F (𝟙_ C)).inv ≫ J.hom ▷ 𝟙_ C ≫ (α_ F F (𝟙_ C)).hom) ≫
        F ◁ ((ρ_ F).hom ≫ (λ_ F).inv) ≫ (α_ F (𝟙_ C) F).inv ≫ ((ρ_ F).hom ≫ (λ_ F).inv) ▷ F
    monoidal
  | n + 1 => by
    rw [tower_succ _ (by omega)]
    have key : ∀ {L L' L'' : C} (p : F ⊗ L ⟶ L') (q : F ⊗ L' ⟶ L'') (t : L'' ⟶ L''),
        (F ◁ p ≫ q) ≫ t = ((α_ F F L).inv ≫ J.hom ▷ L ≫ (α_ F F L).hom) ≫ F ◁ p ≫ q →
        (F ◁ ((α_ F L F).inv ≫ p ▷ F) ≫ (α_ F L' F).inv ≫ q ▷ F) ≫ t ▷ F =
          ((α_ F F (L ⊗ F)).inv ≫ J.hom ▷ (L ⊗ F) ≫ (α_ F F (L ⊗ F)).hom) ≫
            F ◁ ((α_ F L F).inv ≫ p ▷ F) ≫ (α_ F L' F).inv ≫ q ▷ F :=
      fun {L L' L''} p q t h => by
      calc _ = F ◁ (α_ F L F).inv ≫ (α_ F (F ⊗ L) F).inv ≫ ((F ◁ p ≫ q) ≫ t) ▷ F := by monoidal
        _ = _ := by rw [h]; monoidal
    exact key _ _ _ (intertwines_prependIso_pair_zero n)

/-- Two later factors in the power nested to the left. -/
theorem intertwines_prependIso_pair_succ : ∀ {n l : ℕ}, 2 ≤ l → l ≤ n →
    Intertwines (prependIso F n).hom (onRight F (leftPow F n) (tower (lastPair J) l n))
      (tower (lastPair J) (l + 1) (n + 1))
  | 0, l, h, h' => absurd (h.trans h') (by omega)
  | n + 1, l, h, h' => by
    rcases h'.lt_or_eq with h' | rfl
    · rw [tower_succ _ (by omega), tower_succ _ (by omega)]
      refine (intertwines_carry (α_ F (leftPow F n) F).symm
        (onRight F (leftPow F n ⊗ F) (onLeft _ F (tower (lastPair J) l n)))).comp ?_
      rw [carry_associator_middle]
      exact (intertwines_prependIso_pair_succ h (by omega)).onLeft F
    · obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [tower_self, tower_self]
      have key : ∀ {P P' : C} (p : F ⊗ P ⟶ P'),
          ((α_ F (P ⊗ F) F).inv ≫ ((α_ F P F).inv ≫ p ▷ F) ▷ F) ≫
              (α_ P' F F).hom ≫ P' ◁ J.hom ≫ (α_ P' F F).inv =
            F ◁ ((α_ P F F).hom ≫ P ◁ J.hom ≫ (α_ P F F).inv) ≫
              (α_ F (P ⊗ F) F).inv ≫ ((α_ F P F).inv ≫ p ▷ F) ▷ F := fun {P P'} p => by
        calc _ = 𝟙 _ ⊗≫ (p ▷ (F ⊗ F) ≫ P' ◁ J.hom) ⊗≫ 𝟙 _ := by monoidal
          _ = _ := by rw [← whisker_exchange]; monoidal
      exact key (prependIso F n).hom

/-- **Two adjacent factors** in the two nestings. -/
theorem intertwines_atPair : ∀ {n : ℕ} (j : Fin n),
    Intertwines (nestingIso F (n + 1)).hom (unitOfIso (atPair J n j))
      (tower (lastPair J) (j + 2) (n + 1))
  | 0, j => j.elim0
  | n + 1, j => by
    refine Fin.cases ?_ (fun i => ?_) j
    · have key : ∀ {L L' L'' T : C} (e : L ⟶ L') (p : F ⊗ L' ⟶ L'') (q : F ⊗ L'' ⟶ T) (t : T ⟶ T),
          (F ◁ p ≫ q) ≫ t = ((α_ F F L').inv ≫ J.hom ▷ L' ≫ (α_ F F L').hom) ≫ F ◁ p ≫ q →
          (F ◁ (F ◁ e ≫ p) ≫ q) ≫ t =
            ((α_ F F L).inv ≫ J.hom ▷ L ≫ (α_ F F L).hom) ≫ F ◁ (F ◁ e ≫ p) ≫ q :=
        fun {L L' L'' T} e p q t h => by
        calc _ = F ◁ F ◁ e ≫ (F ◁ p ≫ q) ≫ t := by monoidal
          _ = 𝟙 _ ⊗≫ ((F ⊗ F) ◁ e ≫ J.hom ▷ L') ⊗≫ F ◁ p ≫ q := by rw [h]; monoidal
          _ = _ := by rw [whisker_exchange]; monoidal
      exact key _ _ _ _ (intertwines_prependIso_pair_zero J n)
    · rw [Fin.val_succ, show (i : ℕ) + 1 + 2 = i + 2 + 1 by ring]
      exact ((intertwines_atPair i).onRight F).comp
        (intertwines_prependIso_pair_succ J (by omega) (by omega))

/-- Two adjacent factors act on the forms of the power nested to the right. -/
theorem atFactorHom_lastPair (k : Type w) [Field k] [Preadditive C] [Linear k C] {g : ℕ}
    (j : Fin g) :
    atFactorHom k F (g + 1) (tower (lastPair J) (j + 2) (g + 1)) =
      QuotientGroup.mk (Linear.homCongr k (atPair J g j) (Iso.refl (𝟙_ C))) := by
  rw [← projAction_unitOfIso]
  refine congrArg (projAction k _ _) (units_ext ?_)
  have h : (nestingIso F (g + 1)).hom ≫ (tower (lastPair J) (j + 2) (g + 1)).1.asHom =
      (unitOfIso (atPair J g j)).1.asHom ≫ (nestingIso F (g + 1)).hom := intertwines_atPair J j
  show (nestingIso F (g + 1)).hom ≫ (tower (lastPair J) (j + 2) (g + 1)).1.asHom ≫
    (nestingIso F (g + 1)).inv = _
  rw [reassoc_of% h, Iso.hom_inv_id, Category.comp_id]

end Pair

section Joining

variable [RigidCategory C] {i : ∀ L : C, L ⊗ (ᘁL : C) ⟶ F} {θ : 𝟭 C ≅ 𝟭 C}
  (H : HasStrandTwists θ i) {J : F ⊗ F ≅ F ⊗ F}
  (hJ : ∀ X Y : C, (i X ⊗ₘ i Y) ≫ J.hom =
    (α_ X (ᘁX : C) (Y ⊗ (ᘁY : C))).hom ≫
      (X ◁ ((α_ (ᘁX : C) Y (ᘁY : C)).inv ≫
        ((θ.hom.app ((ᘁX : C) ⊗ Y) : (ᘁX : C) ⊗ Y ⟶ (ᘁX : C) ⊗ Y) ▷ (ᘁY : C)) ≫
        (α_ (ᘁX : C) Y (ᘁY : C)).hom)) ≫
      (α_ X (ᘁX : C) (Y ⊗ (ᘁY : C))).inv ≫ (i X ⊗ₘ i Y))

include hJ in
/-- The twist of the inner strands of two factors. -/
theorem innerTwist_eq : innerTwist H = unitOfIso J := by
  refine units_ext (H.toIsLegFamily.pair_hom_ext fun X Y => ?_)
  have h : (X ◁ (α_ (ᘁX : C) Y (ᘁY : C)).hom ≫ (α_ X (ᘁX : C) (Y ⊗ (ᘁY : C))).inv ≫
      (i X ⊗ₘ i Y)) ≫ (innerTwist H).1.asHom = _ := intertwines_innerTwist H X Y
  rw [← cancel_epi (α_ X (ᘁX : C) (Y ⊗ (ᘁY : C))).inv,
    ← cancel_epi (X ◁ (α_ (ᘁX : C) Y (ᘁY : C)).hom)]
  simp only [Category.assoc] at h
  rw [h]
  show X ◁ ((θ.hom.app ((ᘁX : C) ⊗ Y) : (ᘁX : C) ⊗ Y ⟶ (ᘁX : C) ⊗ Y) ▷ (ᘁY : C)) ≫ _ =
    X ◁ _ ≫ _ ≫ (i X ⊗ₘ i Y) ≫ J.hom
  rw [hJ]
  simp

include hJ in
/-- The curves that join two handles. -/
theorem joiningAt_eq : joiningAt H = lastPair J := funext fun
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by rw [joiningAt, join, innerTwist_eq H hJ, lastPair]

end Joining

end StatementNotions.DGGPR
