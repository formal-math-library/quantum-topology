import Canon.DGGPR.StateSpace.Proofs.Bichrome.Turn

/-!
# The cycles of a word are connected

The edges and coupons of one red cycle of a word, shown by their colours, form a connected set.

## Main definitions

* `DGGPR.IsCycleColour`: the colours of the edges and of the coupons of one cycle.

## Main results

* `DGGPR.isPathConnected_cycleWord`: the points of a cycle form a connected set.
* `DGGPR.hangs_cycleWord`: a word without the cycle has only points of its colour that can be joined
  to the source.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open RibbonDiagramB (places ends endColours rowIso obj endColours_tensor endColours_unit
  endColours_of)

universe v u

noncomputable section

namespace DGGPR

theorem notMem_blueRow {C : Type u} {F V : C} (hF : F ≠ V) : ∀ (n : ℕ)
    {B : FreeMonoidalCategory (C × Bool)}, V ∉ endColours B → V ∉ endColours (blueRow F n B)
  | 0, _, h => h
  | n + 1, _, h => notMem_blueRow hF n (notMem_tensor h (notMem_of hF))

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] {F V X : C}
  {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {A : Set (Arrow C)}

/-- The colour of a bichrome coupon on a cycle of colour `X`. -/
def cycleArrow (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F) (X : C) : Arrow C :=
  Arrow.mk ((rowIso (cyclePair X)).hom ≫ TensorCat.toRightCoendLeg i X ≫
    (rowIso (.of (F, true))).inv)

theorem cycleArrow_eq (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F) (X : C) :
    cycleArrow i X = Arrow.mk (TensorCat.toRightCoendLeg i X) := by
  refine congrArg Arrow.mk (?_ : (𝟙 _ ≫ (𝟙 ((Xᘁ : C)) ⊗ₘ 𝟙 X)) ≫ TensorCat.toRightCoendLeg i X ≫
    𝟙 F = TensorCat.toRightCoendLeg i X)
  simp

/-- The colours `V` of edges and `A` of coupons are those of the cycles of colour `V`, as far as the
cycles of colour `X` are concerned. -/
structure IsCycleColour (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F) (V : C) (A : Set (Arrow C)) (X : C) :
    Prop where
  ne : F ≠ V
  mem_iff : cycleArrow i X ∈ A ↔ X = V

theorem hangs_turnWord (B : FreeMonoidalCategory (C × Bool)) (h : IsCycleColour i V A X) :
    Hangs V A false (turnWord i B X) := by
  refine ((hangs_id _ _).tensor ?_).comp ((hangs_struct _ _).comp (hangs_crossing _ _ _))
  rcases eq_or_ne X V with rfl | hX
  · exact hangs_turn _ (h.mem_iff.2 rfl) _ _
  · exact (((hangs_id _ _).tensor ((hangs_struct _ _).comp ((hangs_of_eq_empty
      (shade_cup_eq_empty hX)).tensor (hangs_id _ _)))).comp (hangs_struct _ _)).comp
      ((hangs_of_eq_empty (shade_coupon_eq_empty (notMem_tensor (notMem_of hX) (notMem_of hX))
        (notMem_of h.ne) fun h' => hX (h.mem_iff.1 h'))).tensor (hangs_id _ _))

variable {L R : FreeMonoidalCategory (C × Bool)}

/-- The little arc of another cycle. -/
theorem hangs_littleArc (hX : X ≠ V) : Hangs V A false (littleArc L X) :=
  (hangs_nestedCup hX).tensor (hangs_id _ _)

/-- The little arc of a cycle is connected. -/
theorem isPathConnected_littleArc (hL : V ∉ endColours L) :
    IsPathConnected (shade V A (littleArc L V).figure) :=
  isPathConnected_tensor_left isPathConnected_nestedCup (shade_id_eq_empty hL)

/-- The part of a word above the graph in the box of a cycle. -/
theorem hangs_levelWord (P B : FreeMonoidalCategory (C × Bool)) (h : IsCycleColour i V A X)
    {b : RibbonDiagramB C (FreeMonoidalCategory.unit.tensor L) ((cyclePair X).tensor L)}
    (hb : Hangs V A false b) : Hangs V A false (levelWord i L R P B X b) :=
  ((hangs_id _ _).tensor ((((hangs_id _ _).comp hb).comp (hangs_id _ _)).tensor
    (hangs_id _ _))).comp ((hangs_struct _ _).comp
      ((((hangs_id _ _).tensor (hangs_turnWord B h)).tensor (hangs_id _ _)).comp
        (hangs_struct _ _)))

theorem isPathConnected_levelWord {P B : FreeMonoidalCategory (C × Bool)}
    (h : IsCycleColour i V A V) (hP : V ∉ endColours P) (hB : V ∉ endColours B)
    (hL : V ∉ endColours L) (hR : V ∉ endColours R)
    {b : RibbonDiagramB C (FreeMonoidalCategory.unit.tensor L) ((cyclePair V).tensor L)}
    (hb : IsPathConnected (shade V A b.figure)) :
    IsPathConnected (shade V A (levelWord i L R P B V b).figure) :=
  isPathConnected_comp (isPathConnected_tensor_right (shade_id_eq_empty (notMem_tensor hP hB))
    (isPathConnected_tensor_left (isPathConnected_comp (isPathConnected_comp_right
      (shade_id_eq_empty (notMem_tensor notMem_unit hL)) hb) (hangs_id _ _))
      (shade_id_eq_empty hR))) ((hangs_struct _ _).comp
      ((((hangs_id _ _).tensor (hangs_turnWord B h)).tensor (hangs_id _ _)).comp
        (hangs_struct _ _)))

variable {c : ℕ → C} {cap : RibbonDiagramB C (guideRow L R) .unit}
  {b : ∀ j, RibbonDiagramB C (FreeMonoidalCategory.unit.tensor L) ((cyclePair (c j)).tensor L)}

theorem hangs_cycleWord (hcap : Hangs V A false cap) :
    ∀ (n : ℕ) (P B : FreeMonoidalCategory (C × Bool)) (x : obj (blueRow F n B) ⟶ 𝟙_ C),
    (∀ j < n, IsCycleColour i V A (c j) ∧ Hangs V A false (b j)) →
    V ∉ endColours (blueRow F n B) →
    Arrow.mk ((rowIso (blueRow F n B)).hom ≫ x ≫ (rowIso .unit).inv) ∉ A →
    Hangs V A false (cycleWord i cap b n P B x)
  | 0, _, _, _, _, hB, hx => (((hangs_id _ _).tensor (hangs_of_eq_empty
      (shade_coupon_eq_empty hB notMem_unit hx))).tensor hcap).comp (hangs_struct _ _)
  | n + 1, P, B, x, h, hB, hx =>
    (hangs_levelWord P B (h n n.lt_succ_self).1 (h n n.lt_succ_self).2).comp
      (hangs_cycleWord hcap n _ _ x (fun j hj => h j (hj.trans n.lt_succ_self)) hB hx)

/-- **The cycles of a word are connected**, if they are in their boxes. -/
theorem isPathConnected_cycleWord (hcap : Hangs V A false cap) (hL : V ∉ endColours L)
    (hR : V ∉ endColours R) {k : ℕ} (hk' : c k = V)
    (hb : IsPathConnected (shade V A (b k).figure)) :
    ∀ (n : ℕ) (P B : FreeMonoidalCategory (C × Bool)) (x : obj (blueRow F n B) ⟶ 𝟙_ C), k < n →
    (∀ j < n, IsCycleColour i V A (c j) ∧ (j ≠ k → c j ≠ V ∧ Hangs V A false (b j))) →
    V ∉ endColours P → V ∉ endColours B →
    Arrow.mk ((rowIso (blueRow F n B)).hom ≫ x ≫ (rowIso .unit).inv) ∉ A →
    IsPathConnected (shade V A (cycleWord i cap b n P B x).figure)
  | 0, _, _, _, hk, _, _, _, _ => absurd hk k.not_lt_zero
  | n + 1, P, B, x, hk, h, hP, hB, hx => by
    obtain ⟨h1, h2⟩ := h n n.lt_succ_self
    have hB' := notMem_tensor hB (notMem_of (a := (F, true)) h1.ne)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · obtain ⟨hn, hb'⟩ := h2 hk.ne'
      exact isPathConnected_comp_right ((hangs_levelWord P B h1 hb').shade_eq_empty
        (face_eq_empty (notMem_tensor (notMem_tensor hP hB) (notMem_tensor (notMem_tensor
          notMem_unit hL) hR)) _))
        (isPathConnected_cycleWord hcap hL hR hk' hb n _ _ x hk
          (fun j hj => h j (hj.trans n.lt_succ_self))
          (notMem_tensor hP (notMem_tensor (notMem_of hn) (notMem_of hn))) hB' hx)
    · subst hk'
      exact isPathConnected_comp (isPathConnected_levelWord h1 hP hB hL hR hb)
        (hangs_cycleWord hcap k _ _ x (fun j hj => ⟨(h j (hj.trans k.lt_succ_self)).1,
          ((h j (hj.trans k.lt_succ_self)).2 hj.ne).2⟩) (notMem_blueRow h1.ne k hB') hx)

end DGGPR

end
