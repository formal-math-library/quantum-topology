/-
Rings that are removed with their framings.
-/
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.LinkedRings.Loops

/-!
# Contraction of linked rings

Let a function of morphisms not change when, in any slot, a loop framed `±1` around an object is
replaced by the opposite twist of the object: this is what the blow down of a circle does to the
classes of presented cobordisms. Then a pair of linked unframed rings, one around `B` and one
around `E`, may be replaced by a clasp of `B` and `E`: blow up a circle on the clasp of the
rings, then blow down the rings and that circle.

## Main definitions

* `FiniteTypeFoundations.LinkedRings.SlotEq`: morphisms that replace each other in every slot.
* `FiniteTypeFoundations.LinkedRings.linkedPair`: two linked rings.

## Main results

* `FiniteTypeFoundations.LinkedRings.contract`: a framed loop linking two objects.
* `FiniteTypeFoundations.LinkedRings.linkedPair_slotEq`: two linked rings.
-/

open CategoryTheory MonoidalCategory

universe v u

noncomputable section

namespace FiniteTypeFoundations.LinkedRings

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable {s s' : C} (η : 𝟙_ C ⟶ s ⊗ s') (ev : s ⊗ s' ⟶ 𝟙_ C)

variable {v w : C} {α : Type*} (Ψ : (v ⟶ w) → α)

/-- Two morphisms may replace each other in every slot without changing `Ψ`. -/
def SlotEq {X Y : C} (x y : X ⟶ Y) : Prop :=
  ∀ (L R : C) (f : v ⟶ (L ⊗ X) ⊗ R) (g : (L ⊗ Y) ⊗ R ⟶ w),
    Ψ (f ≫ (L ◁ x) ▷ R ≫ g) = Ψ (f ≫ (L ◁ y) ▷ R ≫ g)

variable {Ψ}

omit [BraidedCategory C] in
/-- Replaceable morphisms are so either way. -/
theorem SlotEq.symm {X Y : C} {x y : X ⟶ Y} (h : SlotEq Ψ x y) : SlotEq Ψ y x :=
  fun L R f g => (h L R f g).symm

omit [BraidedCategory C] in
/-- Replacements compose. -/
theorem SlotEq.trans {X Y : C} {x y z : X ⟶ Y} (h : SlotEq Ψ x y) (h' : SlotEq Ψ y z) :
    SlotEq Ψ x z :=
  fun L R f g => (h L R f g).trans (h' L R f g)

omit [BraidedCategory C] in
/-- Equal morphisms replace each other. -/
theorem SlotEq.of_eq {X Y : C} {x y : X ⟶ Y} (h : x = y) : SlotEq Ψ x y :=
  fun _ _ _ _ => by rw [h]

omit [BraidedCategory C] in
/-- Replacement inside a larger morphism. -/
theorem SlotEq.frame {X Y P Q : C} {x y : X ⟶ Y} (h : SlotEq Ψ x y) (Z W : C)
    (a : P ⟶ (Z ⊗ X) ⊗ W) (b : (Z ⊗ Y) ⊗ W ⟶ Q) :
    SlotEq Ψ (a ≫ (Z ◁ x) ▷ W ≫ b) (a ≫ (Z ◁ y) ▷ W ≫ b) := by
  intro L R f g
  have key : ∀ u : X ⟶ Y, f ≫ (L ◁ (a ≫ (Z ◁ u) ▷ W ≫ b)) ▷ R ≫ g =
      (f ≫ (L ◁ a) ▷ R ⊗≫ 𝟙 (((L ⊗ Z) ⊗ X) ⊗ (W ⊗ R))) ≫ ((L ⊗ Z) ◁ u) ▷ (W ⊗ R) ≫
        (𝟙 (((L ⊗ Z) ⊗ Y) ⊗ (W ⊗ R)) ⊗≫ (L ◁ b) ▷ R ≫ g) := fun u => by monoidal
  rw [key, key]
  exact h _ _ _ _

omit [BraidedCategory C] in
/-- Replacement before a further morphism. -/
theorem SlotEq.comp_right {X Y Q : C} {x y : X ⟶ Y} (h : SlotEq Ψ x y) (b : Y ⟶ Q) :
    SlotEq Ψ (x ≫ b) (y ≫ b) := by
  have key : ∀ u : X ⟶ Y, u ≫ b = (𝟙 X ⊗≫ 𝟙 ((𝟙_ C ⊗ X) ⊗ 𝟙_ C)) ≫
      (𝟙_ C ◁ u) ▷ 𝟙_ C ≫ (𝟙 ((𝟙_ C ⊗ Y) ⊗ 𝟙_ C) ⊗≫ b) := fun u => by monoidal
  rw [key, key]
  exact h.frame _ _ _ _

omit [BraidedCategory C] in
/-- Replacement in the first clasp of a chain. -/
theorem SlotEq.chain_left {A B : C} {f f' : A ⊗ s ⟶ A ⊗ s} (h : SlotEq Ψ f f')
    (g : s' ⊗ B ⟶ s' ⊗ B) : SlotEq Ψ (chain η ev f g) (chain η ev f' g) := by
  have key : ∀ u : A ⊗ s ⟶ A ⊗ s, chain η ev u g =
      (A ◁ ((λ_ B).inv ≫ η ▷ B) ⊗≫ 𝟙 ((𝟙_ C ⊗ (A ⊗ s)) ⊗ (s' ⊗ B))) ≫
        (𝟙_ C ◁ u) ▷ (s' ⊗ B) ≫
          (𝟙 ((𝟙_ C ⊗ (A ⊗ s)) ⊗ (s' ⊗ B)) ⊗≫ (A ⊗ s) ◁ g ⊗≫
            A ◁ (ev ▷ B ≫ (λ_ B).hom)) := fun u => by
    simp only [chain, tensorHom_def]; monoidal
  rw [key, key]
  exact h.frame _ _ _ _

omit [BraidedCategory C] in
/-- Replacement in the second clasp of a chain. -/
theorem SlotEq.chain_right {A B : C} (f : A ⊗ s ⟶ A ⊗ s) {g g' : s' ⊗ B ⟶ s' ⊗ B}
    (h : SlotEq Ψ g g') : SlotEq Ψ (chain η ev f g) (chain η ev f g') := by
  have key : ∀ u : s' ⊗ B ⟶ s' ⊗ B, chain η ev f u =
      (A ◁ ((λ_ B).inv ≫ η ▷ B) ⊗≫ f ▷ (s' ⊗ B) ⊗≫
          𝟙 (((A ⊗ s) ⊗ (s' ⊗ B)) ⊗ 𝟙_ C)) ≫
        ((A ⊗ s) ◁ u) ▷ 𝟙_ C ≫
          (𝟙 (((A ⊗ s) ⊗ (s' ⊗ B)) ⊗ 𝟙_ C) ⊗≫ A ◁ (ev ▷ B ≫ (λ_ B).hom)) := fun u => by
    simp only [chain, tensorHom_def]; monoidal
  rw [key, key]
  exact h.frame _ _ _ _

/-- A twist or its inverse. -/
def twistSign (θ : 𝟭 C ≅ 𝟭 C) (e : Bool) (X : C) : X ⟶ X :=
  if e then θ.hom.app X else θ.inv.app X

variable {θ : 𝟭 C ≅ 𝟭 C}

omit [MonoidalCategory C] [BraidedCategory C] in
/-- A twist and its inverse cancel. -/
theorem twistSign_comp_not (e : Bool) (X : C) :
    twistSign θ e X ≫ twistSign θ (!e) X = 𝟙 X := by
  cases e <;> simp [twistSign]

omit [MonoidalCategory C] [BraidedCategory C] in
/-- Both twists are natural. -/
theorem twistSign_naturality (e : Bool) {X Y : C} (f : X ⟶ Y) :
    f ≫ twistSign θ e Y = twistSign θ e X ≫ f := by
  cases e
  · exact θ.inv.naturality f
  · exact θ.hom.naturality f

/-- The twists are balanced. -/
theorem twistSign_tensor
    (hθ : ∀ X Y : C, θ.hom.app (X ⊗ Y) =
      Pivotal.monodromy X Y ≫ (θ.hom.app X ⊗ₘ θ.hom.app Y)) (e : Bool) (X Y : C) :
    twistSign θ e (X ⊗ Y) = clasp e X Y ≫ (twistSign θ e X ⊗ₘ twistSign θ e Y) := by
  cases e
  · have h : (clasp false X Y ≫ (θ.inv.app X ⊗ₘ θ.inv.app Y)) ≫ θ.hom.app (X ⊗ Y) = 𝟙 _ := by
      rw [← clasp_naturality, Category.assoc, hθ]
      change _ ≫ clasp false X Y ≫ clasp (!false) X Y ≫ _ = _
      rw [← Category.assoc (clasp false X Y), clasp_comp_not, Category.id_comp,
        tensorHom_comp_tensorHom]
      simp
    simp only [twistSign, Bool.false_eq_true, if_false]
    rw [← cancel_mono (θ.hom.app (X ⊗ Y))]
    exact (θ.inv_hom_id_app (X ⊗ Y)).trans h.symm
  · exact hθ X Y

variable (hθ : ∀ X Y : C, θ.hom.app (X ⊗ Y) =
    Pivotal.monodromy X Y ≫ (θ.hom.app X ⊗ₘ θ.hom.app Y))
  (hrib : ∀ e, η ≫ twistSign θ e s ▷ s' = η ≫ s ◁ twistSign θ e s')
  (hring : ∀ e σ X, SlotEq Ψ (closeLoop η ev (clasp σ X s ≫ X ◁ twistSign θ e s))
    (twistSign θ (!e) X))

include hθ hring in
/-- **A framed loop linking two objects is contracted to their clasp.** -/
theorem contract (e σ : Bool) (A B : C) :
    SlotEq Ψ (chain η ev (clasp σ A s ≫ A ◁ twistSign θ e s) (clasp (!σ) s' B))
      (clasp (!e) A B ≫ (twistSign θ (!e) A ⊗ₘ twistSign θ (!e) B)) := by
  rw [← closeLoop_clasp_tensor, ← twistSign_tensor hθ]
  exact hring e σ _

omit [BraidedCategory C] in
include hrib in
/-- A framing moves along a loop to the other leg. -/
theorem chain_framing (e : Bool) {B E : C} (f : B ⊗ s ⟶ B ⊗ s) (g : s' ⊗ E ⟶ s' ⊗ E)
    (hf : f ≫ B ◁ twistSign θ e s = B ◁ twistSign θ e s ≫ f) :
    chain η ev f (twistSign θ e s' ▷ E ≫ g) = chain η ev (f ≫ B ◁ twistSign θ e s) g := by
  calc chain η ev f (twistSign θ e s' ▷ E ≫ g)
      = B ◁ ((λ_ E).inv ≫ (η ≫ s ◁ twistSign θ e s') ▷ E ⊗≫ s ◁ g) ⊗≫ f ▷ (s' ⊗ E) ⊗≫
          B ◁ (ev ▷ E ≫ (λ_ E).hom) := by rw [chain_eq_cup]; monoidal
    _ = B ◁ ((λ_ E).inv ≫ η ▷ E) ⊗≫
          (B ◁ twistSign θ e s ▷ (s' ⊗ E) ≫ B ◁ s ◁ g) ⊗≫ f ▷ (s' ⊗ E) ⊗≫
            B ◁ (ev ▷ E ≫ (λ_ E).hom) := by rw [← hrib]; monoidal
    _ = B ◁ ((λ_ E).inv ≫ η ▷ E ⊗≫ s ◁ g) ⊗≫ (B ◁ twistSign θ e s ≫ f) ▷ (s' ⊗ E) ⊗≫
            B ◁ (ev ▷ E ≫ (λ_ E).hom) := by
        rw [← MonoidalCategory.whiskerLeft_comp, ← whisker_exchange]; monoidal
    _ = _ := by rw [← hf, chain_eq_cup]

/-- A pair of unframed loops, the first linking `B`, the second `E`, which link each other. -/
def linkedPair (σ : Bool) (B E : C) : B ⊗ E ⟶ B ⊗ E :=
  chain η ev (clasp σ B s) (chain η ev (clasp (!σ) s' s) (clasp σ s' E))

include hθ hrib hring in
/-- **Two linked rings are a clasp of what they surround**, positive sign. -/
theorem linkedPair_slotEq_monodromy (B E : C) :
    SlotEq Ψ (linkedPair η ev true B E) (Pivotal.monodromy B E) := by
  set t : Bool → ∀ X : C, X ⟶ X := twistSign θ with ht
  -- the loop in the middle
  let Kd := chain η ev (Pivotal.monodromy s' s ≫ s' ◁ t true s) (Pivotal.monodromy s' E)
  have hmid : SlotEq Ψ (clasp false s' s)
      (chain η ev (clasp false s' s ≫ s' ◁ t true s) (Pivotal.monodromy s' s) ≫
        (t true s' ⊗ₘ t true s)) := by
    have h := ((contract η ev hθ hring true false s' s).symm.comp_right (t true s' ⊗ₘ t true s))
    refine SlotEq.trans (SlotEq.of_eq ?_) h
    rw [Category.assoc, tensorHom_comp_tensorHom]
    simp [ht, twistSign]
  refine (SlotEq.chain_right η ev _ (SlotEq.chain_left η ev hmid _)).trans ?_
  have h1 : chain η ev (Pivotal.monodromy B s)
      (chain η ev (chain η ev (clasp false s' s ≫ s' ◁ t true s) (Pivotal.monodromy s' s) ≫
        (t true s' ⊗ₘ t true s)) (Pivotal.monodromy s' E)) =
      chain η ev (chain η ev (Pivotal.monodromy B s ≫ B ◁ t true s) (clasp false s' s) ≫
        B ◁ t true s) Kd := by
    rw [← chain_comp, chain_assoc]
    have e1 : (clasp false s' s ≫ s' ◁ t true s) ≫ t true s' ▷ s =
        t true s' ▷ s ≫ (clasp false s' s ≫ s' ◁ t true s) := by
      rw [Category.assoc, whisker_exchange, ← Category.assoc, ← tensorHom_id,
        ← clasp_naturality, tensorHom_id, Category.assoc]
    have e2 : ∀ X, chain η ev (t true s' ▷ s ≫ (clasp false s' s ≫ s' ◁ t true s)) X =
        t true s' ▷ E ≫ chain η ev (clasp false s' s ≫ s' ◁ t true s) X := fun X => by
      calc _ = (s' ◁ ((λ_ E).inv ≫ η ▷ E) ⊗≫ (t true s' ▷ s) ▷ (s' ⊗ E)) ⊗≫
            ((clasp false s' s ≫ s' ◁ t true s) ⊗ₘ X) ⊗≫ s' ◁ (ev ▷ E ≫ (λ_ E).hom) := by
            simp only [chain, tensorHom_def]; monoidal
        _ = (s' ◁ ((λ_ E).inv ≫ η ▷ E) ≫ t true s' ▷ ((s ⊗ s') ⊗ E)) ⊗≫
            ((clasp false s' s ≫ s' ◁ t true s) ⊗ₘ X) ⊗≫ s' ◁ (ev ▷ E ≫ (λ_ E).hom) := by
            monoidal
        _ = _ := by rw [whisker_exchange]; simp only [chain]; monoidal
    have hc : Pivotal.monodromy B s ≫ B ◁ t true s = B ◁ t true s ≫ Pivotal.monodromy B s := by
      rw [← id_tensorHom B]
      exact (clasp_naturality true (𝟙 B) (t true s)).symm
    rw [e1, e2, chain_framing η ev hrib true _ _ hc, ← chain_assoc]
    -- move the framing of the middle loop
    have e3 : chain η ev (Pivotal.monodromy B s ≫ B ◁ t true s)
        (clasp false s' s ≫ s' ◁ t true s) =
        chain η ev (Pivotal.monodromy B s ≫ B ◁ t true s) (clasp false s' s) ≫
          (𝟙 B ⊗ₘ t true s) := by
      rw [← chain_comp]; simp
    rw [e3, id_tensorHom]
  refine (SlotEq.of_eq h1).trans ?_
  refine (SlotEq.chain_left η ev
    ((contract η ev hθ hring true true B s).comp_right (B ◁ t true s)) _).trans ?_
  have h2 : (clasp (!true) B s ≫ (t (!true) B ⊗ₘ t (!true) s)) ≫ B ◁ t true s =
      clasp false B s ≫ t false B ▷ s := by
    rw [Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom, ← tensorHom_id]
    simp [ht, twistSign]
  refine (SlotEq.of_eq (by rw [h2] :
    _ = chain η ev (clasp false B s ≫ t false B ▷ s) Kd)).trans ?_
  -- the second loop slides over the middle one
  let L := chain η ev (clasp false s s ≫ s ◁ t true s) (Pivotal.monodromy s' E)
  have hL : SlotEq Ψ L (clasp false s E ≫ (t false s ⊗ₘ t false E)) :=
    contract η ev hθ hring true false s E
  let around : (s ⊗ E ⟶ s ⊗ E) → (B ⊗ E ⟶ B ⊗ E) := fun u =>
    B ◁ ((λ_ E).inv ≫ η ▷ E ⊗≫ s ◁ (β_ E s').inv ⊗≫ u ▷ s' ⊗≫ s ◁ (β_ E s').hom) ⊗≫
      (clasp false B s ≫ t false B ▷ s) ▷ (s' ⊗ E) ⊗≫ B ◁ (ev ▷ E ≫ (λ_ E).hom)
  have h4 : chain η ev (clasp false B s ≫ t false B ▷ s) Kd = around L := by
    rw [chain_eq_cup, slide η ev]
  have h5 : SlotEq Ψ (around L) (around (clasp false s E ≫ (t false s ⊗ₘ t false E))) := by
    have key : ∀ u, around u =
        (B ◁ ((λ_ E).inv ≫ η ▷ E ⊗≫ s ◁ (β_ E s').inv) ⊗≫
            𝟙 ((B ⊗ (s ⊗ E)) ⊗ s')) ≫ (B ◁ u) ▷ s' ≫
          (𝟙 ((B ⊗ (s ⊗ E)) ⊗ s') ⊗≫ B ◁ s ◁ (β_ E s').hom ⊗≫
            (clasp false B s ≫ t false B ▷ s) ▷ (s' ⊗ E) ⊗≫
              B ◁ (ev ▷ E ≫ (λ_ E).hom)) := fun u => by
      simp only [around]; monoidal
    rw [key, key]
    exact hL.frame _ _ _ _
  refine (SlotEq.of_eq h4).trans (h5.trans ?_)
  -- the clasp returns to the other leg
  have h6 : around (clasp false s E ≫ (t false s ⊗ₘ t false E)) =
      chain η ev (clasp false B s ≫ B ◁ t false s) (Pivotal.monodromy s' E) ≫
        (t false B ⊗ₘ t false E) := by
    rw [← chain_comp]
    calc around (clasp false s E ≫ (t false s ⊗ₘ t false E))
        = B ◁ ((λ_ E).inv ≫ η ▷ E ⊗≫ s ◁ (β_ E s').inv ⊗≫ clasp false s E ▷ s' ⊗≫
            (t false s ▷ (E ⊗ s') ≫ s ◁ (t false E ▷ s' ≫ (β_ E s').hom))) ⊗≫
            (clasp false B s ≫ t false B ▷ s) ▷ (s' ⊗ E) ⊗≫ B ◁ (ev ▷ E ≫ (λ_ E).hom) := by
          simp only [around, tensorHom_def]; monoidal
      _ = B ◁ ((λ_ E).inv ≫ η ▷ E ⊗≫ s ◁ (β_ E s').inv ⊗≫ clasp false s E ▷ s' ⊗≫
            s ◁ (β_ E s').hom ⊗≫ s ◁ s' ◁ t false E) ⊗≫
            ((B ◁ t false s ≫ clasp false B s) ≫ t false B ▷ s) ▷ (s' ⊗ E) ⊗≫
              B ◁ (ev ▷ E ≫ (λ_ E).hom) := by
          rw [BraidedCategory.braiding_naturality_left (t false E) s', ← whisker_exchange]
          monoidal
      _ = B ◁ ((λ_ E).inv ≫ η ▷ E ⊗≫ s ◁ (Pivotal.monodromy s' E ≫ s' ◁ t false E)) ⊗≫
            ((clasp false B s ≫ B ◁ t false s) ≫ t false B ▷ s) ▷ (s' ⊗ E) ⊗≫
              B ◁ (ev ▷ E ≫ (λ_ E).hom) := by
          rw [← id_tensorHom B (t false s), clasp_naturality, id_tensorHom]
          calc _ = B ◁ (((λ_ E).inv ≫ η ▷ E ⊗≫ s ◁ (β_ E s').inv ⊗≫
                clasp false s E ▷ s' ⊗≫ s ◁ (β_ E s').hom) ≫ s ◁ s' ◁ t false E) ⊗≫
                ((clasp false B s ≫ B ◁ t false s) ≫ t false B ▷ s) ▷ (s' ⊗ E) ⊗≫
                  B ◁ (ev ▷ E ≫ (λ_ E).hom) := by monoidal
            _ = _ := by rw [← moveLeg]; monoidal
      _ = _ := by rw [chain_eq_cup]
  refine (SlotEq.of_eq h6).trans ?_
  refine ((contract η ev hθ hring false false B E).comp_right _).trans (SlotEq.of_eq ?_)
  rw [Category.assoc, tensorHom_comp_tensorHom]
  simp [twistSign, clasp, ht]

include hθ hrib hring in
/-- **Two linked rings are a clasp of what they surround.** -/
theorem linkedPair_slotEq (σ : Bool) (B E : C) :
    SlotEq Ψ (linkedPair η ev σ B E) (clasp σ B E) := by
  cases σ
  · exact @linkedPair_slotEq_monodromy C _ _ (reverseBraiding C) s s' η ev v w α Ψ θ.symm
      (fun X Y => twistSign_tensor hθ false X Y)
      (fun e => match e with
        | true => hrib false
        | false => hrib true)
      (fun e τ X => match e, τ with
        | true, true => hring false false X
        | true, false => hring false true X
        | false, true => hring true false X
        | false, false => hring true true X) B E
  · exact linkedPair_slotEq_monodromy η ev hθ hrib hring B E

end FiniteTypeFoundations.LinkedRings

end
