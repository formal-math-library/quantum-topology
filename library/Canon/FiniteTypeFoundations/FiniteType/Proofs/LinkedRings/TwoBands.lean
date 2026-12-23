/-
A clasp of two leaves of deep slots is deleted.
-/
import Canon.FiniteTypeFoundations.FiniteType.Proofs.LinkedRings.DeepSlots
import Canon.FiniteTypeFoundations.FiniteType.Proofs.LinkedRings.ClimbBands

/-!
# The crossing of two leaves

Two leaves are clasped with loops in deep slots of two braids.  A clasp of the two leaves which is
conjugated by a braid avoiding the second of them makes that leaf a deep family of the band of
the first, linked with the first leaf only: it is deleted.

## Main results

* `FiniteTypeFoundations.LinkedRings.twoBands_slotEq`: the crossing is deleted.
-/

open CategoryTheory MonoidalCategory Braid
open FiniteTypeFoundations.PureBraid

universe v u

noncomputable section

namespace FiniteTypeFoundations.LinkedRings

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- A variable carried past `Xb` and clasped with `m`. -/
def passClasp (τ : Bool) (Xb m a : C) : a ⊗ (Xb ⊗ m) ⟶ a ⊗ (Xb ⊗ m) :=
  (α_ a Xb m).inv ≫ (β_ a Xb).hom ▷ m ≫ (α_ Xb a m).hom ≫ Xb ◁ clasp τ a m ≫
    (α_ Xb a m).inv ≫ (β_ a Xb).inv ▷ m ≫ (α_ a Xb m).hom

variable {Y : C}

/-- An endomorphism of `Y` comes out of a family beside bands. -/
theorem skipFamily_whiskerLeft_comp (O : List C) (e : ↥(PureBraidGroup (O.length + 1)))
    (g : Y ⟶ Y) (P : ∀ a, a ⊗ Y ⟶ a ⊗ Y) (a : C) :
    skipFamily O e (fun a => a ◁ g ≫ P a) a = a ◁ (prodList O ◁ g) ≫ skipFamily O e P a := by
  have go : ∀ {Q : C} (f : a ⊗ Q ⟶ Q ⊗ a) (f' : Q ⊗ a ⟶ a ⊗ Q),
      (α_ a Q Y).inv ≫ f ▷ Y ≫ (α_ Q a Y).hom ≫ Q ◁ (a ◁ g ≫ P a) ≫ (α_ Q a Y).inv ≫
        f' ▷ Y ≫ (α_ a Q Y).hom =
      a ◁ (Q ◁ g) ≫ (α_ a Q Y).inv ≫ f ▷ Y ≫ (α_ Q a Y).hom ≫ Q ◁ P a ≫ (α_ Q a Y).inv ≫
        f' ▷ Y ≫ (α_ a Q Y).hom := fun {Q} f f' => by
    calc _ = 𝟙 _ ⊗≫ (f ▷ Y ≫ (Q ⊗ a) ◁ g) ⊗≫ Q ◁ P a ⊗≫ f' ▷ Y ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [← whisker_exchange]; monoidal
  exact go _ _

/-- Nothing passes the unit object and is clasped with it. -/
theorem skipFamily_passClasp_unit (O : List C) (e : ↥(PureBraidGroup (O.length + 1))) (τ : Bool)
    (Xb m : C) : skipFamily O e (passClasp τ Xb m) (𝟙_ C) = 𝟙 _ := by
  have hP : passClasp τ Xb m (𝟙_ C) = 𝟙 _ := by
    cases τ <;> simp [passClasp, clasp, Pivotal.monodromy]
  have he : braidMap (𝟙_ C :: O) rfl e ≫ braidMap (𝟙_ C :: O) rfl e⁻¹ = 𝟙 _ := by
    rw [← braidMap_mul, inv_mul_cancel, braidMap_one]
  have go : ∀ {Q : C} (E E' : 𝟙_ C ⊗ Q ⟶ 𝟙_ C ⊗ Q), E ≫ E' = 𝟙 _ →
      (α_ (𝟙_ C) Q (Xb ⊗ m)).inv ≫ (E ≫ crossPair false (𝟙_ C) Q) ▷ (Xb ⊗ m) ≫
        (α_ Q (𝟙_ C) (Xb ⊗ m)).hom ≫ Q ◁ 𝟙 _ ≫ (α_ Q (𝟙_ C) (Xb ⊗ m)).inv ≫
          (crossPair true Q (𝟙_ C) ≫ E') ▷ (Xb ⊗ m) ≫ (α_ (𝟙_ C) Q (Xb ⊗ m)).hom = 𝟙 _ :=
    fun {Q} E E' h => by
    have hc : crossPair false (𝟙_ C) Q ≫ crossPair true Q (𝟙_ C) = 𝟙 _ := by
      simp [crossPair]
    simp only [MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.hom_inv_id_assoc,
      ← comp_whiskerRight_assoc, Category.assoc, reassoc_of% hc, h, id_whiskerRight,
      Category.id_comp, Iso.inv_hom_id]
  rw [skipFamily, hP]
  exact go _ _ he

variable {v w : C} {α : Type*} {Ψ : (v ⟶ w) → α}
variable {s s' : C} {η : 𝟙_ C ⟶ s ⊗ s'} {ev : s ⊗ s' ⟶ 𝟙_ C}

/-- Families beside bands respect replacement. -/
theorem SlotEq.skipFamily (O : List C) (e : ↥(PureBraidGroup (O.length + 1)))
    {W W' : ∀ a, a ⊗ Y ⟶ a ⊗ Y} (a : C) (h : SlotEq Ψ (W a) (W' a)) :
    SlotEq Ψ (LinkedRings.skipFamily O e W a) (LinkedRings.skipFamily O e W' a) :=
  (((((h.whiskerLeft _).comp_right _).comp_left _).comp_left _)).comp_left _

variable (hpair : ∀ σ B E, SlotEq Ψ (linkedPair η ev σ B E) (clasp σ B E))

include hpair in
/-- The second leaf read from the band of the first. -/
theorem slideFamily_passClasp {Xb : C} {G : ∀ a, Xb ⊗ a ⟶ Xb ⊗ a} (hG : IsEventFamily Ψ G)
    (τ : Bool) (m a : C) :
    SlotEq Ψ ((β_ a (Xb ⊗ m)).hom ≫ slideFamily η ev τ G m a ≫ (β_ a (Xb ⊗ m)).inv)
      (a ◁ leafFamily η ev τ G m ≫ passClasp τ Xb m a) := by
  refine ((((slideFamily_slotEq η ev hpair hG τ m a).comp_right _).comp_left _)).trans
    (.of_eq ?_)
  set K := leafFamily η ev τ G m
  have hc : (β_ a m).hom ≫ clasp τ m a = clasp τ a m ≫ (β_ a m).hom := by
    rw [← clasp_swap τ a m, Iso.hom_inv_id_assoc]
  simp only [Category.assoc]
  rw [← BraidedCategory.braiding_naturality_right_assoc]
  congr 1
  simp only [passClasp, BraidedCategory.braiding_tensor_right_hom,
    BraidedCategory.braiding_tensor_right_inv]
  calc _ = 𝟙 _ ⊗≫ (β_ a Xb).hom ▷ m ⊗≫ Xb ◁ ((β_ a m).hom ≫ clasp τ m a ≫ (β_ a m).inv) ⊗≫
        (β_ a Xb).inv ▷ m ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by
      rw [reassoc_of% hc, Iso.hom_inv_id, Category.comp_id]; monoidal

include hpair in
/-- **A clasp of the leaves conjugated beside the second is deleted.** -/
theorem leafPair_slotEq {i j : ℕ} (hj : 1 ≤ j)
    (hdeep : ∀ (L : List C) f, IsDeepMap (i + j) L f → SlotEq Ψ f (𝟙 _))
    {X Xb : C} {F : ∀ a, X ⊗ a ⟶ X ⊗ a} {G : ∀ a, Xb ⊗ a ⟶ Xb ⊗ a}
    (hF : IsHeadFamily i fun a => (β_ X a).inv ≫ F a ≫ (β_ X a).hom)
    (hG : IsHeadFamily j fun a => (β_ Xb a).inv ≫ G a ≫ (β_ Xb a).hom)
    (σ τ : Bool) (l m : C) (O : List C) (e : ↥(PureBraidGroup (O.length + 1))) :
    SlotEq Ψ
      ((leafFamily η ev σ F l ⊗ₘ prodList O ◁ leafFamily η ev τ G m) ≫ (α_ X l _).hom ≫
        X ◁ skipFamily O e (passClasp τ Xb m) l ≫ (α_ X l _).inv)
      (leafFamily η ev σ F l ⊗ₘ prodList O ◁ leafFamily η ev τ G m) := by
  have hGev : IsEventFamily Ψ G := (hG.isEventFamily hpair).congr fun a => by simp
  let K := prodList O ◁ leafFamily η ev τ G m
  let inner : ∀ a, a ⊗ (Xb ⊗ m) ⟶ a ⊗ (Xb ⊗ m) := fun a =>
    (β_ a (Xb ⊗ m)).hom ≫ slideFamily η ev τ G m a ≫ (β_ a (Xb ⊗ m)).inv
  have hW : IsHeadFamily j (skipFamily O e inner) :=
    ((isHeadFamily_slideFamily τ hG m).rev_braiding).skip O e
  have hval : ∀ a, SlotEq Ψ (skipFamily O e inner a)
      (a ◁ K ≫ skipFamily O e (passClasp τ Xb m) a) := fun a =>
    (SlotEq.skipFamily O e (W' := fun a => a ◁ leafFamily η ev τ G m ≫ passClasp τ Xb m a) a
      (slideFamily_passClasp hpair hGev τ m a)).trans
        (.of_eq (skipFamily_whiskerLeft_comp O e _ _ a))
  have h := IsHeadFamily.leaf_slotEq hpair σ hj hdeep hF hW l
  have hone : SlotEq Ψ ((λ_ _).inv ≫ skipFamily O e inner (𝟙_ C) ≫ (λ_ _).hom) K := by
    refine ((((hval (𝟙_ C)).comp_right _).comp_left _)).trans (.of_eq ?_)
    rw [skipFamily_passClasp_unit]
    monoidal
  refine SlotEq.trans ?_ (h.trans ?_)
  · refine SlotEq.trans (.of_eq ?_)
      ((((((hval l).symm.whiskerLeft X).comp_right _).comp_left _).comp_left _))
    simp only [MonoidalCategory.tensorHom_def, Category.assoc, K]
    monoidal
  · rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def]
    exact (hone.whiskerLeft _).comp_left _

omit [BraidedCategory C] in
/-- The last band put after the others. -/
theorem appendIso_lastIso : ∀ (L : List C) (m : C),
    (appendIso L [m]).hom ≫ (lastIso L m).hom = prodList L ◁ (ρ_ m).hom
  | [], m => by
    show (λ_ (m ⊗ 𝟙_ C)).hom ≫ (ρ_ m).hom ≫ (λ_ m).inv = 𝟙_ C ◁ (ρ_ m).hom
    monoidal
  | a :: L, m => by
    have go : ∀ {P Q : C} (i : P ⊗ (m ⊗ 𝟙_ C) ≅ Q) (j : Q ⟶ P ⊗ m),
        i.hom ≫ j = P ◁ (ρ_ m).hom →
        ((α_ a P (m ⊗ 𝟙_ C)).hom ≫ a ◁ i.hom) ≫ a ◁ j ≫ (α_ a P m).inv =
          (a ⊗ P) ◁ (ρ_ m).hom := fun {P Q} i j h => by
      rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, h]
      monoidal
    exact go (appendIso L [m]) _ (appendIso_lastIso L m)

/-- The leaves with the marked bands brought to the bands `l`, `u`, `m` and `R`. -/
def toBands (X Xb l u m : C) (R : List C) :
    (X ⊗ l) ⊗ (prodList (u :: R) ⊗ (Xb ⊗ m)) ⟶ (X ⊗ Xb) ⊗ prodList (l :: u :: m :: R) :=
  (α_ X l _).hom ≫
    X ◁ (((α_ l (prodList (u :: R)) (Xb ⊗ m)).inv ≫ (α_ _ Xb m).inv ≫
      (β_ (l ⊗ prodList (u :: R)) Xb).hom ▷ m ≫ (α_ Xb _ m).hom) ≫
      Xb ◁ ((α_ l (prodList (u :: R)) m).hom ≫
        l ◁ ((α_ u (prodList R) m).hom ≫ u ◁ (β_ (prodList R) m).hom))) ≫ (α_ X Xb _).inv

/-- The variable with a clasp goes to the left of the bands. -/
private theorem pass_aux {Xb Q l m : C} (τ : Bool) (E E' : l ⊗ Q ⟶ l ⊗ Q) :
    ((α_ l Q (Xb ⊗ m)).inv ≫ (E ≫ crossPair false l Q) ▷ (Xb ⊗ m) ≫ (α_ Q l (Xb ⊗ m)).hom ≫
      Q ◁ passClasp τ Xb m l ≫ (α_ Q l (Xb ⊗ m)).inv ≫
        (crossPair true Q l ≫ E') ▷ (Xb ⊗ m) ≫ (α_ l Q (Xb ⊗ m)).hom) ≫
      (α_ l Q (Xb ⊗ m)).inv ≫ (α_ _ Xb m).inv ≫ (β_ (l ⊗ Q) Xb).hom ▷ m ≫ (α_ Xb _ m).hom =
    ((α_ l Q (Xb ⊗ m)).inv ≫ (α_ _ Xb m).inv ≫ (β_ (l ⊗ Q) Xb).hom ▷ m ≫ (α_ Xb _ m).hom) ≫
      Xb ◁ ((E ≫ crossPair false l Q) ▷ m ≫ (α_ Q l m).hom ≫ Q ◁ clasp τ l m ≫ (α_ Q l m).inv ≫
        (crossPair true Q l ≫ E') ▷ m) := by
  set f := E ≫ crossPair false l Q
  set f' := crossPair true Q l ≫ E'
  have h₁ : (β_ (l ⊗ Q) Xb).hom ≫ Xb ◁ f = f ▷ Xb ≫ (β_ (Q ⊗ l) Xb).hom :=
    (BraidedCategory.braiding_naturality_left f Xb).symm
  have h₂ : f' ▷ Xb ≫ (β_ (l ⊗ Q) Xb).hom = (β_ (Q ⊗ l) Xb).hom ≫ Xb ◁ f' :=
    BraidedCategory.braiding_naturality_left f' Xb
  symm
  calc _ = 𝟙 _ ⊗≫ ((β_ (l ⊗ Q) Xb).hom ≫ Xb ◁ f) ▷ m ⊗≫
        (Xb ⊗ Q) ◁ clasp τ l m ⊗≫ (Xb ◁ f') ▷ m ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ f ▷ (Xb ⊗ m) ⊗≫ Q ◁ (β_ l Xb).hom ▷ m ⊗≫
        ((β_ Q Xb).hom ▷ (l ⊗ m) ≫ (Xb ⊗ Q) ◁ clasp τ l m) ⊗≫ (Xb ◁ f') ▷ m ⊗≫ 𝟙 _ := by
        rw [h₁, BraidedCategory.braiding_tensor_left_hom]; monoidal
    _ = 𝟙 _ ⊗≫ f ▷ (Xb ⊗ m) ⊗≫ Q ◁ (β_ l Xb).hom ▷ m ⊗≫ Q ◁ Xb ◁ clasp τ l m ⊗≫
        Q ◁ (β_ l Xb).inv ▷ m ⊗≫ ((β_ (Q ⊗ l) Xb).hom ≫ Xb ◁ f') ▷ m ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange, BraidedCategory.braiding_tensor_left_hom]
        symm
        calc _ = 𝟙 _ ⊗≫ f ▷ (Xb ⊗ m) ⊗≫ Q ◁ (β_ l Xb).hom ▷ m ⊗≫ Q ◁ Xb ◁ clasp τ l m ⊗≫
              Q ◁ ((β_ l Xb).inv ≫ (β_ l Xb).hom) ▷ m ⊗≫
              (β_ Q Xb).hom ▷ (l ⊗ m) ⊗≫ (Xb ◁ f') ▷ m ⊗≫ 𝟙 _ := by monoidal
          _ = _ := by rw [Iso.inv_hom_id]; monoidal
    _ = _ := by rw [← h₂]; simp only [passClasp]; monoidal

omit [BraidedCategory C] in
/-- The climb of the last band after it is put last. -/
private theorem climbed_aux {l u m P T T' : C} (i : P ⊗ (m ⊗ 𝟙_ C) ≅ T) (last : T ⟶ P ⊗ m)
    (b : P ⊗ m ⟶ T') (h : i.hom ≫ last = P ◁ (ρ_ m).hom) :
    ((l ⊗ (u ⊗ P)) ◁ (ρ_ m).inv ≫ (α_ l (u ⊗ P) (m ⊗ 𝟙_ C)).hom ≫
        l ◁ ((α_ u P (m ⊗ 𝟙_ C)).hom ≫ u ◁ i.hom)) ≫ l ◁ u ◁ (last ≫ b) =
      (α_ l (u ⊗ P) m).hom ≫ l ◁ ((α_ u P m).hom ≫ u ◁ b) := by
  calc _ = 𝟙 _ ⊗≫ l ◁ u ◁ (P ◁ (ρ_ m).inv) ⊗≫ l ◁ u ◁ ((i.hom ≫ last) ≫ b) := by monoidal
    _ = _ := by rw [h]; monoidal

/-- The bands of the clasp of the ends with a braid beside the last. -/
private theorem ends_aux {Q l m T : C} (i : Q ⊗ (m ⊗ 𝟙_ C) ≅ T) (K : l ⊗ m ⟶ l ⊗ m)
    (E E' : l ⊗ Q ⟶ l ⊗ Q) :
    ((l ⊗ Q) ◁ (ρ_ m).inv ≫ (α_ l Q (m ⊗ 𝟙_ C)).hom ≫ l ◁ i.hom) ≫
      (((l ◁ i.inv ≫ (α_ l Q (m ⊗ 𝟙_ C)).inv) ≫ E ▷ (m ⊗ 𝟙_ C) ≫
          ((α_ l Q (m ⊗ 𝟙_ C)).hom ≫ l ◁ i.hom)) ≫
        ((l ◁ i.inv ≫ (α_ l Q (m ⊗ 𝟙_ C)).inv ≫ crossPair false l Q ▷ (m ⊗ 𝟙_ C) ≫
            (α_ Q l (m ⊗ 𝟙_ C)).hom) ≫
          Q ◁ (l ◁ (ρ_ m).hom ≫ K ≫ l ◁ (ρ_ m).inv) ≫
          ((α_ Q l (m ⊗ 𝟙_ C)).inv ≫ crossPair (!false) Q l ▷ (m ⊗ 𝟙_ C) ≫
            (α_ l Q (m ⊗ 𝟙_ C)).hom ≫ l ◁ i.hom)) ≫
        ((l ◁ i.inv ≫ (α_ l Q (m ⊗ 𝟙_ C)).inv) ≫ E' ▷ (m ⊗ 𝟙_ C) ≫
          ((α_ l Q (m ⊗ 𝟙_ C)).hom ≫ l ◁ i.hom))) =
    ((E ≫ crossPair false l Q) ▷ m ≫ (α_ Q l m).hom ≫ Q ◁ K ≫ (α_ Q l m).inv ≫
      (crossPair true Q l ≫ E') ▷ m) ≫
      (l ⊗ Q) ◁ (ρ_ m).inv ≫ (α_ l Q (m ⊗ 𝟙_ C)).hom ≫ l ◁ i.hom := by
  have i₁ : l ◁ i.hom ≫ l ◁ i.inv = 𝟙 _ := by
    rw [← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id]
  simp only [Category.assoc, reassoc_of% i₁, Bool.not_false]
  monoidal

omit [BraidedCategory C] in
/-- What passes to the bands passes with them. -/
private theorem move_aux (X : C) {l A B T T' Xb : C} {t : l ⊗ A ⟶ l ⊗ A} {c : B ⟶ B}
    {P : l ⊗ A ⟶ Xb ⊗ B} {j : B ⟶ T} {D : T ⟶ T}
    {κ : T ⟶ T'} {D' : T' ⟶ T'} (h₁ : t ≫ P = P ≫ Xb ◁ c)
    (h₂ : j ≫ D = c ≫ j) (h₃ : κ ≫ D' = D ≫ κ) :
    ((α_ X l A).hom ≫ X ◁ (P ≫ Xb ◁ (j ≫ κ)) ≫ (α_ X Xb T').inv) ≫ (X ⊗ Xb) ◁ D' =
      ((α_ X l A).hom ≫ X ◁ t ≫ (α_ X l A).inv) ≫
        ((α_ X l A).hom ≫ X ◁ (P ≫ Xb ◁ (j ≫ κ)) ≫ (α_ X Xb T').inv) := by
  calc _ = (α_ X l A).hom ≫ X ◁ (P ≫ Xb ◁ (j ≫ (κ ≫ D'))) ≫ (α_ X Xb T').inv := by monoidal
    _ = (α_ X l A).hom ≫ X ◁ ((P ≫ Xb ◁ c) ≫ Xb ◁ (j ≫ κ)) ≫ (α_ X Xb T').inv := by
        rw [h₃, reassoc_of% h₂]; monoidal
    _ = _ := by rw [← h₁]; monoidal

include hpair in
/-- **The crossing of two deep leaves is deleted**: a conjugate of the clasp of the first band with
the third. -/
theorem twoBands_slotEq {i j : ℕ} (hj : 1 ≤ j)
    (hdeep : ∀ (L : List C) f, IsDeepMap (i + j) L f → SlotEq Ψ f (𝟙 _))
    {X Xb : C} {F : ∀ a, X ⊗ a ⟶ X ⊗ a} {G : ∀ a, Xb ⊗ a ⟶ Xb ⊗ a}
    (hF : IsHeadFamily i fun a => (β_ X a).inv ≫ F a ≫ (β_ X a).hom)
    (hG : IsHeadFamily j fun a => (β_ Xb a).inv ≫ G a ≫ (β_ Xb a).hom)
    (σ τ : Bool) (l u m : C) (R : List C) {n : ℕ} (hn : (l :: u :: m :: R).length = n)
    (p q : Fin n) (hp : p.val = 0) (hq : q.val = 2) {x : ↥(PureBraidGroup n)}
    (hx : (x : BraidGroup n) = PureBraidGroup.A p q) {y : ↥(PureBraidGroup n)}
    (hy : y ∈ Subgroup.normalClosure {x}) :
    let Φ := (leafFamily η ev σ F l ⊗ₘ prodList (u :: R) ◁ leafFamily η ev τ G m) ≫
      toBands X Xb l u m R
    SlotEq Ψ (Φ ≫ (X ⊗ Xb) ◁ braidMap (l :: u :: m :: R) hn y) Φ := by
  intro Φ
  obtain rfl : n = R.length + 2 + 1 := hn.symm
  let Z : ↥(PureBraidGroup (R.length + 2 + 1)) → _ := fun z =>
    (X ⊗ Xb) ◁ braidMap (l :: u :: m :: R) hn z
  have hZ : ∀ z z', Z (z * z') = Z z' ≫ Z z := fun z z' =>
    (congrArg ((X ⊗ Xb) ◁ ·) (braidMap_mul _ hn z z')).trans
      (MonoidalCategory.whiskerLeft_comp _ _ _)
  have hZ1 : Z 1 = 𝟙 _ :=
    (congrArg ((X ⊗ Xb) ◁ ·) (braidMap_one _ hn)).trans (MonoidalCategory.whiskerLeft_id _ _)
  let K : Subgroup ↥(PureBraidGroup (R.length + 2 + 1)) :=
    { carrier := {z | SlotEq Ψ (Φ ≫ Z z) Φ}
      one_mem' := .of_eq (by rw [hZ1, Category.comp_id])
      mul_mem' := fun {a b} ha hb => by
        refine (SlotEq.of_eq ?_).trans ((SlotEq.comp_right hb (Z a)).trans ha)
        rw [hZ]
        exact (Category.assoc _ _ _).symm
      inv_mem' := fun {a} ha => by
        refine ((SlotEq.comp_right ha (Z a⁻¹)).symm).trans (.of_eq ?_)
        rw [Category.assoc, ← hZ, inv_mul_cancel, hZ1, Category.comp_id] }
  suffices hK : Subgroup.normalClosure {x} ≤ K from hK hy
  -- the conjugates by the climb
  let g := climb (R.length + 2 + 1) 2 R.length
  let φ : ↥(PureBraidGroup (R.length + 2)) →* ↥(PureBraidGroup (R.length + 2 + 1)) :=
    (MulAut.conjNormal g).toMonoidHom.comp (PureBraidGroup.inclSucc _)
  obtain ⟨x₀, hx₀, hx₀'⟩ := exists_claspEnds (C := C) (u :: R)
    (show (u :: R).length + 2 = R.length + 2 + 1 from rfl) τ
  have hcore : ∀ e : ↥(PureBraidGroup (R.length + 2)),
      φ e⁻¹ * MulAut.conjNormal g x₀ * φ e ∈ K := fun e => by
    set w := PureBraidGroup.inclSucc _ e⁻¹ * x₀ * PureBraidGroup.inclSucc _ e
    have hz : φ e⁻¹ * MulAut.conjNormal g x₀ * φ e = MulAut.conjNormal g w := by
      simp [φ, w]
    rw [hz]
    have hclimb := braidMap_climb l u m R (by simp) hn w (MulAut.conjNormal g w) (by
      show g * w.1 = g * w.1 * g⁻¹ * g
      group)
    show SlotEq Ψ (Φ ≫ Z (MulAut.conjNormal g w)) Φ
    have hD : braidMap (l :: u :: (R ++ [m])) (by simp) w =
        braidMap (l :: u :: (R ++ [m])) (by simp) (PureBraidGroup.inclSucc _ e) ≫
          braidMap (l :: u :: (R ++ [m])) (by simp) x₀ ≫
            braidMap (l :: u :: (R ++ [m])) (by simp) (PureBraidGroup.inclSucc _ e⁻¹) :=
      (braidMap_mul _ _ _ _).trans (congrArg (_ ≫ ·) (braidMap_mul _ _ _ _))
    have h₁ := braidMap_inclSucc (l :: u :: R) (n := R.length + 2) rfl m e
    have h₂ := braidMap_inclSucc (l :: u :: R) (n := R.length + 2) rfl m e⁻¹
    have h₃ := (hx₀' l m).trans (congrArg₂ (fun a b => a ≫ _ ≫ b)
      (skipIso_inv false (u :: R) [m] l) (skipIso_hom false (u :: R) [m] l))
    have hι := ends_aux (Q := prodList (u :: R)) (l := l) (m := m) (appendIso (u :: R) [m])
      (clasp τ l m) (braidMap (l :: u :: R) rfl e) (braidMap (l :: u :: R) rfl e⁻¹)
    have hD' := hD.trans (congrArg₂ (fun a b => a ≫ b) h₁
      (congrArg₂ (fun a b => a ≫ b) h₃ h₂))
    have hmove := move_aux X (pass_aux τ (braidMap (l :: u :: R) rfl e)
      (braidMap (l :: u :: R) rfl e⁻¹) (Xb := Xb) (Q := prodList (u :: R)) (m := m))
      ((congrArg (fun D => ((l ⊗ prodList (u :: R)) ◁ (ρ_ m).inv ≫
        (α_ l (prodList (u :: R)) (m ⊗ 𝟙_ C)).hom ≫ l ◁ (appendIso (u :: R) [m]).hom) ≫ D)
          hD').trans hι) hclimb
    have hκ : ((l ⊗ prodList (u :: R)) ◁ (ρ_ m).inv ≫
        (α_ l (prodList (u :: R)) (m ⊗ 𝟙_ C)).hom ≫ l ◁ (appendIso (u :: R) [m]).hom) ≫
        l ◁ u ◁ ((lastIso R m).hom ≫ (β_ (prodList R) m).hom) =
        (α_ l (prodList (u :: R)) m).hom ≫
          l ◁ ((α_ u (prodList R) m).hom ≫ u ◁ (β_ (prodList R) m).hom) :=
      climbed_aux (appendIso R [m]) _ _ (appendIso_lastIso R m)
    have hmove' : toBands X Xb l u m R ≫ Z (MulAut.conjNormal g w) =
        ((α_ X l _).hom ≫ X ◁ skipFamily (u :: R) e (passClasp τ Xb m) l ≫ (α_ X l _).inv) ≫
          toBands X Xb l u m R := by
      rw [toBands, ← hκ]
      exact hmove
    refine (SlotEq.of_eq ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hmove').trans
      (Category.assoc _ _ _).symm))).trans ?_
    exact (leafPair_slotEq hpair hj hdeep hF hG σ τ l m (u :: R) e).comp_right _
  refine normalClosure_A_le (fun h => by rw [h, hq] at hp; omega) hx K fun k hk => ?_
  have hgen : Subgroup.closure {z : ↥(PureBraidGroup (R.length + 2 + 1)) |
      ∃ a b, a ≠ q ∧ b ≠ q ∧ (z : BraidGroup _) = PureBraidGroup.A a b} ≤ φ.range := by
    rw [Subgroup.closure_le]
    rintro z ⟨a, b, ha, hb, e⟩
    obtain ⟨a', b', ha', hb', e'⟩ := exists_avoid_conj (n := R.length + 2 + 1) R.length a b
      (by omega) (fun h => ha (Fin.ext (by omega))) (fun h => hb (Fin.ext (by omega)))
    have la := a'.isLt
    have lb := b'.isLt
    refine ⟨⟨PureBraidGroup.A (⟨a', by omega⟩ : Fin (R.length + 2)) ⟨b', by omega⟩,
      PureBraidGroup.A_mem _ _⟩, Subtype.ext ?_⟩
    show g * BraidGroup.inclSucc _ (PureBraidGroup.A _ _) * g⁻¹ = z.1
    rw [Combing.inclSucc_A, e, ← e']
    rfl
  have h01 : (⟨PureBraidGroup.A p ⟨1, by omega⟩, PureBraidGroup.A_mem _ _⟩ :
      ↥(PureBraidGroup (R.length + 2 + 1))) ∈ φ.range :=
    hgen (Subgroup.subset_closure ⟨p, ⟨1, by omega⟩, fun h => by rw [h, hq] at hp; omega,
      fun h => by simp [← h] at hq, rfl⟩)
  obtain ⟨e, he⟩ := mul_mem (hgen hk) (inv_mem h01)
  have hmem := hcore e⁻¹
  rw [inv_inv, map_inv, he] at hmem
  have hx₁ : MulAut.conjNormal g x₀ =
      bif τ then (⟨_, PureBraidGroup.A_mem p ⟨1, by omega⟩⟩ * x *
          (⟨_, PureBraidGroup.A_mem p ⟨1, by omega⟩⟩ : ↥(PureBraidGroup _))⁻¹)
        else (⟨_, PureBraidGroup.A_mem p ⟨1, by omega⟩⟩ * x *
          (⟨_, PureBraidGroup.A_mem p ⟨1, by omega⟩⟩ : ↥(PureBraidGroup _))⁻¹)⁻¹ := by
    refine Subtype.ext ?_
    rw [MulAut.conjNormal_apply, hx₀]
    have h := climb_conj (n := R.length + 2 + 1) R.length (by omega)
    have hp' : p = ⟨0, by omega⟩ := Fin.ext hp
    have hq' : q = ⟨2, by omega⟩ := Fin.ext hq
    simp only [List.length_cons] at *
    cases τ
    · simp only [cond_false, Subgroup.coe_inv, Subgroup.coe_mul, hx, hp', hq']
      rw [← h]
      simp only [g]
      group
    · simp only [cond_true, Subgroup.coe_inv, Subgroup.coe_mul, hx, hp', hq']
      exact h
  rw [hx₁] at hmem
  cases τ
  · have := K.inv_mem hmem
    simpa [mul_assoc] using this
  · simpa [mul_assoc] using hmem

end FiniteTypeFoundations.LinkedRings

end
