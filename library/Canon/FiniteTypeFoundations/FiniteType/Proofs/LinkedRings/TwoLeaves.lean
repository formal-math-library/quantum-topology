/-
A crossing of leaves in different slots is deleted.
-/
import Canon.FiniteTypeFoundations.FiniteType.Proofs.LinkedRings.TwoBands
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.CrossedTwists

/-!
# The crossing of two leaves of different slots

Two leaves are clasped with arcs which carry deep braids on their first legs.  A clasp of a leg
of one leaf with a leg of the other, however conjugated by pure braids of the legs and further
bands, is deleted.  A leg of a leaf clasped with the arc is exchanged with its partner by a
crossing, so each of the four pairs of legs is the first and the third band.

## Main definitions

* `FiniteTypeFoundations.LinkedRings.slotLeaf`, `twoArcs`, `DeletesClasp`.

## Main results

* `FiniteTypeFoundations.LinkedRings.DeletesClasp.carry`: deletions pass crossings of the bands.
* `FiniteTypeFoundations.LinkedRings.deletesClasp_slotLeaves`: the crossing is deleted.
-/

open CategoryTheory MonoidalCategory Braid

universe v u

noncomputable section

namespace FiniteTypeFoundations.LinkedRings

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable {v w : C} {α : Type*} {Ψ : (v ⟶ w) → α}
variable {s s' : C} (η : 𝟙_ C ⟶ s ⊗ s') (ev : s ⊗ s' ⟶ 𝟙_ C)
variable {X Xb : C}

/-- A leaf clasped with an arc whose first leg is the variable of a family. -/
def slotLeaf (F : ∀ a, X ⊗ a ⟶ X ⊗ a) : X ⟶ X ⊗ (s ⊗ s') :=
  (ρ_ X).inv ≫ X ◁ η ⊗≫ F s ▷ s' ⊗≫ X ◁ claspArcs η ev

/-- An arc whose first leg is clasped with the loop of a leaf. -/
def claspedArc (σ : Bool) (F : ∀ a, X ⊗ a ⟶ X ⊗ a) {l u : C} (c : 𝟙_ C ⟶ l ⊗ u) :
    X ⟶ X ⊗ (l ⊗ u) :=
  (ρ_ X).inv ≫ X ◁ c ≫ (α_ X l u).inv ≫ leafFamily η ev σ F l ▷ u ≫ (α_ X l u).hom

/-- The leaf is the arc clasped on its first leg. -/
theorem slotLeaf_eq_first (F : ∀ a, X ⊗ a ⟶ X ⊗ a) :
    slotLeaf η ev F = claspedArc η ev true F η := by
  calc slotLeaf η ev F
      = (ρ_ X).inv ≫ X ◁ η ⊗≫ (F s ▷ (s' ⊗ 𝟙_ C) ≫ (X ⊗ s) ◁ (s' ◁ η)) ⊗≫
          X ◁ s ◁ Pivotal.monodromy s' s ▷ s' ⊗≫ X ◁ ev ▷ (s ⊗ s') ⊗≫ 𝟙 _ := by
        simp only [slotLeaf, claspArcs]; monoidal
    _ = (ρ_ X).inv ⊗≫ X ◁ (η ▷ 𝟙_ C ≫ (s ⊗ s') ◁ η) ⊗≫ F s ▷ (s' ⊗ (s ⊗ s')) ⊗≫
          X ◁ s ◁ Pivotal.monodromy s' s ▷ s' ⊗≫ X ◁ ev ▷ (s ⊗ s') ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
    _ = _ := by
        rw [← whisker_exchange]
        simp only [claspedArc, leafFamily, chain, clasp, MonoidalCategory.tensorHom_def]; monoidal

/-- The leaf is the arc clasped on its second leg, drawn first. -/
theorem slotLeaf_eq_second (F : ∀ a, X ⊗ a ⟶ X ⊗ a) :
    slotLeaf η ev F = claspedArc η ev false F (η ≫ (β_ s s').hom) ≫ X ◁ (β_ s s').inv := by
  have h : s' ◁ (η ≫ (β_ s s').hom) ⊗≫ clasp false s' s' ▷ s ⊗≫ s' ◁ (β_ s s').inv =
      s' ◁ η ⊗≫ Pivotal.monodromy s' s ▷ s' ⊗≫ 𝟙 (s' ⊗ (s ⊗ s')) := by
    have h₁ : s' ◁ η ≫ Pivotal.monodromy s' (s ⊗ s') = s' ◁ η := by
      rw [Pivotal.monodromy_naturality_right]
      simp [Pivotal.monodromy]
    have h₂ : s' ◁ (β_ s s').hom ⊗≫ clasp false s' s' ▷ s ⊗≫ s' ◁ (β_ s s').inv =
        (α_ s' s s').inv ≫ (β_ s s').inv ▷ s' ≫ (α_ s s' s').hom ≫ s ◁ clasp false s' s' ≫
          (α_ s s' s').inv ≫ (β_ s s').hom ▷ s' ≫ (α_ s' s s').hom := by
      have hn : (β_ s (s' ⊗ s')).hom ≫ clasp false s' s' ▷ s =
          s ◁ clasp false s' s' ≫ (β_ s (s' ⊗ s')).hom :=
        (BraidedCategory.braiding_naturality_right s _).symm
      calc _ = s' ◁ (β_ s s').hom ⊗≫
            ((β_ s (s' ⊗ s')).inv ≫ ((β_ s (s' ⊗ s')).hom ≫ clasp false s' s' ▷ s)) ⊗≫
              s' ◁ (β_ s s').inv := by
            rw [Iso.inv_hom_id_assoc]
        _ = 𝟙 _ ⊗≫ s' ◁ ((β_ s s').hom ≫ (β_ s s').inv) ⊗≫ (β_ s s').inv ▷ s' ⊗≫
            s ◁ clasp false s' s' ⊗≫ (β_ s s').hom ▷ s' ⊗≫
            s' ◁ ((β_ s s').hom ≫ (β_ s s').inv) ⊗≫ 𝟙 _ := by
            rw [hn, BraidedCategory.braiding_tensor_right_hom,
              BraidedCategory.braiding_tensor_right_inv]
            monoidal
        _ = _ := by rw [Iso.hom_inv_id]; monoidal
    calc _ = s' ◁ η ≫ (s' ◁ (β_ s s').hom ⊗≫ clasp false s' s' ▷ s ⊗≫ s' ◁ (β_ s s').inv) := by
          monoidal
      _ = (s' ◁ η ≫ Pivotal.monodromy s' (s ⊗ s')) ≫ _ := by rw [h₁]
      _ = s' ◁ η ⊗≫ (β_ s' s).hom ▷ s' ⊗≫
          s ◁ ((β_ s' s').hom ≫ (β_ s' s').hom) ⊗≫
          ((β_ s s').hom ≫ (β_ s s').inv) ▷ s' ⊗≫
          s ◁ clasp false s' s' ⊗≫ (β_ s s').hom ▷ s' ⊗≫ 𝟙 _ := by
          rw [h₂]
          simp only [Pivotal.monodromy, BraidedCategory.braiding_tensor_left_hom,
            BraidedCategory.braiding_tensor_right_hom]
          monoidal
      _ = s' ◁ η ⊗≫ (β_ s' s).hom ▷ s' ⊗≫
          s ◁ (Pivotal.monodromy s' s' ≫ clasp false s' s') ⊗≫
          (β_ s s').hom ▷ s' ⊗≫ 𝟙 _ := by
          rw [Iso.hom_inv_id]; simp only [Pivotal.monodromy]; monoidal
      _ = _ := by
          rw [show Pivotal.monodromy s' s' ≫ clasp false s' s' = 𝟙 _ from clasp_comp_not true _ _]
          simp only [Pivotal.monodromy]
          monoidal
  calc slotLeaf η ev F
      = (ρ_ X).inv ≫ X ◁ η ⊗≫ F s ▷ s' ⊗≫
          (X ⊗ s) ◁ (𝟙 s' ⊗≫ (s' ◁ η ⊗≫ Pivotal.monodromy s' s ▷ s' ⊗≫
            𝟙 (s' ⊗ (s ⊗ s')))) ⊗≫ X ◁ ev ▷ (s ⊗ s') ⊗≫ 𝟙 _ := by
        simp only [slotLeaf, claspArcs]; monoidal
    _ = (ρ_ X).inv ≫ X ◁ η ⊗≫ (F s ▷ (s' ⊗ 𝟙_ C) ≫ (X ⊗ s) ◁ (s' ◁ (η ≫ (β_ s s').hom))) ⊗≫
          X ◁ s ◁ clasp false s' s' ▷ s ⊗≫
            X ◁ ((s ⊗ s') ◁ (β_ s s').inv ≫ ev ▷ (s ⊗ s')) ⊗≫ 𝟙 _ := by
        rw [← h]; monoidal
    _ = (ρ_ X).inv ⊗≫ X ◁ (η ▷ 𝟙_ C ≫ (s ⊗ s') ◁ (η ≫ (β_ s s').hom)) ⊗≫
          F s ▷ (s' ⊗ (s' ⊗ s)) ⊗≫ X ◁ s ◁ clasp false s' s' ▷ s ⊗≫
            X ◁ (ev ▷ (s' ⊗ s) ≫ 𝟙_ C ◁ (β_ s s').inv) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange, whisker_exchange ev]; monoidal
    _ = _ := by
        rw [← whisker_exchange]
        simp only [claspedArc, leafFamily, chain, MonoidalCategory.tensorHom_def]; monoidal

/-- Two arcs with the leaves and the bands after them. -/
def twoArcs {l u m v' : C} (A : X ⟶ X ⊗ (l ⊗ u)) (B : Xb ⟶ Xb ⊗ (m ⊗ v')) (L : List C) :
    (X ⊗ Xb) ⊗ prodList L ⟶ (X ⊗ Xb) ⊗ prodList (l :: u :: m :: v' :: L) :=
  (A ⊗ₘ B) ▷ prodList L ⊗≫ X ◁ (β_ (l ⊗ u) Xb).hom ▷ ((m ⊗ v') ⊗ prodList L) ⊗≫
    (𝟙 ((X ⊗ Xb) ⊗ (l ⊗ (u ⊗ (m ⊗ (v' ⊗ prodList L))))))

private theorem twoArcs_first_aux {l u l' u' B P : C} (A : X ⟶ X ⊗ (l ⊗ u))
    (f : l ⊗ u ⟶ l' ⊗ u') (D : Xb ⟶ Xb ⊗ B) :
    ((A ≫ X ◁ f) ⊗ₘ D) ▷ P ⊗≫ X ◁ (β_ (l' ⊗ u') Xb).hom ▷ (B ⊗ P) ⊗≫
        𝟙 ((X ⊗ Xb) ⊗ (l' ⊗ (u' ⊗ (B ⊗ P)))) =
      ((A ⊗ₘ D) ▷ P ⊗≫ X ◁ (β_ (l ⊗ u) Xb).hom ▷ (B ⊗ P) ⊗≫
        𝟙 ((X ⊗ Xb) ⊗ (l ⊗ (u ⊗ (B ⊗ P))))) ≫
      (X ⊗ Xb) ◁ ((α_ l u _).inv ≫ f ▷ (B ⊗ P) ≫ (α_ l' u' _).hom) := by
  simp only [MonoidalCategory.tensorHom_def]
  calc _ = A ▷ Xb ▷ P ⊗≫ ((X ◁ f) ▷ Xb ≫ (X ⊗ (l' ⊗ u')) ◁ D) ▷ P ⊗≫
        X ◁ (β_ (l' ⊗ u') Xb).hom ▷ (B ⊗ P) ⊗≫ 𝟙 _ := by monoidal
    _ = A ▷ Xb ▷ P ⊗≫ (X ⊗ (l ⊗ u)) ◁ D ▷ P ⊗≫
        X ◁ (f ▷ Xb ≫ (β_ (l' ⊗ u') Xb).hom) ▷ (B ⊗ P) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
    _ = _ := by rw [BraidedCategory.braiding_naturality_left]; monoidal

/-- A morphism of the legs of the first arc passes to the bands. -/
theorem twoArcs_comp_first {l u l' u' m v' : C} (A : X ⟶ X ⊗ (l ⊗ u))
    (f : l ⊗ u ⟶ l' ⊗ u') (B : Xb ⟶ Xb ⊗ (m ⊗ v')) (L : List C) :
    twoArcs (A ≫ X ◁ f) B L = twoArcs A B L ≫ (X ⊗ Xb) ◁
      (show prodList (l :: u :: m :: v' :: L) ⟶ prodList (l' :: u' :: m :: v' :: L) from
        (α_ l u _).inv ≫ f ▷ _ ≫ (α_ l' u' _).hom) := by
  have h := twoArcs_first_aux (P := prodList L) A f B
  show _ = twoArcs A B L ≫ (X ⊗ Xb) ◁
    ((α_ l u (m ⊗ (v' ⊗ prodList L))).inv ≫ f ▷ _ ≫ (α_ l' u' _).hom)
  calc _ = (((A ≫ X ◁ f) ⊗ₘ B) ▷ prodList L ⊗≫
        X ◁ (β_ (l' ⊗ u') Xb).hom ▷ ((m ⊗ v') ⊗ prodList L) ⊗≫
          𝟙 ((X ⊗ Xb) ⊗ (l' ⊗ (u' ⊗ ((m ⊗ v') ⊗ prodList L))))) ≫
            (X ⊗ Xb) ◁ l' ◁ u' ◁ (α_ m v' _).hom := by simp only [twoArcs]; monoidal
    _ = _ := by rw [h]; simp only [twoArcs]; monoidal

/-- A morphism of the legs of the second arc passes to the bands. -/
theorem twoArcs_comp_second {l u m v' m' v'' : C} (A : X ⟶ X ⊗ (l ⊗ u))
    (B : Xb ⟶ Xb ⊗ (m ⊗ v')) (f : m ⊗ v' ⟶ m' ⊗ v'') (L : List C) :
    twoArcs A (B ≫ Xb ◁ f) L = twoArcs A B L ≫ (X ⊗ Xb) ◁
      (show prodList (l :: u :: m :: v' :: L) ⟶ prodList (l :: u :: m' :: v'' :: L) from
        l ◁ u ◁ ((α_ m v' _).inv ≫ f ▷ _ ≫ (α_ m' v'' _).hom)) := by
  show _ = twoArcs A B L ≫ (X ⊗ Xb) ◁
    (l ◁ u ◁ ((α_ m v' (prodList L)).inv ≫ f ▷ _ ≫ (α_ m' v'' _).hom))
  simp only [twoArcs, MonoidalCategory.tensorHom_def]
  calc _ = A ▷ Xb ▷ prodList L ⊗≫ (X ⊗ (l ⊗ u)) ◁ B ▷ prodList L ⊗≫
        X ◁ ((l ⊗ u) ⊗ Xb) ◁ (f ▷ prodList L) ⊗≫
        X ◁ (β_ (l ⊗ u) Xb).hom ▷ ((m' ⊗ v'') ⊗ prodList L) ⊗≫
          𝟙 ((X ⊗ Xb) ⊗ (l ⊗ (u ⊗ (m' ⊗ (v'' ⊗ prodList L))))) := by monoidal
    _ = A ▷ Xb ▷ prodList L ⊗≫ (X ⊗ (l ⊗ u)) ◁ B ▷ prodList L ⊗≫
        X ◁ (((l ⊗ u) ⊗ Xb) ◁ (f ▷ prodList L) ≫
          (β_ (l ⊗ u) Xb).hom ▷ ((m' ⊗ v'') ⊗ prodList L)) ⊗≫
          𝟙 ((X ⊗ Xb) ⊗ (l ⊗ (u ⊗ (m' ⊗ (v'' ⊗ prodList L))))) := by monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

variable {η ev}
variable (hpair : ∀ σ B E, SlotEq Ψ (linkedPair η ev σ B E) (clasp σ B E))

/-- Two leaves with arcs, the second one pulled to the end and back. -/
private theorem arcs_aux {l u m v' P : C} (c : 𝟙_ C ⟶ l ⊗ u) (d : 𝟙_ C ⟶ m ⊗ v')
    (K : X ⊗ l ⟶ X ⊗ l) (K' : Xb ⊗ m ⟶ Xb ⊗ m) :
    (((ρ_ X).inv ≫ X ◁ c ≫ (α_ X l u).inv ≫ K ▷ u ≫ (α_ X l u).hom) ⊗ₘ
        ((ρ_ Xb).inv ≫ Xb ◁ d ≫ (α_ Xb m v').inv ≫ K' ▷ v' ≫ (α_ Xb m v').hom)) ▷ P ⊗≫
      X ◁ (β_ (l ⊗ u) Xb).hom ▷ ((m ⊗ v') ⊗ P) ⊗≫
      (𝟙 ((X ⊗ Xb) ⊗ (l ⊗ (u ⊗ (m ⊗ (v' ⊗ P)))))) =
    ((((ρ_ X).inv ≫ X ◁ c) ⊗ₘ ((ρ_ Xb).inv ≫ Xb ◁ d)) ▷ P ⊗≫
      (X ⊗ l) ◁ u ◁ (β_ (v' ⊗ P) (Xb ⊗ m)).inv ⊗≫
        𝟙 ((X ⊗ l) ⊗ ((u ⊗ (v' ⊗ P)) ⊗ (Xb ⊗ m)))) ≫
      (K ⊗ₘ (u ⊗ (v' ⊗ P)) ◁ K') ≫
        ((α_ X l _).hom ≫
          X ◁ (((α_ l (u ⊗ (v' ⊗ P)) (Xb ⊗ m)).inv ≫ (α_ _ Xb m).inv ≫
            (β_ (l ⊗ (u ⊗ (v' ⊗ P))) Xb).hom ▷ m ≫ (α_ Xb _ m).hom) ≫
            Xb ◁ ((α_ l (u ⊗ (v' ⊗ P)) m).hom ≫
              l ◁ ((α_ u (v' ⊗ P) m).hom ≫ u ◁ (β_ (v' ⊗ P) m).hom))) ≫
          (α_ X Xb (l ⊗ (u ⊗ (m ⊗ (v' ⊗ P))))).inv) := by
  have hK' : (β_ (v' ⊗ P) (Xb ⊗ m)).inv ≫ (v' ⊗ P) ◁ K' ≫ (β_ (v' ⊗ P) (Xb ⊗ m)).hom =
      K' ▷ (v' ⊗ P) := by
    rw [BraidedCategory.braiding_naturality_right, Iso.inv_hom_id_assoc]
  symm
  calc _ = (((ρ_ X).inv ≫ X ◁ c) ⊗ₘ ((ρ_ Xb).inv ≫ Xb ◁ d)) ▷ P ⊗≫
        ((X ⊗ l) ◁ (u ◁ (β_ (v' ⊗ P) (Xb ⊗ m)).inv ≫ (α_ u (v' ⊗ P) (Xb ⊗ m)).inv) ≫
            K ▷ ((u ⊗ (v' ⊗ P)) ⊗ (Xb ⊗ m))) ⊗≫
        X ◁ l ◁ u ◁ (v' ⊗ P) ◁ K' ⊗≫
        X ◁ l ◁ u ◁ (β_ (v' ⊗ P) Xb).hom ▷ m ⊗≫
        X ◁ ((β_ (l ⊗ u) Xb).hom ▷ ((v' ⊗ P) ⊗ m) ≫
          (Xb ⊗ (l ⊗ u)) ◁ (β_ (v' ⊗ P) m).hom) ⊗≫ 𝟙 _ := by
        simp only [MonoidalCategory.tensorHom_def, BraidedCategory.braiding_tensor_left_hom]
        monoidal
    _ = (((ρ_ X).inv ≫ X ◁ c) ⊗ₘ ((ρ_ Xb).inv ≫ Xb ◁ d)) ▷ P ⊗≫
        K ▷ (u ⊗ ((Xb ⊗ m) ⊗ (v' ⊗ P))) ⊗≫
        X ◁ l ◁ u ◁ ((β_ (v' ⊗ P) (Xb ⊗ m)).inv ≫ (v' ⊗ P) ◁ K' ≫
          (β_ (v' ⊗ P) (Xb ⊗ m)).hom) ⊗≫
        X ◁ (β_ (l ⊗ u) Xb).hom ▷ (m ⊗ (v' ⊗ P)) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange, ← whisker_exchange (β_ (l ⊗ u) Xb).hom,
          BraidedCategory.braiding_tensor_right_hom (v' ⊗ P) Xb m]
        simp only [MonoidalCategory.tensorHom_def]
        monoidal
    _ = _ := by
        rw [hK']
        simp only [MonoidalCategory.tensorHom_def]
        calc _ = ((ρ_ X).inv ≫ X ◁ c) ▷ Xb ▷ P ⊗≫
              ((X ⊗ (l ⊗ u)) ◁ ((ρ_ Xb).inv ≫ Xb ◁ d) ≫
                ((α_ X l u).inv ≫ K ▷ u ≫ (α_ X l u).hom) ▷ (Xb ⊗ (m ⊗ v'))) ▷ P ⊗≫
              (X ⊗ (l ⊗ u)) ◁ (K' ▷ v') ▷ P ⊗≫
              X ◁ (β_ (l ⊗ u) Xb).hom ▷ ((m ⊗ v') ⊗ P) ⊗≫ 𝟙 _ := by monoidal
          _ = _ := by rw [whisker_exchange]; monoidal

/-- The arcs go through the leaves of the bands. -/
theorem twoArcs_eq_toBands (σ τ : Bool) {F : ∀ a, X ⊗ a ⟶ X ⊗ a} {G : ∀ a, Xb ⊗ a ⟶ Xb ⊗ a}
    {l u m v' : C} (c : 𝟙_ C ⟶ l ⊗ u) (d : 𝟙_ C ⟶ m ⊗ v') (L : List C) :
    ∃ Q : (X ⊗ Xb) ⊗ prodList L ⟶ (X ⊗ l) ⊗ (prodList (u :: v' :: L) ⊗ (Xb ⊗ m)),
      twoArcs (claspedArc η ev σ F c) (claspedArc η ev τ G d) L =
        Q ≫ (leafFamily η ev σ F l ⊗ₘ prodList (u :: v' :: L) ◁ leafFamily η ev τ G m) ≫
          toBands X Xb l u m (v' :: L) := by
  refine ⟨(((ρ_ X).inv ≫ X ◁ c) ⊗ₘ ((ρ_ Xb).inv ≫ Xb ◁ d)) ▷ prodList L ⊗≫
    (X ⊗ l) ◁ u ◁ (β_ (v' ⊗ prodList L) (Xb ⊗ m)).inv ⊗≫
      𝟙 ((X ⊗ l) ⊗ ((u ⊗ (v' ⊗ prodList L)) ⊗ (Xb ⊗ m))), ?_⟩
  exact arcs_aux (P := prodList L) c d _ _

/-- The crossing of the bands `p` and `q` after `P` is deleted. -/
def DeletesClasp (Ψ : (v ⟶ w) → α) {S X' : C} {n : ℕ} (M : List C) (hM : M.length = n)
    (P : S ⟶ X' ⊗ prodList M) (p q : Fin n) : Prop :=
  ∀ x y : ↥(PureBraidGroup n), (x : BraidGroup n) = PureBraidGroup.A p q →
    y ∈ Subgroup.normalClosure {x} → SlotEq Ψ (P ≫ X' ◁ braidMap M hM y) P

/-- The deletion passes a word which crosses the bands. -/
theorem DeletesClasp.carry {S X' : C} {n : ℕ} {M M' : List C} {hM : M.length = n}
    (hM' : M'.length = n) {P : S ⟶ X' ⊗ prodList M} {p q : Fin n}
    (h : DeletesClasp Ψ M hM P p q) {vg : List (Fin (n - 1) × Bool)}
    {χ : prodList M ⟶ prodList M'} (hχ : crossTo (positions vg) M = ⟨M', χ⟩) {p' q' : Fin n}
    (hp : BraidGroup.toPerm n (BraidGroup.mk n (FreeGroup.mk vg)) p = p')
    (hq : BraidGroup.toPerm n (BraidGroup.mk n (FreeGroup.mk vg)) q = q') :
    DeletesClasp Ψ M' hM' (P ≫ X' ◁ χ) p' q' := by
  intro x y hx hy
  set b := BraidGroup.mk n (FreeGroup.mk vg)
  let x₀ : ↥(PureBraidGroup n) := ⟨_, PureBraidGroup.A_mem p q⟩
  let y₀ : ↥(PureBraidGroup n) := MulAut.conjNormal b⁻¹ y
  have hback : ∀ a, BraidGroup.toPerm n b⁻¹ (BraidGroup.toPerm n b a) = a := fun a => by
    rw [map_inv]; exact Equiv.symm_apply_apply _ a
  have hy₀ : y₀ ∈ Subgroup.normalClosure {x₀} := by
    refine Subgroup.normalClosure_mono ?_
      (PureBraid.conjNormal_mem_normalClosure b⁻¹ {p'} {q'} (z := y) ?_)
    · rintro z ⟨a, ha, c, hc, hz⟩
      simp only [Finset.image_singleton, Finset.mem_singleton, ← hp, ← hq, hback] at ha hc
      subst ha hc
      exact Subtype.ext hz
    · refine Subgroup.normalClosure_mono ?_ hy
      rintro z rfl
      exact ⟨p', Finset.mem_singleton_self p', q', Finset.mem_singleton_self q', hx⟩
  have hconj := bandsHom_conj hM hM' hχ (w := y₀) (z := y) (by
    simp only [y₀, MulAut.conjNormal_apply, b]
    group)
  refine (SlotEq.of_eq ?_).trans ((h x₀ y₀ rfl hy₀).comp_right (X' ◁ χ))
  simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
  exact congrArg (fun f => P ≫ X' ◁ f) hconj

include hpair in
/-- The base: arcs clasped on their first legs. -/
theorem deletesClasp_twoArcs {i j : ℕ} (hj : 1 ≤ j)
    (hdeep : ∀ (L : List C) f, IsDeepMap (i + j) L f → SlotEq Ψ f (𝟙 _))
    {F : ∀ a, X ⊗ a ⟶ X ⊗ a} {G : ∀ a, Xb ⊗ a ⟶ Xb ⊗ a}
    (hF : IsHeadFamily i fun a => (β_ X a).inv ≫ F a ≫ (β_ X a).hom)
    (hG : IsHeadFamily j fun a => (β_ Xb a).inv ≫ G a ≫ (β_ Xb a).hom)
    (σ τ : Bool) {l u m v' : C} (c : 𝟙_ C ⟶ l ⊗ u) (d : 𝟙_ C ⟶ m ⊗ v') (L : List C) {n : ℕ}
    (hn : (l :: u :: m :: v' :: L).length = n) (p q : Fin n) (hp : p.val = 0) (hq : q.val = 2) :
    DeletesClasp Ψ (l :: u :: m :: v' :: L) hn
      (twoArcs (claspedArc η ev σ F c) (claspedArc η ev τ G d) L) p q := by
  intro x y hx hy
  obtain ⟨Q, hQ⟩ := twoArcs_eq_toBands (η := η) (ev := ev) σ τ (F := F) (G := G) c d L
  rw [hQ]
  refine (SlotEq.of_eq (Category.assoc _ _ _)).trans ?_
  exact (twoBands_slotEq hpair hj hdeep hF hG σ τ l u m (v' :: L) hn p q hp hq hx hy).comp_left Q

/-- A word of a pure braid on the first band gives a deep family. -/
theorem isHeadFamily_headFamily {nx k : ℕ} {La : List C} {vc : List (Fin (nx - 1) × Bool)}
    (hnx : nx = La.length + 1) (hvc : BraidGroup.mk nx (FreeGroup.mk vc) ∈ PureBraidGroup nx)
    (hc : (⟨_, hvc⟩ : ↥(PureBraidGroup nx)) ∈ pureLCS nx k) :
    IsHeadFamily k fun a => (β_ (prodList La) a).inv ≫ headFamily (positions vc) La a ≫
      (β_ (prodList La) a).hom := by
  subst hnx
  refine ⟨La, _, 𝟙 _, 𝟙 _, hc, fun a => ?_⟩
  have go : ∀ (W B : a ⊗ prodList La ⟶ a ⊗ prodList La), W = B →
      (β_ (prodList La) a).inv ≫ ((β_ (prodList La) a).hom ≫ W ≫ (β_ (prodList La) a).inv) ≫
        (β_ (prodList La) a).hom = a ◁ 𝟙 _ ≫ B ≫ a ◁ 𝟙 _ := fun W B h => by simp [h]
  exact go _ _ (bandsHom_mk (a :: La) rfl vc hvc).symm

include hpair in
/-- **A clasp of two leaves in slots of deep families is deleted.** -/
theorem deletesClasp_slotLeaves {i j : ℕ} (hj : 1 ≤ j)
    (hdeep : ∀ (L : List C) f, IsDeepMap (i + j) L f → SlotEq Ψ f (𝟙 _))
    {F : ∀ a, X ⊗ a ⟶ X ⊗ a} {G : ∀ a, Xb ⊗ a ⟶ Xb ⊗ a}
    (hF : IsHeadFamily i fun a => (β_ X a).inv ≫ F a ≫ (β_ X a).hom)
    (hG : IsHeadFamily j fun a => (β_ Xb a).inv ≫ G a ≫ (β_ Xb a).hom) (L : List C) {n : ℕ}
    (hn : (s :: s' :: s :: s' :: L).length = n) (p q : Fin n) (hp : p.val < 2) (hq : 2 ≤ q.val)
    (hq' : q.val < 4) :
    DeletesClasp Ψ (s :: s' :: s :: s' :: L) hn
      (twoArcs (slotLeaf η ev F) (slotLeaf η ev G) L) p q := by
  have hlen : 4 ≤ n := by rw [← hn]; simp
  let k₀ : Fin (n - 1) := ⟨0, by omega⟩
  let k₂ : Fin (n - 1) := ⟨2, by omega⟩
  let z₀ : Fin n := ⟨0, by omega⟩
  let z₂ : Fin n := ⟨2, by omega⟩
  have hσ : ∀ (k : Fin (n - 1)) (a : Fin n),
      BraidGroup.toPerm n (BraidGroup.mk n (FreeGroup.mk [(k, false)])) a =
        Equiv.swap (⟨k, by omega⟩ : Fin n) ⟨k + 1, by omega⟩ a := fun k a => by
    rw [BraidGroup.mk_mk_eq_prod]
    simp [BraidGroup.adjSwap]
  -- a leg of the second leaf
  have step₂ : ∀ (A : X ⟶ X ⊗ (s ⊗ s')) (a : Fin n), a.val < 2 →
      (∀ (σ : Bool) {m v' : C} (d : 𝟙_ C ⟶ m ⊗ v')
        (hn' : (s :: s' :: m :: v' :: L).length = n),
        DeletesClasp Ψ (s :: s' :: m :: v' :: L) hn'
          (twoArcs A (claspedArc η ev σ G d) L) a z₂) →
      DeletesClasp Ψ (s :: s' :: s :: s' :: L) hn (twoArcs A (slotLeaf η ev G) L) a q := by
    intro A a ha h
    rcases (by omega : q.val = 2 ∨ q.val = 3) with e | e
    · rw [slotLeaf_eq_first, show q = z₂ from Fin.ext e]
      exact h true η hn
    · rw [slotLeaf_eq_second, twoArcs_comp_second]
      refine (h false (η ≫ (β_ s s').hom) (by simpa using hn)).carry hn (vg := [(k₂, false)])
        ?_ ?_ ?_
      · refine Sigma.ext rfl (heq_of_eq ?_)
        exact Category.comp_id _
      · rw [hσ]
        exact Equiv.swap_apply_of_ne_of_ne (by simp [k₂, Fin.ext_iff]; omega)
          (by simp [k₂, Fin.ext_iff]; omega)
      · rw [hσ, show z₂ = ⟨k₂.val, by omega⟩ from rfl, Equiv.swap_apply_left]
        exact Fin.ext (by simp [k₂]; omega)
  refine step₂ _ p hp fun σ m v' d hn' => ?_
  rcases (by omega : p.val = 0 ∨ p.val = 1) with e | e
  · rw [slotLeaf_eq_first, show p = z₀ from Fin.ext e]
    exact deletesClasp_twoArcs hpair hj hdeep hF hG true σ η d L hn' z₀ z₂ rfl rfl
  · rw [slotLeaf_eq_second, twoArcs_comp_first]
    refine (deletesClasp_twoArcs hpair hj hdeep hF hG false σ (η ≫ (β_ s s').hom) d L
      (by simpa using hn') z₀ z₂ rfl rfl).carry hn' (vg := [(k₀, false)])
      ?_ ?_ ?_
    · refine Sigma.ext rfl (heq_of_eq ?_)
      exact Category.comp_id _
    · rw [hσ, show z₀ = ⟨k₀.val, by omega⟩ from rfl, Equiv.swap_apply_left]
      exact Fin.ext (by simp [k₀]; omega)
    · rw [hσ]
      exact Equiv.swap_apply_of_ne_of_ne (by simp [k₀, z₂, Fin.ext_iff])
        (by simp [k₀, z₂, Fin.ext_iff])

end FiniteTypeFoundations.LinkedRings

end
