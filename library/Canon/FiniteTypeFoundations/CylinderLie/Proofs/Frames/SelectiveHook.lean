/-
A hook on some of the bands beside it.
-/
import Canon.FiniteTypeFoundations.FiniteType.Proofs.LinkedRings.Removable

/-!
# Selective hooks

An arc hooks some of the bands to its right with a finger over the others.  The selected bands are
sifted to the left over the others; then the arc hooks their product, and the band of the selected
strands takes the place of the leg of an arc clasped with it.

## Main definitions

* `FiniteTypeFoundations.LinkedRings.selected`, `sift`, `passOne`, `selClasp`, `selHook`,
  `cabledFamily`.

## Main results

* `FiniteTypeFoundations.LinkedRings.sift_clasp`: the product clasp, sifted back.
* `FiniteTypeFoundations.LinkedRings.IsEventFamily.selHook`: insertion by a selective hook.
-/

open CategoryTheory MonoidalCategory

universe v u

noncomputable section

namespace FiniteTypeFoundations.LinkedRings

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The selected bands. -/
def selected : List (Bool × C) → List C
  | [] => []
  | (true, a) :: L => a :: selected L
  | (false, _) :: L => selected L

/-- The bands which are not selected. -/
def unselected : List (Bool × C) → List C
  | [] => []
  | (true, _) :: L => unselected L
  | (false, a) :: L => a :: unselected L

variable [BraidedCategory C]

/-- The selected bands moved to the left over the others. -/
def sift : ∀ L : List (Bool × C),
    prodList (L.map Prod.snd) ≅ prodList (selected L) ⊗ prodList (unselected L)
  | [] => (λ_ (𝟙_ C)).symm
  | (true, a) :: L => whiskerLeftIso a (sift L) ≪≫ (α_ _ _ _).symm
  | (false, a) :: L => whiskerLeftIso a (sift L) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (β_ (prodList (selected L)) a).symm _ ≪≫ α_ _ _ _

/-- An endomorphism beside `X` with `X` carried over `a` to it. -/
def passOne (X a : C) {R : C} (f : X ⊗ R ⟶ X ⊗ R) : X ⊗ (a ⊗ R) ⟶ X ⊗ (a ⊗ R) :=
  (α_ X a R).inv ≫ (β_ X a).hom ▷ R ≫ (α_ a X R).hom ≫ a ◁ f ≫ (α_ a X R).inv ≫
    (β_ X a).inv ▷ R ≫ (α_ X a R).hom

/-- Negative clasps of `X` with the selected bands, carried over the others, the nearer first. -/
def selClasp (X : C) : ∀ L : List (Bool × C),
    X ⊗ prodList (L.map Prod.snd) ⟶ X ⊗ prodList (L.map Prod.snd)
  | [] => 𝟙 _
  | (true, a) :: L => (α_ X a _).inv ≫ clasp false X a ▷ _ ≫ (α_ X a _).hom ≫
      passOne X a (selClasp X L)
  | (false, a) :: L => passOne X a (selClasp X L)

/-- The negative clasp with a tensor product: the nearer factor first, `X` over it. -/
theorem clasp_false_tensor (X A B : C) :
    clasp false X (A ⊗ B) = (α_ X A B).inv ≫ clasp false X A ▷ B ≫ (α_ X A B).hom ≫
      passOne X A (clasp false X B) := by
  symm
  calc _ = 𝟙 _ ⊗≫ (β_ A X).inv ▷ B ⊗≫ ((β_ X A).inv ≫ (β_ X A).hom) ▷ B ⊗≫
        A ◁ (β_ B X).inv ⊗≫ A ◁ (β_ X B).inv ⊗≫ (β_ X A).inv ▷ B ⊗≫ 𝟙 _ := by
        simp only [passOne, clasp]; monoidal
    _ = clasp false X (A ⊗ B) := by
        rw [Iso.inv_hom_id]
        simp only [clasp]
        rw [BraidedCategory.braiding_tensor_left_inv, BraidedCategory.braiding_tensor_right_inv]
        monoidal

/-- A clasp moved over by a band passes it as well. -/
theorem clasp_pass (σ : Bool) (X P a : C) :
    X ◁ (β_ P a).inv ≫ (α_ X P a).inv ≫ clasp σ X P ▷ a ≫ (α_ X P a).hom ≫ X ◁ (β_ P a).hom =
      passOne X a (clasp σ X P) := by
  have h := BraidedCategory.braiding_naturality_left (clasp σ X P) a
  rw [BraidedCategory.braiding_tensor_left_hom] at h
  have h' : clasp σ X P ▷ a ≫ (α_ X P a).hom ≫ X ◁ (β_ P a).hom =
      ((α_ X P a).hom ≫ X ◁ (β_ P a).hom ≫ (α_ X a P).inv ≫ (β_ X a).hom ▷ P ≫
        (α_ a X P).hom) ≫ a ◁ clasp σ X P ≫ (α_ a X P).inv ≫ (β_ X a).inv ▷ P ≫
          (α_ X a P).hom := by
    rw [← Category.assoc _ (a ◁ clasp σ X P), ← h]
    simp
  rw [h']
  calc _ = X ◁ ((β_ P a).inv ≫ (β_ P a).hom) ≫ passOne X a (clasp σ X P) := by
        simp only [passOne]; monoidal
    _ = _ := by rw [Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- Beside a further object. -/
theorem passOne_whiskerRight (X a : C) {R : C} (f : X ⊗ R ⟶ X ⊗ R) (U : C) :
    passOne X a ((α_ X R U).inv ≫ f ▷ U ≫ (α_ X R U).hom) =
      X ◁ (α_ a R U).inv ≫ (α_ X (a ⊗ R) U).inv ≫ passOne X a f ▷ U ≫ (α_ X (a ⊗ R) U).hom ≫
        X ◁ (α_ a R U).hom := by
  simp only [passOne]; monoidal

/-- A change of what is passed. -/
theorem passOne_conj (X a : C) {R R' : C} (i : R ≅ R') (f : X ⊗ R' ⟶ X ⊗ R') :
    passOne X a (X ◁ i.hom ≫ f ≫ X ◁ i.inv) =
      X ◁ (a ◁ i.hom) ≫ passOne X a f ≫ X ◁ (a ◁ i.inv) := by
  have h1 : (β_ X a).hom ▷ R ≫ (a ⊗ X) ◁ i.hom = (X ⊗ a) ◁ i.hom ≫ (β_ X a).hom ▷ R' :=
    (whisker_exchange _ _).symm
  have h2 : (a ⊗ X) ◁ i.inv ≫ (β_ X a).inv ▷ R = (β_ X a).inv ▷ R' ≫ (X ⊗ a) ◁ i.inv :=
    whisker_exchange _ _
  calc _ = 𝟙 _ ⊗≫ ((β_ X a).hom ▷ R ≫ (a ⊗ X) ◁ i.hom) ⊗≫ a ◁ f ⊗≫
        ((a ⊗ X) ◁ i.inv ≫ (β_ X a).inv ▷ R) ⊗≫ 𝟙 _ := by
        simp only [passOne]; monoidal
    _ = _ := by rw [h1, h2]; simp only [passOne]; monoidal

/-- **The product clasp, sifted back, is the selective clasps.** -/
theorem sift_clasp (X : C) : ∀ L : List (Bool × C),
    X ◁ (sift L).hom ≫ ((α_ X _ _).inv ≫ clasp false X (prodList (selected L)) ▷ _ ≫
      (α_ X _ _).hom) ≫ X ◁ (sift L).inv = selClasp X L
  | [] => by
    show X ◁ (λ_ (𝟙_ C)).inv ≫ ((α_ X (𝟙_ C) (𝟙_ C)).inv ≫ clasp false X (𝟙_ C) ▷ 𝟙_ C ≫
      (α_ X (𝟙_ C) (𝟙_ C)).hom) ≫ X ◁ (λ_ (𝟙_ C)).hom = 𝟙 _
    have e : clasp false X (𝟙_ C) = 𝟙 _ := by simp [clasp]
    rw [e]
    monoidal
  | (true, a) :: L => by
    have ih := sift_clasp X L
    simp only [selClasp]
    rw [← ih, passOne_conj, passOne_whiskerRight]
    show X ◁ (a ◁ (sift L).hom ≫ (α_ a _ _).inv) ≫ ((α_ X (a ⊗ prodList (selected L)) _).inv ≫
      clasp false X (a ⊗ prodList (selected L)) ▷ _ ≫ (α_ X _ _).hom) ≫
        X ◁ ((α_ a _ _).hom ≫ a ◁ (sift L).inv) = _
    rw [clasp_false_tensor]
    calc _ = 𝟙 _ ⊗≫ ((X ⊗ a) ◁ (sift L).hom ≫ clasp false X a ▷
          (prodList (selected L) ⊗ prodList (unselected L))) ⊗≫
        passOne X a (clasp false X (prodList (selected L))) ▷ prodList (unselected L) ⊗≫
          X ◁ a ◁ (sift L).inv ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [whisker_exchange]; monoidal
  | (false, a) :: L => by
    have ih := sift_clasp X L
    simp only [selClasp]
    rw [← ih, passOne_conj, passOne_whiskerRight, ← clasp_pass]
    show X ◁ (a ◁ (sift L).hom ≫ (α_ a _ _).inv ≫ (β_ (prodList (selected L)) a).inv ▷ _ ≫
      (α_ _ a _).hom) ≫ ((α_ X (prodList (selected L)) _).inv ≫
        clasp false X (prodList (selected L)) ▷ _ ≫ (α_ X _ _).hom) ≫
      X ◁ ((((α_ _ a _).inv ≫ (β_ (prodList (selected L)) a).hom ▷ _) ≫ (α_ a _ _).hom) ≫
        a ◁ (sift L).inv) = _
    calc _ = 𝟙 _ ⊗≫ X ◁ a ◁ (sift L).hom ⊗≫
          X ◁ ((β_ (prodList (selected L)) a).inv ▷ prodList (unselected L)) ⊗≫
          ((clasp false X (prodList (selected L))) ▷ (a ⊗ prodList (unselected L))) ⊗≫
          X ◁ ((β_ (prodList (selected L)) a).hom ▷ prodList (unselected L)) ⊗≫
            X ◁ a ◁ (sift L).inv ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by monoidal

variable {v w : C} {α : Type*} {Ψ : (v ⟶ w) → α} {s s' : C}
variable (η : 𝟙_ C ⟶ s ⊗ s') (ev : s ⊗ s' ⟶ 𝟙_ C)

/-- An arc which hooks the selected bands. -/
def selHook (L : List (Bool × C)) :
    (s ⊗ s') ⊗ prodList (L.map Prod.snd) ⟶ prodList (L.map Prod.snd) :=
  (α_ s s' _).hom ≫ s ◁ selClasp s' L ≫ (α_ s s' _).inv ≫ ev ▷ _ ≫ (λ_ _).hom

/-- A family at the band of the selected strands. -/
def cabledFamily {X Y : C} (F : ∀ a, X ⊗ a ⟶ Y ⊗ a) (L : List (Bool × C)) :
    X ⊗ prodList (L.map Prod.snd) ⟶ Y ⊗ prodList (L.map Prod.snd) :=
  X ◁ (sift L).hom ≫ (α_ X _ _).inv ≫ F (prodList (selected L)) ▷ _ ≫ (α_ Y _ _).hom ≫
    Y ◁ (sift L).inv

variable (hpair : ∀ σ B E, SlotEq Ψ (linkedPair η ev σ B E) (clasp σ B E))

include hpair in
/-- **A selective hook inserts the selected band.** -/
theorem IsEventFamily.selHook {X Y : C} {F : ∀ a, X ⊗ a ⟶ Y ⊗ a} (hF : IsEventFamily Ψ F)
    (L : List (Bool × C)) :
    SlotEq Ψ (X ◁ ((λ_ _).inv ≫ η ▷ prodList (L.map Prod.snd)) ⊗≫
      F s ▷ (s' ⊗ prodList (L.map Prod.snd)) ⊗≫
      Y ◁ (claspArcs η ev ▷ prodList (L.map Prod.snd) ≫ LinkedRings.selHook ev L))
      (cabledFamily F L) := by
  set M := prodList (L.map Prod.snd)
  set P := prodList (selected L)
  set U := prodList (unselected L)
  have hook : LinkedRings.selHook ev L =
      (s ⊗ s') ◁ (sift L).hom ≫ (α_ (s ⊗ s') P U).inv ≫ hookBand ev P ▷ U ≫ (sift L).inv := by
    show (α_ s s' M).hom ≫ s ◁ selClasp s' L ≫ (α_ s s' M).inv ≫ ev ▷ M ≫ (λ_ M).hom = _
    rw [← sift_clasp s' L]
    calc _ = 𝟙 _ ⊗≫ s ◁ s' ◁ (sift L).hom ⊗≫ s ◁ (clasp false s' P ▷ U) ⊗≫
          ((s ⊗ s') ◁ (sift L).inv ≫ ev ▷ M) ⊗≫ 𝟙 M := by monoidal
      _ = _ := by rw [whisker_exchange]; simp only [hookBand]; monoidal
  have h := ((hF.claspHook η ev hpair P).whiskerRight U).comp_left
    (X ◁ (sift L).hom ≫ (α_ X P U).inv) |>.comp_right ((α_ Y P U).hom ≫ Y ◁ (sift L).inv)
  refine (SlotEq.of_eq ?_).trans (h.trans (.of_eq ?_))
  · rw [hook]
    calc _ = 𝟙 _ ⊗≫ (X ◁ η) ▷ M ⊗≫ F s ▷ (s' ⊗ M) ⊗≫
          Y ◁ (claspArcs η ev ▷ M ≫ (s ⊗ s') ◁ (sift L).hom) ⊗≫ Y ◁ hookBand ev P ▷ U ⊗≫
            Y ◁ (sift L).inv ⊗≫ 𝟙 (Y ⊗ M) := by monoidal
      _ = 𝟙 _ ⊗≫ (X ◁ η) ▷ M ⊗≫ ((F s ▷ s') ▷ M ≫ ((Y ⊗ s) ⊗ s') ◁ (sift L).hom) ⊗≫
          Y ◁ (claspArcs η ev ▷ P) ▷ U ⊗≫ Y ◁ hookBand ev P ▷ U ⊗≫
            Y ◁ (sift L).inv ⊗≫ 𝟙 (Y ⊗ M) := by
          rw [← whisker_exchange (claspArcs η ev)]; monoidal
      _ = 𝟙 _ ⊗≫ ((X ◁ η) ▷ M ≫ (X ⊗ (s ⊗ s')) ◁ (sift L).hom) ⊗≫ F s ▷ (s' ⊗ P ⊗ U) ⊗≫
          Y ◁ (claspArcs η ev ▷ P) ▷ U ⊗≫ Y ◁ hookBand ev P ▷ U ⊗≫
            Y ◁ (sift L).inv ⊗≫ 𝟙 (Y ⊗ M) := by
          rw [← whisker_exchange (F s ▷ s')]; monoidal
      _ = _ := by rw [← whisker_exchange (X ◁ η)]; monoidal
  · simp only [cabledFamily, Category.assoc]
    rfl

end FiniteTypeFoundations.LinkedRings

end
