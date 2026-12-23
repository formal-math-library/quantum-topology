/-
The value of a filling of a handlebody closed by the complementary one.
-/
import Canon.BraidRep.Basic
import Canon.Lemmas.RibbonDiagram.Eval
import Canon.Lemmas.TensorCat.Shimizu.DualTranslation
import Canon.Lyubashenko.RenormalizedInvariant
import Canon.Lemmas.CGP.RenormalizedGraph

/-!
# The pairing of coupon fillings of complementary handlebodies

In the union of two complementary handlebodies the core loops of one are linked once with those
of the other, handle by handle.  A coupon on the loops of each side then reads as the two coupons
followed by one linked pair of loops for each handle, and its value is the pairing of the coend
taken slot by slot on the two coupons followed by the legs.

## Main definitions

* `DGGPR.StateSpace.pairPower w n`: the pairing `F^{⊗n} ⊗ F^{⊗n} ⟶ 𝟙` that is `w` in each slot.
* `DGGPR.StateSpace.loopRow`, `DGGPR.StateSpace.loopLegs`: the rows of pairs of ends of loops and
  their legs.
* `DGGPR.StateSpace.pairLinks`: the linked pairs of loops.
* `DGGPR.StateSpace.pairingDiagram`: the two coupons on the linked loops.

## Main results

* `DGGPR.StateSpace.eval_pairingDiagram`: the value of that diagram.
* `DGGPR.StateSpace.exists_pairWith_eq`: for a non-degenerate pairing every morphism
  `F^{⊗n} ⟶ 𝟙` is the pairing with a point.
* `DGGPR.StateSpace.isCutValueAt_pairing`: the value at a cut of the closed graph of a coupon
  `f`, linked loops with a point, and a coupon `η` is the trace of `f ≫ (pairing) ≫ η`.
-/

open CategoryTheory MonoidalCategory RibbonGraphB
open TensorCat

noncomputable section

universe w v u

namespace DGGPR.StateSpace

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Pairing

variable [BraidedCategory C]

/-- The pairing of `F^{⊗n}` with itself that is `w` in each slot, the second power moving past
the first by the braiding. -/
def pairPower {F : C} (w : F ⊗ F ⟶ 𝟙_ C) :
    (n : ℕ) → (BraidRep.tensorPow F n ⊗ BraidRep.tensorPow F n ⟶ 𝟙_ C)
  | 0 => (λ_ (𝟙_ C)).hom
  | n + 1 => tensorμ F (BraidRep.tensorPow F n) F (BraidRep.tensorPow F n) ≫
      (w ⊗ₘ pairPower w n) ≫ (λ_ (𝟙_ C)).hom

/-- The morphism `F^{⊗n} ⟶ 𝟙` that pairs with a point on the right. -/
def pairWith {F : C} (w : F ⊗ F ⟶ 𝟙_ C) (n : ℕ) (q : 𝟙_ C ⟶ BraidRep.tensorPow F n) :
    BraidRep.tensorPow F n ⟶ 𝟙_ C :=
  (ρ_ _).inv ≫ BraidRep.tensorPow F n ◁ q ≫ pairPower w n

/-- The interleaved product of two pairs with snake identities satisfies the snake identity. -/
theorem snake_interleaved {A B : C} {w : A ⊗ A ⟶ 𝟙_ C} {c : 𝟙_ C ⟶ A ⊗ A}
    {w' : B ⊗ B ⟶ 𝟙_ C} {c' : 𝟙_ C ⟶ B ⊗ B}
    (h : (ρ_ A).inv ≫ A ◁ c ≫ (α_ A A A).inv ≫ w ▷ A ≫ (λ_ A).hom = 𝟙 A)
    (h' : (ρ_ B).inv ≫ B ◁ c' ≫ (α_ B B B).inv ≫ w' ▷ B ≫ (λ_ B).hom = 𝟙 B) :
    (ρ_ (A ⊗ B)).inv ≫ (A ⊗ B) ◁ ((λ_ (𝟙_ C)).inv ≫ (c ⊗ₘ c') ≫ tensorδ A B A B) ≫
      (α_ (A ⊗ B) (A ⊗ B) (A ⊗ B)).inv ≫
        (tensorμ A B A B ≫ (w ⊗ₘ w') ≫ (λ_ (𝟙_ C)).hom) ▷ (A ⊗ B) ≫ (λ_ (A ⊗ B)).hom =
      𝟙 (A ⊗ B) := by
  have hA : 𝟙 A ⊗≫ A ◁ c ⊗≫ w ▷ A ⊗≫ 𝟙 A = 𝟙 A :=
    Eq.trans (by simp only [monoidalComp]; monoidal) h
  have hB : 𝟙 B ⊗≫ B ◁ c' ⊗≫ w' ▷ B ⊗≫ 𝟙 B = 𝟙 B :=
    Eq.trans (by simp only [monoidalComp]; monoidal) h'
  have hc : 𝟙 B ⊗≫ B ◁ c ⊗≫ (β_ B A).hom ▷ A ⊗≫ 𝟙 ((A ⊗ B) ⊗ A) =
      𝟙 B ⊗≫ c ▷ B ⊗≫ A ◁ (β_ B A).inv ⊗≫ 𝟙 ((A ⊗ B) ⊗ A) := by
    have e := BraidedCategory.braiding_naturality_right B c
    rw [BraidedCategory.braiding_tensor_right_hom, braiding_tensorUnit_right] at e
    have e' : B ◁ c ≫ (α_ B A A).inv ≫ (β_ B A).hom ▷ A =
        ((ρ_ B).hom ≫ (λ_ B).inv) ≫ c ▷ B ≫ (α_ A A B).hom ≫ A ◁ (β_ B A).inv ≫
          (α_ A B A).inv := by
      simp only [Category.assoc] at e
      rw [Category.assoc, ← reassoc_of% e]
      simp
    calc _ = 𝟙 B ⊗≫ (B ◁ c ≫ (α_ B A A).inv ≫ (β_ B A).hom ▷ A) ⊗≫ 𝟙 ((A ⊗ B) ⊗ A) := by
          simp only [monoidalComp]; monoidal
      _ = _ := by rw [e']; simp only [monoidalComp]; monoidal
  have hw : 𝟙 (A ⊗ (B ⊗ B)) ⊗≫ (β_ B A).inv ▷ B ⊗≫ B ◁ (β_ B A).inv ⊗≫ w' ▷ A ⊗≫ 𝟙 A =
      𝟙 (A ⊗ (B ⊗ B)) ⊗≫ A ◁ w' ⊗≫ 𝟙 A := by
    have e : w' ▷ A = (β_ (B ⊗ B) A).hom ≫ A ◁ w' ≫ (ρ_ A).hom ≫ (λ_ A).inv := by
      rw [← BraidedCategory.braiding_naturality_left_assoc, braiding_tensorUnit_left]
      simp
    calc _ = 𝟙 _ ⊗≫ (β_ (B ⊗ B) A).inv ≫ w' ▷ A ⊗≫ 𝟙 A := by
          rw [BraidedCategory.braiding_tensor_left_inv]
          simp only [monoidalComp]; monoidal
      _ = _ := by
          rw [e]
          simp [monoidalComp]
  calc _ = 𝟙 (A ⊗ B) ⊗≫ A ◁ (B ◁ c) ⊗≫ ((A ⊗ B) ⊗ (A ⊗ A)) ◁ c' ⊗≫
        (A ⊗ (B ⊗ A)) ◁ ((β_ B A).inv ▷ B) ⊗≫ A ◁ ((β_ B A).hom ▷ ((B ⊗ A) ⊗ B)) ⊗≫
          w ▷ ((B ⊗ B) ⊗ (A ⊗ B)) ⊗≫ w' ▷ (A ⊗ B) ⊗≫ 𝟙 (A ⊗ B) := by
        simp only [tensorμ, tensorδ, MonoidalCategory.tensorHom_def, monoidalComp]
        monoidal
    _ = 𝟙 (A ⊗ B) ⊗≫ A ◁ (B ◁ c) ⊗≫ ((A ⊗ B) ⊗ (A ⊗ A)) ◁ c' ⊗≫
        A ◁ ((B ⊗ A) ◁ ((β_ B A).inv ▷ B) ≫ (β_ B A).hom ▷ ((B ⊗ A) ⊗ B)) ⊗≫
          w ▷ ((B ⊗ B) ⊗ (A ⊗ B)) ⊗≫ w' ▷ (A ⊗ B) ⊗≫ 𝟙 (A ⊗ B) := by
        simp only [monoidalComp]; monoidal
    _ = 𝟙 (A ⊗ B) ⊗≫ A ◁ (B ◁ c) ⊗≫ A ◁ (((B ⊗ A) ⊗ A) ◁ c' ≫
          (β_ B A).hom ▷ A ▷ (B ⊗ B)) ⊗≫
          (A ⊗ (A ⊗ B)) ◁ ((β_ B A).inv ▷ B) ⊗≫
            w ▷ ((B ⊗ B) ⊗ (A ⊗ B)) ⊗≫ w' ▷ (A ⊗ B) ⊗≫ 𝟙 (A ⊗ B) := by
        rw [whisker_exchange]; simp only [monoidalComp]; monoidal
    _ = 𝟙 (A ⊗ B) ⊗≫ A ◁ (𝟙 B ⊗≫ B ◁ c ⊗≫ (β_ B A).hom ▷ A ⊗≫ 𝟙 ((A ⊗ B) ⊗ A)) ⊗≫
          ((A ⊗ A) ⊗ (B ⊗ A)) ◁ c' ⊗≫ ((A ⊗ A) ◁ (B ◁ ((β_ B A).inv ▷ B))) ⊗≫
            w ▷ ((B ⊗ B) ⊗ (A ⊗ B)) ⊗≫ w' ▷ (A ⊗ B) ⊗≫ 𝟙 (A ⊗ B) := by
        rw [whisker_exchange]; simp only [monoidalComp]; monoidal
    _ = 𝟙 (A ⊗ B) ⊗≫ A ◁ (c ▷ B) ⊗≫ (A ⊗ A) ◁ (β_ B A).inv ⊗≫
          (((A ⊗ A) ⊗ (B ⊗ A)) ◁ c' ≫ w ▷ (B ⊗ A) ▷ (B ⊗ B)) ⊗≫
            B ◁ ((β_ B A).inv ▷ B) ⊗≫ w' ▷ (A ⊗ B) ⊗≫ 𝟙 (A ⊗ B) := by
        rw [hc]
        calc _ = 𝟙 (A ⊗ B) ⊗≫ A ◁ (c ▷ B) ⊗≫ (A ⊗ A) ◁ (β_ B A).inv ⊗≫
              ((A ⊗ A) ⊗ (B ⊗ A)) ◁ c' ⊗≫
              ((A ⊗ A) ◁ (B ◁ ((β_ B A).inv ▷ B)) ≫ w ▷ (B ⊗ ((B ⊗ A) ⊗ B))) ⊗≫
                w' ▷ (A ⊗ B) ⊗≫ 𝟙 (A ⊗ B) := by
              simp only [monoidalComp]; monoidal
          _ = _ := by rw [whisker_exchange]; simp only [monoidalComp]; monoidal
    _ = (𝟙 (A ⊗ B) ⊗≫ A ◁ (c ▷ B) ⊗≫ ((A ⊗ A) ◁ (β_ B A).inv ≫ w ▷ (B ⊗ A)) ⊗≫
          (B ⊗ A) ◁ c') ⊗≫ B ◁ ((β_ B A).inv ▷ B) ⊗≫ w' ▷ (A ⊗ B) ⊗≫ 𝟙 (A ⊗ B) := by
        rw [whisker_exchange]; simp only [monoidalComp]; monoidal
    _ = 𝟙 (A ⊗ B) ⊗≫ (𝟙 A ⊗≫ A ◁ c ⊗≫ w ▷ A ⊗≫ 𝟙 A) ▷ B ⊗≫
          ((β_ B A).inv ▷ 𝟙_ C ≫ (B ⊗ A) ◁ c') ⊗≫
            B ◁ ((β_ B A).inv ▷ B) ⊗≫ w' ▷ (A ⊗ B) ⊗≫ 𝟙 (A ⊗ B) := by
        rw [whisker_exchange]; simp only [monoidalComp]; monoidal
    _ = 𝟙 (A ⊗ B) ⊗≫ (A ⊗ B) ◁ c' ⊗≫
          (𝟙 (A ⊗ (B ⊗ B)) ⊗≫ (β_ B A).inv ▷ B ⊗≫ B ◁ (β_ B A).inv ⊗≫ w' ▷ A ⊗≫ 𝟙 A) ▷ B ⊗≫
            𝟙 (A ⊗ B) := by
        rw [hA, ← whisker_exchange]; simp only [monoidalComp]; monoidal
    _ = 𝟙 (A ⊗ B) ⊗≫ A ◁ (𝟙 B ⊗≫ B ◁ c' ⊗≫ w' ▷ B ⊗≫ 𝟙 B) ⊗≫ 𝟙 (A ⊗ B) := by
        rw [hw]; simp only [monoidalComp]; monoidal
    _ = 𝟙 (A ⊗ B) := by rw [hB]; simp only [monoidalComp]; monoidal

variable [RightRigidCategory C]

omit [BraidedCategory C] in
/-- A non-degenerate pairing has a copairing with the snake identity. -/
theorem exists_snake {F : C} {w : F ⊗ F ⟶ 𝟙_ C} (hw : IsNondegeneratePairing w) :
    ∃ c : 𝟙_ C ⟶ F ⊗ F,
      (ρ_ F).inv ≫ F ◁ c ≫ (α_ F F F).inv ≫ w ▷ F ≫ (λ_ F).hom = 𝟙 F := by
  have : IsIso (pairingTranspose w) := hw
  refine ⟨η_ F (Fᘁ : C) ≫ F ◁ inv (pairingTranspose w), ?_⟩
  conv_rhs => rw [← IsIso.hom_inv_id (pairingTranspose w)]
  simp only [pairingTranspose, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, leftUnitor_naturality]

/-- So has the pairing in each slot. -/
theorem exists_snake_pairPower {F : C} {w : F ⊗ F ⟶ 𝟙_ C} (hw : IsNondegeneratePairing w) :
    ∀ n : ℕ, ∃ c : 𝟙_ C ⟶ BraidRep.tensorPow F n ⊗ BraidRep.tensorPow F n,
      (ρ_ _).inv ≫ BraidRep.tensorPow F n ◁ c ≫ (α_ _ _ _).inv ≫
        pairPower w n ▷ BraidRep.tensorPow F n ≫ (λ_ _).hom = 𝟙 _
  | 0 => ⟨(λ_ (𝟙_ C)).inv, by
      change (ρ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ (λ_ (𝟙_ C)).inv ≫ (α_ _ _ _).inv ≫
        (λ_ (𝟙_ C)).hom ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom = 𝟙 (𝟙_ C)
      monoidal⟩
  | n + 1 => by
      obtain ⟨c, hc⟩ := exists_snake hw
      obtain ⟨c', hc'⟩ := exists_snake_pairPower hw n
      exact ⟨_, snake_interleaved hc hc'⟩

/-- For a non-degenerate pairing every morphism `F^{⊗n} ⟶ 𝟙` pairs with a point. -/
theorem exists_pairWith_eq {F : C} {w : F ⊗ F ⟶ 𝟙_ C} (hw : IsNondegeneratePairing w) (n : ℕ)
    (x : BraidRep.tensorPow F n ⟶ 𝟙_ C) : ∃ q, pairWith w n q = x := by
  obtain ⟨c, hc⟩ := exists_snake_pairPower hw n
  refine ⟨c ≫ BraidRep.tensorPow F n ◁ x ≫ (ρ_ _).hom, ?_⟩
  conv_rhs => rw [← Category.id_comp x, ← hc]
  simp only [pairWith, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← leftUnitor_naturality, ← whisker_exchange_assoc]
  monoidal

end Pairing

section Rearrangements

/-- Two coupons followed by two maps and a form on their first factors. -/
theorem coupons_aux {A B P Q E G : C} (f : A ⟶ P) (h : B ⟶ Q ⊗ E) (a : P ⟶ G) (b : Q ⟶ G)
    (p : G ⊗ G ⟶ 𝟙_ C) :
    (f ⊗ₘ h) ≫ (α_ P Q E).inv ≫ (((a ⊗ₘ b) ≫ p) ⊗ₘ 𝟙 E) ≫ (λ_ E).hom =
      ((f ≫ a) ⊗ₘ (h ≫ b ▷ E)) ≫ (α_ G G E).inv ≫ p ▷ E ≫ (λ_ E).hom := by
  rw [← tensorHom_comp_tensorHom, tensorHom_id, comp_whiskerRight, ← tensorHom_id (a ⊗ₘ b),
    ← tensorHom_id b]
  simp only [Category.assoc]
  rw [associator_inv_naturality_assoc]

/-- A map followed by a form with a point. -/
theorem point_aux {A P Q G Z : C} (f : A ⟶ P) (q : 𝟙_ C ⟶ Q) (η : 𝟙_ C ⟶ Z) (a : P ⟶ G)
    (b : Q ⟶ G) (p : G ⊗ G ⟶ 𝟙_ C) :
    f ≫ (ρ_ P).inv ≫ (𝟙 P ⊗ₘ q) ≫ ((a ⊗ₘ b) ≫ p) ≫ η =
      f ≫ a ≫ ((ρ_ G).inv ≫ G ◁ (q ≫ b) ≫ p) ≫ η := by
  rw [Category.assoc, tensorHom_comp_tensorHom_assoc, Category.id_comp,
    MonoidalCategory.tensorHom_def]
  simp only [Category.assoc]
  rw [← rightUnitor_inv_naturality_assoc]

variable [BraidedCategory C]

/-- Forms on two pairs of factors, the middle factors braided. -/
theorem interleave_aux {A B A' B' G H : C} (a : A ⟶ G) (b : B ⟶ H) (a' : A' ⟶ G) (b' : B' ⟶ H)
    (p : G ⊗ G ⟶ 𝟙_ C) (r : H ⊗ H ⟶ 𝟙_ C) :
    (α_ A B (A' ⊗ B')).hom ≫
        (𝟙 A ⊗ₘ ((α_ B A' B').inv ≫ ((β_ B A').hom ⊗ₘ 𝟙 B') ≫ (α_ A' B B').hom)) ≫
        (α_ A A' (B ⊗ B')).inv ≫ (((a ⊗ₘ a') ≫ p) ⊗ₘ ((b ⊗ₘ b') ≫ r)) ≫ (λ_ (𝟙_ C)).hom =
      ((a ⊗ₘ b) ⊗ₘ (a' ⊗ₘ b')) ≫ tensorμ G H G H ≫ (p ⊗ₘ r) ≫ (λ_ (𝟙_ C)).hom := by
  rw [tensorμ_natural_assoc, ← tensorHom_comp_tensorHom]
  simp only [tensorμ, id_tensorHom, tensorHom_id, MonoidalCategory.whiskerLeft_comp,
    Category.assoc]

end Rearrangements

section Diagrams

variable [RightRigidCategory C]

/-- The row of pairs of ends `(X_j, -) (X_j, +)` of loops of colours `X_j`. -/
def loopRow : (n : ℕ) → (Fin n → C) → FreeMonoidalCategory (C × Bool)
  | 0, _ => .unit
  | n + 1, X =>
    .tensor (.tensor (.of (X 0, false)) (.of (X 0, true))) (loopRow n fun j => X j.succ)

/-- Two loops linked once: the strand `(X, +)` goes twice round `(Y, -)` before the caps. -/
def linkPair (X Y : C) : RibbonDiagramB C
    (.tensor (.tensor (.of (X, false)) (.of (X, true))) (.tensor (.of (Y, false)) (.of (Y, true))))
    .unit :=
  (RibbonDiagramB.struct (α_ _ _ _).hom).comp
    (((RibbonDiagramB.id (.of (X, false))).tensor
      ((RibbonDiagramB.struct (α_ _ _ _).inv).comp
        ((((RibbonDiagramB.crossing (.of (X, true)) (.of (Y, false))).comp
            (RibbonDiagramB.crossing (.of (Y, false)) (.of (X, true)))).tensor
          (RibbonDiagramB.id (.of (Y, true)))).comp
          (RibbonDiagramB.struct (α_ _ _ _).hom)))).comp
      ((RibbonDiagramB.struct (α_ _ _ _).inv).comp
        (((RibbonDiagramB.cap X).tensor (RibbonDiagramB.cap Y)).comp
          (RibbonDiagramB.struct (λ_ FreeMonoidalCategory.unit).hom))))

/-- The loops of the second row linked with those of the first, each with the one of the same
number. -/
def pairLinks : (n : ℕ) → (X Y : Fin n → C) →
    RibbonDiagramB C (.tensor (loopRow n X) (loopRow n Y)) .unit
  | 0, _, _ => RibbonDiagramB.struct (λ_ FreeMonoidalCategory.unit).hom
  | n + 1, X, Y =>
    (RibbonDiagramB.struct (α_ _ _ _).hom).comp
      (((RibbonDiagramB.id _).tensor
        ((RibbonDiagramB.struct (α_ _ _ _).inv).comp
          (((RibbonDiagramB.crossing (loopRow n fun j => X j.succ)
              (.tensor (.of (Y 0, false)) (.of (Y 0, true)))).tensor (RibbonDiagramB.id _)).comp
            (RibbonDiagramB.struct (α_ _ _ _).hom)))).comp
        ((RibbonDiagramB.struct (α_ _ _ _).inv).comp
          (((linkPair (X 0) (Y 0)).tensor (pairLinks n (fun j => X j.succ) fun j => Y j.succ)).comp
            (RibbonDiagramB.struct (λ_ FreeMonoidalCategory.unit).hom))))

/-- The coupon `f` on loops of colours `X` and the coupon `h` on loops of colours `Y` and the
ends `E`, with the loops linked handle by handle. -/
def pairingDiagram {n : ℕ} {X Y : Fin n → C} {A B E : FreeMonoidalCategory (C × Bool)}
    (f : RibbonDiagramB.obj A ⟶ RibbonDiagramB.obj (loopRow n X))
    (h : RibbonDiagramB.obj B ⟶ RibbonDiagramB.obj (.tensor (loopRow n Y) E)) :
    RibbonDiagramB C (.tensor A B) E :=
  ((RibbonDiagramB.coupon A (loopRow n X) f).tensor (RibbonDiagramB.coupon B _ h)).comp
    ((RibbonDiagramB.struct (α_ _ _ _).inv).comp
      (((pairLinks n X Y).tensor (RibbonDiagramB.id E)).comp
        (RibbonDiagramB.struct (λ_ E).hom)))

end Diagrams

section Values

variable [RigidCategory C]

/-- The legs of the coend on a row of pairs of ends of loops. -/
def loopLegs {F : C} (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F) : (n : ℕ) → (X : Fin n → C) →
    (RibbonDiagramB.obj (loopRow n X) ⟶ BraidRep.tensorPow F n)
  | 0, _ => 𝟙 (𝟙_ C)
  | n + 1, X => toRightCoendLeg i (X 0) ⊗ₘ loopLegs i n fun j => X j.succ

variable [BraidedCategory C] (θ : 𝟭 C ≅ 𝟭 C) {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}
  {w : F ⊗ F ⟶ 𝟙_ C}

/-- Two linked loops evaluate to the pairing on the legs. -/
theorem eval_linkPair (hw : IsLeftCoendPairing F i w) (X Y : C) :
    RibbonDiagramB.eval θ (linkPair X Y) =
      (toRightCoendLeg i X ⊗ₘ toRightCoendLeg i Y) ≫ w := by
  rw [hw.isRightCoendPairing_toRightCoendLeg.2 X Y]
  change (α_ (Xᘁ : C) X ((Yᘁ : C) ⊗ Y)).hom ≫
      (𝟙 (Xᘁ : C) ⊗ₘ ((α_ X (Yᘁ : C) Y).inv ≫
        (((β_ X (Yᘁ : C)).hom ≫ (β_ (Yᘁ : C) X).hom) ⊗ₘ 𝟙 Y) ≫ (α_ X (Yᘁ : C) Y).hom)) ≫
      (α_ (Xᘁ : C) X ((Yᘁ : C) ⊗ Y)).inv ≫ (ε_ X (Xᘁ : C) ⊗ₘ ε_ Y (Yᘁ : C)) ≫
        (λ_ (𝟙_ C)).hom = _
  rw [id_tensorHom, tensorHom_id]
  rfl

/-- The linked loops evaluate to the pairing in each slot. -/
theorem eval_pairLinks (hw : IsLeftCoendPairing F i w) : ∀ (n : ℕ) (X Y : Fin n → C),
    RibbonDiagramB.eval θ (pairLinks n X Y) = (loopLegs i n X ⊗ₘ loopLegs i n Y) ≫ pairPower w n
  | 0, _, _ => by
      change (λ_ (𝟙_ C)).hom = (𝟙 (𝟙_ C) ⊗ₘ 𝟙 (𝟙_ C)) ≫ (λ_ (𝟙_ C)).hom
      simp
  | n + 1, X, Y => by
      have ih := eval_pairLinks hw n (fun j => X j.succ) fun j => Y j.succ
      set X' : Fin n → C := fun j => X j.succ
      set Y' : Fin n → C := fun j => Y j.succ
      exact (congrArg₂ (fun a b =>
          (α_ (((X 0)ᘁ : C) ⊗ X 0) (RibbonDiagramB.obj (loopRow n X'))
              ((((Y 0)ᘁ : C) ⊗ Y 0) ⊗ RibbonDiagramB.obj (loopRow n Y'))).hom ≫
            (𝟙 (((X 0)ᘁ : C) ⊗ X 0) ⊗ₘ ((α_ _ _ (RibbonDiagramB.obj (loopRow n Y'))).inv ≫
              ((β_ (RibbonDiagramB.obj (loopRow n X')) (((Y 0)ᘁ : C) ⊗ Y 0)).hom ⊗ₘ 𝟙 _) ≫
                (α_ _ _ _).hom)) ≫
            (α_ _ _ _).inv ≫ (a ⊗ₘ b) ≫ (λ_ (𝟙_ C)).hom)
          (eval_linkPair θ hw (X 0) (Y 0)) ih).trans
        (interleave_aux (toRightCoendLeg i (X 0)) (loopLegs i n X') (toRightCoendLeg i (Y 0))
          (loopLegs i n Y') w (pairPower w n))

/-- The two coupons on the linked loops evaluate to the pairing of their legs. -/
theorem eval_pairingDiagram (hw : IsLeftCoendPairing F i w) {n : ℕ} {X Y : Fin n → C}
    {A B E : FreeMonoidalCategory (C × Bool)}
    (f : RibbonDiagramB.obj A ⟶ RibbonDiagramB.obj (loopRow n X))
    (h : RibbonDiagramB.obj B ⟶ RibbonDiagramB.obj (.tensor (loopRow n Y) E)) :
    RibbonDiagramB.eval θ (pairingDiagram f h) =
      ((f ≫ loopLegs i n X) ⊗ₘ (h ≫ loopLegs i n Y ▷ RibbonDiagramB.obj E)) ≫
        (α_ _ _ _).inv ≫ pairPower w n ▷ RibbonDiagramB.obj E ≫
          (λ_ (RibbonDiagramB.obj E)).hom := by
  change (f ⊗ₘ h) ≫
      (α_ (RibbonDiagramB.obj (loopRow n X)) (RibbonDiagramB.obj (loopRow n Y))
        (RibbonDiagramB.obj E)).inv ≫
        (RibbonDiagramB.eval θ (pairLinks n X Y) ⊗ₘ 𝟙 (RibbonDiagramB.obj E)) ≫
          (λ_ (RibbonDiagramB.obj E)).hom = _
  rw [eval_pairLinks θ hw]
  exact coupons_aux f h (loopLegs i n X) (loopLegs i n Y) (pairPower w n)

/-- If the second coupon reads as a point `q` beside the identity of its ends, the two coupons
read as the first paired with the point, beside the identity. -/
theorem eval_pairingDiagram_of_point (hw : IsLeftCoendPairing F i w) {n : ℕ} {X Y : Fin n → C}
    {A E : FreeMonoidalCategory (C × Bool)}
    (f : RibbonDiagramB.obj A ⟶ RibbonDiagramB.obj (loopRow n X))
    (h : RibbonDiagramB.obj E ⟶ RibbonDiagramB.obj (.tensor (loopRow n Y) E))
    (q : 𝟙_ C ⟶ BraidRep.tensorPow F n)
    (hq : h ≫ loopLegs i n Y ▷ RibbonDiagramB.obj E =
      (λ_ (RibbonDiagramB.obj E)).inv ≫ q ▷ RibbonDiagramB.obj E) :
    RibbonDiagramB.eval θ (pairingDiagram f h) =
      (f ≫ loopLegs i n X ≫ pairWith w n q) ▷ RibbonDiagramB.obj E ≫
        (λ_ (RibbonDiagramB.obj E)).hom := by
  rw [eval_pairingDiagram θ hw, hq, MonoidalCategory.tensorHom_def, pairWith]
  simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [associator_inv_naturality_middle_assoc]
  monoidal

/-- The coupon `f` on loops linked with a point on loops of colours `Y`, followed by a coupon
`η`: the expression of a cut at a strand of colour `P`. -/
def cutPairing {n : ℕ} {X Y : Fin n → C} {P : C}
    (f : P ⟶ RibbonDiagramB.obj (loopRow n X)) (q : 𝟙_ C ⟶ RibbonDiagramB.obj (loopRow n Y))
    (η : 𝟙_ C ⟶ P) : RibbonDiagramB C (.of (P, true)) (.of (P, true)) :=
  (RibbonDiagramB.coupon (.of (P, true)) (loopRow n X) f).comp
    ((RibbonDiagramB.struct (ρ_ _).inv).comp
      (((RibbonDiagramB.id _).tensor (RibbonDiagramB.coupon .unit (loopRow n Y) q)).comp
        ((pairLinks n X Y).comp (RibbonDiagramB.coupon .unit (.of (P, true)) η))))

/-- The value of a coupon linked with a point and followed by a coupon. -/
theorem eval_cutPairing (hw : IsLeftCoendPairing F i w) {n : ℕ} {X Y : Fin n → C} {P : C}
    (f : P ⟶ RibbonDiagramB.obj (loopRow n X)) (q : 𝟙_ C ⟶ RibbonDiagramB.obj (loopRow n Y))
    (η : 𝟙_ C ⟶ P) :
    RibbonDiagramB.eval θ (cutPairing f q η) =
      f ≫ loopLegs i n X ≫ pairWith w n (q ≫ loopLegs i n Y) ≫ η := by
  change f ≫ (ρ_ (RibbonDiagramB.obj (loopRow n X))).inv ≫
      (𝟙 (RibbonDiagramB.obj (loopRow n X)) ⊗ₘ q) ≫
        RibbonDiagramB.eval θ (pairLinks n X Y) ≫ η = _
  rw [eval_pairLinks θ hw]
  exact point_aux f q η (loopLegs i n X) (loopLegs i n Y) (pairPower w n)

variable (k : Type w) [Field k] [Preadditive C] [Linear k C]

/-- **The value of a coupon filling closed by the complementary one.**  A closed graph without
red components that is presented by the closure of a coupon linked with a point and followed by
`η` has at the projective colour `P` the value `t (f ≫ pairing with the point ≫ η)`. -/
theorem isCutValueAt_pairing (hF : IsDualCoend (𝟭 C) F i) (hw : IsLeftCoendPairing F i w)
    (Λ : 𝟙_ C ⟶ F) (t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k)
    (hI : Lyubashenko.IsNonzeroIntegral hF Λ)
    (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t)
    {n : ℕ} {X Y : Fin n → C} {P : C} (hP : isProjective C P)
    (f : P ⟶ RibbonDiagramB.obj (loopRow n X)) (q : 𝟙_ C ⟶ RibbonDiagramB.obj (loopRow n Y))
    (η : 𝟙_ C ⟶ P) (G : Diagram (Boundary.empty : Boundary C) Boundary.empty)
    (κ : Fin 0 → Fin G.graph.ribbons)
    (hG : G.IsPresentedBy (RibbonDiagramB.closure
      ((RibbonDiagramB.id (.of (P, true))).comp (cutPairing f q η)))) :
    Lyubashenko.IsCutValueAt k θ hF Λ t G κ P
      (t ⟨P, hP⟩ (f ≫ loopLegs i n X ≫ pairWith w n (q ≫ loopLegs i n Y) ≫ η)) := by
  rw [← eval_cutPairing θ hw f q η]
  refine ⟨ht, hI, hP, fun _ => cutPairing f q η, (λ_ P).hom ≫
      RibbonDiagramB.eval θ (cutPairing f q η),
    fun X => ⟨G, (Diagram.isRecolouring_zero_iff G G κ X).2 rfl, hG⟩,
    fun X => Iso.inv_hom_id_assoc (λ_ P) _, ?_⟩
  refine congrArg (t ⟨P, hP⟩) ?_
  change (λ_ P).inv ≫ 𝟙 (𝟙_ C) ▷ P ≫ (λ_ P).hom ≫ _ = _
  rw [MonoidalCategory.id_whiskerRight, Category.id_comp]
  exact Iso.inv_hom_id_assoc (λ_ P) _

end Values

end DGGPR.StateSpace

end
