/-
Rows of two ends of strands on a sphere.
-/
import Canon.BraidRep.Basic
import Canon.Lemmas.DefectTQFT.RTDefect.StrandTurns

/-!
# Two ends on a sphere

A morphism between the objects of two strands is a row of two ends.  Braids of the two ends that
keep them are even powers of a crossing, and two crossings are a full turn back of both.  So a braid
with turns that fit does not change the row.

## Main results

* `DefectTQFT.RTDefect.pairRow_turned`: rows that braids with turns do not change.
* `DefectTQFT.RTDefect.eq_of_pairRow`: the rows of all ends determine a morphism.
-/

open CategoryTheory MonoidalCategory TensorCat BraidRep Braid

noncomputable section

universe v u

namespace DefectTQFT.RTDefect

section Ribbon

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] [BraidedCategory B]
  [RightRigidCategory B] {θ : 𝟭 B ≅ 𝟭 B}

omit [BraidedCategory B] [RightRigidCategory B] in
/-- Full turns of the product with the unit. -/
theorem fullTurns_tensorUnit (a : ℤ) (X : B) :
    (fullTurns θ a (X ⊗ 𝟙_ B)).hom = (fullTurns θ a X).hom ▷ 𝟙_ B := by
  rw [← cancel_mono (ρ_ X).hom, ← comp_fullTurns, rightUnitor_naturality]

/-- A full turn of one end of a pair is a full turn of the other end. -/
theorem comp_turn_whiskerRight (hθ : IsRibbon θ) {Z X : B} (c : 𝟙_ B ⟶ Z ⊗ X) :
    c ≫ (fullTurns θ 1 Z).hom ▷ X = c ≫ Z ◁ (fullTurns θ 1 X).hom := by
  obtain ⟨g, rfl⟩ := (tensorLeftHomEquiv (𝟙_ B) Z (Zᘁ : B) X).surjective c
  have h : η_ Z Zᘁ ≫ Z ◁ (fullTurns θ 1 (Zᘁ : B)).hom =
      η_ Z Zᘁ ≫ (fullTurns θ 1 Z).hom ▷ (Zᘁ : B) := by
    rw [fullTurns_one, fullTurns_one]
    exact (congrArg (fun f => η_ Z Zᘁ ≫ Z ◁ f) (hθ.2 Z).symm).trans
      (coevaluation_comp_rightAdjointMate (θ.hom.app Z))
  change ((λ_ _).inv ≫ η_ _ _ ▷ _ ≫ (α_ _ _ _).hom ≫ _ ◁ g) ≫ _ =
    ((λ_ _).inv ≫ η_ _ _ ▷ _ ≫ (α_ _ _ _).hom ≫ _ ◁ g) ≫ _
  simp only [Category.assoc]
  rw [whisker_exchange, ← MonoidalCategory.whiskerLeft_comp, comp_fullTurns, fullTurns_tensorUnit,
    MonoidalCategory.whiskerLeft_comp, ← associator_naturality_left_assoc,
    ← associator_naturality_middle_assoc, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, h]

/-- Full turns of one end of a pair are full turns of the other end. -/
theorem comp_fullTurns_whiskerRight (hθ : IsRibbon θ) {Z X : B} (c : 𝟙_ B ⟶ Z ⊗ X) (n : ℤ) :
    c ≫ (fullTurns θ n Z).hom ▷ X = c ≫ Z ◁ (fullTurns θ n X).hom := by
  have key (n : ℕ) (c : 𝟙_ B ⟶ Z ⊗ X) :
      c ≫ (fullTurns θ n Z).hom ▷ X = c ≫ Z ◁ (fullTurns θ n X).hom := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, fullTurns_add, fullTurns_add, Iso.trans_hom, Iso.trans_hom,
        comp_whiskerRight, reassoc_of% ih, whisker_exchange,
        reassoc_of% comp_turn_whiskerRight hθ c, ← MonoidalCategory.whiskerLeft_comp,
        comp_fullTurns]
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · exact key m c
  · have h := key m (c ≫ (fullTurns θ (-m) Z).hom ▷ X)
    rw [fullTurns_neg, Iso.symm_hom, Category.assoc, inv_hom_whiskerRight, Category.comp_id] at h
    rw [fullTurns_neg, fullTurns_neg, Iso.symm_hom, Iso.symm_hom]
    nth_rw 2 [h]
    simp

end Ribbon

section Row

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] (θ : 𝟭 B ≅ 𝟭 B)

/-- Full turns of both ends of a pair. -/
def bothTurns (n : ℤ) (Z : B) : Z ⊗ Z ⟶ Z ⊗ Z :=
  (fullTurns θ n Z).hom ▷ Z ≫ Z ◁ (fullTurns θ n Z).hom

theorem bothTurns_zero (Z : B) : bothTurns θ 0 Z = 𝟙 _ := by
  simp [bothTurns]

theorem bothTurns_add (m n : ℤ) (Z : B) :
    bothTurns θ (m + n) Z = bothTurns θ m Z ≫ bothTurns θ n Z := by
  rw [bothTurns, bothTurns, bothTurns, Category.assoc, whisker_exchange_assoc, fullTurns_add,
    Iso.trans_hom, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- A pair of ends as a row. -/
def pairRow {Z : B} (h : 𝟙_ B ⟶ Z ⊗ Z) : 𝟙_ B ⟶ tensorPow Z 2 :=
  h ≫ Z ◁ (ρ_ Z).inv

theorem pairRow_injective {Z : B} : Function.Injective (pairRow (Z := Z)) :=
  fun _ _ h => (cancel_mono (Z ◁ (ρ_ Z).inv)).1 h

variable [BraidedCategory B]

/-- The action of a braid on a row. -/
def braidRow (Z : B) (n : ℕ) (β : BraidGroup n) : tensorPow Z n ⟶ tensorPow Z n :=
  (rep Z n β).hom

theorem braidRow_mul (Z : B) (n : ℕ) (β γ : BraidGroup n) :
    braidRow Z n (β * γ) = braidRow Z n γ ≫ braidRow Z n β :=
  congrArg (fun f : Aut (tensorPow Z n) => f.hom) (map_mul (rep Z n) β γ)

theorem braidRow_one (Z : B) (n : ℕ) : braidRow Z n 1 = 𝟙 _ :=
  congrArg (fun f : Aut (tensorPow Z n) => f.hom) (map_one (rep Z n))

theorem braidRow_σ (Z : B) : braidRow Z 2 (BraidGroup.σ (n := 2) (0 : Fin 1)) =
    (braidFirst Z (𝟙_ B)).hom :=
  congrArg (fun f : Aut (tensorPow Z 2) => f.hom)
    (BraidGroup.lift_σ (n := 2) (gen Z 1) (gen_comm Z 1) (gen_braid Z 1) (0 : Fin 1))

/-- A crossing of the ends of a pair. -/
theorem pairRow_comp_rep_σ {Z : B} (h : 𝟙_ B ⟶ Z ⊗ Z) :
    pairRow h ≫ braidRow Z 2 (BraidGroup.σ (n := 2) (0 : Fin 1)) = pairRow (h ≫ (β_ Z Z).hom) := by
  have h' : (h ≫ Z ◁ (ρ_ Z).inv) ≫ (α_ Z Z (𝟙_ B)).inv ≫ (β_ Z Z).hom ▷ 𝟙_ B ≫
      (α_ Z Z (𝟙_ B)).hom = (h ≫ (β_ Z Z).hom) ≫ Z ◁ (ρ_ Z).inv := by
    simp
  exact (congrArg (pairRow h ≫ ·) ((braidRow_σ Z).trans (braidFirst_hom Z _))).trans h'

variable {θ}

/-- Two crossings of the ends of a pair are a full turn back of both. -/
theorem comp_braiding_braiding (hθ : IsTwist θ) {Z : B} (h : 𝟙_ B ⟶ Z ⊗ Z) :
    h ≫ (β_ Z Z).hom ≫ (β_ Z Z).hom = h ≫ bothTurns θ (-1) Z := by
  have h₁ : h ≫ θ.hom.app (Z ⊗ Z) = h :=
    (θ.hom.naturality h).trans ((congrArg (· ≫ h) hθ.app_unit).trans (Category.id_comp h))
  have h₂ : h ≫ (β_ Z Z).hom ≫ (β_ Z Z).hom ≫ bothTurns θ 1 Z = h := by
    rw [hθ, MonoidalCategory.tensorHom_def] at h₁
    rw [bothTurns, fullTurns_one]
    exact h₁
  conv_rhs => rw [← h₂]
  rw [Category.assoc, Category.assoc, Category.assoc, ← bothTurns_add, add_neg_cancel,
    bothTurns_zero, Category.comp_id]

/-- Crossings of the ends of a pair are full turns back of both. -/
theorem pairRow_comp_braidRow (hθ : IsTwist θ) {Z : B} (h : 𝟙_ B ⟶ Z ⊗ Z) (n : ℤ) :
    pairRow h ≫ braidRow Z 2 ((BraidGroup.σ (n := 2) (0 : Fin 1) ^ 2) ^ n) =
      pairRow (h ≫ bothTurns θ (-n) Z) := by
  have assoc {X : B} (f : X ⟶ tensorPow Z 2) (β γ : BraidGroup 2) :
      f ≫ braidRow Z 2 (β * γ) = (f ≫ braidRow Z 2 γ) ≫ braidRow Z 2 β :=
    (congrArg (f ≫ ·) (braidRow_mul Z 2 β γ)).trans (Category.assoc _ _ _).symm
  let b : BraidGroup 2 := BraidGroup.σ (n := 2) (0 : Fin 1) ^ 2
  have step (h : 𝟙_ B ⟶ Z ⊗ Z) : pairRow h ≫ braidRow Z 2 b = pairRow (h ≫ bothTurns θ (-1) Z) := by
    refine (congrArg (fun β => pairRow h ≫ braidRow Z 2 β) (sq _)).trans ((assoc _ _ _).trans ?_)
    rw [pairRow_comp_rep_σ, pairRow_comp_rep_σ, Category.assoc, comp_braiding_braiding hθ]
  have key (n : ℕ) (h : 𝟙_ B ⟶ Z ⊗ Z) :
      pairRow h ≫ braidRow Z 2 (b ^ n) = pairRow (h ≫ bothTurns θ (-n) Z) := by
    induction n generalizing h with
    | zero =>
      rw [pow_zero, braidRow_one, Nat.cast_zero, neg_zero, bothTurns_zero, Category.comp_id,
        Category.comp_id]
    | succ n ih =>
      refine (congrArg (fun β => pairRow h ≫ braidRow Z 2 β) (pow_succ b n)).trans
        ((assoc _ _ _).trans ?_)
      rw [step, ih, Category.assoc, ← bothTurns_add, Nat.cast_succ, neg_add_rev]
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [zpow_natCast]
    exact key m h
  · have h' := key m (h ≫ bothTurns θ m Z)
    rw [Category.assoc, ← bothTurns_add, add_neg_cancel, bothTurns_zero, Category.comp_id] at h'
    rw [← h', neg_neg, zpow_neg, zpow_natCast]
    refine (assoc _ _ _).symm.trans ?_
    rw [inv_mul_cancel, braidRow_one, Category.comp_id]

end Row

section Ends

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] {Z : B}

/-- A morphism with an upper end, whose lower end is bent up. -/
theorem bend_eq_pairRow {X Y : B} (c : 𝟙_ B ⟶ Z ⊗ X) (g : X ⟶ Y) (z : Y ⟶ Z) :
    (λ_ (𝟙_ B)).inv ≫ c ▷ 𝟙_ B ≫ (α_ _ _ _).hom ≫ Z ◁ (g ▷ 𝟙_ B ≫ (z ⊗ₘ 𝟙 (𝟙_ B))) =
      pairRow (c ≫ Z ◁ (g ≫ z)) := by
  change _ = (c ≫ Z ◁ (g ≫ z)) ≫ Z ◁ (ρ_ Z).inv
  rw [tensorHom_id, ← comp_whiskerRight]
  simp [unitors_inv_equal]

variable [BraidedCategory B]

/-- Objects whose exchange gives a sign. -/
theorem braidRow_σ_eq_neg [Preadditive B] [MonoidalPreadditive B] (h : (β_ Z Z).hom = -𝟙 _) :
    braidRow Z 2 (BraidGroup.σ (n := 2) (0 : Fin 1)) = -𝟙 _ := by
  have e : (-𝟙 (Z ⊗ Z)) ▷ 𝟙_ B = -𝟙 (Z ⊗ Z) ▷ 𝟙_ B := (tensorRight (𝟙_ B)).map_neg
  have h' : (α_ Z Z (𝟙_ B)).inv ≫ (β_ Z Z).hom ▷ 𝟙_ B ≫ (α_ Z Z (𝟙_ B)).hom = -𝟙 _ := by
    rw [h, e]
    simp
  exact (braidRow_σ Z).trans ((braidFirst_hom Z _).trans h')

variable [RightRigidCategory B] {X Y : B} {θ : 𝟭 B ≅ 𝟭 B}

/-- A braid with turns does not change a pair whose morphism carries the turns of one end to those
of the other. -/
theorem pairRow_turned (hθ : IsRibbon θ) {g : X ⟶ Y} {ρ : X ≅ X} {ρ' : Y ≅ Y} {n : ℤ}
    (h : g ≫ ρ'.hom = ρ.hom ≫ g ≫ (fullTurns θ (2 * n) Y).hom) (c : 𝟙_ B ⟶ Z ⊗ X) (z : Y ⟶ Z) :
    pairRow (c ≫ Z ◁ (ρ.inv ≫ g ≫ ρ'.hom ≫ z)) ≫
        braidRow Z 2 ((BraidGroup.σ (n := 2) (0 : Fin 1) ^ 2) ^ n) =
      pairRow (c ≫ Z ◁ (g ≫ z)) := by
  rw [pairRow_comp_braidRow hθ.1]
  congr 1
  have h₁ : ρ.inv ≫ g ≫ ρ'.hom ≫ z = g ≫ z ≫ (fullTurns θ (2 * n) Z).hom := by
    rw [reassoc_of% h, Iso.inv_hom_id_assoc, comp_fullTurns]
  rw [h₁, bothTurns, Category.assoc, whisker_exchange_assoc,
    reassoc_of% comp_fullTurns_whiskerRight hθ c, ← MonoidalCategory.whiskerLeft_comp,
    ← MonoidalCategory.whiskerLeft_comp]
  refine congrArg (fun u => c ≫ Z ◁ u) ?_
  have h₂ : (fullTurns θ (2 * n) Z).hom ≫ (fullTurns θ (-n) Z).hom ≫ (fullTurns θ (-n) Z).hom =
      𝟙 Z := by
    rw [← Iso.trans_hom, ← Iso.trans_hom, ← fullTurns_add, ← fullTurns_add,
      show 2 * n + (-n + -n) = 0 by ring, fullTurns_zero]
    rfl
  rw [← comp_fullTurns, Category.assoc, Category.assoc, Category.assoc, h₂, Category.comp_id]

open Limits in
/-- The rows of all ends determine a morphism. -/
theorem eq_of_pairRow [Preadditive B] [HasBinaryBiproducts B] {u w : X ⟶ Y}
    (h : ∀ (Z : B) (c : 𝟙_ B ⟶ Z ⊗ X) (z : Y ⟶ Z),
      pairRow (c ≫ Z ◁ (u ≫ z)) = pairRow (c ≫ Z ◁ (w ≫ z))) : u = w := by
  let _ : ExactPairing (Xᘁ : B) X := BraidedCategory.exactPairing_swap X Xᘁ
  have h := congrArg (· ≫ (biprod.fst ▷ _ ≫ (Xᘁ : B) ◁ biprod.snd)) (pairRow_injective
    (h ((Xᘁ : B) ⊞ Y) (η_ (Xᘁ : B) X ≫ biprod.inl ▷ X) biprod.inr))
  have key (u : X ⟶ Y) : ((η_ (Xᘁ : B) X ≫ biprod.inl ▷ X) ≫
      ((Xᘁ : B) ⊞ Y) ◁ (u ≫ (biprod.inr : Y ⟶ (Xᘁ : B) ⊞ Y))) ≫
        (biprod.fst ▷ _ ≫ (Xᘁ : B) ◁ biprod.snd) = η_ (Xᘁ : B) X ≫ (Xᘁ : B) ◁ u := by
    rw [Category.assoc, Category.assoc, whisker_exchange_assoc, ← comp_whiskerRight_assoc,
      biprod.inl_fst, id_whiskerRight, Category.id_comp, ← MonoidalCategory.whiskerLeft_comp,
      Category.assoc, biprod.inr_snd, Category.comp_id]
  have h := (key u).symm.trans (h.trans (key w))
  have h' (u : X ⟶ Y) : tensorLeftHomEquiv (𝟙_ B) (Xᘁ : B) X Y ((ρ_ X).hom ≫ u) =
      η_ (Xᘁ : B) X ≫ (Xᘁ : B) ◁ u := by
    simp [tensorLeftHomEquiv, ← unitors_equal]
  exact (cancel_epi _).1 ((tensorLeftHomEquiv (𝟙_ B) (Xᘁ : B) X Y).injective
    ((h' u).trans (h.trans (h' w).symm)))

open Limits in
/-- If full turns of one end and crossings of the two ends together change no row of an object, the
turns are twice as many as the pairs of crossings. -/
theorem fullTurns_eq_of_pairRow [Preadditive B] [HasBinaryBiproducts B] (hθ : IsRibbon θ) {a n : ℤ}
    (h : ∀ (Z : B) (c : 𝟙_ B ⟶ Z ⊗ X) (z : X ⟶ Z),
      pairRow (c ≫ Z ◁ ((fullTurns θ a X).hom ≫ z)) ≫
          braidRow Z 2 ((BraidGroup.σ (n := 2) (0 : Fin 1) ^ 2) ^ n) = pairRow (c ≫ Z ◁ z)) :
    fullTurns θ a X = fullTurns θ (2 * n) X := by
  refine CategoryTheory.Iso.ext (eq_of_pairRow fun Z c z => ?_)
  have h' := pairRow_turned hθ (g := 𝟙 X) (ρ := CategoryTheory.Iso.refl X)
    (ρ' := fullTurns θ (2 * n) X) (n := n) (by simp) c z
  simp only [CategoryTheory.Iso.refl_inv, Category.id_comp] at h'
  have : IsIso (braidRow Z 2 ((BraidGroup.σ (n := 2) (0 : Fin 1) ^ 2) ^ n)) :=
    CategoryTheory.Iso.isIso_hom (rep Z 2 _)
  exact (cancel_mono _).1 ((h Z c z).trans h'.symm)

end Ends

end DefectTQFT.RTDefect
