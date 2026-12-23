/-
One arc passes to the front of a plat.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.CarriedBraids
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.LeafRows

/-!
# An arc at the front of a plat

An arc at the left of two bands and of a plat, which passes the first band over, the second and
the bands of the plat under, and then goes to its place among the leaves, is the first two bands
of a pure braid of all of them: twists of its first leg come from those at its place.

## Main results

* `FiniteTypeFoundations.LinkedRings.exists_leafFront`: the arc at the front.
-/

open CategoryTheory MonoidalCategory Braid

universe v u

noncomputable section

namespace FiniteTypeFoundations.LinkedRings

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable {s s' : C}

/-- The passage of an arc to its place, on the legs. -/
def insLegs (s s' : C) {n : ℕ} (i : Fin (n + 1)) :
    s ⊗ (s' ⊗ prodList (legsList s s' n)) ⟶ prodList (legsList s s' (n + 1)) :=
  (α_ s s' _).inv ≫ (s ⊗ s') ◁ (legsIso s s' n).hom ≫ insArc s s' i ≫
    (legsIso s s' (n + 1)).inv

/-- The passage of an arc is a word of crossings. -/
theorem exists_insWord : ∀ {n : ℕ} (i : Fin (n + 1)), ∃ w,
    crossTo w (s :: s' :: legsList s s' n) = ⟨legsList s s' (n + 1), insLegs s s' i⟩ ∧
      ∀ {β : Type} (a b : β) (l : List β), l.length = 2 * n →
        (permuteBy w (a :: b :: l))[2 * (i : ℕ)]? = some a
  | n, ⟨0, h⟩ => by
    refine ⟨[], Sigma.ext rfl (heq_of_eq ?_), fun a b l _ => rfl⟩
    show 𝟙 (s ⊗ (s' ⊗ prodList (legsList s s' n))) = (α_ s s' _).inv ≫
      (s ⊗ s') ◁ (legsIso s s' n).hom ≫ insArc s s' (⟨0, h⟩ : Fin (n + 1)) ≫
        ((α_ s s' (arcsObj s s' n)).hom ≫ s ◁ s' ◁ (legsIso s s' n).inv)
    rw [show insArc s s' (⟨0, h⟩ : Fin (n + 1)) = 𝟙 ((s ⊗ s') ⊗ arcsObj s s' n) by
      cases n <;> rfl]
    symm
    calc _ = 𝟙 _ ⊗≫ (s ⊗ s') ◁ ((legsIso s s' n).hom ≫ (legsIso s s' n).inv) ⊗≫ 𝟙 _ := by
          monoidal
      _ = _ := by rw [Iso.hom_inv_id]; monoidal
  | n + 1, ⟨i + 1, h⟩ => by
    have hi' : i < n + 1 := by omega
    obtain ⟨w, hw, hperm⟩ := exists_insWord (⟨i, hi'⟩ : Fin (n + 1))
    refine ⟨blockWord false 2 2 ++ shiftBy 2 w, ?_, fun a b l hl => ?_⟩
    · refine (crossTo_trans (crossTo_pairBlock false s s' [s, s'] (legsList s s' n))
        ((crossTo_shiftBy [s, s'] w (s :: s' :: legsList s s' n)).trans
          (congrArg (preTo [s, s']) hw))).trans (Sigma.ext rfl (heq_of_eq ?_))
      obtain ⟨J, hJ⟩ : ∃ J : (s ⊗ s') ⊗ arcsObj s s' n ⟶ arcsObj s s' (n + 1),
          J = insArc s s' (⟨i, hi'⟩ : Fin (n + 1)) := ⟨_, rfl⟩
      obtain ⟨K, hK⟩ : ∃ K : arcsObj s s' (n + 1) ⟶ prodList (legsList s s' (n + 1)),
          K = (legsIso s s' (n + 1)).inv := ⟨_, rfl⟩
      obtain ⟨H, hH⟩ : ∃ H : prodList (legsList s s' n) ⟶ arcsObj s s' n,
          H = (legsIso s s' n).hom := ⟨_, rfl⟩
      have hins : insLegs s s' (⟨i, hi'⟩ : Fin (n + 1)) =
          (α_ s s' _).inv ≫ (s ⊗ s') ◁ H ≫ J ≫ K := by subst hJ hK hH; rfl
      rw [hins]
      show (s ◁ s' ◁ (s ◁ (s' ◁ (λ_ _).inv ≫ (α_ s' _ _).inv) ≫ (α_ s _ _).inv) ≫
          (α_ s s' _).inv ≫ (α_ (s ⊗ s') (s ⊗ (s' ⊗ 𝟙_ C)) _).inv ≫
          (β_ (s ⊗ (s' ⊗ 𝟙_ C)) (s ⊗ s')).inv ▷ prodList (legsList s s' n) ≫
          (α_ (s ⊗ (s' ⊗ 𝟙_ C)) (s ⊗ s') _).hom ≫ (s ⊗ (s' ⊗ 𝟙_ C)) ◁ (α_ s s' _).hom ≫
            ((α_ s _ _).hom ≫ s ◁ ((α_ s' _ _).hom ≫ s' ◁ (λ_ _).hom))) ≫
        ((s ◁ (s' ◁ (λ_ _).inv ≫ (α_ s' _ _).inv) ≫ (α_ s _ _).inv) ≫
          (s ⊗ (s' ⊗ 𝟙_ C)) ◁ ((α_ s s' _).inv ≫ (s ⊗ s') ◁ H ≫ J ≫ K) ≫
            ((α_ s _ _).hom ≫ s ◁ ((α_ s' _ _).hom ≫ s' ◁ (λ_ _).hom))) =
        (α_ s s' _).inv ≫ (s ⊗ s') ◁ (s ◁ s' ◁ (legsIso s s' n).hom ≫ (α_ s s' _).inv) ≫
          ((α_ _ _ _).inv ≫ (β_ (s ⊗ s') (s ⊗ s')).inv ▷ arcsObj s s' n ≫ (α_ _ _ _).hom ≫
            (s ⊗ s') ◁ insArc s s' (⟨i, hi'⟩ : Fin (n + 1))) ≫
          ((α_ s s' (arcsObj s s' (n + 1))).hom ≫ s ◁ s' ◁ (legsIso s s' (n + 1)).inv)
      rw [← hJ, ← hK, ← hH]
      have hb : (β_ (s ⊗ (s' ⊗ 𝟙_ C)) (s ⊗ s')).inv =
          (s ⊗ s') ◁ (s ◁ (ρ_ s').hom) ≫ (β_ (s ⊗ s') (s ⊗ s')).inv ≫
            (s ◁ (ρ_ s').inv) ▷ (s ⊗ s') := by
        rw [← BraidedCategory.braiding_inv_naturality_right, ← Category.assoc,
          ← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp]
        simp
      rw [hb]
      calc _ = 𝟙 _ ⊗≫ ((β_ (s ⊗ s') (s ⊗ s')).inv ▷ prodList (legsList s s' n) ≫
            ((s ⊗ s') ⊗ (s ⊗ s')) ◁ H) ⊗≫ (s ⊗ s') ◁ J ⊗≫ (s ⊗ s') ◁ K ⊗≫ 𝟙 _ := by monoidal
        _ = _ := by rw [← whisker_exchange]; monoidal
    · match l, hl with
      | c :: d :: l, hl =>
        rw [permuteBy_append,
          show permuteBy (blockWord false 2 2) (a :: b :: c :: d :: l) = c :: d :: a :: b :: l from
            permuteBy_blockWord false [a, b] [c, d] l,
          show c :: d :: a :: b :: l = [c, d] ++ a :: b :: l from rfl,
          show shiftBy 2 w = shiftBy [c, d].length w from rfl, permuteBy_shiftBy,
          show 2 * ((⟨i + 1, h⟩ : Fin (n + 1 + 1)) : ℕ) = 2 * i + 1 + 1 by simp; omega]
        simpa using hperm a b l (by simp at hl; omega)
      | [], hl => simp at hl
      | [_], hl => simp at hl; omega

/-- **The arc at the front**: with the passes it is the first two bands of a braid. -/
theorem exists_leafFront (D E : C) {L : List C} {n N : ℕ}
    (hN : (L ++ legsList s s' (n + 1)).length = N) (i : Fin (n + 1)) :
    ∃ φ : ↥(PureBraidGroup N) →*
        ↥(PureBraidGroup ((D :: E :: (L ++ legsList s s' n)).length + 2)),
      (∀ x, PureBraid.IsTwistAt (L.length + 2 * (i : ℕ)) x → PureBraid.IsTwistAt 0 (φ x)) ∧
      ∀ x (κ : Fin (n + 1) → (s ⊗ s' ⟶ 𝟙_ C)),
        (α_ _ _ _).inv ≫ passLeaf s s' D E ▷ (prodList L ⊗ arcsObj s s' n) ≫ (α_ _ _ _).hom ≫
          (D ⊗ E) ◁ ((α_ _ _ _).inv ≫ (β_ (prodList L) (s ⊗ s')).inv ▷ arcsObj s s' n ≫
            (α_ _ _ _).hom ≫ prodList L ◁ (insArc s s' i ≫ (legsIso s s' (n + 1)).inv) ≫
              (appendIso L (legsList s s' (n + 1))).hom ≫ braidMap _ hN x ≫
              (appendIso L (legsList s s' (n + 1))).inv ≫
              prodList L ◁ ((legsIso s s' (n + 1)).hom ≫ capsList κ) ≫ (ρ_ _).hom) =
        (s ⊗ s') ◁ ((D ⊗ E) ◁ (prodList L ◁ (legsIso s s' n).inv ≫
            (appendIso L (legsList s s' n)).hom) ≫ (α_ D E _).hom) ≫
          (α_ s s' _).hom ≫ braidMap (s :: s' :: D :: E :: (L ++ legsList s s' n)) rfl (φ x) ≫
            (α_ s s' _).inv ≫
          (κ i ▷ prodList (D :: E :: (L ++ legsList s s' n)) ≫ (λ_ _).hom ≫ (α_ D E _).inv ≫
            (D ⊗ E) ◁ ((appendIso L (legsList s s' n)).inv ≫ prodList L ◁
              ((legsIso s s' n).hom ≫ capsList fun j => κ (i.succAbove j)) ≫ (ρ_ _).hom)) := by
  subst hN
  let M := D :: E :: (L ++ legsList s s' n)
  obtain ⟨wi, hwi, hperm⟩ := exists_insWord (s := s) (s' := s') i
  let w := blockWord true 2 [D].length ++ shiftBy [D].length (blockWord false 2 [E].length ++
    shiftBy [E].length (blockWord false 2 L.length ++ shiftBy L.length wi))
  have h₃ := crossTo_trans (crossTo_pairBlock false s s' L (legsList s s' n))
    ((crossTo_shiftBy L wi (s :: s' :: legsList s s' n)).trans (congrArg (preTo L) hwi))
  have h₂ := crossTo_trans (crossTo_pairBlock false s s' [E] (L ++ legsList s s' n))
    ((crossTo_shiftBy [E] _ _).trans (congrArg (preTo [E]) h₃))
  have h₁ : crossTo w (s :: s' :: M) = _ :=
    crossTo_trans (crossTo_pairBlock true s s' [D] (E :: (L ++ legsList s s' n)))
      ((crossTo_shiftBy [D] _ _).trans (congrArg (preTo [D]) h₂))
  -- the crossings of the passes
  let P := prodList L
  let Y := prodList (L ++ legsList s s' n)
  let Y' := prodList (L ++ legsList s s' (n + 1))
  obtain ⟨kw, hkw⟩ : ∃ kw : s ⊗ (s' ⊗ (D ⊗ (E ⊗ Y))) ⟶ D ⊗ (E ⊗ Y'), kw =
      𝟙 _ ⊗≫ passLeaf s s' D E ▷ Y ⊗≫
        (D ⊗ E) ◁ (s ⊗ s') ◁ (appendIso L (legsList s s' n)).inv ⊗≫
        (D ⊗ E) ◁ ((β_ P (s ⊗ s')).inv ▷ prodList (legsList s s' n)) ⊗≫
        (D ⊗ E) ◁ (P ◁ insLegs s s' i) ⊗≫
        (D ⊗ E) ◁ (appendIso L (legsList s s' (n + 1))).hom ⊗≫ 𝟙 (D ⊗ (E ⊗ Y')) := ⟨_, rfl⟩
  have hw : crossTo w (s :: s' :: M) = ⟨D :: E :: (L ++ legsList s s' (n + 1)), kw⟩ := by
    refine h₁.trans (Sigma.ext rfl (heq_of_eq ?_))
    show (s ◁ s' ◁ (D ◁ (λ_ (E ⊗ Y)).inv ≫ (α_ D (𝟙_ C) _).inv) ≫ (α_ s s' _).inv ≫
        (α_ (s ⊗ s') (D ⊗ 𝟙_ C) _).inv ≫ (β_ (s ⊗ s') (D ⊗ 𝟙_ C)).hom ▷ (E ⊗ Y) ≫
        (α_ (D ⊗ 𝟙_ C) (s ⊗ s') _).hom ≫ (D ⊗ 𝟙_ C) ◁ (α_ s s' (E ⊗ Y)).hom ≫
          ((α_ D (𝟙_ C) _).hom ≫ D ◁ (λ_ _).hom)) ≫
      ((D ◁ (λ_ _).inv ≫ (α_ D (𝟙_ C) _).inv) ≫ (D ⊗ 𝟙_ C) ◁
        ((s ◁ s' ◁ (E ◁ (λ_ Y).inv ≫ (α_ E (𝟙_ C) _).inv) ≫ (α_ s s' _).inv ≫
          (α_ (s ⊗ s') (E ⊗ 𝟙_ C) _).inv ≫ (β_ (E ⊗ 𝟙_ C) (s ⊗ s')).inv ▷ Y ≫
          (α_ (E ⊗ 𝟙_ C) (s ⊗ s') _).hom ≫ (E ⊗ 𝟙_ C) ◁ (α_ s s' Y).hom ≫
            ((α_ E (𝟙_ C) _).hom ≫ E ◁ (λ_ _).hom)) ≫
        ((E ◁ (λ_ _).inv ≫ (α_ E (𝟙_ C) _).inv) ≫ (E ⊗ 𝟙_ C) ◁
          ((s ◁ s' ◁ (appendIso L (legsList s s' n)).inv ≫ (α_ s s' _).inv ≫
            (α_ (s ⊗ s') P _).inv ≫ (β_ P (s ⊗ s')).inv ▷ prodList (legsList s s' n) ≫
            (α_ P (s ⊗ s') _).hom ≫ P ◁ (α_ s s' _).hom ≫
              (appendIso L (s :: s' :: legsList s s' n)).hom) ≫
          ((appendIso L (s :: s' :: legsList s s' n)).inv ≫ P ◁ insLegs s s' i ≫
            (appendIso L (legsList s s' (n + 1))).hom)) ≫
          ((α_ E (𝟙_ C) _).hom ≫ E ◁ (λ_ _).hom))) ≫
        ((α_ D (𝟙_ C) _).hom ≫ D ◁ (λ_ _).hom)) = kw
    simp only [Category.assoc]
    have hcancel : ∀ {X Z : C} (f : X ⟶ prodList L ⊗ prodList (s :: s' :: legsList s s' n))
        (g : prodList L ⊗ prodList (s :: s' :: legsList s s' n) ⟶ Z),
        (f ≫ (appendIso L (s :: s' :: legsList s s' n)).hom) ≫
          (appendIso L (s :: s' :: legsList s s' n)).inv ≫ g = f ≫ g := fun f g => by simp
    erw [hcancel]
    rw [hkw, BraidedCategory.braiding_tensor_right_hom, BraidedCategory.braiding_tensor_left_inv,
      braiding_tensorUnit_right, braiding_inv_tensorUnit_left]
    simp only [passLeaf, P, Y, Y']
    monoidal
  let N' := (L ++ legsList s s' (n + 1)).length
  suffices hk : ∀ (k : ℕ) (hk : (s :: s' :: M).length = k),
      ∃ φ : ↥(PureBraidGroup N') →* ↥(PureBraidGroup k),
      (∀ x, PureBraid.IsTwistAt (L.length + 2 * (i : ℕ)) x → PureBraid.IsTwistAt 0 (φ x)) ∧
      ∀ x, braidMap (s :: s' :: M) hk (φ x) ≫ kw =
        kw ≫ D ◁ E ◁ braidMap (L ++ legsList s s' (n + 1)) rfl x by
    obtain ⟨φ, hφ, hφ'⟩ := hk (M.length + 2) rfl
    refine ⟨φ, hφ, fun x κ => ?_⟩
    obtain ⟨ρx, hρx⟩ : ∃ ρx : Y' ⟶ Y', ρx = braidMap (L ++ legsList s s' (n + 1)) rfl x :=
      ⟨_, rfl⟩
    obtain ⟨ρφ, hρφ⟩ : ∃ ρφ : s ⊗ (s' ⊗ (D ⊗ (E ⊗ Y))) ⟶ s ⊗ (s' ⊗ (D ⊗ (E ⊗ Y))),
        ρφ = braidMap (s :: s' :: M) rfl (φ x) := ⟨_, rfl⟩
    have hc : ρφ ≫ kw = kw ≫ D ◁ E ◁ ρx := by subst hρx hρφ; exact hφ' x
    obtain ⟨K₂, hK₂⟩ : ∃ K₂, K₂ = capsList fun j => κ (i.succAbove j) := ⟨_, rfl⟩
    obtain ⟨H, hH⟩ : ∃ H, H = (legsIso s s' n).hom := ⟨_, rfl⟩
    obtain ⟨H', hH'⟩ : ∃ H', H' = (legsIso s s' n).inv := ⟨_, rfl⟩
    have hins : insLegs s s' i ≫ (legsIso s s' (n + 1)).hom ≫ capsList κ =
        (α_ s s' _).inv ≫ (s ⊗ s') ◁ H ≫ (κ i ⊗ₘ K₂) ≫ (λ_ (𝟙_ C)).hom := by
      simp only [insLegs, Category.assoc, Iso.inv_hom_id_assoc, insArc_capsList, hH, hK₂]
    rw [← hK₂, ← hH, ← hH', ← hρx, ← hρφ]
    show _ = (s ⊗ s') ◁ ((D ⊗ E) ◁ (P ◁ H' ≫ (appendIso L (legsList s s' n)).hom) ≫
      (α_ D E Y).hom) ≫ (α_ s s' _).hom ≫ ρφ ≫ (α_ s s' _).inv ≫
      (κ i ▷ (D ⊗ (E ⊗ Y)) ≫ (λ_ (D ⊗ (E ⊗ Y))).hom ≫ (α_ D E Y).inv ≫
        (D ⊗ E) ◁ ((appendIso L (legsList s s' n)).inv ≫ P ◁ (H ≫ K₂) ≫ (ρ_ P).hom))
    -- the passes with the caps
    have hβ : (β_ P (s ⊗ s')).inv ≫ P ◁ κ i = κ i ▷ P ≫ (λ_ P).hom ≫ (ρ_ P).inv := by
      rw [← BraidedCategory.braiding_inv_naturality_left, braiding_inv_tensorUnit_right]
    have hpass : passLeaf s s' D E ≫ (D ⊗ E) ◁ κ i = κ i ▷ (D ⊗ E) ⊗≫ 𝟙 _ := by
      have hE : (β_ E (s ⊗ s')).inv ≫ E ◁ κ i = κ i ▷ E ≫ (λ_ E).hom ≫ (ρ_ E).inv := by
        rw [← BraidedCategory.braiding_inv_naturality_left, braiding_inv_tensorUnit_right]
      have hD : (β_ (s ⊗ s') D).hom ≫ D ◁ κ i = κ i ▷ D ≫ (λ_ D).hom ≫ (ρ_ D).inv := by
        rw [← BraidedCategory.braiding_naturality_left, braiding_tensorUnit_left]
      calc _ = 𝟙 _ ⊗≫ (β_ (s ⊗ s') D).hom ▷ E ⊗≫ D ◁ ((β_ E (s ⊗ s')).inv ≫ E ◁ κ i) ⊗≫
            𝟙 _ := by simp only [passLeaf]; monoidal
        _ = 𝟙 _ ⊗≫ ((β_ (s ⊗ s') D).hom ≫ D ◁ κ i) ▷ E ⊗≫ 𝟙 _ := by rw [hE]; monoidal
        _ = _ := by rw [hD]; monoidal
    have hend : kw ≫ (α_ D E Y').inv ≫ (D ⊗ E) ◁ ((appendIso L (legsList s s' (n + 1))).inv ≫
          P ◁ ((legsIso s s' (n + 1)).hom ≫ capsList κ) ≫ (ρ_ P).hom) =
        (α_ s s' _).inv ≫ (κ i ▷ (D ⊗ (E ⊗ Y)) ≫ (λ_ (D ⊗ (E ⊗ Y))).hom ≫ (α_ D E Y).inv ≫
          (D ⊗ E) ◁ ((appendIso L (legsList s s' n)).inv ≫ P ◁ (H ≫ K₂) ≫ (ρ_ P).hom)) := by
      rw [hkw]
      calc _ = 𝟙 _ ⊗≫ passLeaf s s' D E ▷ Y ⊗≫
            (D ⊗ E) ◁ (s ⊗ s') ◁ (appendIso L (legsList s s' n)).inv ⊗≫
            (D ⊗ E) ◁ ((β_ P (s ⊗ s')).inv ▷ prodList (legsList s s' n)) ⊗≫
            (D ⊗ E) ◁ (P ◁ insLegs s s' i ≫
              ((appendIso L (legsList s s' (n + 1))).hom ≫
                (appendIso L (legsList s s' (n + 1))).inv) ≫
              P ◁ ((legsIso s s' (n + 1)).hom ≫ capsList κ)) ⊗≫ 𝟙 _ := by monoidal
        _ = 𝟙 _ ⊗≫ passLeaf s s' D E ▷ Y ⊗≫
            (D ⊗ E) ◁ (s ⊗ s') ◁ (appendIso L (legsList s s' n)).inv ⊗≫
            (D ⊗ E) ◁ (((β_ P (s ⊗ s')).inv ≫ P ◁ κ i) ▷ prodList (legsList s s' n)) ⊗≫
            (D ⊗ E) ◁ P ◁ (H ≫ K₂) ⊗≫ 𝟙 _ := by
          rw [Iso.hom_inv_id, Category.id_comp, ← MonoidalCategory.whiskerLeft_comp P, hins,
            MonoidalCategory.tensorHom_def (κ i) K₂]
          symm
          calc _ = 𝟙 _ ⊗≫ passLeaf s s' D E ▷ Y ⊗≫
                (D ⊗ E) ◁ (s ⊗ s') ◁ (appendIso L (legsList s s' n)).inv ⊗≫
                (D ⊗ E) ◁ ((β_ P (s ⊗ s')).inv ▷ prodList (legsList s s' n)) ⊗≫
                (D ⊗ E) ◁ P ◁ (κ i ▷ prodList (legsList s s' n) ≫ 𝟙_ C ◁ H) ⊗≫
                (D ⊗ E) ◁ P ◁ K₂ ⊗≫ 𝟙 _ := by monoidal
            _ = _ := by rw [← whisker_exchange]; monoidal
        _ = 𝟙 _ ⊗≫ passLeaf s s' D E ▷ Y ⊗≫
            (D ⊗ E) ◁ ((s ⊗ s') ◁ (appendIso L (legsList s s' n)).inv ≫
              κ i ▷ (P ⊗ prodList (legsList s s' n))) ⊗≫
            (D ⊗ E) ◁ P ◁ (H ≫ K₂) ⊗≫ 𝟙 _ := by rw [hβ]; monoidal
        _ = 𝟙 _ ⊗≫ (passLeaf s s' D E ≫ (D ⊗ E) ◁ κ i) ▷ Y ⊗≫
            (D ⊗ E) ◁ (appendIso L (legsList s s' n)).inv ⊗≫
            (D ⊗ E) ◁ P ◁ (H ≫ K₂) ⊗≫ 𝟙 _ := by rw [whisker_exchange]; monoidal
        _ = _ := by rw [hpass]; monoidal
    rw [← hend]
    rw [reassoc_of% hc, hkw]
    symm
    calc _ = 𝟙 _ ⊗≫ (((s ⊗ s') ⊗ (D ⊗ E)) ◁ (P ◁ H' ≫ (appendIso L (legsList s s' n)).hom) ≫
          passLeaf s s' D E ▷ Y) ⊗≫
          (D ⊗ E) ◁ (s ⊗ s') ◁ (appendIso L (legsList s s' n)).inv ⊗≫
          (D ⊗ E) ◁ ((β_ P (s ⊗ s')).inv ▷ prodList (legsList s s' n)) ⊗≫
          (D ⊗ E) ◁ (P ◁ insLegs s s' i) ⊗≫
          (D ⊗ E) ◁ ((appendIso L (legsList s s' (n + 1))).hom ≫ ρx ≫
            (appendIso L (legsList s s' (n + 1))).inv ≫
            P ◁ ((legsIso s s' (n + 1)).hom ≫ capsList κ) ≫ (ρ_ P).hom) := by monoidal
      _ = 𝟙 _ ⊗≫ passLeaf s s' D E ▷ (P ⊗ arcsObj s s' n) ⊗≫
          (D ⊗ E) ◁ (((s ⊗ s') ⊗ P) ◁ H' ≫
            (β_ P (s ⊗ s')).inv ▷ prodList (legsList s s' n)) ⊗≫
          (D ⊗ E) ◁ (P ◁ insLegs s s' i) ⊗≫
          (D ⊗ E) ◁ ((appendIso L (legsList s s' (n + 1))).hom ≫ ρx ≫
            (appendIso L (legsList s s' (n + 1))).inv ≫
            P ◁ ((legsIso s s' (n + 1)).hom ≫ capsList κ) ≫ (ρ_ P).hom) := by
        rw [whisker_exchange (passLeaf s s' D E)]
        symm
        calc _ = 𝟙 _ ⊗≫ passLeaf s s' D E ▷ (P ⊗ arcsObj s s' n) ⊗≫
              (D ⊗ E) ◁ (s ⊗ s') ◁ (P ◁ H' ≫ (appendIso L (legsList s s' n)).hom ≫
                (appendIso L (legsList s s' n)).inv) ⊗≫
              (D ⊗ E) ◁ ((β_ P (s ⊗ s')).inv ▷ prodList (legsList s s' n)) ⊗≫
              (D ⊗ E) ◁ (P ◁ insLegs s s' i) ⊗≫
              (D ⊗ E) ◁ ((appendIso L (legsList s s' (n + 1))).hom ≫ ρx ≫
                (appendIso L (legsList s s' (n + 1))).inv ≫
                P ◁ ((legsIso s s' (n + 1)).hom ≫ capsList κ) ≫ (ρ_ P).hom) := by
              rw [Iso.hom_inv_id, Category.comp_id]; monoidal
          _ = _ := by monoidal
      _ = _ := by
        rw [whisker_exchange]
        rw [hH', insLegs]
        calc _ = 𝟙 _ ⊗≫ passLeaf s s' D E ▷ (P ⊗ arcsObj s s' n) ⊗≫
              (D ⊗ E) ◁ (β_ P (s ⊗ s')).inv ▷ arcsObj s s' n ⊗≫
              (D ⊗ E) ◁ P ◁ ((s ⊗ s') ◁ ((legsIso s s' n).inv ≫ (legsIso s s' n).hom) ≫
                insArc s s' i ≫ (legsIso s s' (n + 1)).inv) ⊗≫
              (D ⊗ E) ◁ ((appendIso L (legsList s s' (n + 1))).hom ≫ ρx ≫
                (appendIso L (legsList s s' (n + 1))).inv ≫
                P ◁ ((legsIso s s' (n + 1)).hom ≫ capsList κ) ≫ (ρ_ P).hom) := by monoidal
          _ = _ := by
              rw [Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]
              monoidal
  intro k hk
  obtain rfl : k = N' + 1 + 1 := by
    simp only [M, N', List.length_cons, List.length_append, length_legsList] at hk ⊢; omega
  let g := carryBraid (N' + 1 + 1) w
  refine ⟨(MulAut.conjNormal (H := PureBraidGroup (N' + 1 + 1)) g⁻¹).toMonoidHom.comp
    ((PureBraid.shiftHomPure (N' + 1)).comp (PureBraid.shiftHomPure N')),
    fun x hx => ?_, fun x => ?_⟩
  · have hp : L.length + 2 * (i : ℕ) + 1 + 1 < N' + 1 + 1 := by
      have := i.isLt
      simp only [N', List.length_append, length_legsList]; omega
    have hg : BraidGroup.toPerm (N' + 1 + 1) g ⟨0, by omega⟩ = ⟨_, hp⟩ := by
      refine toPerm_carryBraid ?_
      obtain ⟨rl, rr, hr, hrl, hrr⟩ : ∃ rl rr : List ℕ,
          List.range (N' + 1 + 1) = 0 :: 1 :: 2 :: 3 :: (rl ++ rr) ∧ rl.length = L.length ∧
            rr.length = 2 * n := by
        refine ⟨((List.range L.length).map (4 + ·)),
          ((List.range (2 * n)).map (L.length + ·)).map (4 + ·), ?_, by simp, by simp⟩
        rw [show N' + 1 + 1 = 4 + (L.length + 2 * n) by
          simp only [N', List.length_append, length_legsList]; omega, List.range_add,
          List.range_add, List.map_append]
        rfl
      show (permuteBy w (List.range (N' + 1 + 1)))[L.length + 2 * (i : ℕ) + 1 + 1]? = some 0
      have e : permuteBy w (0 :: 1 :: 2 :: 3 :: (rl ++ rr)) =
          2 :: 3 :: (rl ++ permuteBy wi (0 :: 1 :: rr)) := by
        simp only [w, ← hrl]
        rw [permuteBy_append, show (0 :: 1 :: 2 :: 3 :: (rl ++ rr)) =
            [0, 1] ++ ([2] ++ 3 :: (rl ++ rr)) from rfl,
          show permuteBy (blockWord true 2 [D].length) _ = _ from
          permuteBy_blockWord true [0, 1] [2] (3 :: (rl ++ rr))]
        refine (permuteBy_shiftBy _ [2] _).trans (congrArg (2 :: ·) ?_)
        rw [permuteBy_append, show ([0, 1] ++ 3 :: (rl ++ rr)) = [0, 1] ++ ([3] ++ (rl ++ rr))
            from rfl, show permuteBy (blockWord false 2 [E].length) _ = _ from
          permuteBy_blockWord false [0, 1] [3] (rl ++ rr)]
        refine (permuteBy_shiftBy _ [3] _).trans (congrArg (3 :: ·) ?_)
        rw [permuteBy_append, show permuteBy (blockWord false 2 rl.length) _ = _ from
          permuteBy_blockWord false [0, 1] rl rr, permuteBy_shiftBy]
        rfl
      rw [hr, e, List.getElem?_cons_succ, List.getElem?_cons_succ, ← hrl,
        List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
      exact hperm 0 1 rr hrr
    clear_value g
    have hs : PureBraid.IsTwistAt ((⟨_, hp⟩ : Fin (N' + 1 + 1)) : ℕ)
        (PureBraid.shiftHomPure (N' + 1) (PureBraid.shiftHomPure N' x)) := hx.shift.shift
    have h' := hs.conj g⁻¹
    rw [← hg, map_inv, Equiv.Perm.inv_def, Equiv.symm_apply_apply] at h'
    exact h'
  · have hsh : braidMap (D :: E :: (L ++ legsList s s' (n + 1))) rfl
        (PureBraid.shiftHomPure (N' + 1) (PureBraid.shiftHomPure N' x)) =
        D ◁ E ◁ braidMap (L ++ legsList s s' (n + 1)) rfl x := by
      rw [braidMap_shift D (L := E :: (L ++ legsList s s' (n + 1))) (N := N' + 1) rfl
          (p := PureBraid.shiftHomPure N' x) (PureBraid.coe_shiftHomPure _),
        braidMap_shift E (L := L ++ legsList s s' (n + 1)) (N := N') rfl (p := x)
          (PureBraid.coe_shiftHomPure _)]
      rfl
    have hc := comp_braidMap_carry hk rfl hw
      (PureBraid.shiftHomPure (N' + 1) (PureBraid.shiftHomPure N' x))
    rw [hsh] at hc
    exact hc.symm

end FiniteTypeFoundations.LinkedRings

end
