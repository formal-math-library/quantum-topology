import Canon.Bridge.Proofs.Knot.TwoBridgeRibbon.SymmetricUnion
import Canon.Bridge.Proofs.Knot.TwoBridgeRibbon.PlatType
import Canon.Other.Proofs.Lemmas.Braid.Dehornoy.Basic

/-!
# Symmetric unions of braids

Whether the pieces of a symmetric union of six strands make one path is decided by the permutation
of its braid alone.  The two windows may be moved by the braid of the last four crossings to the
pairs of positions `1, 2` and `3, 4`.  For the families of ribbon two-bridge knots the parities of
their parameters make the permutation right.

## Main definitions

* `Canon.TwoBridgeRibbon.pathOrder`: the order along the path, from the permutation.
* `Canon.TwoBridgeRibbon.IsConnecting`: the pieces make one path.

## Main results

* `Canon.TwoBridgeRibbon.exists_isRibbonKnot_of_isConnecting`
-/

noncomputable section

open scoped Manifold

namespace Canon.TwoBridgeRibbon

open BraidWord BraidGroup SlicedTangle BridgePlat

/-- The other place of a pair of neighbours. -/
def pairMate (p : Fin 6) : Fin 6 := ![1, 0, 3, 2, 5, 4] p

/-- The order of the strands along the path from the free end `0`, when `f` sends a top place to
its foot. -/
def pathOrder (f : Equiv.Perm (Fin 6)) : Fin 6 → Fin 6 :=
  let a := f.symm 0
  let b := f.symm (pairMate (f (pairMate a)))
  let c := f.symm (pairMate (f (pairMate b)))
  ![a, pairMate a, b, pairMate b, c, pairMate c]

/-- The pieces of a symmetric union with the feet `f` make one path through all strands to the
free end `1`. -/
def IsConnecting (f : Equiv.Perm (Fin 6)) : Prop :=
  Function.Bijective (pathOrder f) ∧ f (pathOrder f 5) = 1

/-- To be connecting is decidable. -/
instance (f : Equiv.Perm (Fin 6)) : Decidable (IsConnecting f) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- A pair is a half. -/
theorem pairMate_half (p : Fin 6) : (p : ℕ) / 2 = (pairMate p : ℕ) / 2 := by
  revert p
  decide

/-- Connecting feet give an order along the path. -/
theorem IsConnecting.isPathOrder {w : BraidWord 6} {f : Equiv.Perm (Fin 6)}
    (hf : ∀ p, foot₀ w p = f p) (h : IsConnecting f) : IsPathOrder w (pathOrder f) where
  bijective := h.1
  first := by simp [hf, pathOrder]
  last := by rw [hf, h.2]; rfl
  max₀ := pairMate_half _
  min₁ := by
    simp only [hf]
    exact (pairMate_half _).trans (by simp [pathOrder])
  max₂ := pairMate_half _
  min₃ := by
    simp only [hf]
    exact (pairMate_half _).trans (by simp [pathOrder])
  max₄ := pairMate_half _

/-- The braid that carries the pairs of positions `2, 3` and `4, 5` to `1, 2` and `3, 4`. -/
def windowShift : BraidGroup 6 := σ 4 * σ 3 * σ 2 * σ 1

/-- The shift of the windows lowers the numbers of the crossings. -/
theorem windowShift_conj :
    windowShift * σ 2 * windowShift⁻¹ = σ 1 ∧ windowShift * σ 4 * windowShift⁻¹ = σ 3 := by
  have b12 : (σ 1 : BraidGroup 6) * σ 2 * σ 1 = σ 2 * σ 1 * σ 2 := σ_braid rfl
  have b34 : (σ 3 : BraidGroup 6) * σ 4 * σ 3 = σ 4 * σ 3 * σ 4 := σ_braid rfl
  have c13 : Commute (σ 1 : BraidGroup 6) (σ 3) := commute_σ (Or.inl (by decide))
  have c14 : Commute (σ 1 : BraidGroup 6) (σ 4) := commute_σ (Or.inl (by decide))
  have c24 : Commute (σ 2 : BraidGroup 6) (σ 4) := commute_σ (Or.inl (by decide))
  constructor <;> rw [windowShift, mul_inv_eq_iff_eq_mul]
  · calc (σ 4 : BraidGroup 6) * σ 3 * σ 2 * σ 1 * σ 2 = σ 4 * σ 3 * (σ 2 * σ 1 * σ 2) := by group
      _ = σ 4 * σ 3 * σ 1 * σ 2 * σ 1 := by rw [← b12]; group
      _ = σ 4 * σ 1 * σ 3 * σ 2 * σ 1 := by rw [mul_assoc (σ 4), ← c13.eq]; group
      _ = σ 1 * (σ 4 * σ 3 * σ 2 * σ 1) := by rw [← c14.eq]; group
  · calc (σ 4 : BraidGroup 6) * σ 3 * σ 2 * σ 1 * σ 4 = σ 4 * σ 3 * σ 2 * (σ 1 * σ 4) := by group
      _ = σ 4 * σ 3 * (σ 2 * σ 4) * σ 1 := by rw [c14.eq]; group
      _ = (σ 4 * σ 3 * σ 4) * σ 2 * σ 1 := by rw [c24.eq]; group
      _ = σ 3 * (σ 4 * σ 3 * σ 2 * σ 1) := by rw [← b34]; group

/-- A braid with connecting feet gives a ribbon knot whose plat of six strands is the braid, the
crossings `o₁`, `o₃` on the pairs `1, 2` and `3, 4`, and the inverse of the braid. -/
theorem exists_isRibbonKnot_of_isConnecting (γ : BraidGroup 6)
    (hγ : IsConnecting (toPerm (γ * windowShift))⁻¹) (o₁ o₃ : Bool) :
    ∃ K : _root_.Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      _root_.Knot.IsRibbonKnot K.toSphere ∧ IsSixPlatOf K.toPeriodOneKnot
        (γ * (cond o₁ (σ 1) (σ 1)⁻¹ * cond o₃ (σ 3) (σ 3)⁻¹) * γ⁻¹) := by
  obtain ⟨w, hw⟩ := ofWord_surjective (γ * windowShift)
  obtain ⟨K, hR, hK⟩ := exists_isRibbonKnot_isSixPlatOf
    (hγ.isPathOrder (w := w) fun p => by rw [foot₀, Layer.bottom_ofWord, hw]) o₁ o₃
  refine ⟨K, hR, ?_⟩
  have e₁ : windowShift * cond o₁ (σ 2) (σ 2)⁻¹ * windowShift⁻¹ = cond o₁ (σ 1) (σ 1)⁻¹ := by
    cases o₁ <;> simp [← windowShift_conj.1, mul_assoc]
  have e₃ : windowShift * cond o₃ (σ 4) (σ 4)⁻¹ * windowShift⁻¹ = cond o₃ (σ 3) (σ 3)⁻¹ := by
    cases o₃ <;> simp [← windowShift_conj.2, mul_assoc]
  have hw2 : (ofWord ([(2, o₁), (4, o₃)] : BraidWord 6)) =
      cond o₁ (σ 2) (σ 2)⁻¹ * cond o₃ (σ 4) (σ 4)⁻¹ := by simp [ofWord]
  rw [ofWord_append, ofWord_append, BraidGroup.ofWord_invRev, hw, hw2] at hK
  rw [← e₁, ← e₃]
  convert hK using 1
  group

/-- Whether a permutation of four places keeps two nested minima nested, and whether it carries
them to minima side by side. -/
def nestedClass (π : Equiv.Perm (Fin 4)) : Bool × Bool :=
  (decide ((π 0 : ℕ) + π 3 ≠ 3), decide ((π 0 : ℕ) + π 3 ≠ 1 ∧ (π 0 : ℕ) + π 3 ≠ 5))

/-- The permutation of a braid tells the parities of the image of two nested minima. -/
theorem odd_platAction_iff (β : BraidGroup 4) :
    (Odd (platAction β (platBase true)).1 ↔ (nestedClass (toPerm β)).1 = true) ∧
      (Odd (platAction β (platBase true)).2 ↔ (nestedClass (toPerm β)).2 = true) := by
  have key : ∀ (i : Fin (4 - 1)) (π : Equiv.Perm (Fin 4)),
      nestedClass (Equiv.swap (left i) (right i) * π) =
        if i = 1 then ((nestedClass π).1, xor (nestedClass π).2 (nestedClass π).1)
        else (xor (nestedClass π).1 (nestedClass π).2, (nestedClass π).2) := by decide
  have step : ∀ (i : Fin (4 - 1)) (o : Bool) (β : BraidGroup 4),
      ((Odd (platAction β (platBase true)).1 ↔ (nestedClass (toPerm β)).1 = true) ∧
        (Odd (platAction β (platBase true)).2 ↔ (nestedClass (toPerm β)).2 = true)) →
      (Odd (platAction (cond o (σ i) (σ i)⁻¹ * β) (platBase true)).1 ↔
          (nestedClass (toPerm (cond o (σ i) (σ i)⁻¹ * β))).1 = true) ∧
        (Odd (platAction (cond o (σ i) (σ i)⁻¹ * β) (platBase true)).2 ↔
          (nestedClass (toPerm (cond o (σ i) (σ i)⁻¹ * β))).2 = true) := by
    intro i o β h
    have hperm : toPerm (cond o (σ i) (σ i)⁻¹) = Equiv.swap (left i) (right i) := by
      cases o <;> simp
    rw [map_mul, map_mul, hperm, key, Equiv.Perm.mul_apply]
    generalize platAction β (platBase true) = v at h ⊢
    generalize nestedClass (toPerm β) = c at h ⊢
    obtain ⟨a, b⟩ := c
    obtain ⟨h₁, h₂⟩ := h
    simp only [Int.odd_iff] at h₁ h₂ ⊢
    cases a <;> cases b <;> simp only [Bool.false_eq_true, iff_false, iff_true] at h₁ h₂ <;>
      fin_cases i <;> cases o <;> simp <;> omega
  induction β using BraidGroup.induction_on with
  | one => simp [platBase, nestedClass]
  | σ_mul i β ih => exact step i true β ih
  | inv_σ_mul i β ih => exact step i false β ih

end Canon.TwoBridgeRibbon

end
