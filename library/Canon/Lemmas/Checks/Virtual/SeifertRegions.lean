/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Diagram.Vogel.Basic
import Canon.Virtual.BlackRegion

/-!
# Black regions and Seifert circles

Boden and Chrisman (p. 20) take a checkerboard coloured diagram of an oriented virtual link all of
whose crossings are of type I: the black surface is then a Seifert surface, and its discs, the
black regions, are what the oriented smoothing of all crossings leaves.

## Main results

* `Checks.blackWalk_eq_smooth`: around a black region one goes along the arcs and the oriented
  smoothings.
* `Checks.card_blackRegion_eq_numCircles`: the black regions are as many as the curves of the
  oriented smoothing.
-/

open Diagram Virtual Virtual.LinkDiagram

namespace Checks

variable {D : LinkDiagram} {χ : D.code.Dart → Bool}

/-- The oriented smoothing of all classical crossings of a virtual link diagram. -/
def seifertState (D : LinkDiagram) (o : D.code.Orientation) : D.State :=
  fun c => D.code.seifertResolution o c.1

/-- All crossings of the coloured oriented diagram are of type I: every black corner lies between
an end at which a strand arrives and one at which a strand leaves. -/
def IsTypeOne (D : LinkDiagram) (χ : D.code.Dart → Bool) (o : D.code.Orientation) : Prop :=
  ∀ h : D.BlackCorner χ, o.out (h.1.1, h.1.2 - 1) = !o.out h.1

/-- At a classical crossing the oriented smoothing is that of the code. -/
theorem smooth_seifertState (o : D.code.Orientation) {d : D.code.Dart}
    (h : D.isVirtual d.1 = false) :
    D.smooth (seifertState D o) d = D.code.smooth (D.code.seifertResolution o) d :=
  dif_pos h

/-- The oriented smoothing cuts off the black corners. -/
theorem smooth_of_isTypeOne (hχ : D.IsCheckerboardColouring χ) {o : D.code.Orientation}
    (ho : IsTypeOne D χ o) {d : D.code.Dart} (hd : χ d = false) :
    D.smooth (seifertState D o) d = D.turn d := by
  obtain ⟨c, i⟩ := d
  cases hv : D.isVirtual c
  · have ht : D.turn (c, i) = (c, i + 1) := if_neg (by simp [hv])
    rw [smooth_seifertState o hv, ht]
    have hb : χ (c, i + 1) = true := by rw [hχ.apply_add_one hv, hd]; rfl
    have h1 := ho ⟨(c, i + 1), hv, hb⟩
    have h2 := D.code.out_smooth_seifert o (c, i)
    have h3 := o.out_opp (c, i + 1)
    have e : ∀ i : ZMod 4, i + 1 + 2 = i - 1 := by decide
    simp only [PD.opp, e, add_sub_cancel_right] at h1 h3
    unfold PD.smooth at h2 ⊢
    split_ifs at h2 ⊢ with h
    · rfl
    · rw [h3, h1] at h2
      simp at h2
  · exact (dif_neg (by simp [hv])).trans (if_pos hv).symm

/-- **Around a black region.**  The next dart on the boundary of a black region is reached along
the arc and then along the oriented smoothing of the crossing. -/
theorem blackWalk_eq_smooth (hχ : D.IsCheckerboardColouring χ) {o : D.code.Orientation}
    (ho : IsTypeOne D χ o) (d : D.BlackDart χ) :
    (blackWalk hχ d : D.code.Dart) = D.smooth (seifertState D o) (D.code.edge d) :=
  (smooth_of_isTypeOne hχ ho ((hχ.2 d).trans (by rw [d.2]; rfl))).symm

/-- Along the curves of the oriented smoothing the black darts go round the black regions, and the
others, turned round along their arcs, go round them backwards. -/
theorem numCycles_smoothPerm (hχ : D.IsCheckerboardColouring χ) {o : D.code.Orientation}
    (ho : IsTypeOne D χ o) :
    numCycles (D.smoothPerm (seifertState D o) * D.code.edgePerm) =
      2 * Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (blackWalk hχ))) := by
  classical
  set ε := D.code.edgePerm
  set τ := D.smoothPerm (seifertState D o)
  set σ := τ * ε with hσ
  have hεε : ∀ d, ε (ε d) = d := D.code.edge_edge
  have hττ : ∀ d, τ (τ d) = d := D.smooth_involutive _
  have hinv : ∀ d, σ⁻¹ d = ε (τ d) := fun d => by
    rw [Equiv.Perm.inv_eq_iff_eq]
    exact (congrArg τ (hεε (τ d))).trans (hττ d) |>.symm
  have hconj : ε * σ⁻¹ * ε⁻¹ = σ := Equiv.ext fun d => by
    have h : ε⁻¹ d = ε d := Equiv.Perm.inv_eq_iff_eq.2 (hεε d).symm
    show ε (σ⁻¹ (ε⁻¹ d)) = τ (ε d)
    rw [h, hinv, hεε]
  have hblack : ∀ d : D.BlackDart χ, σ d = (blackWalk hχ d : D.code.Dart) := fun d =>
    (blackWalk_eq_smooth hχ ho d).symm
  have hpres : ∀ d, χ (σ d) = true ↔ χ d = true := by
    intro d
    refine ⟨fun h => ?_, fun h => hblack ⟨d, h⟩ ▸ (blackWalk hχ ⟨d, h⟩).2⟩
    have h1 := hblack ((blackWalk hχ).symm ⟨σ d, h⟩)
    rw [Equiv.apply_symm_apply] at h1
    exact σ.injective h1 ▸ ((blackWalk hχ).symm ⟨σ d, h⟩).2
  have hsub : σ.subtypePerm hpres = blackWalk hχ := Equiv.ext fun d => Subtype.ext (hblack d)
  have hsame : ∀ a b : D.BlackDart χ, (blackWalk hχ).SameCycle a b ↔ σ.SameCycle a b := by
    intro a b
    rw [← hsub]
    exact Equiv.Perm.sameCycle_subtypePerm
  have hturn : ∀ a b, σ.SameCycle (ε a) (ε b) ↔ σ.SameCycle a b := by
    intro a b
    conv_lhs => rw [← hconj]
    have h : ∀ d, ε⁻¹ (ε d) = d := ε.symm_apply_apply
    rw [Equiv.Perm.sameCycle_conj, h, h, Equiv.Perm.sameCycle_inv]
  have hcol : ∀ a b, σ.SameCycle a b → (χ a = true ↔ χ b = true) := by
    rintro a b h
    obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, hpres, ih]
  let f : Quotient (Equiv.Perm.SameCycle.setoid (blackWalk hχ)) →
      Quotient (Equiv.Perm.SameCycle.setoid σ) :=
    Quotient.map Subtype.val fun a b h => (hsame a b).1 h
  let g : Quotient (Equiv.Perm.SameCycle.setoid (blackWalk hχ)) →
      Quotient (Equiv.Perm.SameCycle.setoid σ) :=
    Quotient.map (fun d => ε d.1) fun a b h => (hturn a b).2 ((hsame a b).1 h)
  have hwhite : ∀ d : D.BlackDart χ, χ (ε d.1) = false := fun d =>
    (hχ.2 d.1).trans (by rw [d.2]; rfl)
  have hfg : Function.Bijective (Sum.elim f g) := by
    refine ⟨?_, fun q => Quotient.inductionOn q fun d => ?_⟩
    · have key : ∀ (p q : Quotient (Equiv.Perm.SameCycle.setoid (blackWalk hχ))),
          (f p = f q → p = q) ∧ f p ≠ g q ∧ (g p = g q → p = q) := fun p q =>
        Quotient.inductionOn₂ p q fun a b =>
          ⟨fun h => Quotient.sound ((hsame a b).2 (Quotient.exact h)), fun h => by
            have h1 := (hcol a.1 (ε b.1) (Quotient.exact h)).1 a.2
            rw [hwhite b] at h1
            exact absurd h1 (by decide), fun h =>
            Quotient.sound ((hsame a b).2 ((hturn a.1 b.1).1 (Quotient.exact h)))⟩
      rintro (p | p) (q | q) h
      · exact congrArg Sum.inl ((key p q).1 h)
      · exact ((key p q).2.1 h).elim
      · exact ((key q p).2.1 h.symm).elim
      · exact congrArg Sum.inr ((key p q).2.2 h)
    · cases h : χ d
      · refine ⟨Sum.inr (Quotient.mk _ ⟨ε d, (hχ.2 d).trans (by rw [h]; rfl)⟩), ?_⟩
        exact congrArg (Quotient.mk _) (hεε d)
      · exact ⟨Sum.inl (Quotient.mk _ ⟨d, h⟩), rfl⟩
  rw [numCycles_eq_natCard, ← Nat.card_eq_of_bijective _ hfg, Nat.card_sum, two_mul]

/-- **Black regions are Seifert discs.**  If all crossings of an oriented checkerboard coloured
diagram are of type I, then the black regions are as many as the closed curves left by the oriented
smoothing of all crossings. -/
theorem card_blackRegion_eq_numCircles (hχ : D.IsCheckerboardColouring χ)
    {o : D.code.Orientation} (ho : IsTypeOne D χ o) :
    Nat.card (BlackRegion hχ) = D.numCircles (seifertState D o) := by
  show Nat.card (_ ⊕ Fin D.code.loops) = _ / 2 + D.code.loops
  rw [numCycles_smoothPerm hχ ho, Nat.card_sum, Nat.card_fin, Nat.mul_div_cancel_left _ two_pos]

end Checks
