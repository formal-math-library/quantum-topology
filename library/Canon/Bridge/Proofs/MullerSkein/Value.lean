import Canon.Bridge.Proofs.MullerSkein.Lift
import Canon.Lemmas.Skein.MullerAlgebra
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.ShiftExchange
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.ShiftMap

/-!
# The class of a link by its lifts

Given the exchange of two ends which are neighbours in height at a marked point, the class of a
lift times `v` to the power of the twist less the pairs of ends plus twice the inversions does not
depend on the heights and the width.

## Main definitions and results

* `Canon.MarkedSurface.HasLiftExchange`: the exchange law of lifts;
* `Canon.MarkedSurface.liftValue`: the class of a link;
* `Canon.MarkedSurface.HasLiftExchange.liftValue_eq_smul_mk`: it is given by the lift
  at any heights and width.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.MarkedSurface

open Canon.Skein Canon.Skein.Shift

variable {S : MarkedSurface} (hS : S.BoundaryMarked)
  (o : _root_.Manifold.Orientation (𝓡∂ 2) S.carrier) {R : Type*} [CommRing R] (v : Rˣ)

/-- The class of the lift of a link at heights and a width. -/
abbrev liftClass {L : Link S} {h : Fin L.numCurves → ℝ → ℝ} {r : ℝ}
    (H : IsLiftHeight L h r) :
    _root_.Skein.MullerSkein o (S.marked : Set S.carrier) R (v ^ 2) :=
  _root_.Skein.MullerSkein.mk o (S.marked : Set S.carrier) R (v ^ 2) (liftTangle hS H)

/-- The exchange law: if two ends in positive order are neighbours in height at their marked
point with the second above, the lift is `v⁻²` times a lift in which the first is above and all
other pairs keep their order. -/
def HasLiftExchange : Prop :=
  ∀ (L : Link S) (h h' : Fin L.numCurves → ℝ → ℝ) (r r' : ℝ) (H : IsLiftHeight L h r)
    (H' : IsLiftHeight L h' r') (a b : L.ends), (a, b) ∈ L.inversions h →
    (∀ z : L.ends, L.endPoint z = L.endPoint a →
      ¬(h a.1.1 (endParam a.1.2) < h z.1.1 (endParam z.1.2) ∧
        h z.1.1 (endParam z.1.2) < h b.1.1 (endParam b.1.2))) →
    h' b.1.1 (endParam b.1.2) < h' a.1.1 (endParam a.1.2) →
    (∀ x y : L.ends, L.endPoint x = L.endPoint y → x ≠ y →
      ¬((x = a ∧ y = b) ∨ (x = b ∧ y = a)) →
      0 < (h x.1.1 (endParam x.1.2) - h y.1.1 (endParam y.1.2)) *
        (h' x.1.1 (endParam x.1.2) - h' y.1.1 (endParam y.1.2))) →
    liftClass hS o v H = (↑(v ^ 2)⁻¹ : R) • liftClass hS o v H'

/-- The exponent of `v` by which the lift at heights `h` gives the class of a link. -/
def liftExponent (L : Link S) (h : Fin L.numCurves → ℝ → ℝ) : ℤ :=
  L.endpointTwist - L.numEndPairs + 2 * (L.inversions h).card

/-- The class of a link in the skein module: its lift at chosen heights, times the power of `v`
of these heights. -/
def liftValue (L : Link S) : _root_.Skein.MullerSkein o (S.marked : Set S.carrier) R (v ^ 2) :=
  ((v ^ liftExponent L (fieldHeight (Link.exists_isLiftHeight hS L).choose L) : Rˣ) : R) •
    liftClass hS o v (Link.exists_isLiftHeight hS L).choose_spec.2.choose_spec

namespace HasLiftExchange

variable {hS o v}

/-- Heights without inversions give every other lift up to the power of `v⁻²` which counts its
inversions. -/
theorem liftClass_eq_smul (hex : HasLiftExchange hS o v) {L : Link S}
    {h h₀ : Fin L.numCurves → ℝ → ℝ} {r r₀ : ℝ} (H : IsLiftHeight L h r)
    (H₀ : IsLiftHeight L h₀ r₀) (h₀0 : L.inversions h₀ = ∅) :
    liftClass hS o v H =
      (↑((v ^ 2)⁻¹ ^ (L.inversions h).card) : R) • liftClass hS o v H₀ := by
  classical
  obtain ⟨B⟩ := exists_shiftBoxes hS
  induction hn : (L.inversions h).card generalizing h r with
  | zero =>
    rw [pow_zero, Units.val_one, one_smul]
    refine _root_.Skein.MullerSkein.mk_eq_of_isotopic _ _ _ _ (isotopicB_liftTangle hS H H₀ ?_)
    have hs := B.isShiftHeight_of_inversions_eq_empty H.toIsLinkHeight
      (Finset.card_eq_zero.1 hn)
    have hs₀ := B.isShiftHeight_of_inversions_eq_empty H₀.toIsLinkHeight h₀0
    intro i hi a j hj b e
    by_cases hne : i = j ∧ a = b
    · obtain ⟨rfl, rfl⟩ := hne
      simp
    · rcases (B.endCoord_ne L.toCurveDiagram hi hj e hne).lt_or_gt with h1 | h1
      · exact iff_of_false (hs.end_order i hi a j hj b e h1).not_gt
          (hs₀.end_order i hi a j hj b e h1).not_gt
      · exact iff_of_true (hs.end_order j hj b i hi a e.symm h1)
          (hs₀.end_order j hj b i hi a e.symm h1)
  | succ n ih =>
    obtain ⟨⟨a, b⟩, hab, hmin⟩ := Finset.exists_min_image (L.inversions h)
      (fun p => h p.2.1.1 (endParam p.2.1.2) - h p.1.1.1 (endParam p.1.1.2))
      (Finset.card_pos.1 (by omega))
    obtain ⟨⟨hp, hf⟩, hlt⟩ := Link.mem_inversions.1 hab
    have hne : a ≠ b := fun e => by simp [e] at hlt
    set g : L.ends → ℝ := fun z => h z.1.1 (endParam z.1.2)
    have hginj : ∀ x y : L.ends, L.endPoint x = L.endPoint y → x ≠ y → g x ≠ g y :=
      fun x y e hxy => H.end_ne _ (CurveDiagram.isArc_of_mem_ends x) _ _
        (CurveDiagram.isArc_of_mem_ends y) _ e fun e' => hxy (Subtype.ext (Prod.ext e'.1 e'.2))
    have hgap : ∀ z, L.endPoint z = L.endPoint a → ¬(g a < g z ∧ g z < g b) := by
      rintro z hz ⟨h1, h2⟩
      have hza : z ≠ a := fun e => by simp [e] at h1
      rcases (B.endAt_ne hz.symm hza.symm).lt_or_gt with h3 | h3
      · have := hmin (a, z) (Link.mem_inversions.2
          ⟨⟨hz.symm, (B.isPositiveFrame_end_iff hz.symm).2 h3⟩, h1⟩)
        simp only at this
        linarith
      · have := hmin (z, b) (Link.mem_inversions.2 ⟨⟨hz.trans hp, (B.isPositiveFrame_end_iff
          (hz.trans hp)).2 (h3.trans ((B.isPositiveFrame_end_iff hp).1 hf))⟩, h2⟩)
        simp only at this
        linarith
    set σ := Equiv.swap a b
    let e : Fin L.numCurves → Bool → ℝ := fun i c =>
      if hi : L.isArc i = true then
        g (σ ⟨(i, c), Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩) else 0
    obtain ⟨G, hG, hGe⟩ := exists_heightField hS L e
    set h' := fieldHeight G L
    have hg' : ∀ z : L.ends, h' z.1.1 (endParam z.1.2) = g (σ z) := fun z => by
      rw [hGe _ (CurveDiagram.isArc_of_mem_ends z)]
      exact dif_pos (CurveDiagram.isArc_of_mem_ends z)
    have hpt : ∀ z, L.endPoint (σ z) = L.endPoint z := fun z => by
      rcases eq_or_ne z a with rfl | h1
      · simp [σ, hp]
      rcases eq_or_ne z b with rfl | h2
      · simp [σ, hp]
      · simp [σ, Equiv.swap_apply_of_ne_of_ne h1 h2]
    have H'h : IsLinkHeight L h' := hG.isLinkHeight fun i hi x j hj y e' hne' => by
      let x' : L.ends := ⟨(i, x), Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
      let y' : L.ends := ⟨(j, y), Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩⟩
      show h' x'.1.1 (endParam x'.1.2) ≠ h' y'.1.1 (endParam y'.1.2)
      rw [hg', hg']
      refine hginj _ _ (by rw [hpt, hpt]; exact e') fun e'' => hne' ?_
      exact ⟨congrArg (fun z : L.ends => z.1.1) (σ.injective e''),
        congrArg (fun z : L.ends => z.1.2) (σ.injective e'')⟩
    obtain ⟨r', H'⟩ := H'h.exists_isLiftHeight hS
    -- off the exchanged pair the order is kept
    have hkeep : ∀ x y : L.ends, L.endPoint x = L.endPoint y → x ≠ y →
        ¬((x = a ∧ y = b) ∨ (x = b ∧ y = a)) → (g x < g y ↔ g (σ x) < g (σ y)) := by
      intro x y e' hxy hnot
      have hout : ∀ z, z ≠ a → z ≠ b → L.endPoint z = L.endPoint a →
          (g z < g a ↔ g z < g b) ∧ (g a < g z ↔ g b < g z) := fun z h1 h2 hz =>
        ⟨⟨fun h => h.trans hlt, fun h => lt_of_le_of_ne (not_lt.1 fun h' => hgap z hz ⟨h', h⟩)
            (hginj z a hz h1)⟩,
          ⟨fun h => lt_of_le_of_ne (not_lt.1 fun h' => hgap z hz ⟨h, h'⟩)
            (hginj b z (hp.symm.trans hz.symm) h2.symm), fun h => hlt.trans h⟩⟩
      rcases eq_or_ne x a with rfl | hxa
      · have := hout y hxy.symm (fun e'' => hnot (.inl ⟨rfl, e''⟩)) e'.symm
        rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hxy.symm
          fun e'' => hnot (.inl ⟨rfl, e''⟩)]
        exact this.2
      rcases eq_or_ne x b with rfl | hxb
      · have := hout y (fun e'' => hnot (.inr ⟨rfl, e''⟩)) hxy.symm (e'.symm.trans hp.symm)
        rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne
          (fun e'' => hnot (.inr ⟨rfl, e''⟩)) hxy.symm]
        exact this.2.symm
      rw [show σ x = x from Equiv.swap_apply_of_ne_of_ne hxa hxb]
      rcases eq_or_ne y a with rfl | hya
      · rw [Equiv.swap_apply_left]
        exact (hout x hxa hxb e').1
      rcases eq_or_ne y b with rfl | hyb
      · rw [Equiv.swap_apply_right]
        exact (hout x hxa hxb (e'.trans hp.symm)).1.symm
      rw [show σ y = y from Equiv.swap_apply_of_ne_of_ne hya hyb]
    have hswap : h' b.1.1 (endParam b.1.2) < h' a.1.1 (endParam a.1.2) := by
      rw [hg', hg', Equiv.swap_apply_left, Equiv.swap_apply_right]
      exact hlt
    rw [hex L h h' r r' H H' a b hab hgap hswap fun x y e' hxy hnot => ?_]
    · have hcard : (L.inversions h').card = n := by
        suffices L.inversions h' = (L.inversions h).erase (a, b) by
          rw [this, Finset.card_erase_of_mem hab, hn, Nat.add_sub_cancel]
        ext ⟨x, y⟩
        rw [Finset.mem_erase, Link.mem_inversions, Link.mem_inversions, hg', hg']
        constructor
        · rintro ⟨⟨e', hf'⟩, hl⟩
          have hxy : x ≠ y := fun e'' => by simp [e''] at hl
          have hnot : ¬((x = a ∧ y = b) ∨ (x = b ∧ y = a)) := by
            rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · rw [Equiv.swap_apply_left, Equiv.swap_apply_right] at hl
              exact lt_asymm hl hlt
            · exact lt_asymm ((B.isPositiveFrame_end_iff e').1 hf')
                ((B.isPositiveFrame_end_iff hp).1 hf)
          exact ⟨fun e'' => hnot (.inl (Prod.ext_iff.1 e'')), ⟨e', hf'⟩,
            (hkeep x y e' hxy hnot).2 hl⟩
        · rintro ⟨hne', ⟨e', hf'⟩, hl⟩
          have hxy : x ≠ y := fun e'' => by simp [e''] at hl
          refine ⟨⟨e', hf'⟩, (hkeep x y e' hxy ?_).1 hl⟩
          rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact hne' rfl
          · exact lt_asymm ((B.isPositiveFrame_end_iff e').1 hf')
              ((B.isPositiveFrame_end_iff hp).1 hf)
      rw [ih H' hcard, smul_smul, ← Units.val_mul, ← pow_succ']
    · have hiff := hkeep x y e' hxy hnot
      rw [hg', hg']
      rcases (hginj x y e' hxy).lt_or_gt with h1 | h1
      · exact mul_pos_of_neg_of_neg (sub_neg.2 h1) (sub_neg.2 (hiff.1 h1))
      · exact mul_pos (sub_pos.2 h1) (sub_pos.2 ((hkeep y x e'.symm hxy.symm fun hh =>
          hnot (hh.symm.imp (fun q => ⟨q.2, q.1⟩) fun q => ⟨q.2, q.1⟩)).1 h1))

/-- The lifts at any two choices of heights and widths agree after their powers of `v`. -/
theorem smul_liftClass_eq (hex : HasLiftExchange hS o v) {L : Link S}
    {h h' : Fin L.numCurves → ℝ → ℝ} {r r' : ℝ} (H : IsLiftHeight L h r)
    (H' : IsLiftHeight L h' r') :
    ((v ^ liftExponent L h : Rˣ) : R) • liftClass hS o v H =
      ((v ^ liftExponent L h' : Rˣ) : R) • liftClass hS o v H' := by
  obtain ⟨B⟩ := exists_shiftBoxes hS
  obtain ⟨G, hG⟩ := exists_shiftField B L
  obtain ⟨r₀, H₀⟩ := hG.isShiftHeight.toIsLinkHeight.exists_isLiftHeight hS
  have h₀0 := B.inversions_eq_empty hG.isShiftHeight
  rw [hex.liftClass_eq_smul H H₀ h₀0, hex.liftClass_eq_smul H' H₀ h₀0, smul_smul, smul_smul,
    ← Units.val_mul, ← Units.val_mul]
  congr 2
  have key : ∀ k : ℕ, ((v ^ 2)⁻¹ ^ k : Rˣ) = v ^ (-2 * (k : ℤ)) := fun k => by
    rw [← zpow_natCast v 2, ← zpow_neg, ← zpow_natCast, ← zpow_mul]
    rfl
  rw [key, key, ← zpow_add, ← zpow_add]
  congr 1
  simp only [liftExponent]
  ring

/-- The class of a link is given by its lift at any heights and width. -/
theorem liftValue_eq_smul_mk (hex : HasLiftExchange hS o v) {L : Link S}
    {h : Fin L.numCurves → ℝ → ℝ} {r : ℝ} (H : IsLiftHeight L h r) :
    liftValue hS o v L = ((v ^ liftExponent L h : Rˣ) : R) • liftClass hS o v H :=
  hex.smul_liftClass_eq _ H

end HasLiftExchange

end Canon.MarkedSurface

end
