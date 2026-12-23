/-
Two-bridge knots of one type, or of mirror types, are ribbon together.
-/
import Canon.Bridge.Proofs.Diagram.SlotCode
import Canon.Bridge.Proofs.Knot.CoreStraightening.LinkSmoothEquivalence
import Canon.Bridge.Proofs.Knot.TwoBridgeSufficiency
import Canon.Bridge.Proofs.Knot.Unoriented
import Canon.Bridge.Proofs.KnotPolynomial.RationalTangle
import Canon.Lemmas.Diagram.RationalShift
import Canon.Lemmas.Knot.RibbonDisc.Invariance
import Canon.Lemmas.Knot.SliceRibbon.PretzelSymmetry
import Canon.Lemmas.LinkPoly.MortonCromwell.ClosedWords
import Canon.Other.Proofs.Lemmas.Knot.TwistKnot.Unknot
import Canon.Other.Proofs.Lemmas.Knot.TwoBridge.RationalPlat

/-!
# Ribbon two-bridge knots of one type

Two knots `b(p, m)`, `b(p, m')` with `m' ≡ m` or `m m' ≡ 1` modulo `p` are equal up to direction,
as their plats differ by an isotopy, and the mirror image of `b(p, m)` is `b(p, -m)`, as negating
a continued fraction switches all crossings.  So if one of `b(p, m)`, `b(p, m')` is ribbon and
`m' ≡ ± m` or `m m' ≡ ± 1`, then so is the other.

## Main results

* `Canon.Link.IsTwoBridgeOfType.mirror`: the mirror image of `b(p, m)` is `b(p, -m)`.
* `Knot.unorientedEquivalent_toSphere_of_isTwoBridgeOfType`: sufficiency for knots of space.
* `Knot.IsRibbonKnot.of_isTwoBridgeOfType`: the statement above.
-/

open scoped Manifold
open Metric Set

noncomputable section

namespace Diagram

/-- Switching all crossings mirrors the denominator closure. -/
theorem denominator_switchCrossings (T : TangleB.PD 2 2) :
    denominator (switchCrossings T) = (denominator T).mirror := by
  have h : (denominator (switchCrossings T)).isOver = fun d => !(denominator T).isOver d := by
    funext d
    show PD.overOfOdd (fun c => !T.oddOver c) d = !PD.overOfOdd T.oddOver d
    simp only [PD.overOfOdd]
    cases T.oddOver d.1 <;> simp
  unfold PD.mirror denominator closeUp switchCrossings
  congr 1

namespace PD

/-- The code of the mirror image is the mirror image of the code. -/
theorem isIso_toUnoriented_mirror (P : PD) : P.mirror.toUnoriented.IsIso P.toUnoriented.mirror := by
  set ρ : P.Crossing → ZMod 4 := fun c => P.slotShift c + 1
  have hρ : ∀ c, P.mirror.isOver (c, 1 + ρ c) = true := fun c => by
    show (!P.isOver (c, 1 + (P.slotShift c + 1))) = true
    have h1 := P.isOver_rot c (1 + P.slotShift c)
    rw [add_assoc] at h1
    exact (congrArg Bool.not h1).trans
      ((Bool.not_not _).trans (isOver_one_add_slotShift (P := P) c))
  refine (P.mirror.isIso_slotCode hρ).trans ?_
  rw [← slotCode_slotShift]
  refine ⟨rfl, Equiv.refl _, fun _ => false, fun x => ?_⟩
  simp only [Bool.false_eq_true, if_false, add_zero]
  have hs : ∀ y : Fin P.numCrossings × Fin 4,
      P.slotAt ρ y = P.slotAt P.slotShift (y.1, y.2 + 1) := fun y => by
    refine Prod.ext rfl ?_
    have key : ∀ (σ : ZMod 4) (s : Fin 4),
        σ + 1 + (ZMod.finEquiv 4) s = σ + (ZMod.finEquiv 4) (s + 1) := by decide
    exact key _ _
  apply (P.slotAt ρ).injective
  refine (P.slotAt_edge ρ x).trans ?_
  rw [hs x]
  refine (P.slotAt_edge P.slotShift (x.1, x.2 + 1)).symm.trans ?_
  refine Eq.trans ?_ (hs _).symm
  exact congrArg _ (Prod.ext rfl (sub_add_cancel _ _).symm)

end PD

end Diagram

namespace Canon

open UnorientedVirtualTangleDiagram (denominatorClosure)

/-- Negating a continued fraction negates its value. -/
theorem continuedFractionPair_map_neg (l : List ℤ) : ∃ ε : ℤˣ,
    continuedFractionPair (l.map Neg.neg) =
      ((ε : ℤ) * (continuedFractionPair l).1, -((ε : ℤ) * (continuedFractionPair l).2)) := by
  induction l with
  | nil => exact ⟨1, by simp [continuedFractionPair]⟩
  | cons a l ih =>
    obtain ⟨ε, h⟩ := ih
    refine ⟨-ε, ?_⟩
    simp only [List.map_cons, continuedFractionPair, h, Units.val_neg]
    ext <;> ring

/-- The closed code of a negated continued fraction is the mirror image. -/
theorem isIso_denominatorClosure_map_neg (l : List ℤ) :
    (denominatorClosure (UnorientedVirtualTangleDiagram.rationalTangle l)).mirror.IsIso
      (denominatorClosure (UnorientedVirtualTangleDiagram.rationalTangle (l.map Neg.neg))) := by
  refine (Diagram.isIso_denominatorClosure_rationalTangle l).mirror.trans ?_
  refine (Diagram.PD.isIso_toUnoriented_mirror _).symm.trans ?_
  rw [← Diagram.denominator_switchCrossings]
  have h : Diagram.rationalTangle (l.map Neg.neg) =
      Diagram.switchCrossings (Diagram.rationalTangle l) := Diagram.rationalAux_map_neg true l
  rw [← h]
  exact (Diagram.isIso_denominatorClosure_rationalTangle _).symm

namespace Link

/-- The mirror image of `b(p, m)` is `b(p, -m)`. -/
theorem IsTwoBridgeOfType.mirror {p : ℕ} {m : ℤ} {L : Link} (h : L.IsTwoBridgeOfType p m) :
    L.mirror.IsTwoBridgeOfType p (-m) := by
  obtain ⟨l, hrep, hpair⟩ := h
  obtain ⟨ε, hε⟩ := continuedFractionPair_map_neg l
  obtain ⟨E, hE, hL⟩ := UnorientedDiagram.Represents.mirror hrep
  refine ⟨l.map Neg.neg, ⟨E, hE.trans (isIso_denominatorClosure_map_neg l), hL⟩, ?_⟩
  simp only [IsSchubertPair, hε] at hpair ⊢
  rcases Int.units_eq_one_or ε with rfl | rfl <;>
    simp only [Units.val_one, Units.val_neg, one_mul, neg_mul, neg_neg] <;>
    rcases hpair with ⟨h2, ⟨c, hc⟩ | ⟨c, hc⟩⟩ | ⟨h2, ⟨c, hc⟩ | ⟨c, hc⟩⟩
  · exact .inr ⟨by rw [h2], .inl ⟨-c, by linear_combination -hc⟩⟩
  · exact .inr ⟨by rw [h2], .inr ⟨-c, by linear_combination -hc⟩⟩
  · exact .inl ⟨by rw [h2, neg_neg], .inl ⟨-c, by linear_combination -hc⟩⟩
  · exact .inl ⟨by rw [h2, neg_neg], .inr ⟨-c, by linear_combination -hc⟩⟩
  · exact .inl ⟨h2, .inl ⟨-c, by linear_combination -hc⟩⟩
  · exact .inl ⟨h2, .inr ⟨c, by linear_combination hc⟩⟩
  · exact .inr ⟨h2, .inl ⟨-c, by linear_combination -hc⟩⟩
  · exact .inr ⟨h2, .inr ⟨c, by linear_combination hc⟩⟩

end Link

end Canon

namespace Knot

open Canon.UnorientedVirtualTangleDiagram (rationalTangleAux numCrossings_rationalTangleAux
  natAbs_continuedFractionPair_le_one)
open Canon (continuedFractionPair)
open Canon.PlatModel (platSet twistWord)

/-- The relation of equal or inverse residues passes along. -/
theorem modEq_or_inv_trans {p x m y : ℤ} (h₁ : p ∣ m - x ∨ p ∣ m * x - 1)
    (h₂ : p ∣ m - y ∨ p ∣ m * y - 1) : p ∣ y - x ∨ p ∣ y * x - 1 := by
  rcases h₁ with ⟨a, ha⟩ | ⟨a, ha⟩ <;> rcases h₂ with ⟨b, hb⟩ | ⟨b, hb⟩
  · exact .inl ⟨a - b, by linear_combination ha - hb⟩
  · exact .inr ⟨b - a * y, by linear_combination hb - y * ha⟩
  · exact .inr ⟨a - b * x, by linear_combination ha - x * hb⟩
  · exact .inl ⟨b * x - a * y, by linear_combination x * hb - y * ha⟩

/-- A knot `b(p, m)` is, up to isotopy, a knot on the plat of a continued fraction of that type. -/
theorem exists_isotopicB_carrier_platSet {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {p : ℕ}
    {m : ℤ} (hp : 1 < p) (hK : K.toPeriodOneKnot.1.IsTwoBridgeOfType p m) :
    ∃ (l : List ℤ) (τ : ℤˣ) (A : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1),
      K.UnorientedEquivalent A ∧ A.carrier = platSet (twistWord true l) ∧
      (continuedFractionPair l).2 = (τ : ℤ) * p ∧
      ((p : ℤ) ∣ m - τ * (continuedFractionPair l).1 ∨
        (p : ℤ) ∣ m * (τ * (continuedFractionPair l).1) - 1) := by
  obtain ⟨l, hrep, hpair⟩ := hK
  obtain ⟨K₁, hK₁, himg⟩ := Canon.PlatModel.exists_knot_image_platSet_twistWord hrep (by
    change 0 < (rationalTangleAux true l).numCrossings
    rw [numCrossings_rationalTangleAux, Nat.pos_iff_ne_zero]
    intro h0
    have := (natAbs_continuedFractionPair_le_one l h0).2
    have hd : (continuedFractionPair l).2.natAbs = p := by
      rcases hpair with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
    omega)
  obtain ⟨e, hKA⟩ := Link.exists_isotopicB_ofPeriodOne hK₁
  obtain ⟨τ, hτ, hτm⟩ : ∃ τ : ℤˣ, (continuedFractionPair l).2 = (τ : ℤ) * p ∧
      ((p : ℤ) ∣ m - τ * (continuedFractionPair l).1 ∨
        (p : ℤ) ∣ m * (τ * (continuedFractionPair l).1) - 1) := by
    rcases hpair with ⟨h, hm⟩ | ⟨h, hm⟩
    · exact ⟨1, by simp [h], by simpa using hm⟩
    · refine ⟨-1, by simp [h], hm.imp (fun h => by simpa using h) fun h => ?_⟩
      simpa [neg_add, sub_eq_add_neg, add_comm] using h.neg_right
  exact ⟨l, τ, Link.ofPeriodOne K₁.1 e, hKA.equivalent.unorientedEquivalent,
    (Link.carrier_ofPeriodOne _ _).trans himg, hτ, hτm⟩

/-- Knots `b(p, m)` and `b(p, m')` with `m' ≡ m` or `m m' ≡ 1` modulo `p` are the same knot of the
sphere up to direction. -/
theorem unorientedEquivalent_toSphere_of_isTwoBridgeOfType
    {K K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {p : ℕ} {m m' : ℤ} (hp : 1 < p)
    (hK : K.toPeriodOneKnot.1.IsTwoBridgeOfType p m)
    (hK' : K'.toPeriodOneKnot.1.IsTwoBridgeOfType p m')
    (hc : (p : ℤ) ∣ m' - m ∨ (p : ℤ) ∣ m' * m - 1) :
    K.toSphere.UnorientedEquivalent K'.toSphere := by
  obtain ⟨l, τ, A, hKA, hA, hτ, hm⟩ := exists_isotopicB_carrier_platSet hp hK
  obtain ⟨l', τ', B, hKB, hB, hτ', hm'⟩ := exists_isotopicB_carrier_platSet hp hK'
  have hu : (τ : ℤ) * τ = 1 := by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  -- both sides name one residue up to inversion
  have hxy := modEq_or_inv_trans (modEq_or_inv_trans (m := (m : ℤ))
    (hm.imp (fun h => h) fun h => h) (hc.imp (fun h => (dvd_sub_comm).1 h) fun h => by
      rwa [mul_comm])) hm'
  obtain ⟨g, hg, hgi⟩ := TwoBridgeCover.exists_isotopicB_refl_image_platSet l l' (τ' * τ) (by
      rw [hτ, hτ', Units.val_mul]
      linear_combination -((τ' : ℤ) * p) * hu) (by
      rw [hτ, Units.val_mul]
      have hd : ∀ {x : ℤ}, (p : ℤ) ∣ x → (τ : ℤ) * p ∣ x := fun {x} hx =>
        (IsUnit.mul_left_dvd (Units.isUnit _)).2 hx
      rcases hxy with ⟨c, hc⟩ | ⟨c, hc⟩
      · exact Or.inl (hd ⟨τ * c, by
          linear_combination (τ : ℤ) * hc + (continuedFractionPair l).1 * hu⟩)
      · exact Or.inr (hd ⟨c, by linear_combination hc⟩))
  have hAB : OrientationPreservingEquivalent A.toSphere.carrier B.toSphere.carrier := by
    refine ⟨g, TwoBridgeCover.isOrientationPreserving_of_isotopicB_refl hg isOpen_univ
      fun _ => rfl, ?_⟩
    rw [Link.carrier_toSphere, Link.carrier_toSphere, hA, hB]
    exact hgi
  exact ((Link.unorientedEquivalent_toSphere_iff.2 hKA).trans
    (Link.unorientedEquivalent_of_orientationPreservingEquivalent _ _ hAB)).trans
      (Link.unorientedEquivalent_toSphere_iff.2 hKB).symm

/-- The mirror image of a knot of space of type `b(p, m)` is of type `b(p, -m)`. -/
theorem Link.isTwoBridgeOfType_mirror {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {p : ℕ}
    {m : ℤ} (h : K.toPeriodOneKnot.1.IsTwoBridgeOfType p m) :
    K.mirror.toPeriodOneKnot.1.IsTwoBridgeOfType p (-m) := by
  have he : K.mirror.toPeriodOneKnot.1 = K.toPeriodOneKnot.1.mirror := by
    refine Canon.Link.mk_congr ?_ ..
    intro i t
    rfl
  rw [he]
  exact h.mirror

/-- **Two-bridge knots of one type or of mirror types are ribbon together.** -/
theorem IsRibbonKnot.of_isTwoBridgeOfType {K₀ K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {p : ℕ}
    {m₀ m : ℤ} (hR : IsRibbonKnot K₀.toSphere) (hp : 1 < p)
    (h₀ : K₀.toPeriodOneKnot.1.IsTwoBridgeOfType p m₀)
    (h : K.toPeriodOneKnot.1.IsTwoBridgeOfType p m)
    (hc : (p : ℤ) ∣ m - m₀ ∨ (p : ℤ) ∣ m + m₀ ∨ (p : ℤ) ∣ m * m₀ - 1 ∨ (p : ℤ) ∣ m * m₀ + 1) :
    IsRibbonKnot K.toSphere := by
  have key : ∀ {K₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {m₀ : ℤ},
      IsRibbonKnot K₀.toSphere → K₀.toPeriodOneKnot.1.IsTwoBridgeOfType p m₀ →
      ((p : ℤ) ∣ m - m₀ ∨ (p : ℤ) ∣ m * m₀ - 1) → IsRibbonKnot K.toSphere :=
    fun {K₀ m₀} hR h₀ hc => by
      rcases Link.unorientedEquivalent_iff.1
        (unorientedEquivalent_toSphere_of_isTwoBridgeOfType hp h₀ h hc) with hi | hi
      · exact hR.of_isotopicB hi
      · exact (isRibbonKnot_reverse.2 hR).of_isotopicB hi
  have hR' : IsRibbonKnot K₀.mirror.toSphere := by
    rw [LinkPoly.MortonCromwell.toSphere_mirror]
    exact isRibbonKnot_sphereMirror_iff.2 hR
  rcases hc with hc | hc | hc | hc
  · exact key hR h₀ (.inl hc)
  · exact key hR' (Link.isTwoBridgeOfType_mirror h₀) (.inl (by rwa [sub_neg_eq_add]))
  · exact key hR h₀ (.inr hc)
  · exact key hR' (Link.isTwoBridgeOfType_mirror h₀) (.inr (by
      rw [show m * -m₀ - 1 = -(m * m₀ + 1) by ring]; exact hc.neg_right))

end Knot

end
