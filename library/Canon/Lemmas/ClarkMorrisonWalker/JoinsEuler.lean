/-
The Euler characteristic of a surface given by a pairing and joins, from labels of its regions and
boundary curves.
-/
import Canon.ClarkMorrisonWalker.StateSurface

/-!
# Counting the regions and the boundary curves

The surface of a pairing and joins has one region of genus zero for each class of pieces of the
boundary.  If labels tell the classes apart, and other labels the boundary curves, its Euler
characteristic is twice the number of the former less the numbers of curves and of seams.

## Main results

* `ClarkMorrisonWalker.DisorientedSurface.eulerChar_ofJoins_of_labels`.
-/

namespace ClarkMorrisonWalker.DisorientedSurface

open Function Sum

variable {S T : DisorientedSmoothing} {mate : EndMark S T → EndMark S T}

/-- Labels that are constant exactly on the regions and on the boundary curves count both. -/
theorem eulerChar_ofJoins_of_labels (h : IsSeamPairing mate)
    (join : Piece S ⊕ Piece T → Piece S ⊕ Piece T → Prop) {n k : ℕ}
    (ρ : BoundaryPiece S T (PairingSeam S T) → Fin n)
    (κ : BoundaryPiece S T (PairingSeam S T) → Fin k)
    (hρs : Surjective ρ) (hκs : Surjective κ)
    (hρ : ∀ p q, JoinStep h.seamOf join p q → ρ p = ρ q)
    (hρ' : ∀ p q, ρ p = ρ q → Relation.EqvGen (JoinStep h.seamOf join) p q)
    (hκ : ∀ p q, IntervalStep h.seamOf p q → κ p = κ q)
    (hκ' : ∀ p q, κ p = κ q → Relation.EqvGen (IntervalStep h.seamOf) p q) :
    (ofJoins h join).eulerChar =
      2 * n - k - Nat.card {m : EndMark S T // m.isEntry = true} := by
  let Y := ofJoins h join
  let F : Quot (JoinStep h.seamOf join) → Fin n := Quot.lift ρ hρ
  have hF : Bijective F :=
    ⟨fun x y => Quot.induction_on₂ x y fun p q e => Quot.eqvGen_sound (hρ' p q e),
      fun i => (hρs i).elim fun p hp => ⟨Quot.mk _ p, hp⟩⟩
  let G : (Σ r : Y.Region, Y.BoundaryCurve r) → Fin k :=
    fun x => Quot.lift (fun p : {p // Y.regionOf p = x.1} => κ p.1) (fun p q e => hκ _ _ e) x.2
  have same : ∀ p q, Relation.EqvGen (IntervalStep h.seamOf) p q →
      Y.regionOf p = Y.regionOf q ∧ ∀ r (hp : Y.regionOf p = r) (hq : Y.regionOf q = r),
        (Quot.mk _ ⟨p, hp⟩ : Y.BoundaryCurve r) = Quot.mk _ ⟨q, hq⟩ := by
    intro p q hpq
    induction hpq with
    | rel p q hs => exact ⟨Y.regionOf_step _ _ hs, fun r hp hq => Quot.sound hs⟩
    | refl p => exact ⟨rfl, fun r hp hq => rfl⟩
    | symm p q _ ih => exact ⟨ih.1.symm, fun r hp hq => (ih.2 r hq hp).symm⟩
    | trans p q t _ _ ih₁ ih₂ =>
      exact ⟨ih₁.1.trans ih₂.1, fun r hp hq =>
        (ih₁.2 r hp (ih₁.1.symm.trans hp)).trans (ih₂.2 r _ hq)⟩
  have hG : Bijective G := by
    refine ⟨?_, fun i => (hκs i).elim fun p hp => ⟨⟨_, Quot.mk _ ⟨p, rfl⟩⟩, hp⟩⟩
    rintro ⟨r, ⟨p, hp⟩⟩ ⟨t, ⟨q, hq⟩⟩ e
    obtain ⟨e', he⟩ := same p q (hκ' p q e)
    obtain rfl : r = t := hp.symm.trans (e'.trans hq)
    exact congrArg (Sigma.mk r) (he r hp hq)
  have : Finite Y.Region := Y.finite_region
  have : Fintype Y.Region := Fintype.ofFinite _
  have hn : Nat.card Y.Region = n := (Nat.card_eq_of_bijective F hF).trans (Nat.card_fin n)
  have : Finite (Σ r : Y.Region, Y.BoundaryCurve r) := Finite.of_injective G hG.1
  have : ∀ r, Finite (Y.BoundaryCurve r) := fun r =>
    Finite.of_injective (fun x : Y.BoundaryCurve r => (⟨r, x⟩ : Σ r, Y.BoundaryCurve r))
      fun x y e => eq_of_heq (Sigma.mk.inj e).2
  have hk : ∑ r, Nat.card (Y.BoundaryCurve r) = k := by
    rw [← Nat.card_sigma, Nat.card_eq_of_bijective G hG, Nat.card_fin]
  show ∑ᶠ r : Y.Region, Y.euler r - _ = _
  rw [finsum_eq_sum_of_fintype]
  show ∑ r : Y.Region, ((2 : ℤ) - Nat.card (Y.BoundaryCurve r)) - _ = _
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ← Nat.cast_sum, hk,
    ← Nat.card_eq_fintype_card, hn]
  simp only [nsmul_eq_mul]
  ring

end ClarkMorrisonWalker.DisorientedSurface
