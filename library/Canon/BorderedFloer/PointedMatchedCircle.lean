/-
Pointed matched circles and their orientation reversal.
-/
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Logic.Function.Iterate

/-!
# Pointed matched circles

A pointed matched circle of genus `k` is an oriented circle with a basepoint and `4k` further
points, matched in `2k` pairs, so that surgery along the pairs leaves a single circle.  The points
are numbered `0, …, 4k - 1` in the order in which they are met after the basepoint, so that only
the matching is data.

## Main definitions

* `BorderedFloer.PointedMatchedCircle k`: pointed matched circles of genus `k`.
* `BorderedFloer.PointedMatchedCircle.reverse`: the same circle with the other orientation.
-/

namespace BorderedFloer

open Finset

/-- The other point in the pair of `p` for a matching `M`, and `p` itself when there is none. -/
def matchingPartner {n m : ℕ} (M : Fin n → Fin m) (p : Fin n) : Fin n :=
  ((List.finRange n).find? fun q => decide (q ≠ p ∧ M q = M p)).getD p

/-- The successor of the gap after the point `p` on the circle surgered along the matching `M`:
go on to the next point and continue from its partner. -/
def surgeryNext {n m : ℕ} (M : Fin n → Fin m) (p : Fin n) : Fin n :=
  matchingPartner M (finRotate n p)

theorem finRotate_rev_rev {n : ℕ} (a : Fin n) :
    (finRotate n a.rev).rev = (finRotate n).symm a := by
  rw [Equiv.eq_symm_apply]
  cases n with
  | zero => exact a.elim0
  | succ m =>
    ext
    simp only [coe_finRotate, Fin.val_rev, Fin.ext_iff, Fin.val_last]
    have := a.2
    split_ifs <;> omega

theorem matchingPartner_spec {n m : ℕ} {M : Fin n → Fin m}
    (hM : ∀ i, (univ.filter fun q => M q = i).card = 2) (p : Fin n) :
    matchingPartner M p ≠ p ∧ M (matchingPartner M p) = M p ∧
      ∀ q, q ≠ p → M q = M p → q = matchingPartner M p := by
  obtain ⟨a, b, hab, h⟩ := Finset.card_eq_two.1 (hM (M p))
  have hmem : ∀ q, M q = M p ↔ q = a ∨ q = b := fun q => by
    simpa using congrArg (fun S => q ∈ S) h
  obtain ⟨q₀, hq₀, hq₀'⟩ : ∃ q, q ≠ p ∧ M q = M p := by
    rcases (hmem p).1 rfl with rfl | rfl
    · exact ⟨b, hab.symm, (hmem b).2 (Or.inr rfl)⟩
    · exact ⟨a, hab, (hmem a).2 (Or.inl rfl)⟩
  have hsome : ((List.finRange n).find? fun q => decide (q ≠ p ∧ M q = M p)).isSome :=
    List.find?_isSome.2 ⟨q₀, List.mem_finRange q₀, by simp [hq₀, hq₀']⟩
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 hsome
  have hr' : r ≠ p ∧ M r = M p := by simpa using List.find?_some hr
  have he : matchingPartner M p = r := by rw [matchingPartner, hr]; rfl
  refine ⟨he ▸ hr'.1, he ▸ hr'.2, fun q hq hq' => ?_⟩
  rw [he]
  have := (hmem q).1 hq'
  have := (hmem p).1 rfl
  have := (hmem r).1 hr'.2
  have := hr'.1
  grind

/-- A *pointed matched circle* of genus `k`: an oriented circle with a basepoint and `4k` other
points, numbered from the basepoint along the orientation, and a matching of them in `2k` pairs
such that surgery along the pairs gives a connected one-manifold.

See more: lot-bordered-heegaard-floer p.30
Convention: only the order of the points matters, so the circle, its points and the basepoint are recorded by the numbering; the pairs are numbered too; genus zero is allowed. -/
@[ext]
structure PointedMatchedCircle (k : ℕ) where
  /-- The pair of a point. -/
  matching : Fin (4 * k) → Fin (2 * k)
  /-- Every pair has two points. -/
  card_fiber : ∀ i, (univ.filter fun q => matching q = i).card = 2
  /-- The surgered circle is connected: all its gaps lie on one cycle. -/
  connected : ∀ p q, ∃ j, (surgeryNext matching)^[j] p = q

namespace PointedMatchedCircle

variable {k : ℕ} (Z : PointedMatchedCircle k)

/-- The point matched with `p`. -/
def partner (p : Fin (4 * k)) : Fin (4 * k) :=
  matchingPartner Z.matching p

theorem partner_ne (p : Fin (4 * k)) : Z.partner p ≠ p :=
  (matchingPartner_spec Z.card_fiber p).1

theorem matching_partner (p : Fin (4 * k)) : Z.matching (Z.partner p) = Z.matching p :=
  (matchingPartner_spec Z.card_fiber p).2.1

theorem eq_or_eq_partner {p q : Fin (4 * k)} (h : Z.matching q = Z.matching p) :
    q = p ∨ q = Z.partner p :=
  or_iff_not_imp_left.2 fun hq => (matchingPartner_spec Z.card_fiber p).2.2 q hq h

theorem partner_partner (p : Fin (4 * k)) : Z.partner (Z.partner p) = p :=
  ((Z.eq_or_eq_partner (Z.matching_partner p).symm).resolve_left (Z.partner_ne p).symm).symm

theorem card_fiber_rev (i : Fin (2 * k)) :
    (univ.filter fun q : Fin (4 * k) => Z.matching q.rev = i).card = 2 := by
  refine Eq.trans ?_ (Z.card_fiber i)
  exact Finset.card_bij (fun q _ => q.rev) (fun q hq => by simpa using hq)
    (fun _ _ _ _ h => Fin.rev_injective h) fun q hq => ⟨q.rev, by simpa using hq, Fin.rev_rev q⟩

theorem connected_rev (p q : Fin (4 * k)) :
    ∃ j, (surgeryNext fun r => Z.matching r.rev)^[j] p = q := by
  have hp : ∀ r, matchingPartner (fun r => Z.matching r.rev) r = (Z.partner r.rev).rev := fun r => by
    refine ((matchingPartner_spec Z.card_fiber_rev r).2.2 _ (fun h => Z.partner_ne r.rev ?_)
      (by simp [Z.matching_partner])).symm
    exact Fin.rev_injective (by rw [Fin.rev_rev, h])
  let τ : Fin (4 * k) → Fin (4 * k) := fun a => (finRotate _).symm (Z.partner a)
  let φ : Fin (4 * k) → Fin (4 * k) := fun a => (Z.partner a).rev
  have hrot := fun a : Fin (4 * k) => finRotate_rev_rev a
  have hsemi : Function.Semiconj φ τ (surgeryNext fun r => Z.matching r.rev) := fun a => by
    simp only [φ, τ, surgeryNext, hp, hrot]
  have hτ : Function.LeftInverse τ (surgeryNext Z.matching) := fun a => by
    simp only [τ, surgeryNext]
    exact (congrArg _ (Z.partner_partner _)).trans (Equiv.symm_apply_apply _ _)
  obtain ⟨j, hj⟩ := Z.connected (Z.partner q.rev) (Z.partner p.rev)
  refine ⟨j, ?_⟩
  have h1 : φ (Z.partner p.rev) = p := by simp [φ, Z.partner_partner]
  have h2 : τ^[j] (Z.partner p.rev) = Z.partner q.rev := by rw [← hj]; exact hτ.iterate j _
  rw [← h1, ← hsemi.iterate_right j, h2]
  simp [φ, Z.partner_partner]

/-- The pointed matched circle `-Z`: the orientation of the circle is reversed, so the points are
met in the opposite order, and the pairs keep their names.

See more: lot-bordered-heegaard-floer p.78 -/
def reverse : PointedMatchedCircle k where
  matching p := Z.matching p.rev
  card_fiber := Z.card_fiber_rev
  connected := Z.connected_rev

theorem reverse_reverse : Z.reverse.reverse = Z := by
  ext p
  simp [reverse]

end PointedMatchedCircle

end BorderedFloer
