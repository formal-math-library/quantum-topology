/-
Names of two-bridge knots in the two parts of the library.
-/
import Canon.Knot.TwoBridge
import Canon.Lemmas.BranchedCover.Homeomorph
import Canon.Lemmas.Manifold3.LensSpace.Homeomorph
import Canon.Other.Proofs.Knot.Families.TwoBridge.NormalForm
import Canon.Other.Proofs.Lemmas.CharacterVariety.TwoBridge.Irreducible.DoubleTwist.Main

/-!
# Names of two-bridge knots

The names `b(p, m)` of the other part of the library are read modulo `p` and up to inversion; with a choice
of hand, up to sign too, they are carried along the congruences that the classification of lens
spaces leaves.  A double twist knot with two bands of at least two crossings has such a name, and
a name of this library may be taken with odd `m`.

## Main results

* `Canon.Link.IsTwoBridgeOfType.of_modEq`
* `Canon.Link.IsDoubleTwist.exists_isTwoBridgeOfType`
* `Knot.exists_odd_name_of_isTwoBridge`
-/

open scoped Manifold

namespace Canon.Link

open UnorientedVirtualTangleDiagram (rationalTangle denominatorClosure)

variable {L : Link} {p : ℕ}

/-- Congruent, opposite, inverse and opposite inverse numbers name the same link up to hand. -/
theorem IsTwoBridgeOfType.of_modEq {m q : ℤ} (h : L.IsTwoBridgeOfType p m)
    (hq : q ≡ m [ZMOD p] ∨ q ≡ -m [ZMOD p] ∨ m * q ≡ 1 [ZMOD p] ∨ m * q ≡ -1 [ZMOD p]) :
    L.IsTwoBridgeOfType p q ∨ L.IsTwoBridgeOfType p (-q) := by
  obtain ⟨l, hl, hv⟩ := h
  set v := continuedFractionPair l
  have hdvd : ∀ x y : ℤ, (p : ℤ) ∣ x - y ↔ (x : ZMod p) = y := fun x y =>
    ((ZMod.intCast_eq_intCast_iff_dvd_sub y x p).symm.trans eq_comm)
  have hmod : ∀ x y : ℤ, x ≡ y [ZMOD p] ↔ (x : ZMod p) = y := fun x y =>
    (ZMod.intCast_eq_intCast_iff x y p).symm
  -- both signs of the pair are the case of the value `a / p`
  suffices key : ∀ a : ℤ, ((p : ℤ) ∣ m - a ∨ (p : ℤ) ∣ m * a - 1) →
      ((p : ℤ) ∣ q - a ∨ (p : ℤ) ∣ q * a - 1) ∨
        ((p : ℤ) ∣ -q - a ∨ (p : ℤ) ∣ -q * a - 1) by
    rcases hv with ⟨h2, hm⟩ | ⟨h2, hm⟩
    · exact (key v.1 hm).imp (fun h => ⟨l, hl, .inl ⟨h2, h⟩⟩) (fun h => ⟨l, hl, .inl ⟨h2, h⟩⟩)
    · have conv : ∀ x : ℤ, ((p : ℤ) ∣ x - -v.1 ∨ (p : ℤ) ∣ x * -v.1 - 1) ↔
          ((p : ℤ) ∣ x + v.1 ∨ (p : ℤ) ∣ x * v.1 + 1) := fun x => by
        rw [sub_neg_eq_add, show x * -v.1 - 1 = -(x * v.1 + 1) by ring, dvd_neg]
      refine (key (-v.1) ((conv m).2 hm)).imp (fun h => ?_) (fun h => ?_)
      · exact ⟨l, hl, .inr ⟨h2, (conv q).1 h⟩⟩
      · exact ⟨l, hl, .inr ⟨h2, (conv (-q)).1 h⟩⟩
  intro a ha
  simp only [hdvd, Int.cast_mul, Int.cast_neg, Int.cast_one] at ha ⊢
  simp only [hmod, Int.cast_mul, Int.cast_neg, Int.cast_one] at hq
  rcases ha with ha | ha <;> rcases hq with e | e | e | e
  · exact .inl (.inl (e.trans ha))
  · exact .inr (.inl (by rw [e, neg_neg, ha]))
  · exact .inl (.inr (by rw [← e, ha, mul_comm]))
  · exact .inr (.inr (by rw [neg_mul, ← ha, mul_comm, e, neg_neg]))
  · exact .inl (.inr (by rw [e, ha]))
  · exact .inr (.inr (by rw [e, neg_neg, ha]))
  · refine .inl (.inl ?_)
    calc (q : ZMod p) = q * (m * a) := by rw [ha, mul_one]
      _ = m * q * a := by ring
      _ = a := by rw [e, one_mul]
  · refine .inr (.inl ?_)
    calc -(q : ZMod p) = -(q * (m * a)) := by rw [ha, mul_one]
      _ = -(m * q * a) := by ring
      _ = a := by rw [e, neg_one_mul, neg_neg]

/-- A double twist knot with at least two crossings in each band is a two-bridge knot `b(p, m)`
with `p > 1` odd and coprime to `m`. -/
theorem IsDoubleTwist.exists_isTwoBridgeOfType {K : Knot} {k l : ℤ} (h : K.1.IsDoubleTwist k l)
    (hk : 2 ≤ k.natAbs) (hl : 2 ≤ l.natAbs) :
    ∃ (p : ℕ) (m : ℤ), Odd p ∧ 1 < p ∧ IsCoprime (p : ℤ) m ∧ K.1.IsTwoBridgeOfType p m := by
  have hrep : (denominatorClosure (rationalTangle [0, k, -l])).Represents K.1 := h
  have hd : 1 < (1 - k * l).natAbs := by
    have : 4 ≤ (k * l).natAbs := by
      rw [Int.natAbs_mul]; exact Nat.mul_le_mul hk hl
    omega
  have hc : 0 < (denominatorClosure (rationalTangle [0, k, -l])).numCrossings := by
    have key : ∀ m : List ℤ, 0 < (m.map Int.natAbs).sum →
        0 < (denominatorClosure (rationalTangle m)).numCrossings := fun m hm => by
      show 0 < (UnorientedVirtualTangleDiagram.rationalTangleAux true m).numCrossings
      rwa [UnorientedVirtualTangleDiagram.numCrossings_rationalTangleAux]
    exact key _ (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega)
  have hodd := UnorientedVirtualTangleDiagram.odd_of_represents_denominatorClosure hrep hc
  rw [CharacterVariety.DoubleTwist.continuedFractionPair_eq] at hodd
  have hcop : IsCoprime (1 - k * l) (-l) := ⟨1, -k, by ring⟩
  have habs : ((1 - k * l).natAbs : ℤ) = 1 - k * l ∨ ((1 - k * l).natAbs : ℤ) = -(1 - k * l) :=
    Int.natAbs_eq (1 - k * l) |>.imp (fun e => e.symm) (fun e => by omega)
  rcases habs with e | e
  · refine ⟨_, -l, Int.natAbs_odd.2 hodd, hd, by rwa [e], [0, k, -l], hrep, .inl ⟨?_, .inl ?_⟩⟩
    · rw [CharacterVariety.DoubleTwist.continuedFractionPair_eq, e]
    · simp [CharacterVariety.DoubleTwist.continuedFractionPair_eq]
  · refine ⟨_, l, Int.natAbs_odd.2 hodd, hd, by rw [e]; simpa using hcop.neg_right.neg_left,
      [0, k, -l], hrep, .inr ⟨?_, .inl ?_⟩⟩
    · rw [CharacterVariety.DoubleTwist.continuedFractionPair_eq, e, neg_neg]
    · simp [CharacterVariety.DoubleTwist.continuedFractionPair_eq]

end Canon.Link

namespace Knot

/-- A two-bridge knot `b(p, m)` with odd `p` has a name with odd `m`. -/
theorem exists_odd_name_of_isTwoBridge
    {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {p : ℕ} {m : ℤ}
    (hp : Odd p) (h : IsTwoBridge p m K) :
    ∃ b : ℤ, Odd b ∧ IsCoprime (p : ℤ) b ∧ IsTwoBridge p b K := by
  rcases Int.even_or_odd m with hm | hm
  · have h1 : IsTwoBridge p (m + 1 * p) K := by
      obtain ⟨hc, K₀, hK, hb, π, hπ⟩ := h
      obtain ⟨e, -⟩ := Manifold3.ComplexSphere.exists_homeomorph_of_modEq
        (isQuotientMap_quotient_mk' : Topology.IsQuotientMap (Manifold3.LensSpace.mk p m))
        (isQuotientMap_quotient_mk' :
          Topology.IsQuotientMap (Manifold3.LensSpace.mk p (m + 1 * p)))
        (Circle.exp_two_pi_div_pow_self p) (fun _ _ => Quotient.eq) (fun _ _ => Quotient.eq)
        (show m ≡ m + 1 * (p : ℤ) [ZMOD p] from Int.modEq_iff_add_fac.2 ⟨1, by ring⟩)
      exact ⟨hc.add_mul_right_right 1, K₀, hK, hb, π ∘ e.symm,
        BranchedCover.isDoubleBranchedCover_comp_homeomorph hπ e.symm⟩
    exact ⟨m + 1 * p, by rw [one_mul]; exact hm.add_odd (by exact_mod_cast hp), h1.1, h1⟩
  · exact ⟨m, hm, h.1, h⟩

end Knot
