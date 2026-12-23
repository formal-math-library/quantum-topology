/-
Slice two-bridge knots are ribbon, from the embedding of strings and the ribbon families.
-/
import Canon.Bridge.Proofs.Knot.TwoBridgeCover
import Canon.Bridge.Proofs.Knot.TwoBridgeRational
import Canon.Lemmas.Knot.BridgeNumberValues
import Canon.Lemmas.Knot.RibbonDisc.GraphDisc
import Canon.Lemmas.Knot.RibbonDisc.Invariance
import Canon.Lemmas.Knot.SliceIsotopy
import Canon.Lemmas.Knot.SliceRibbon.Lisca.Standard
import Canon.Lemmas.Knot.Sphere

/-!
# Assembly of Lisca's theorem on two-bridge knots

A slice knot of bridge number two is of some type `(p, q)`, `p` odd, `0 < q < p`.  The strings of
`p / q` and `p / (p - q)` have total excess `-2`, so one of them is negative; when slice knots make
the chains embed, that string gives a ribbon pair, hence so does `(p, q)`.  Knots of bridge number
one are trivial, and so ribbon.

## Main results

* `Knot.IsSlice.toSphere_of_unorientedEquivalent`: slice does not see direction or isotopy.
* `Knot.SliceRibbon.Lisca.isRibbonKnot_of_bridgeNumber_le_two`: the theorem from its two inputs.
-/

open Metric
open scoped Manifold

namespace Knot

/-- Isotopic knots of the sphere are slice together. -/
theorem IsSlice.of_isotopicB {K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : IsSlice K) (hi : K.IsotopicB K') : IsSlice K' := by
  show sliceGenus K' = 0
  rw [← hi.sliceGenus_eq]
  exact h

/-- A knot of space equivalent without direction to a slice one is slice. -/
theorem IsSlice.toSphere_of_unorientedEquivalent
    {K K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (h : IsSlice K.toSphere)
    (he : K.UnorientedEquivalent K') : IsSlice K'.toSphere := by
  rcases Link.unorientedEquivalent_iff.1 he with hi | hi
  · exact h.of_isotopicB hi.toSphere
  · refine IsSlice.of_isotopicB ?_ hi.toSphere
    rw [Link.toSphere_reverse]
    show sInf {g | ∃ S, IsSlice.IsSurface K.toSphere.reverse S g} = 0
    unfold IsSlice.IsSurface
    rw [Link.carrier_reverse]
    exact h

open RibbonKnotTest in
/-- The unknot is ribbon: it bounds a cap with one minimum. -/
theorem isRibbonKnot_toSphere_unknot : IsRibbonKnot unknot.toSphere :=
  ⟨graphDisc (1 / 4) 0, isSurface_graphDisc (by norm_num), zero_notMem_graphDisc (by norm_num),
    radial_conditions_graphDisc (by norm_num) (by norm_num)
      (fun _ hz h => hessian_radiusSq_injective (by norm_num) (by norm_num) (by norm_num)
        (Or.inl ⟨rfl, by norm_num⟩) hz h)
      fun z _ => not_isLocalMax_radiusSq_of_le_half (by norm_num) z⟩

namespace SliceRibbon.Lisca

/-- **Lisca's theorem from its inputs**: embedded strings for slice knots, and ribbon discs for
the families of pairs. -/
theorem isRibbonKnot_of_bridgeNumber_le_two
    (hemb : ∀ {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {p : ℕ} {m : ℤ}, 1 < p → Odd p →
      IsSlice L.toSphere → L.toPeriodOneKnot.1.IsTwoBridgeOfType p m → ∀ a : List ℤ,
        (∀ x ∈ a, 2 ≤ x) → (ncfPair a).1 = p →
        ((ncfPair a).2 ≡ m [ZMOD p] ∨ (ncfPair a).2 ≡ -m [ZMOD p]) → Embeds a)
    (hrib : ∀ {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {p q : ℕ}, 1 < p → Odd p →
      IsRibbonPair p q → (L.toPeriodOneKnot.1.IsTwoBridgeOfType p q ∨
        L.toPeriodOneKnot.1.IsTwoBridgeOfType p (-q)) → IsRibbonKnot L.toSphere)
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    (hiso : K.IsotopicB K₀.toSphere) (hbridge : bridgeNumber K₀ ≤ 2) (hK : IsSlice K) :
    IsRibbonKnot K := by
  refine IsRibbonKnot.of_isotopicB ?_ hiso.symm
  have hS := hK.of_isotopicB hiso
  rcases (show bridgeNumber K₀ = 1 ∨ bridgeNumber K₀ = 2 by
    have := one_le_bridgeNumber K₀
    omega) with h1 | h2
  · exact isRibbonKnot_toSphere_unknot.of_isotopicB
      ((bridgeNumber_eq_one_iff K₀).1 h1).toSphere.symm
  obtain ⟨p, m, hp, hodd, htype⟩ := exists_isTwoBridgeOfType_of_bridgeNumber_eq_two h2
  have hcop := (isTwoBridge_toSphere_of_isTwoBridgeOfType hp hodd htype).1
  obtain ⟨q, -, hqp, hq⟩ := htype.exists_odd_lt hodd hp hcop
  obtain ⟨e, he, hqe⟩ : ∃ e : ℤ, K₀.toPeriodOneKnot.1.IsTwoBridgeOfType p e ∧
      (e = q ∨ e = -q) := hq.elim (fun h => ⟨_, h, .inl rfl⟩) fun h => ⟨_, h, .inr rfl⟩
  have hcq : Nat.Coprime p q := by
    have hc := (isTwoBridge_toSphere_of_isTwoBridgeOfType hp hodd he).1
    rcases hqe with rfl | rfl
    · simpa using Int.isCoprime_iff_nat_coprime.1 hc
    · simpa using Int.isCoprime_iff_nat_coprime.1 hc
  have hq0 : 0 < q := Nat.pos_of_ne_zero fun h0 => by
    subst h0
    rw [Nat.coprime_zero_right] at hcq
    omega
  obtain ⟨X, Y, hXY, hX, hY⟩ := exists_growPair_of_coprime hq0 hqp hcq
  have hexc := hXY.excess_add
  have hpair : IsRibbonPair p q := by
    rcases (show excess X < 0 ∨ excess Y < 0 by omega) with hx | hy
    · have hEmb : Embeds X := hemb hp hodd hS he X hXY.two_le.1 (by rw [hX]) (by
        rw [hX]
        rcases hqe with rfl | rfl
        · exact .inl rfl
        · exact .inr (by rw [neg_neg]))
      obtain ⟨p', q', h', hR⟩ := exists_isRibbonPair_of_embeds hEmb hXY.two_le.1 hx
        (by rw [hX]; exact (Int.odd_coe_nat p).2 hodd)
      simp only [hX, Prod.ext_iff, Nat.cast_inj] at h'
      obtain ⟨rfl, rfl⟩ : p = p' ∧ q = q' := h'
      exact hR
    · have hEmb : Embeds Y := hemb hp hodd hS he Y hXY.two_le.2 (by rw [hY]) (by
        rw [hY, Nat.cast_sub hqp.le]
        rcases hqe with rfl | rfl
        · exact .inr (Int.modEq_iff_dvd.2 ⟨-1, by ring⟩)
        · exact .inl (Int.modEq_iff_dvd.2 ⟨-1, by ring⟩))
      obtain ⟨p', q', h', hR⟩ := exists_isRibbonPair_of_embeds hEmb hXY.two_le.2 hy
        (by rw [hY]; exact (Int.odd_coe_nat p).2 hodd)
      simp only [hY, Prod.ext_iff, Nat.cast_inj] at h'
      obtain ⟨rfl, rfl⟩ : p = p' ∧ p - q = q' :=
        h'
      simpa [Nat.sub_sub_self hqp.le] using hR.compl
  exact hrib hp hodd hpair hq

end SliceRibbon.Lisca

end Knot
