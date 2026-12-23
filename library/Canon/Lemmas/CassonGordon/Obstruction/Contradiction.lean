/-
The defects of the lens spaces cannot be balanced by the branched covers of discs.
-/
import Canon.Lemmas.CassonGordon.Obstruction.DefectSum
import Canon.Lemmas.CassonGordon.Signature.CutFixedPart
import Canon.Lemmas.CassonGordon.Signature.PrimitiveMoving
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# The closed model of a slice twist knot does not exist

Let a cyclic group of order `p ^ (a + 1)` act on a closed oriented 4-manifold so that all weights
see the same signature, as for a free action, and let it be cut into invariant pieces: `d ^ 4`
branched covers of discs, with no invariant signature and at most the totient of the order on
primitive classes, and one piece whose defect is that of `p ^ a` times the sums of the defects of
the lens spaces `L(d ^ 2, 2)`.  For odd `d ≥ 5` divisible by `p` this is impossible.

## Main results

* `Knot.CassonGordon.false_of_model`.
-/

open Set Finset Pointwise AlgebraicTopology LinearMap.BilinForm
open Knot.LensDefect

noncomputable section

namespace Knot.CassonGordon

/-- **No closed model.**  The defects of `L(d ^ 2, 2)` are too big to be balanced. -/
theorem false_of_model {G : Type} [CommGroup G] [Fintype G] {M : Type} [TopologicalSpace M]
    [T2Space M] [CompactSpace M] [MulAction G M] [ContinuousConstSMul G M]
    {O : singularChain M 4 → M → Prop} (hO : IsOrientation O)
    (hg : ∀ g : G, MapsOrientation ((Homeomorph.smul g : M ≃ₜ M) : C(M, M)) O O)
    (hall : ∀ w : MonoidAlgebra ℚ G, IsUnit w → w.mapDomain (·⁻¹) = w →
      (Fintype.card G : ℤ) * ((Oriented.selfPairing hO (k := 2) rfl).weighted
          (cohomologyRep G M 2) w).signatureOn ⊤ =
        (MonoidAlgebra.circulantForm w).signatureOn ⊤ *
          (Oriented.selfPairing hO (k := 2) rfl).signatureOn ⊤)
    {d p a : ℕ} (hd : Odd d) (hd₅ : 5 ≤ d) (hp : p.Prime) (hpd : p ∣ d)
    (hcard : Fintype.card G = p ^ (a + 1)) {g : G} (hgen : orderOf g = p ^ (a + 1))
    [Fintype (Subgroup.zpowers (g ^ p ^ a))]
    {ι : Type} [Fintype ι] (hι : Fintype.card ι = (d ^ 2) ^ 2) {U N : Set M} {V : ι → Set M}
    (hU : IsOpen U) (hV : ∀ i, IsOpen (V i)) (hN : IsOpen N)
    (hcov : U ∪ (⋃ i, V i) ∪ N = univ) (hUV : ∀ i, Disjoint U (V i))
    (hdisj : Pairwise (Function.onFun Disjoint V)) (hinv : ∀ h : G, h • U = U)
    (hinv' : ∀ i, ∀ h : G, h • V i = V i)
    (hext : ∀ b ∈ singularCocyclesB ℚ M ℚ 2,
      b ∈ coboundariesOn U 2 → b ∈ coboundariesOn (⋃ i, V i) 2 → b ∈ coboundariesOn N 2)
    (hfix : ∀ i, (Oriented.selfPairing hO (k := 2) rfl).signatureOn
      (classesIn (V i) 2 ⊓ fixedPart ⊤ (cohomologyRep G M 2)) = 0)
    (hprim : ∀ i, ((Oriented.selfPairing hO (k := 2) rfl).signatureOn (classesIn (V i) 2 ⊓
      _root_.CassonGordon.primitivePart (p ^ (a + 1)) (cohomologyRep G M 2 g))).natAbs ≤
        (p ^ (a + 1)).totient)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hfree : (Oriented.selfPairing hO (k := 2) rfl).signatureOn
        (classesIn U 2 ⊓ movingPart (Subgroup.zpowers (g ^ p ^ a)) (cohomologyRep G M 2)) -
          ((p : ℤ) - 1) * (p ^ a : ℕ) * (Oriented.selfPairing hO (k := 2) rfl).signatureOn
            (classesIn U 2 ⊓ fixedPart ⊤ (cohomologyRep G M 2)) =
        (p ^ a : ℕ) * (ε * (∑ i ∈ range p, sawtoothSum ((d : ℤ) ^ 2) (i * (d / p : ℕ) * d) -
          p * sawtoothSum ((d : ℤ) ^ 2) 0))) : False := by
  have hk : orderOf (g ^ p ^ a) = p := by
    rw [orderOf_pow_of_dvd (pow_ne_zero _ hp.ne_zero) (hgen ▸ pow_dvd_pow p (Nat.le_succ a)), hgen,
      pow_succ, Nat.mul_div_cancel_left _ (pow_pos hp.pos a)]
  have hK : Nat.card (Subgroup.zpowers (g ^ p ^ a)) = p := (Nat.card_zpowers _).trans hk
  have hindex : (Subgroup.zpowers (g ^ p ^ a)).index = p ^ a := by
    have h := (Subgroup.zpowers (g ^ p ^ a)).card_mul_index
    rw [hK, Nat.card_eq_fintype_card, hcard, pow_succ'] at h
    exact mul_left_cancel₀ hp.ne_zero h
  have key := Oriented.natAbs_defect_le_of_cut hO hg (by norm_num) rfl (⟨1, rfl⟩ : Even 2)
    (Subgroup.zpowers (g ^ p ^ a)) hall hU hV hN hcov hUV hdisj hinv hinv' hext hfix
    (φ := (p ^ (a + 1)).totient) fun i => by
      rw [movingPart_zpowers_eq_primitivePart _ hp hgen]
      exact hprim i
  rw [hK, hindex, hfree, Int.natAbs_mul, Int.natAbs_natCast, hι,
    Nat.totient_prime_pow_succ hp] at key
  have := lt_natAbs_defect hd hd₅ hpd hp.one_lt hε
  have h2 := Nat.mul_lt_mul_of_pos_left this (pow_pos hp.pos a)
  rw [mul_comm ((d ^ 2) ^ 2) _, mul_assoc] at key
  omega

end Knot.CassonGordon
