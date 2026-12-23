/-
The signatures of the free part for the lens spaces of the twist knots.
-/
import Canon.Lemmas.CassonGordon.CyclicSurface.FixedSignature

/-!
# The values on the square of the Fermat surface for `L(d ^ 2, 2)`

For a divisor `p` of `d` the characters of `ℤ/d²` killing the subgroup of index `p` are the
multiples of `(d / p) d`.  So the signatures on the invariant classes give the sums of sawtooth
sums of the closed model.

## Main results

* `Knot.CassonGordon.zpowers_ofAdd_sup_eq_top`: the subgroup and the generator.
* `Knot.CassonGordon.exists_signatureOn_fixedPart_sub`: the values.
-/

open Set Finset AlgebraicTopology LinearMap.BilinForm

noncomputable section

namespace Knot.CassonGordon

/-- The subgroup and the generator give everything, and the `p`-th power of the generator lies in
the subgroup. -/
theorem zpowers_ofAdd_sup_eq_top {N : ℕ} [NeZero N] (p : ℕ) :
    Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod N)) ⊔
        Subgroup.zpowers (Multiplicative.ofAdd (1 : ZMod N)) = ⊤ ∧
      Multiplicative.ofAdd (1 : ZMod N) ^ p ∈
        Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod N)) := by
  refine ⟨eq_top_iff.2 fun g _ => Subgroup.mem_sup_right ⟨(g.toAdd.val : ℤ), ?_⟩, ?_⟩
  · show Multiplicative.ofAdd (1 : ZMod N) ^ (g.toAdd.val : ℤ) = g
    rw [zpow_natCast, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_zmod_val, ofAdd_toAdd]
  · rw [← ofAdd_nsmul, nsmul_one]
    exact Subgroup.mem_zpowers _

/-- The characters killing the multiples of `p`. -/
theorem forall_mem_zpowers_mul_eq_zero {N : ℕ} [NeZero N] {p : ℕ} {s : ZMod N} :
    (∀ h ∈ Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod N)), s * h.toAdd = 0) ↔
      s * p = 0 := by
  refine ⟨fun h => h _ (Subgroup.mem_zpowers _), ?_⟩
  rintro h _ ⟨i, rfl⟩
  show s * (i • (p : ZMod N)) = 0
  rw [mul_smul_comm, h, smul_zero]

/-- The residues killed by `p`, for `N = p m`, are the multiples of `m`. -/
theorem sum_filter_mul_eq_zero {N m p : ℕ} [NeZero N] (hN : N = p * m) (F : ℕ → ℤ) :
    ∑ s ∈ univ.filter (fun s : ZMod N => s * p = 0), F s.val = ∑ i ∈ range p, F (i * m) := by
  have hpm : 0 < p * m := hN ▸ Nat.pos_of_ne_zero (NeZero.ne N)
  have hm : 0 < m := pos_of_mul_pos_right hpm (Nat.zero_le p)
  have hp : 0 < p := pos_of_mul_pos_left hpm (Nat.zero_le m)
  have key : ∀ s : ZMod N, s * p = 0 ↔ m ∣ s.val := fun s => by
    conv_lhs => rw [← ZMod.natCast_zmod_val s, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
    refine ⟨fun h => (Nat.mul_dvd_mul_iff_right hp).1 ?_, fun h => ?_⟩
    · exact (dvd_of_eq (by rw [hN, mul_comm])).trans h
    · exact (dvd_of_eq (by rw [hN, mul_comm])).trans ((Nat.mul_dvd_mul_iff_right hp).2 h)
  refine Finset.sum_nbij' (fun s => s.val / m) (fun i => ((i * m : ℕ) : ZMod N)) (fun s hs => ?_)
    (fun i hi => ?_) (fun s hs => ?_) (fun i hi => ?_) fun s hs => ?_
  · rw [Finset.mem_range, Nat.div_lt_iff_lt_mul hm, ← hN]
    exact ZMod.val_lt s
  · rw [Finset.mem_filter, key, ZMod.val_natCast, Nat.mod_eq_of_lt (by
      rw [hN]; exact Nat.mul_lt_mul_of_pos_right (Finset.mem_range.1 hi) hm)]
    exact ⟨Finset.mem_univ _, dvd_mul_left m i⟩
  · rw [Finset.mem_filter, key] at hs
    rw [Nat.div_mul_cancel hs.2, ZMod.natCast_zmod_val]
  · rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by
      rw [hN]; exact Nat.mul_lt_mul_of_pos_right (Finset.mem_range.1 hi) hm), Nat.mul_div_cancel _ hm]
  · rw [Finset.mem_filter, key] at hs
    rw [Nat.div_mul_cancel hs.2]

open Classical in
/-- **The values on the classes fixed by the subgroup of index `p`.** -/
theorem exists_signatureOn_fixedPart_sub {d p : ℕ} [NeZero (d ^ 2)] [Fact (1 < d ^ 2)]
    (hpd : p ∣ d)
    [Fintype (Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod (d ^ 2))))] :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      (Oriented.selfPairing (SquareSurface.isOrientation_chainOrientation (N := d ^ 2) (b := 2))
          (rfl : 2 + 2 = 4)).signatureOn
        (fixedPart (Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod (d ^ 2))))
          (cohomologyRep (Multiplicative (ZMod (d ^ 2))) (SquareSurface (d ^ 2) 2) 2)) -
        (p : ℤ) *
          (Oriented.selfPairing
              (SquareSurface.isOrientation_chainOrientation (N := d ^ 2) (b := 2))
              (rfl : 2 + 2 = 4)).signatureOn
            (fixedPart ⊤ (cohomologyRep (Multiplicative (ZMod (d ^ 2)))
              (SquareSurface (d ^ 2) 2) 2)) =
      ε * (∑ i ∈ range p, Knot.LensDefect.sawtoothSum ((d : ℤ) ^ 2) (i * (d / p : ℕ) * d) -
        p * Knot.LensDefect.sawtoothSum ((d : ℤ) ^ 2) 0) := by
  obtain ⟨ε, hε, h⟩ := SquareSurface.exists_signatureOn_fixedPart_two (N := d ^ 2)
  refine ⟨ε, hε, ?_⟩
  rw [h, h ⊤, filter_congr fun s _ => forall_mem_zpowers_mul_eq_zero,
    sum_filter_mul_eq_zero (m := d / p * d) (p := p)
      (by rw [← mul_assoc, Nat.mul_div_cancel' hpd, sq])
      fun v => Knot.LensDefect.sawtoothSum ((d ^ 2 : ℕ) : ℤ) v]
  have htop : univ.filter (fun s : ZMod (d ^ 2) =>
      ∀ g ∈ (⊤ : Subgroup (Multiplicative (ZMod (d ^ 2)))), s * g.toAdd = 0) = {0} := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun hs => ?_, fun hs g _ => by rw [hs, zero_mul]⟩
    simpa using hs (Multiplicative.ofAdd 1) trivial
  rw [htop, Finset.sum_singleton, ZMod.val_zero]
  push_cast
  simp only [mul_assoc]
  ring

end Knot.CassonGordon
