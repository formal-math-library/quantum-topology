/-
Integral homology whose dimension modulo every prime is at most one.
-/
import Canon.Lemmas.FloerApplications.LensSpace.Integral.FieldRank
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Noetherian.Orzech
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# At most one class modulo every prime

A class of order a prime `l` in the homology `H` of a finite free complex over the integers is
counted twice in the dimension modulo `l`: once among the elements killed by `l` and once in
`H ⧸ l H`.  So if that dimension is at most one for every prime, `H` has no torsion; this reads
the bound on the points of a staircase over every prime field back over the integers.

## Main results

* `FarFloer.LensSpace.isAddTorsionFree_of_natCard_le`: no torsion.
-/

noncomputable section

namespace FarFloer.LensSpace

open Finsupp Module

variable {ι : Type*} [Finite ι] {d : (ι →₀ ℤ) →ₗ[ℤ] (ι →₀ ℤ)} (hd : ∀ v, d (d v) = 0)

include hd

/-- **At most one dimension modulo every prime leaves no torsion.** -/
theorem isAddTorsionFree_of_natCard_le
    (h : ∀ l : ℕ, l.Prime →
      Nat.card ι ≤ 2 * finrank (ZMod l) (LinearMap.range (reduceMod d l)) + 1) :
    IsAddTorsionFree (LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) := by
  have hprime : ∀ l : ℕ, l.Prime →
      ∀ a : LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d),
        l • a = 0 → a = 0 := by
    intro l hl
    have : Fact l.Prime := ⟨hl⟩
    have : NeZero l := ⟨hl.ne_zero⟩
    set H := LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)
    have hmul := natCard_homology_mul_eq (d := d) l hd
    set U := (nsmulAddMonoidHom l : H →+ H).range
    set V := (nsmulAddMonoidHom l : H →+ H).ker
    have hle : Nat.card (H ⧸ U) * Nat.card V ≤ l := by
      refine Nat.le_of_mul_le_mul_right ?_
        (Nat.pos_of_ne_zero (pow_ne_zero (2 * finrank (ZMod l) (LinearMap.range (reduceMod d l)))
          hl.ne_zero))
      rw [hmul, ← pow_succ']
      exact Nat.pow_le_pow_right hl.pos (h l hl)
    have hpos : Nat.card (H ⧸ U) * Nat.card V ≠ 0 := fun h0 => by
      rw [h0, zero_mul] at hmul
      exact pow_ne_zero _ hl.ne_zero hmul.symm
    by_contra hne
    push Not at hne
    obtain ⟨a, ha, ha0⟩ := hne
    -- a class killed by `l` makes its count at least `l`, so every class is a multiple of `l`
    have hV : l ≤ Nat.card V := by
      have hfin : Finite V := (Nat.card_ne_zero.1 (right_ne_zero_of_mul hpos)).2
      refine Nat.le_of_dvd Nat.card_pos ?_
      have hord : addOrderOf (⟨a, ha⟩ : V) = l :=
        addOrderOf_eq_prime (Subtype.ext ha) fun h => ha0 (congrArg Subtype.val h)
      exact hord ▸ addOrderOf_dvd_natCard _
    have hU : Nat.card (H ⧸ U) = 1 := by
      have h1 := Nat.one_le_iff_ne_zero.2 (left_ne_zero_of_mul hpos)
      refine le_antisymm ?_ h1
      by_contra h2
      have : 2 * l ≤ Nat.card (H ⧸ U) * Nat.card V := Nat.mul_le_mul (by omega) hV
      have := hl.pos
      omega
    have htop : U = ⊤ := by
      refine AddSubgroup.index_eq_one.1 ?_
      exact hU
    let μ : H →ₗ[ℤ] H := (l : ℤ) • LinearMap.id
    refine ha0 (OrzechProperty.injective_of_surjective_endomorphism μ (fun b => ?_)
      (show μ a = μ 0 by
        rw [map_zero]
        show (l : ℤ) • a = 0
        rwa [natCast_zsmul]))
    obtain ⟨c, hc⟩ := (htop ▸ AddSubgroup.mem_top b : b ∈ U)
    exact ⟨c, show (l : ℤ) • c = b by rw [natCast_zsmul]; exact hc⟩
  have key : ∀ m : ℕ, m ≠ 0 →
      ∀ a : LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d),
        m • a = 0 → a = 0 := by
    intro m
    induction m using Nat.recOnMul with
    | zero => exact fun h0 => absurd rfl h0
    | one => exact fun _ a ha => by rwa [one_nsmul] at ha
    | prime l hl => exact fun _ => hprime l hl
    | mul m m' hm hm' =>
      intro hmm a ha
      rw [mul_nsmul'] at ha
      exact hm' (right_ne_zero_of_mul hmm) a (hm (left_ne_zero_of_mul hmm) _ ha)
  exact ⟨fun m hm a b hab => sub_eq_zero.1 (key m hm _ (by
    rw [smul_sub]; exact sub_eq_zero.2 hab))⟩

end FarFloer.LensSpace

end
