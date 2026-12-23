/-
Characters of periodic domains extend to all domains.
-/
import Canon.Lemmas.Manifold3.PointedHeegaardDiagram
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Extension of characters of periodic domains

The periodic domains at a basepoint, read off the circles, are a saturated subgroup of the
functions there.  So modulo two they are a subspace, and a sign on them that is multiplicative
extends to a multiplicative sign of all functions, which can be taken to ignore constants.

## Main results

* `FloerAnalysis.Orientation.exists_domain_character`: the extension.
-/

open Set Manifold3 HeegaardFloer

noncomputable section

namespace FloerAnalysis.Orientation

variable {M : Type*} [TopologicalSpace M] {S A B : Set M}

/-- The quarters of a crossing chart lie on the surface off the two sets. -/
theorem cornerSet_subset_diff {p : M} {c : OpenPartialHomeomorph S ℂ}
    (hc : IsCrossingChart S A B p c) (j : ZMod 4) : cornerSet c j ⊆ S \ (A ∪ B) := by
  rintro q ⟨w, hw, rfl⟩
  have h : w.re ≠ 0 ∧ w.im ≠ 0 := by
    have hj : ∀ k : ZMod 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
    rcases hj j with rfl | rfl | rfl | rfl
    · exact ⟨((mem_sector_zero_iff w).1 hw).2.1.ne', ((mem_sector_zero_iff w).1 hw).2.2.ne'⟩
    · exact ⟨((mem_sector_one_iff w).1 hw).2.1.ne, ((mem_sector_one_iff w).1 hw).2.2.ne'⟩
    · exact ⟨((mem_sector_two_iff w).1 hw).2.1.ne, ((mem_sector_two_iff w).1 hw).2.2.ne⟩
    · exact ⟨((mem_sector_three_iff w).1 hw).2.1.ne', ((mem_sector_three_iff w).1 hw).2.2.ne⟩
  refine ⟨(c.symm w).2, ?_⟩
  rintro (hA | hB)
  · exact h.2 ((hc.mem_lower_iff (mem_ball_zero_iff.2 hw.1)).1 hA)
  · exact h.1 ((hc.mem_upper_iff (mem_ball_zero_iff.2 hw.1)).1 hB)

/-- The exponent of a sign. -/
def signBit (ε : ℤˣ) : ZMod 2 :=
  if ε = 1 then 0 else 1

/-- The sign with a given exponent. -/
def bitSign (x : ZMod 2) : ℤˣ :=
  if x = 0 then 1 else -1

theorem signBit_mul : ∀ ε δ : ℤˣ, signBit (ε * δ) = signBit ε + signBit δ := by decide

theorem bitSign_add : ∀ x y : ZMod 2, bitSign (x + y) = bitSign x * bitSign y := by decide

theorem bitSign_signBit : ∀ ε : ℤˣ, bitSign (signBit ε) = ε := by decide

/-- A sign on periodic domains at `z`, multiplicative and depending only on the values off the
circles, extends to a sign of all functions that is multiplicative, depends only on the values
off the circles and is one on constants. -/
theorem exists_domain_character {z : M} (hz : z ∈ S \ (A ∪ B)) (g : (M → ℤ) → ℤˣ)
    (hmul : ∀ P Q, IsPeriodicDomain S A B {z} P → IsPeriodicDomain S A B {z} Q →
      g (P + Q) = g P * g Q)
    (hcongr : ∀ P Q, IsPeriodicDomain S A B {z} P → IsPeriodicDomain S A B {z} Q →
      EqOn P Q (S \ (A ∪ B)) → g P = g Q) :
    ∃ G : (M → ℤ) → ℤˣ, (∀ f h, G (f + h) = G f * G h) ∧
      (∀ f h, EqOn f h (S \ (A ∪ B)) → G f = G h) ∧ (∀ c : ℤ, G (fun _ => c) = 1) ∧
      ∀ P, IsPeriodicDomain S A B {z} P → G P = g P := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let Ω := ↥(S \ (A ∪ B))
  have hadd : ∀ P Q, IsPeriodicDomain S A B {z} P → IsPeriodicDomain S A B {z} Q →
      IsPeriodicDomain S A B {z} (P + Q) := fun P Q hP hQ =>
    IsPeriodicDomain.add (hP.mono (empty_subset _)) (hQ.mono (empty_subset _)) fun y hy => by
      rw [hP.2.1 y hy, hQ.2.1 y hy, add_zero]
  have hzero : IsPeriodicDomain S A B {z} (0 : M → ℤ) :=
    ⟨fun _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ _ _ => by simp⟩
  let Dom : AddSubgroup (M → ℤ) :=
    { carrier := {P | IsPeriodicDomain S A B {z} P}
      add_mem' := fun {P Q} hP hQ => hadd P Q hP hQ
      zero_mem' := hzero
      neg_mem' := fun {P} hP => hP.neg }
  let φ : Dom →+ ZMod 2 :=
    AddMonoidHom.mk' (fun P => signBit (g P)) fun P Q => by
      rw [AddSubgroup.coe_add, hmul _ _ P.2 Q.2, signBit_mul]
  let res : (M → ℤ) →+ (Ω → ZMod 2) :=
    AddMonoidHom.mk' (fun f p => ((f p.1 : ℤ) : ZMod 2)) fun f h => funext fun p => by simp
  let ψ : Dom →+ (Ω → ZMod 2) := res.comp Dom.subtype
  have hker : ψ.rangeRestrict.ker ≤ φ.ker := by
    rintro ⟨P, hP⟩ h
    rw [AddMonoidHom.ker_rangeRestrict] at h
    have h2 : ∀ p : Ω, (2 : ℤ) ∣ P p.1 := fun p =>
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 (congrFun (show res P = 0 from h) p)
    choose k hk using h2
    let H : M → ℤ := fun p => if hp : p ∈ S \ (A ∪ B) then k ⟨p, hp⟩ else 0
    have hH : ∀ p ∈ S \ (A ∪ B), P p = 2 * H p := fun p hp => by
      simp only [H, dif_pos hp]
      exact hk ⟨p, hp⟩
    have hHper : IsPeriodicDomain S A B {z} H := by
      refine ⟨fun x hx y hy => ?_, fun y hy => ?_, fun p hp c hc q hq => ?_⟩
      · have := hP.1 x hx y hy
        rw [hH x hx, hH y (connectedComponentIn_subset _ _ hy)] at this
        linarith
      · obtain rfl : y = z := hy
        have := hP.2.1 y rfl
        rw [hH y hz] at this
        linarith
      · have h := hP.2.2 p hp c hc q hq
        simp only [fun j => hH (q j) (cornerSet_subset_diff hc j (hq j)), mul_left_comm _ (2 : ℤ),
          ← Finset.mul_sum] at h
        linarith
    have hg : g P = g H * g H := by
      rw [← hmul H H hHper hHper]
      exact hcongr _ _ hP (hadd H H hHper hHper) fun p hp => by
        rw [hH p hp, Pi.add_apply, two_mul]
    show signBit (g P) = 0
    rw [hg, signBit_mul]
    exact CharTwo.add_self_eq_zero _
  let φ' : ψ.range →+ ZMod 2 :=
    ψ.rangeRestrict.liftOfSurjective ψ.rangeRestrict_surjective ⟨φ, hker⟩
  let W : Submodule (ZMod 2) (Ω → ZMod 2) := AddSubgroup.toZModSubmodule 2 ψ.range
  let φ₂ : W →+ ZMod 2 :=
    AddMonoidHom.mk' (fun w => φ' ⟨w.1, w.2⟩) fun v w => map_add φ' ⟨v.1, v.2⟩ ⟨w.1, w.2⟩
  obtain ⟨L, hL⟩ := LinearMap.exists_extend (K := ZMod 2) (φ₂.toZModLinearMap 2)
  refine ⟨fun f => bitSign (L (res fun p => f p - f z)), fun f h => ?_, fun f h he => ?_,
    fun c => ?_, fun P hP => ?_⟩
  · show bitSign _ = _
    rw [← bitSign_add, ← map_add, ← map_add]
    refine congrArg (fun u => bitSign (L (res u))) (funext fun p => ?_)
    simp only [Pi.add_apply]
    ring
  · refine congrArg (fun u => bitSign (L u)) (funext fun p => ?_)
    simp [res, he p.2, he hz]
  · show bitSign _ = _
    rw [show res (fun _ => c - c) = 0 from funext fun p => by simp [res], map_zero]
    rfl
  · show bitSign _ = _
    rw [show (fun p => P p - P z) = P from funext fun p => by rw [hP.2.1 z rfl, sub_zero]]
    have hW : res P ∈ W := ⟨⟨P, hP⟩, rfl⟩
    have e := LinearMap.congr_fun hL ⟨res P, hW⟩
    simp only [LinearMap.comp_apply, Submodule.subtype_apply] at e
    rw [e]
    show bitSign (φ' (ψ.rangeRestrict ⟨P, hP⟩)) = g P
    rw [AddMonoidHom.liftOfRightInverse_comp_apply]
    exact bitSign_signBit _

end FloerAnalysis.Orientation
