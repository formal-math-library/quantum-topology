/-
Functions that are additive next to the automorphisms that are inner on the closed surface.
-/
import Canon.Casson.Morita.Proofs.Core.ClosedCore
import Canon.FurtherTheorems.CassonCore.Proofs.ChainCentraliser

/-!
# Functions that vanish on the inner automorphisms of the closed surface

A rational function on the stabiliser of the surface word that is additive next to the automorphisms
that are inner on the closed surface is an invariant homomorphism on them.  It vanishes at the
commutators, at an automorphism together with its conjugate by one that acts as `-1` on the classes,
and so everywhere, once it vanishes at the conjugation by the surface word.

## Main results

* `FurtherTheorems.CassonCore.eq_zero_of_realises`: the vanishing.
-/

open Matrix
open scoped commutatorElement

noncomputable section

namespace FurtherTheorems.CassonCore

open Surface.Johnson (wordStabilizer)
open FiniteTypeFoundations.MoritaCore
open FiniteTypeFoundations.JohnsonKernel

variable {g : ℕ}

/-- A product realises the product of the words. -/
theorem realises_mul {α β : wordStabilizer g} {v w : FreeGroup (Fin g ⊕ Fin g)}
    (hv : Realises α v) (hw : Realises β w) : Realises (α * β) (v * w) := by
  refine realises_iff.2 fun z => ?_
  rw [Subgroup.coe_mul, MulAut.mul_apply, mk_apply_congr α (x := (β : Aut g) z) (y := w * z * w⁻¹)
    (by rw [realises_iff.1 hw z]; rfl), realises_iff.1 hv]
  simp [mul_assoc]

/-- The inverse realises the inverse word. -/
theorem realises_inv {α : wordStabilizer g} {w : FreeGroup (Fin g ⊕ Fin g)} (hw : Realises α w) :
    Realises α⁻¹ w⁻¹ := by
  refine realises_iff.2 fun z => ?_
  have h := realises_iff.1 hw ((α : Aut g)⁻¹ z)
  rw [MulAut.apply_inv_self] at h
  rw [InvMemClass.coe_inv, h, QuotientGroup.mk_inv]
  group

/-- A conjugate realises the image of the word. -/
theorem realises_conj {α : wordStabilizer g} {w : FreeGroup (Fin g ⊕ Fin g)} (hw : Realises α w)
    (q : wordStabilizer g) : Realises (q * α * q⁻¹) ((q : Aut g) w) := by
  refine realises_iff.2 fun z => ?_
  simp only [Subgroup.coe_mul, InvMemClass.coe_inv, MulAut.mul_apply]
  rw [mk_apply_congr q (y := w * (q : Aut g)⁻¹ z * w⁻¹) (realises_iff.1 hw _), map_mul, map_mul,
    map_inv, MulAut.apply_inv_self]
  rfl

/-- **A function that is additive next to the automorphisms that are inner on the closed surface
vanishes on them**, if it vanishes on the conjugation by the surface word. -/
theorem eq_zero_of_realises (hg : 2 ≤ g) {f : wordStabilizer g → ℚ}
    (hf : ∀ κ w, Realises κ w → ∀ α, f (κ * α) = f κ + f α ∧ f (α * κ) = f α + f κ)
    (h0 : f (relatorConj g) = 0) {κ : wordStabilizer g} {w : FreeGroup (Fin g ⊕ Fin g)}
    (hκ : Realises κ w) : f κ = 0 := by
  have h1 : ∃ w, Realises (1 : wordStabilizer g) w := ⟨1, realises_iff.2 fun z => by simp⟩
  have hf1 : f 1 = 0 := by
    obtain ⟨w, hw⟩ := h1
    have h := (hf 1 w hw 1).1
    rwa [one_mul, left_eq_add] at h
  have hinv : ∀ {κ w}, Realises κ w → f κ⁻¹ = -f κ := fun {κ w} hκ => by
    have h := (hf κ w hκ κ⁻¹).1
    rw [mul_inv_cancel, hf1] at h
    linarith
  have hconj : ∀ {κ w}, Realises κ w → ∀ q, f (q * κ * q⁻¹) = f κ := fun {κ w} hκ q => by
    have h := (hf _ _ (realises_conj hκ q) q).1
    rw [inv_mul_cancel_right, (hf κ w hκ q).2] at h
    linarith
  -- the elements that realise a word and at which the function vanishes
  let N : Subgroup (wordStabilizer g) :=
    { carrier := {κ | (∃ w, Realises κ w) ∧ f κ = 0}
      one_mem' := ⟨h1, hf1⟩
      mul_mem' := fun {α β} ⟨⟨v, hv⟩, hα⟩ ⟨⟨w, hw⟩, hβ⟩ =>
        ⟨⟨_, realises_mul hv hw⟩, by rw [(hf α v hv β).1, hα, hβ, add_zero]⟩
      inv_mem' := fun {α} ⟨⟨v, hv⟩, hα⟩ => ⟨⟨_, realises_inv hv⟩, by rw [hinv hv, hα, neg_zero]⟩ }
  have hcomm : commutator (FreeGroup (Fin g ⊕ Fin g)) ≤ realisedWords N := by
    obtain ⟨n, rfl⟩ : ∃ n, g = n + 1 := ⟨g - 1, by omega⟩
    refine Subgroup.commutator_le.2 fun x _ y _ => ?_
    obtain ⟨p, -, hp⟩ : x ∈ realisedWords (⊤ : Subgroup (wordStabilizer (n + 1))) :=
      realisedWords_top n ▸ trivial
    obtain ⟨q, -, hq⟩ : y ∈ realisedWords (⊤ : Subgroup (wordStabilizer (n + 1))) :=
      realisedWords_top n ▸ trivial
    have h := realises_mul (realises_mul (realises_mul hp hq) (realises_inv hp)) (realises_inv hq)
    refine ⟨_, ⟨⟨_, h⟩, ?_⟩, h⟩
    rw [(hf _ _ (realises_inv hq) _).2, (hf _ _ (realises_inv hp) _).2, (hf _ _ hq _).2, hinv hp,
      hinv hq]
    ring
  have hzero : ∀ {θ w}, Realises θ w → cl w = 0 → f θ = 0 := fun {θ w} hθ hw => by
    obtain ⟨α, hα, hαw⟩ := hcomm (mem_commutator_of_cl_eq_zero hw)
    have h := realises_iff.1 (realises_mul (realises_inv hαw) hθ)
    have hR : relatorConj g ∈ N := ⟨⟨Surface.surfaceRelator g, fun z => by
      rw [show (relatorConj g : Aut g) z = Surface.surfaceRelator g * z *
        (Surface.surfaceRelator g)⁻¹ from rfl, inv_mul_cancel]
      exact one_mem _⟩, h0⟩
    have hmem := Subgroup.zpowers_le.2 hR (mem_zpowers_relatorConj_of_trivial hg (α⁻¹ * θ)
      fun u => (QuotientGroup.eq_one_iff _).1 (by
        rw [QuotientGroup.mk_mul, h, inv_mul_cancel]
        simp))
    have := (mul_mem hα hmem).2
    rwa [mul_inv_cancel_left] at this
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hg
  obtain ⟨ι, hι, -⟩ := exists_neg_commute_chainTwo m
  have h := hzero (realises_mul hκ (realises_conj hκ ι))
    (by rw [cl_mul, cl_apply, hι, Matrix.neg_mulVec, Matrix.one_mulVec, add_neg_cancel])
  rw [(hf κ w hκ _).1, hconj hκ] at h
  linarith

end FurtherTheorems.CassonCore
