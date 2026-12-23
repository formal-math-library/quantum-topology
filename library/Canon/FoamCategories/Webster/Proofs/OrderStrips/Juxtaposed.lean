/-
Juxtaposed blocks of strands inside the diagrams of a number of strands.
-/
import Canon.Lemmas.FloerLinks.Webster.CornerFreeness
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.Cyclotomic.SizeAlgebra
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.ShuffleRestriction

/-!
# Juxtaposed blocks in the algebra of a number of strands

Juxtaposition of the diagrams of two weights lands in one factor of the algebra of the diagrams
with as many strands as both. The diagrams from juxtaposed blocks into a given colour sequence are
free on the left over pairs of diagrams, on the words of the shuffles of the sequence.

## Main definitions

* `FloerLinks.Webster.blockJuxtapose`: juxtaposition into the algebra of all the strands.

## Main results

* `FloerLinks.Webster.isLeftFree_blockJuxtapose`: the freeness.
-/

noncomputable section

universe u v

open Canon.KLR Canon.KLR.SizeAlgebra
open scoped TensorProduct Classical

namespace FloerLinks.Webster

variable {I : Type u} {D : Canon.CartanDatum I} {k : Type v} [Field k]
  (P : Canon.KLRParameters D k) (ν ν' : I →₀ ℕ)

/-- Juxtaposition of two weights, as a map to the algebra of all the strands. -/
def blockJuxtapose :
    Canon.KLR.KLRAlgebra P ν ⊗[k] Canon.KLR.KLRAlgebra P ν' →ₙ+* SizeAlgebra P (size (ν + ν')) where
  toFun c := Pi.single (⟨ν + ν', rfl⟩ : SizeWeight I (size (ν + ν'))) (juxtapose P ν ν' c)
  map_zero' := by rw [map_zero, Pi.single_zero]
  map_add' c d := by rw [map_add, Pi.single_add]
  map_mul' c d := by rw [map_mul, Pi.single_mul]

variable {P ν ν'}

theorem blockJuxtapose_apply (c : Canon.KLR.KLRAlgebra P ν ⊗[k] Canon.KLR.KLRAlgebra P ν') :
    blockJuxtapose P ν ν' c = Pi.single ⟨ν + ν', rfl⟩ (juxtapose P ν ν' c) :=
  rfl

/-- A single factor times an element is the product inside that factor. -/
theorem single_mul_apply {N : ℕ} (μ : SizeWeight I N) (r : Canon.KLR.KLRAlgebra P μ.1)
    (y : SizeAlgebra P N) :
    Pi.single (M := fun μ : SizeWeight I N => Canon.KLR.KLRAlgebra P μ.1) μ r * y =
      Pi.single μ (r * y μ) := by
  funext μ'
  by_cases h : μ' = μ
  · subst h; simp
  · simp [Pi.mul_apply, Pi.single_eq_of_ne h]

/-- An element times a single factor is the product inside that factor. -/
theorem mul_single_apply {N : ℕ} (μ : SizeWeight I N) (r : Canon.KLR.KLRAlgebra P μ.1)
    (y : SizeAlgebra P N) :
    y * Pi.single (M := fun μ : SizeWeight I N => Canon.KLR.KLRAlgebra P μ.1) μ r =
      Pi.single μ (y μ * r) := by
  funext μ'
  by_cases h : μ' = μ
  · subst h; simp
  · simp [Pi.mul_apply, Pi.single_eq_of_ne h]

/-- **The diagrams from juxtaposed blocks into a sequence are free on the shuffles.** -/
theorem isLeftFree_blockJuxtapose (s : Seq (ν + ν')) :
    IsLeftFree (blockJuxtapose P ν ν') (E P s.1)
      (fun f : Shuffle ν ν' s => e P f.leftSeq ⊗ₜ[k] e P f.rightSeq)
      (fun f : Shuffle ν ν' s => Pi.single ⟨ν + ν', rfl⟩
        (crossingWord P (ν + ν') (shuffleLetters 0 f.1) * e P s)) := by
  let μ : SizeWeight I (size (ν + ν')) := ⟨ν + ν', rfl⟩
  have hE : E (n := size (ν + ν')) P s.1 μ = e P s := E_apply μ s
  have hsum : ∀ c : Shuffle ν ν' s → Canon.KLR.KLRAlgebra P ν ⊗[k] Canon.KLR.KLRAlgebra P ν',
      ∑ f, blockJuxtapose P ν ν' (c f) * Pi.single μ
        (crossingWord P (ν + ν') (shuffleLetters 0 f.1) * e P s) =
      Pi.single μ (shuffleMap P s c) := fun c => by
    rw [shuffleMap_apply]
    exact (Finset.sum_congr rfl fun f _ => (Pi.single_mul (i := μ) _ _).symm).trans
      (map_sum (AddMonoidHom.single
        (fun μ : SizeWeight I (size (ν + ν')) => Canon.KLR.KLRAlgebra P μ.1) μ) _ _).symm
  refine ⟨fun f => ?_, fun f => ?_, fun f => ?_, fun y h₁ h₂ => ?_, fun c hc h => ?_⟩
  · rw [IsIdempotentElem, Algebra.TensorProduct.tmul_mul_tmul, e_mul_self, e_mul_self]
  · rw [single_mul_apply, hE, mul_assoc, e_mul_self]
  · have hw : f.leftSeq.append f.rightSeq = wordSeq (shuffleLetters 0 f.1) s := Seq.ext (by
      have := (crossingWord_shuffleLetters_mem_degreePiece P f.1 s.1 [] s f.length_eq rfl).1
      simpa [Shuffle.leftSeq, Shuffle.rightSeq] using this.symm)
    rw [blockJuxtapose_apply, ← Pi.single_mul, juxtapose_e, hw, crossingWord_mul_e, ← mul_assoc,
      e_mul_self]
  · obtain ⟨c, hc, hs⟩ := exists_shuffleMap_eq P s (y μ)
    refine ⟨Finsupp.equivFunOnFinite.symm c, fun f => hc f, ?_⟩
    rw [Finsupp.sum_fintype _ _ fun f => by rw [map_zero, zero_mul]]
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
    rw [hsum, hs]
    conv_rhs => rw [← h₂, ← h₁, Algebra.TensorProduct.one_def, blockJuxtapose_apply,
      juxtapose_one, single_mul_apply, single_mul_apply]
    rw [hE]
  · have h0 : shuffleMap P s ⇑c = 0 := by
      rw [Finsupp.sum_fintype _ _ fun f => by rw [map_zero, zero_mul], hsum] at h
      simpa using congrFun h μ
    exact Finsupp.ext (congrFun (shuffleMap_injective P (c := ⇑c) (c' := 0) hc
      (fun f => zero_mul _) (by rw [h0, map_zero])))

end FloerLinks.Webster

end
