/-
Vanishing loci with values in projective modules.
-/
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.RingTheory.FinitePresentation

/-!
# Cutting down a represented functor by equations

An equation with values in a projective module `W` on a functor represented by an algebra `B`
cuts out the quotient of `B` by a finitely generated ideal.

* `Module.exists_vanishingIdeal`: the vanishing ideal of an element of `B ⊗ W`.
-/

noncomputable section

open TensorProduct

universe u

namespace Module

variable {A : Type u} [CommRing A]

/-- An element `w` of `B ⊗ W`, with `W` projective, maps to zero exactly along the algebra maps
killing a finitely generated ideal. -/
theorem exists_vanishingIdeal {W : Type*} [AddCommGroup W] [Module A W] [Module.Projective A W]
    {B : Type u} [CommRing B] [Algebra A B] (w : B ⊗[A] W) :
    ∃ J : Ideal B, J.FG ∧ ∀ (S : Type u) [CommRing S] [Algebra A S] (f : B →ₐ[A] S),
      f.toLinearMap.rTensor W w = 0 ↔ ∀ a ∈ J, f a = 0 := by
  classical
  obtain ⟨s, hs⟩ := (Module.projective_def').mp (inferInstance : Module.Projective A W)
  let c : W →₀ B := TensorProduct.finsuppScalarRight A A B W (s.lTensor B w)
  refine ⟨Ideal.span ↑(c.support.image c), ⟨_, rfl⟩, fun S _ _ f ↦ ?_⟩
  have hcoord : ∀ (z : B ⊗[A] W) (i : W),
      TensorProduct.finsuppScalarRight A A S W (s.lTensor S (f.toLinearMap.rTensor W z)) i =
        f (TensorProduct.finsuppScalarRight A A B W (s.lTensor B z) i) := fun z i ↦ by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, Finsupp.add_apply, ha, hb]
    | tmul a v => simp
  have hinj : Function.Injective (s.lTensor S) := by
    refine Function.LeftInverse.injective (g := (Finsupp.linearCombination A id).lTensor S) ?_
    intro z
    rw [← LinearMap.lTensor_comp_apply, hs, LinearMap.lTensor_id, LinearMap.id_apply]
  constructor
  · intro h a ha
    refine (Ideal.span_le (I := RingHom.ker f)).2 ?_ ha
    intro b hb
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hb)
    rw [SetLike.mem_coe, RingHom.mem_ker, ← hcoord, h]
    simp
  · intro h
    refine hinj ((TensorProduct.finsuppScalarRight A A S W).injective (Finsupp.ext fun i ↦ ?_))
    rw [hcoord, map_zero, map_zero, Finsupp.zero_apply]
    by_cases hi : c i = 0
    · rw [show (TensorProduct.finsuppScalarRight A A B W (s.lTensor B w)) i = 0 from hi, map_zero]
    · exact h _ (Ideal.subset_span (Finset.mem_coe.2
        (Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.2 hi))))

end Module
