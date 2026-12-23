/-
Multimodules as modules over a tensor product.
-/
import Canon.Lemmas.PiTensorProduct.LiftCommute
import Mathlib.Data.Int.Order.Units

/-!
# Multimodules as modules over a tensor product

A line where several surfaces meet carries a space on which the algebras of the surfaces act, those
of the negative surfaces from the other side.  Such commuting actions are the same as one action of
the tensor product of the algebras and opposite algebras.

* `DefectTQFT.commuting_actions_iff_existsUnique_algHom`: the comparison.
-/

open scoped TensorProduct

namespace DefectTQFT

variable {k ι V : Type*} [Field k] [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module k V]
  {A B : ι → Type*} [∀ i, Ring (A i)] [∀ i, Algebra k (A i)] [∀ i, Ring (B i)]
  [∀ i, Algebra k (B i)] {ε : ι → ℤˣ}

/-- **Multimodules are the modules over a tensor product.**  Let `e i` identify the algebra `B i`
with `A i` where the sign `ε i` is positive and with its opposite where it is negative.  Linear
maps `ρ i` from the `A i` to the endomorphisms of a space are commuting actions, of the algebras or
their opposites as the signs say, if and only if they come from an action of the tensor product of
the `B i`.  It is unique. -/
theorem commuting_actions_iff_existsUnique_algHom (e : ∀ i, A i ≃ₗ[k] B i) (hone : ∀ i, e i 1 = 1)
    (hmul : ∀ i a b, e i (a * b) = if ε i = 1 then e i a * e i b else e i b * e i a)
    (ρ : ∀ i, A i →ₗ[k] Module.End k V) :
    ((∀ i, ρ i 1 = 1) ∧
        (∀ i a b, ρ i (a * b) = if ε i = 1 then ρ i a * ρ i b else ρ i b * ρ i a) ∧
        ∀ i j, i ≠ j → ∀ a b, Commute (ρ i a) (ρ j b)) ↔
      ∃! f : (⨂[k] i, B i) →ₐ[k] Module.End k V,
        ∀ i a, f (PiTensorProduct.singleAlgHom i (e i a)) = ρ i a := by
  refine ⟨fun ⟨h1, h2, h3⟩ => ?_, fun ⟨f, hf, _⟩ => ⟨fun i => ?_, fun i a b => ?_,
    fun i j hij a b => ?_⟩⟩
  · have hm : ∀ i a b, ρ i ((e i).symm (a * b)) = ρ i ((e i).symm a) * ρ i ((e i).symm b) :=
      fun i a b => by
        obtain ⟨a, rfl⟩ := (e i).surjective a
        obtain ⟨b, rfl⟩ := (e i).surjective b
        obtain h | h := eq_or_ne (ε i) 1
        · have h4 := hmul i a b
          rw [if_pos h] at h4
          simp [← h4, h2, h]
        · have h4 := hmul i b a
          rw [if_neg h] at h4
          simp [← h4, h2, h]
    let φ : ∀ i, B i →ₐ[k] Module.End k V := fun i =>
      AlgHom.ofLinearMap (ρ i ∘ₗ (e i).symm.toLinearMap) (by simp [← hone i, h1]) (hm i)
    have hφ : ∀ i a, φ i (e i a) = ρ i a := fun i a => congrArg (ρ i) ((e i).symm_apply_apply a)
    have hc : Pairwise fun i j => ∀ a b, Commute (φ i a) (φ j b) := fun i j hij a b =>
      h3 i j hij _ _
    refine ⟨PiTensorProduct.liftCommute φ hc, fun i a =>
      (PiTensorProduct.liftCommute_single φ hc i (e i a)).trans (hφ i a), fun f hf =>
        PiTensorProduct.liftCommute_unique φ hc f fun i => AlgHom.ext fun b => ?_⟩
    obtain ⟨a, rfl⟩ := (e i).surjective b
    exact (hf i a).trans (hφ i a).symm
  · rw [← hf, hone, map_one, map_one]
  · simp only [← hf, hmul, ← map_mul]
    split_ifs <;> rfl
  · rw [← hf, ← hf, PiTensorProduct.singleAlgHom_apply, PiTensorProduct.singleAlgHom_apply]
    exact (Pi.mulSingle_commute hij _ _).tprod.map f

end DefectTQFT
