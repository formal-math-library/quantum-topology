import Canon.Lemmas.BMW.MarkovModel.Level
import Mathlib.Algebra.Algebra.Subalgebra.MulOpposite
import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Group.Units.Opposite
import Mathlib.RingTheory.Finiteness.Basic

/-!
# The opposite model

The presentation of the Birman–Murakami–Wenzl algebras reads the same from right to left, so the
opposite algebra of a model is again a model. A fact about left multiplication in a model gives
in this way the one about right multiplication.

## Main definitions

* `BMW.MarkovModel.op`: the opposite model.
-/

open MulOpposite

namespace BMW

/-- The levels of the opposite generators are the opposites of the levels. -/
theorem mem_levelOf_op {B : Type*} [Ring B] [Algebra ℂ B] (G : ℕ → Bˣ) (E : ℕ → B) (n : ℕ)
    (a : Bᵐᵒᵖ) :
    a ∈ levelOf (fun i => Units.opEquiv.symm (op (G i))) (fun i => op (E i)) n ↔
      a.unop ∈ levelOf G E n := by
  rw [← Subalgebra.mem_op, levelOf, levelOf, Subalgebra.op_adjoin]
  have hset : ∀ f : ℕ → B, (fun i => op (f i)) '' {i | i + 1 < n} =
      unop ⁻¹' (f '' {i | i + 1 < n}) := fun f =>
    Set.ext fun b => ⟨fun ⟨i, hi, e⟩ => ⟨i, hi, e ▸ rfl⟩,
      fun ⟨i, hi, e⟩ => ⟨i, hi, unop_injective e⟩⟩
  rw [Set.preimage_union, ← hset, ← hset]
  rfl

namespace MarkovModel

variable {r q : ℂˣ} {B : Type*} [Ring B] [Algebra ℂ B] (M : MarkovModel r q B)

/-- The opposite model. -/
noncomputable def op : MarkovModel r q Bᵐᵒᵖ where
  G i := Units.opEquiv.symm (MulOpposite.op (M.G i))
  E i := MulOpposite.op (M.E i)
  relations n := by
    have h := M.relations n
    constructor
    · exact fun i => unop_injective (h.e_mul_e i)
    · intro i j hij
      refine unop_injective ?_
      simpa [← mul_assoc] using h.braid i j hij
    · exact fun i j hij => unop_injective (h.g_comm i j hij).symm
    · exact fun i j hij => unop_injective (h.g_e_comm i j hij).symm
    · exact fun i j hij => unop_injective (h.e_comm i j hij).symm
    · intro i j hij
      refine unop_injective ?_
      simpa [← mul_assoc] using h.e_e_e i j hij
    · intro i j hij
      refine unop_injective ?_
      simpa [← mul_assoc] using h.e_g_g i j hij
    · intro i j hij
      refine unop_injective ?_
      simpa [← mul_assoc] using h.g_g_e i j hij
    · exact fun i => unop_injective (h.skein i)
    · exact fun i => unop_injective (h.e_mul_g i)
    · exact fun i => unop_injective (h.g_mul_e i)
    · intro i j hij
      refine unop_injective ?_
      simpa [← mul_assoc] using h.e_g_e i j hij
  tr := M.tr ∘ₗ (opLinearEquiv ℂ).symm.toLinearMap
  tr_one := M.tr_one
  tr_mul_comm _ _ := M.tr_mul_comm _ _
  tr_mul_G n a ha := (M.tr_mul_comm _ _).trans (M.tr_mul_G n _ ((mem_levelOf_op _ _ _ a).1 ha))
  tr_mul_E n a ha := (M.tr_mul_comm _ _).trans (M.tr_mul_E n _ ((mem_levelOf_op _ _ _ a).1 ha))
  nondegenerate n a ha h := unop_injective <| M.nondegenerate n _ ((mem_levelOf_op _ _ _ a).1 ha)
    fun b hb => (M.tr_mul_comm _ _).trans (h _ ((mem_levelOf_op _ _ _ (MulOpposite.op b)).2 hb))
  finite n := by
    have := M.finite n
    let f : levelOf M.G M.E n →ₗ[ℂ] levelOf (fun i => Units.opEquiv.symm (MulOpposite.op (M.G i)))
        (fun i => MulOpposite.op (M.E i)) n :=
      { toFun := fun a => ⟨MulOpposite.op (a : B), (mem_levelOf_op _ _ _ _).2 a.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact Module.Finite.of_surjective f fun a =>
      ⟨⟨a.1.unop, (mem_levelOf_op _ _ _ _).1 a.2⟩, rfl⟩

/-- The levels of the opposite model are the opposites of the levels. -/
theorem mem_op_level {n : ℕ} {a : Bᵐᵒᵖ} : a ∈ M.op.level n ↔ a.unop ∈ M.level n :=
  mem_levelOf_op _ _ _ a

end MarkovModel

end BMW
