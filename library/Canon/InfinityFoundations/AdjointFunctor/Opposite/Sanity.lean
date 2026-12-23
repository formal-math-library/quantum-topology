import Canon.InfinityFoundations.AdjointFunctor.Opposite
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.SSet.JoyalHorn.Dual
import Canon.Lemmas.SSet.NerveOppositeCategory
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# Tests for the opposite infinity-category

* Faces and degeneracies are those of the infinity-category in the reverse order.
* The opposite of a nerve is the nerve of the opposite category.
* A simplicial set is an infinity-category exactly if its opposite is one.
* The natural numbers with their order have a first object and no last one, so they are not
  isomorphic to their opposite.
-/

namespace RefinedNotions.OppositeSanity

universe v u

open CategoryTheory Simplicial Opposite SSet

section General

variable (C : SSet.{u})

/-- The `i`-th face of a simplex is its `(n - i)`-th face in the opposite. -/
theorem face {n : ℕ} (i : Fin (n + 2)) (x : C _⦋n + 1⦌) :
    (oppositeInfinityCategory C).δ i (opObjEquiv.symm x) = opObjEquiv.symm (C.δ i.rev x) :=
  op_δ C i _

/-- The `i`-th degeneracy of a simplex is its `(n - i)`-th degeneracy in the opposite. -/
theorem degeneracy {n : ℕ} (i : Fin (n + 1)) (x : C _⦋n⦌) :
    (oppositeInfinityCategory C).σ i (opObjEquiv.symm x) = opObjEquiv.symm (C.σ i.rev x) :=
  op_σ C i _

/-- A simplicial set is the opposite of its opposite. -/
theorem nonempty_opposite_opposite :
    Nonempty (oppositeInfinityCategory (oppositeInfinityCategory C) ≅ C) :=
  ⟨opFunctorCompOpFunctorIso.app C⟩

/-- A simplicial set is an infinity-category exactly if its opposite is one. -/
theorem quasicategory_opposite_iff :
    (oppositeInfinityCategory C).Quasicategory ↔ C.Quasicategory :=
  ⟨fun _ ↦ have : C.op.op.Quasicategory := JoyalHorn.quasicategory_op
    InfinityCat.quasicategory_of_iso (X := C.op.op) (opFunctorCompOpFunctorIso.app C),
    fun _ ↦ JoyalHorn.quasicategory_op⟩

end General

/-- The opposite of the nerve of a category is the nerve of the opposite category. -/
theorem nonempty_iso_nerve (C : Type u) [Category.{v} C] :
    Nonempty (oppositeInfinityCategory (nerve C) ≅ nerve Cᵒᵖ) :=
  ⟨(nerveOppositeIso C).symm⟩

/-- Some infinity-category is not isomorphic to its opposite: the order of the natural numbers has
a first object and no last one. -/
theorem exists_isEmpty_iso :
    ∃ C : SSet.{0}, C.Quasicategory ∧ IsEmpty (oppositeInfinityCategory C ≅ C) := by
  refine ⟨nerve ℕ, inferInstance, ⟨fun e ↦ ?_⟩⟩
  let x : (nerve ℕ).op _⦋0⦌ := e.inv.app _ (nerveEquiv.symm 0)
  let y : (nerve ℕ).op _⦋0⦌ := opObjEquiv.symm (nerveEquiv.symm (nerveEquiv (opObjEquiv x) + 1))
  let f : (nerve ℕ).Edge (nerveEquiv.symm 0) (e.hom.app _ y) :=
    (nerve.edgeMk (homOfLE (Nat.zero_le _))).ofEq rfl (nerveEquiv.symm_apply_apply _)
  have h := leOfHom (nerve.homEquiv (Edge.mk' (opObjEquiv (f.map e.inv).edge)))
  rw [δ_opObjEquiv, δ_opObjEquiv] at h
  have h₀ : (nerve ℕ).op.δ (Fin.rev 0) (f.map e.inv).edge = x := (f.map e.inv).src_eq
  have h₁ : (nerve ℕ).op.δ (Fin.rev 1) (f.map e.inv).edge = y :=
    (f.map e.inv).tgt_eq.trans (ConcreteCategory.congr_hom (e.hom_inv_id_app _) y)
  rw [h₀, h₁] at h
  exact Nat.not_succ_le_self _ h

end RefinedNotions.OppositeSanity
