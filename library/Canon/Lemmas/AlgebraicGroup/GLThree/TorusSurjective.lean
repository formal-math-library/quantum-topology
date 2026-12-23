/-
The diagonal torus of `GL₃` is a closed subgroup.
-/
import Canon.Lemmas.AlgebraicGroup.GLThree.Torus

/-!
# The diagonal torus of `GL₃` is a closed subgroup

The comorphism `k[GL₃] → k[ℤ³]` of the diagonal torus is surjective: every character of the torus
is the restriction of a function on `GL₃`.
-/

noncomputable section

open HopfAlgebra TensorProduct RootPairingExamples

namespace HopfAlgebra.GLThree

variable {k : Type} [CommRing k]

/-- The comorphism of the diagonal torus sends the diagonal coefficient `x_{aa}` to the
character `e_a`. -/
lemma torusAlgHom_x_diag (a : Fin 3) :
    torusAlgHom k (x a a) = AddMonoidAlgebra.single (e a) 1 := by
  rw [torusAlgHom_x, torusMatrix, if_pos rfl]

/-- The comorphism of the diagonal torus sends the inverse of the determinant to the inverse of
the character `e₁ + e₂ + e₃`. -/
lemma single_mul_torusAlgHom_dinv :
    (AddMonoidAlgebra.single (e 0 + e 1 + e 2) 1 : AddMonoidAlgebra k XG) *
      torusAlgHom k dinv = 1 := by
  have hd := congrArg (torusAlgHom k) (det_mul_dinv (k := k))
  rw [map_mul, map_one, map_det3] at hd
  have hdet : (det3 fun i j => torusAlgHom k (x i j)) =
      AddMonoidAlgebra.single (e 0 + e 1 + e 2) 1 := by
    rw [← det3_torusMatrix]
    exact congrArg det3 (funext fun i => funext fun j => torusAlgHom_x i j)
  rwa [hdet] at hd

/-- The comorphism of the diagonal torus of `GL₃` is surjective. -/
theorem torus_surjective : Function.Surjective (torusGL3 k) := by
  let G : AddSubgroup XG :=
    { carrier := {χ | AddMonoidAlgebra.single χ (1 : k) ∈ (torusAlgHom k).range ∧
        AddMonoidAlgebra.single (-χ) (1 : k) ∈ (torusAlgHom k).range}
      add_mem' := fun {a b} ha hb => by
        refine ⟨?_, ?_⟩
        · have := Subalgebra.mul_mem _ ha.1 hb.1
          rwa [AddMonoidAlgebra.single_mul_single, mul_one] at this
        · have := Subalgebra.mul_mem _ ha.2 hb.2
          rwa [AddMonoidAlgebra.single_mul_single, mul_one, ← neg_add] at this
      zero_mem' := by
        simp only [Set.mem_ofPred_eq, neg_zero, and_self, ← AddMonoidAlgebra.one_def]
        exact Subalgebra.one_mem _
      neg_mem' := fun {a} ha => by simpa only [Set.mem_ofPred_eq, neg_neg, and_comm] using ha }
  -- the character `e_a` is the image of `x_{aa}`, and its inverse is the image of the product
  -- of the two other diagonal coefficients and the inverse of the determinant
  have hG : ∀ a b c : Fin 3, e a + e b + e c = e 0 + e 1 + e 2 → e a ∈ G := by
    intro a b c habc
    refine ⟨⟨x a a, torusAlgHom_x_diag a⟩, ⟨x b b * x c c * dinv, ?_⟩⟩
    change torusAlgHom k (x b b * x c c * dinv) = _
    rw [map_mul, map_mul, torusAlgHom_x_diag, torusAlgHom_x_diag]
    have h1 : (AddMonoidAlgebra.single (e a) 1 : AddMonoidAlgebra k XG) *
        AddMonoidAlgebra.single (e b) 1 * AddMonoidAlgebra.single (e c) 1 *
          torusAlgHom k dinv = 1 := by
      rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, mul_one,
        mul_one, habc]
      exact single_mul_torusAlgHom_dinv
    linear_combination (AddMonoidAlgebra.single (-e a) (1 : k)) * h1 -
      (AddMonoidAlgebra.single (e b) (1 : k) * AddMonoidAlgebra.single (e c) 1 *
        torusAlgHom k dinv) * single_mul_neg (k := k) (e a)
  have h0 : e 0 ∈ G := hG 0 1 2 rfl
  have h1 : e 1 ∈ G := hG 1 0 2 (by decide)
  have h2 : e 2 ∈ G := hG 2 0 1 (by decide)
  have key : ∀ χ : XG, AddMonoidAlgebra.single χ (1 : k) ∈ (torusAlgHom k).range := by
    intro χ
    have : χ = χ.1 • e 0 + χ.2.1 • e 1 + χ.2.2 • e 2 := by
      ext <;> simp [e]
    rw [this]
    exact (G.add_mem (G.add_mem (G.zsmul_mem h0 _) (G.zsmul_mem h1 _)) (G.zsmul_mem h2 _)).1
  intro y
  have : y ∈ (torusAlgHom k).range := by
    induction y using AddMonoidAlgebra.induction_linear with
    | zero => exact Subalgebra.zero_mem _
    | add f g hf hg => exact Subalgebra.add_mem _ hf hg
    | single χ c =>
      have := Subalgebra.smul_mem _ (key χ) c
      rwa [AddMonoidAlgebra.smul_single', mul_one] at this
  exact this

end HopfAlgebra.GLThree
