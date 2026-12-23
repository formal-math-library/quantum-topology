/-
Tests for tensor products of lists of representations.
-/
import Canon.Hopf.FDRep.TensorList
import Canon.Lemmas.Hopf.Representation
import Canon.Lemmas.Hopf.SweedlerRep
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Tests for `Hopf.FDRep.tensorList`

* The empty product is the trivial representation, one factor gives that factor, the product is
  built factor by factor in the order of the list, and the dimensions multiply.
* On pure tensors of two factors a group-like element acts on both and a skew-primitive one by
  its coproduct in the order of the list; for Sweedler's algebra the signs show the order.
-/

namespace Hopf

namespace FDRepTensorListSanity

universe u v

open CategoryTheory
open scoped TensorProduct

variable {k : Type u} {A : Type v} [Field k] [Ring A] [Bialgebra k A]

/-- Value. The empty product is the ground field with the counit. -/
theorem tensorList_nil : FDRep.tensorList ([] : List (FDRep k A)) = FDRep.trivial k A := rfl

/-- Value. The product begins with the first factor. -/
theorem tensorList_cons (M : FDRep k A) (l : List (FDRep k A)) :
    FDRep.tensorList (M :: l) = M.tensor (FDRep.tensorList l) := rfl

/-- Property. A product of one factor is isomorphic to the factor. -/
theorem tensorList_singleton (M : FDRep k A) : Nonempty (FDRep.tensorList [M] ≅ M) :=
  ⟨FDRep.ridIso M⟩

/-- Property. A product of two factors is isomorphic to their tensor product. -/
theorem tensorList_pair (M N : FDRep k A) :
    Nonempty (FDRep.tensorList [M, N] ≅ M.tensor N) :=
  ⟨(FDRep.associator M N (FDRep.trivial k A)).symm ≪≫ FDRep.ridIso (M.tensor N)⟩

/-- Value. A group-like element acts on each factor of a product of two. -/
theorem tensorList_pair_apply_groupLike {g : A} (hg : IsGroupLikeElem k g) (M N : FDRep k A)
    (m : M.V) (n : N.V) :
    (FDRep.tensorList [M, N]).ρ g (m ⊗ₜ[k] (n ⊗ₜ[k] (1 : k))) =
      M.ρ g m ⊗ₜ[k] (N.ρ g n ⊗ₜ[k] (1 : k)) := by
  show tensorRep M.ρ (tensorRep N.ρ (trivialRep k A)) g (m ⊗ₜ[k] (n ⊗ₜ[k] (1 : k))) =
    (M.ρ g m ⊗ₜ[k] (N.ρ g n ⊗ₜ[k] (1 : k)) : M.V ⊗[k] (N.V ⊗[k] k))
  simp [tensorRep_of_isGroupLikeElem _ _ hg, trivialRep, hg.counit_eq_one]

/-- Value. An element with `Δ a = a ⊗ g + 1 ⊗ a` acts on the first factor with `g` on the second,
and on the second with nothing on the first. -/
theorem tensorList_pair_apply_skewPrimitive {a g : A} (hg : IsGroupLikeElem k g)
    (ha : Coalgebra.comul (R := k) a = a ⊗ₜ[k] g + 1 ⊗ₜ[k] a)
    (hε : Coalgebra.counit (R := k) a = 0) (M N : FDRep k A) (m : M.V) (n : N.V) :
    (FDRep.tensorList [M, N]).ρ a (m ⊗ₜ[k] (n ⊗ₜ[k] (1 : k))) =
      M.ρ a m ⊗ₜ[k] (N.ρ g n ⊗ₜ[k] (1 : k)) + m ⊗ₜ[k] (N.ρ a n ⊗ₜ[k] (1 : k)) := by
  show tensorRep M.ρ (tensorRep N.ρ (trivialRep k A)) a (m ⊗ₜ[k] (n ⊗ₜ[k] (1 : k))) =
    (M.ρ a m ⊗ₜ[k] (N.ρ g n ⊗ₜ[k] (1 : k)) + m ⊗ₜ[k] (N.ρ a n ⊗ₜ[k] (1 : k)) :
      M.V ⊗[k] (N.V ⊗[k] k))
  simp [tensorRep_of_comul_eq _ _ ha, tensorRep_of_isGroupLikeElem _ _ hg, trivialRep,
    hg.counit_eq_one, hε]

/-- Example. On the square of the plane of Sweedler's algebra `x` sends `e₁ ⊗ e₁` to
`e₁ ⊗ e₀ - e₀ ⊗ e₁`: the coproduct is taken in the order of the list. -/
theorem tensorList_sweedler :
    let P : FDRep ℚ (Sweedler ℚ) := { V := Fin 2 → ℚ, ρ := Sweedler.rep }
    let e : Fin 2 → (Fin 2 → ℚ) := fun i => Pi.single i 1
    (FDRep.tensorList [P, P]).ρ Sweedler.x (e 1 ⊗ₜ[ℚ] (e 1 ⊗ₜ[ℚ] (1 : ℚ))) =
      e 1 ⊗ₜ[ℚ] (e 0 ⊗ₜ[ℚ] (1 : ℚ)) - e 0 ⊗ₜ[ℚ] (e 1 ⊗ₜ[ℚ] (1 : ℚ)) := by
  intro P e
  have hg : IsGroupLikeElem ℚ (Sweedler.g : Sweedler ℚ) := ⟨by simp, Sweedler.comul_g⟩
  refine (tensorList_pair_apply_skewPrimitive hg Sweedler.comul_x (by simp) P P (e 1) (e 1)).trans ?_
  have hx : Sweedler.rep (Sweedler.x : Sweedler ℚ) (e 1) = e 0 := by
    ext i
    fin_cases i <;> simp [e, Sweedler.rep_apply, Sweedler.repMatrix_x, Pi.single_apply]
  have hg1 : Sweedler.rep (Sweedler.g : Sweedler ℚ) (e 1) = -e 1 := by
    ext i
    fin_cases i <;> simp [e, Sweedler.rep_apply, Sweedler.repMatrix_g, Pi.single_apply]
  show Sweedler.rep _ (e 1) ⊗ₜ[ℚ] (Sweedler.rep _ (e 1) ⊗ₜ[ℚ] (1 : ℚ)) +
    e 1 ⊗ₜ[ℚ] (Sweedler.rep _ (e 1) ⊗ₜ[ℚ] (1 : ℚ)) = _
  rw [hx, hg1, TensorProduct.neg_tmul, TensorProduct.tmul_neg]
  abel

/-- Property. The dimensions multiply. -/
theorem finrank_tensorList (l : List (FDRep k A)) :
    Module.finrank k (FDRep.tensorList l).V = (l.map fun M => Module.finrank k M.V).prod := by
  induction l with
  | nil => exact Module.finrank_self k
  | cons M l ih =>
    rw [List.map_cons, List.prod_cons, ← ih]
    exact Module.finrank_tensorProduct (R := k) (S := k)

end FDRepTensorListSanity

end Hopf
