import Canon.AlgebraicTopology.FactorizationHomology.GluingPattern
import Canon.Lemmas.BraidRep.Basic
import Canon.Lemmas.Semisimple.HandlePower
import Canon.Lemmas.TensorCat.VerlindeGenus
import Canon.ReshetikhinTuraev.StateSpace
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# The state space as morphisms into powers of the coend

Let `C` be a braided linear category over a field `k` with right duals and finitely many classes
of simple objects, and let `X` be an object isomorphic to `⨁ V* ⊗ V`, the sum over the
representatives of these classes.  The braiding identifies `X` with the handle object
`⨁ V ⊗ V*`, so the morphisms from the unit object into the left-bracketed power `X ^ g` form the
Reshetikhin–Turaev state space of genus `g`.

## Main results

* `AGS.nonempty_linearEquiv_unit_hom`: `(𝟙 ⟶ X ^ g) ≃ₗ[k] V_g`.
* `AGS.finrank_stateSpace_eq`: in a modular category over an algebraically closed field,
  `dim V_g = w ^ (g - 1) * ∑ d(V) ^ (2 - 2 g)` for `w = ∑ d(V) ^ 2`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

namespace AGS

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The left-bracketed and the right-bracketed tensor powers of an object are isomorphic. -/
theorem nonempty_tensorPow_iso (X : C) :
    ∀ n : ℕ, Nonempty (GluingPattern.tensorPow X n ≅ BraidRep.tensorPow X n)
  | 0 => ⟨Iso.refl _⟩
  | n + 1 =>
    let ⟨e⟩ := nonempty_tensorPow_iso X n
    ⟨whiskerRightIso e X ≪≫ (Semisimple.tensorPowSuccIso X n).symm⟩

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [BraidedCategory C]
  [RightRigidCategory C] [HasFiniteBiproducts C] [Fintype (TensorCat.SimpleClass C)]

/-- For an object `X` isomorphic to the sum of the `V* ⊗ V`, the morphisms from the unit object
into the left-bracketed power `X ^ g` form the state space of genus `g`. -/
theorem nonempty_linearEquiv_unit_hom (X : C)
    (e : (biproduct fun a : TensorCat.SimpleClass C => (a.outᘁ : C) ⊗ a.out) ≅ X) (g : ℕ) :
    Nonempty ((𝟙_ C ⟶ GluingPattern.tensorPow X g) ≃ₗ[k]
      ReshetikhinTuraev.stateSpace k C g) := by
  obtain ⟨p⟩ := nonempty_tensorPow_iso X g
  have q : X ≅ ReshetikhinTuraev.handleObject C :=
    e.symm ≪≫ biproduct.mapIso fun a => β_ (a.outᘁ : C) a.out
  exact ⟨Linear.homCongr k (Iso.refl (𝟙_ C)) (p ≪≫ BraidRep.tensorPowCongr q g)⟩

/-- **The Verlinde number.**  In a modular category over an algebraically closed field, the state
space of genus `g` has dimension `w ^ (g - 1) * ∑ d(V) ^ (2 - 2 g)`, where `w = ∑ d(V) ^ 2`. -/
theorem finrank_stateSpace_eq [IsAlgClosed k] [TensorCat.IsFusion k C] {θ : 𝟭 C ≅ 𝟭 C}
    (h : TensorCat.IsModular k θ) (g : ℕ) :
    (Module.finrank k (ReshetikhinTuraev.stateSpace k C g) : k) =
      TensorCat.premodularDim k θ ^ ((g : ℤ) - 1) *
        ∑ᶠ a : TensorCat.SimpleClass C,
          TensorCat.ribbonScalarDim k θ a.out ^ (2 - 2 * (g : ℤ)) := by
  obtain ⟨D, hD⟩ := IsAlgClosed.exists_pow_nat_eq (TensorCat.premodularDim k θ) two_pos
  refine (TensorCat.IsModular.natCast_finrank_unit_hom_tensorPow k h hD g).trans ?_
  rw [finsum_eq_sum_of_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [div_zpow, ← hD, ← zpow_natCast D 2, ← zpow_mul, div_eq_mul_inv, ← zpow_neg, neg_sub]
  congr 2
  push_cast
  ring

end AGS
