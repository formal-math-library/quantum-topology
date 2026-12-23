import Canon.Lemmas.BraidRep.Basic

/-!
# The braid group on a tensor power: the formula of the source

Etingof, Gelaki, Nikshych and Ostrik (*Tensor categories*, Remark 8.2.5) let the generator `σ_i` of
the braid group act on the `n`-th tensor power of an object `V` by the braiding `c_{V,V}` on the
factors `i` and `i + 1`, tensored on both sides with identities. Here the formula is proved for
`BraidRep.rep`, in any braided category: the power is cut into its first `i` factors, the next two
and the last ones by associators and unitors alone.

* `Checks.TensorPowerBraids.rep_σ_eq_id_tensor_braiding_tensor_id`: the formula.
-/

namespace Checks.TensorPowerBraids

open CategoryTheory MonoidalCategory BraidRep

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The tensor power of `k + i + 2` factors, cut into the first `i`, the next two and the last `k`
factors by the associativity and unit constraints. -/
def cut (X : C) (k : ℕ) :
    (i : ℕ) → (tensorPow X (k + i + 2) ≅ tensorPow X i ⊗ (X ⊗ X) ⊗ tensorPow X k)
  | 0 => (α_ X X (tensorPow X k)).symm ≪≫ (λ_ _).symm
  | i + 1 => whiskerLeftIso X (cut X k i) ≪≫ (α_ X (tensorPow X i) _).symm

/-- The generator that crosses the strands `i` and `i + 1` acts by the braiding of `X` with itself
on the factors `i` and `i + 1`, and by identities on the first `i` and the last `k` factors. -/
theorem rep_σ_eq_id_tensor_braiding_tensor_id [BraidedCategory C] (X : C) (k i : ℕ) :
    (rep X (k + i + 2) (Braid.BraidGroup.σ ⟨i, by omega⟩)).hom =
      (cut X k i).hom ≫ (𝟙 (tensorPow X i) ⊗ₘ (β_ X X).hom ⊗ₘ 𝟙 (tensorPow X k)) ≫
        (cut X k i).inv := by
  induction i with
  | zero =>
    refine (rep_σ_zero_hom X k).trans ?_
    simp [cut]
  | succ i ih =>
    refine (rep_σ_succ_hom X (k + i + 1) ⟨i, by omega⟩).trans ?_
    refine (congrArg (X ◁ ·) ih).trans ?_
    have h {P Q R S : C} (a : P ⟶ Q ⊗ S ⊗ R) (c : S ⟶ S) (b : Q ⊗ S ⊗ R ⟶ P) :
        X ◁ (a ≫ (𝟙 Q ⊗ₘ c ⊗ₘ 𝟙 R) ≫ b) =
          (X ◁ a ≫ (α_ X _ _).inv) ≫ (𝟙 (X ⊗ Q) ⊗ₘ c ⊗ₘ 𝟙 R) ≫ (α_ X _ _).hom ≫ X ◁ b := by
      simp
    exact h _ _ _

end Checks.TensorPowerBraids
