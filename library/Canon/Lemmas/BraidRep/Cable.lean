import Canon.Lemmas.Braid.CableWord
import Canon.Lemmas.BraidRep.Generator

/-!
# Cables of strands in a braided monoidal category

For an object `V` of a monoidal category, the `n`-th tensor power of the `m`-th tensor power of
`V` is the `m n`-th tensor power of `V`: `n` cables of `m` strands each.

* `BraidRep.cableIso V m n`: the isomorphism `(V^{⊗m})^{⊗n} ≅ V^{⊗(m n)}`.
* `BraidRep.genNat V M i`: the braiding of the strands `i`, `i + 1` of `V^{⊗M}`, for a natural
  number `i`; the identity when there are no such strands.
* `BraidRep.genWord V M w`: the composite of the braidings at the positions listed by `w`, the
  first of the list first.
-/

namespace BraidRep

open CategoryTheory MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The isomorphism `(V^{⊗m})^{⊗n} ≅ V^{⊗(m n)}` that rebrackets `n` cables of `m` strands to
the right. -/
def cableIso (V : C) (m : ℕ) : (n : ℕ) → (tensorPow (tensorPow V m) n ≅ tensorPow V (m * n))
  | 0 => Iso.refl _
  | n + 1 => whiskerLeftIso (tensorPow V m) (cableIso V m n) ≪≫ tensorPowMul V m (m * n)

variable [BraidedCategory C]

/-- The braiding of the strands `i`, `i + 1` of `V^{⊗M}`, for a natural number `i`: the
identity when `M ≤ i + 1`, that is when there are no such strands. -/
def genNat (V : C) : (M : ℕ) → ℕ → (tensorPow V M ⟶ tensorPow V M)
  | 0, _ => 𝟙 _
  | 1, _ => 𝟙 _
  | M + 2, 0 => (braidFirst V (tensorPow V M)).hom
  | M + 2, i + 1 => V ◁ genNat V (M + 1) i

theorem genNat_succ (V : C) (M i : ℕ) :
    genNat V (M + 2) (i + 1) = V ◁ genNat V (M + 1) i := rfl

/-- In range, `genNat` is the braid generator `gen`. -/
theorem genNat_eq_gen (V : C) : ∀ (n : ℕ) (i : Fin n), genNat V (n + 1) i = (gen V n i).hom
  | 0, i => i.elim0
  | n + 1, i => by
    induction i using Fin.cases with
    | zero => rfl
    | succ j =>
      change V ◁ genNat V (n + 1) j = V ◁ (gen V n j).hom
      rw [genNat_eq_gen V n j]

/-- The composite of the braidings of `V^{⊗M}` at the positions listed by `w`, the first of
the list first. -/
def genWord (V : C) (M : ℕ) (w : List ℕ) : tensorPow V M ⟶ tensorPow V M :=
  (w.map (genNat V M)).foldr (· ≫ ·) (𝟙 _)

theorem genWord_nil (V : C) (M : ℕ) : genWord V M [] = 𝟙 _ := rfl

theorem genWord_cons (V : C) (M i : ℕ) (w : List ℕ) :
    genWord V M (i :: w) = genNat V M i ≫ genWord V M w := rfl

theorem genWord_append (V : C) (M : ℕ) (w w' : List ℕ) :
    genWord V M (w ++ w') = genWord V M w ≫ genWord V M w' := by
  induction w with
  | nil => rw [List.nil_append, genWord_nil, Category.id_comp]
  | cons i w ih => rw [List.cons_append, genWord_cons, genWord_cons, ih, Category.assoc]

end BraidRep
