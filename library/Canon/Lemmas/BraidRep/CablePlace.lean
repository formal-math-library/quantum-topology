import Canon.Lemmas.BraidRep.Cable
import Canon.Lemmas.BraidRep.TemperleyLieb

/-!
# Morphisms placed on the strands of cables

* `BraidRep.placeNat X f M i`: an endomorphism `f` of `X ⊗ X` applied to the strands `i`,
  `i + 1` of `X^{⊗M}`, for a natural number `i`; the identity when there are no such strands.
  The braiding placed in this way is `BraidRep.genNat`.
* `BraidRep.onFactor X f n c`: an endomorphism `f` of `X` applied to the factor `c` of `X^{⊗n}`.
* Rebracketing `V^{⊗a} ⊗ V^{⊗M} ≅ V^{⊗(M + a)}` carries a morphism placed at `i` on the second
  factor to the morphism placed at `i + a` (`tensorPowMul_conj_whiskerLeft_placeNat`), and a
  morphism placed at `i` on the first factor to the morphism placed at `i`
  (`tensorPowMul_conj_whiskerRight_placeNat`).
* Under `BraidRep.cableIso`, a morphism placed at the strands `i`, `i + 1` inside the cable `c`
  of `n` cables of `m` strands is placed at the strands `m c + i`, `m c + i + 1` of `V^{⊗(m n)}`
  (`cableIso_conj_onFactor_placeNat`).
-/

namespace BraidRep

open CategoryTheory MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Place

/-- An endomorphism `f` of `X ⊗ X` applied to the strands `i`, `i + 1` of `X^{⊗M}`, for a
natural number `i`: the identity when `M ≤ i + 1`, that is when there are no such strands. -/
def placeNat (X : C) (f : X ⊗ X ⟶ X ⊗ X) : (M : ℕ) → ℕ → (tensorPow X M ⟶ tensorPow X M)
  | 0, _ => 𝟙 _
  | 1, _ => 𝟙 _
  | M + 2, 0 => onFirstTwo X (tensorPow X M) f
  | M + 2, i + 1 => X ◁ placeNat X f (M + 1) i

variable (X : C) (f : X ⊗ X ⟶ X ⊗ X)

/-- One more strand on the left shifts the position by one. -/
theorem placeNat_succ : ∀ M i : ℕ, placeNat X f (M + 1) (i + 1) = X ◁ placeNat X f M i
  | 0, _ => (MonoidalCategory.whiskerLeft_id X (𝟙_ C)).symm
  | _ + 1, _ => rfl

/-- In range, `placeNat` is `place`. -/
theorem placeNat_eq_place : ∀ (n : ℕ) (i : Fin n), placeNat X f (n + 1) i = place X f n i
  | 0, i => i.elim0
  | n + 1, i => by
    induction i using Fin.cases with
    | zero => rfl
    | succ j =>
      change X ◁ placeNat X f (n + 1) j = X ◁ place X f n j
      rw [placeNat_eq_place n j]

/-- A morphism applied to the first two factors is natural in the remaining factor. -/
theorem onFirstTwo_naturality {Y Y' : C} (g : Y ⟶ Y') :
    onFirstTwo X Y f ≫ X ◁ X ◁ g = X ◁ X ◁ g ≫ onFirstTwo X Y' f := by
  simp only [onFirstTwo, Category.assoc]
  rw [← associator_naturality_right, ← whisker_exchange_assoc,
    associator_inv_naturality_right_assoc]

/-- A morphism applied to the first two factors of `X ⊗ (X ⊗ (A ⊗ B))` is the same morphism
applied to the first two factors of `(X ⊗ (X ⊗ A)) ⊗ B`, up to rebracketing. -/
theorem onFirstTwo_tensor_conj (A B : C) :
    (X ◁ (α_ X A B).inv ≫ (α_ X (X ⊗ A) B).inv) ≫ onFirstTwo X A f ▷ B ≫
        (α_ X (X ⊗ A) B).hom ≫ X ◁ (α_ X A B).hom = onFirstTwo X (A ⊗ B) f := by
  simp only [onFirstTwo, comp_whiskerRight, Category.assoc]
  monoidal

/-- Rebracketing `X^{⊗a} ⊗ X^{⊗M} ≅ X^{⊗(M + a)}` carries a morphism placed at `i` on the
second factor to the morphism placed at `i + a`. -/
theorem tensorPowMul_conj_whiskerLeft_placeNat (M i : ℕ) : ∀ a : ℕ,
    (tensorPowMul X a M).inv ≫ tensorPow X a ◁ placeNat X f M i ≫ (tensorPowMul X a M).hom =
      placeNat X f (M + a) (i + a)
  | 0 => by
    change (λ_ (tensorPow X M)).inv ≫ 𝟙_ C ◁ placeNat X f M i ≫ (λ_ (tensorPow X M)).hom = _
    rw [id_whiskerLeft]
    simp
  | a + 1 => by
    have ih := tensorPowMul_conj_whiskerLeft_placeNat M i a
    change (X ◁ (tensorPowMul X a M).inv ≫ (α_ X (tensorPow X a) (tensorPow X M)).inv) ≫
        (X ⊗ tensorPow X a) ◁ placeNat X f M i ≫ (α_ X (tensorPow X a) (tensorPow X M)).hom ≫
          X ◁ (tensorPowMul X a M).hom = placeNat X f (M + a + 1) (i + a + 1)
    rw [placeNat_succ, ← ih]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, tensor_whiskerLeft,
      Iso.inv_hom_id_assoc]

/-- Rebracketing `X^{⊗a} ⊗ X^{⊗M} ≅ X^{⊗(M + a)}` carries a morphism placed at `i` on the first
factor to the morphism placed at `i`. -/
theorem tensorPowMul_conj_whiskerRight_placeNat (M : ℕ) : ∀ a i : ℕ, i + 1 < a →
    (tensorPowMul X a M).inv ≫ placeNat X f a i ▷ tensorPow X M ≫ (tensorPowMul X a M).hom =
      placeNat X f (M + a) i
  | 0, _, h => absurd h (by omega)
  | 1, _, h => absurd h (by omega)
  | a + 2, 0, _ => by
    change (X ◁ (X ◁ (tensorPowMul X a M).inv ≫ (α_ X (tensorPow X a) (tensorPow X M)).inv) ≫
          (α_ X (X ⊗ tensorPow X a) (tensorPow X M)).inv) ≫
        onFirstTwo X (tensorPow X a) f ▷ tensorPow X M ≫
          (α_ X (X ⊗ tensorPow X a) (tensorPow X M)).hom ≫
            X ◁ ((α_ X (tensorPow X a) (tensorPow X M)).hom ≫ X ◁ (tensorPowMul X a M).hom) =
      onFirstTwo X (tensorPow X (M + a)) f
    have h := onFirstTwo_tensor_conj X f (tensorPow X a) (tensorPow X M)
    simp only [Category.assoc] at h
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [reassoc_of% h, onFirstTwo_naturality, ← MonoidalCategory.whiskerLeft_comp_assoc,
      ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
  | a + 2, i + 1, h => by
    have ih := tensorPowMul_conj_whiskerRight_placeNat M (a + 1) i (by omega)
    change (X ◁ (tensorPowMul X (a + 1) M).inv ≫
          (α_ X (tensorPow X (a + 1)) (tensorPow X M)).inv) ≫
        (X ◁ placeNat X f (a + 1) i) ▷ tensorPow X M ≫
          (α_ X (tensorPow X (a + 1)) (tensorPow X M)).hom ≫
            X ◁ (tensorPowMul X (a + 1) M).hom = X ◁ placeNat X f (M + (a + 1)) i
    rw [← ih]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, whisker_assoc,
      Iso.inv_hom_id_assoc]

end Place

section Factor

variable (X : C)

/-- An endomorphism `f` of `X` applied to the factor `c` of `X^{⊗n}`; the identity when there
is no such factor. -/
def onFactor (f : X ⟶ X) : (n : ℕ) → ℕ → (tensorPow X n ⟶ tensorPow X n)
  | 0, _ => 𝟙 _
  | n + 1, 0 => f ▷ tensorPow X n
  | n + 1, c + 1 => X ◁ onFactor f n c

end Factor

section CableIso

variable (V : C) (f : V ⊗ V ⟶ V ⊗ V)

/-- Under `cableIso`, a morphism placed at the strands `i`, `i + 1` inside the cable `c` of `n`
cables of `m` strands is the morphism placed at the strands `m c + i`, `m c + i + 1` of
`V^{⊗(m n)}`. -/
theorem cableIso_conj_onFactor_placeNat (m : ℕ) {i : ℕ} (hi : i + 1 < m) : ∀ n c : ℕ, c < n →
    (cableIso V m n).inv ≫ onFactor (tensorPow V m) (placeNat V f m i) n c ≫
        (cableIso V m n).hom = placeNat V f (m * n) (m * c + i)
  | 0, _, h => absurd h (by omega)
  | n + 1, 0, _ => by
    have h1 := tensorPowMul_conj_whiskerRight_placeNat V f (m * n) m i hi
    rw [Nat.mul_zero, Nat.zero_add]
    change (_ : tensorPow V (m * n + m) ⟶ _) = placeNat V f (m * n + m) i
    rw [← h1]
    change ((tensorPowMul V m (m * n)).inv ≫ tensorPow V m ◁ (cableIso V m n).inv) ≫
      placeNat V f m i ▷ tensorPow (tensorPow V m) n ≫
        tensorPow V m ◁ (cableIso V m n).hom ≫ (tensorPowMul V m (m * n)).hom = _
    rw [Category.assoc, ← whisker_exchange_assoc, whiskerLeft_inv_hom_assoc]
  | n + 1, c + 1, h => by
    have ih := cableIso_conj_onFactor_placeNat m hi n c (by omega)
    have h2 := tensorPowMul_conj_whiskerLeft_placeNat V f (m * n) (m * c + i) m
    have e : m * (c + 1) + i = m * c + i + m := by rw [Nat.mul_succ]; omega
    rw [e]
    change (_ : tensorPow V (m * n + m) ⟶ _) = placeNat V f (m * n + m) (m * c + i + m)
    rw [← h2, ← ih]
    change ((tensorPowMul V m (m * n)).inv ≫ tensorPow V m ◁ (cableIso V m n).inv) ≫
      tensorPow V m ◁ onFactor (tensorPow V m) (placeNat V f m i) n c ≫
        tensorPow V m ◁ (cableIso V m n).hom ≫ (tensorPowMul V m (m * n)).hom = _
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]

end CableIso

section Braided

variable [BraidedCategory C] (V : C)

/-- `genNat` is the braiding placed on two adjacent strands. -/
theorem genNat_eq_placeNat : ∀ M i : ℕ, genNat V M i = placeNat V (β_ V V).hom M i
  | 0, _ => rfl
  | 1, _ => rfl
  | _ + 2, 0 => rfl
  | M + 2, i + 1 => by
    rw [genNat_succ, genNat_eq_placeNat (M + 1) i]
    rfl

/-- Rebracketing `V^{⊗a} ⊗ V^{⊗M} ≅ V^{⊗(M + a)}` carries the composite of the braidings at the
positions of a word on the second factor to the composite at the positions shifted by `a`. -/
theorem tensorPowMul_conj_whiskerLeft_genWord (M a : ℕ) (w : List ℕ) :
    (tensorPowMul V a M).inv ≫ tensorPow V a ◁ genWord V M w ≫ (tensorPowMul V a M).hom =
      genWord V (M + a) (w.map (· + a)) := by
  induction w with
  | nil =>
    rw [List.map_nil, genWord_nil, genWord_nil, MonoidalCategory.whiskerLeft_id,
      Category.id_comp, Iso.inv_hom_id]
  | cons i w ih =>
    rw [List.map_cons, genWord_cons, genWord_cons, ← ih, genNat_eq_placeNat,
      genNat_eq_placeNat, ← tensorPowMul_conj_whiskerLeft_placeNat V (β_ V V).hom M i a]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, Iso.hom_inv_id_assoc]

end Braided

end BraidRep
