/-
Temperley–Lieb generators on the tensor powers of a self-dual object.
-/
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Canon.Lemmas.BraidRep.Kauffman

/-!
# Temperley–Lieb generators on tensor powers

For an object `X` of a monoidal category and an endomorphism `f` of `X ⊗ X`, `BraidRep.place X f
n i` is `f` applied to the tensor factors `i`, `i + 1` of `X^{⊗(n+1)}`, by the recursion that
defines the braid generators `BraidRep.gen`; so `gen X n i` is the braiding placed at `i`
(`gen_hom`, `gen_inv`). Placing is multiplicative and linear in `f`, morphisms placed on
disjoint pairs of factors commute (`place_comm`), and relations between morphisms on three
adjacent factors are carried to all positions by `BraidRep.place₃` (`place_castSucc`,
`place_succ_eq_place₃`).

For an object `V` with an exact pairing with itself, `BraidRep.tl V n i` is the cap followed by
the cup on the factors `i`, `i + 1`. These satisfy the Temperley–Lieb relations (`tl_comp_self`,
`tl_tl_tl`, `tl_tl_tl'`, `tl_comm`), and for a braiding of Kauffman bracket form `A + A⁻¹ U` the
braid generators are `A + A⁻¹ U_i` (`gen_hom_eq`, `gen_inv_eq`, `homRep_σ_eq`, `homRep_σ_inv_eq`).

## Four strands at a tenth root of unity

When `A⁴` is a primitive tenth root of unity the braid group on three strands has finite image,
and the first infinite image appears on four strands. The three endomorphisms `fourVec` of
`V^{⊗4}` span a copy of the three-dimensional irreducible representation of the Temperley–Lieb
algebra (`fourVec_comp_tl`, matrices `tlMat`), on which the braid `σ₀ σ₁⁻¹ σ₂` has trace
`A (2 - A⁴ - 2 A⁻⁴)` (`trace_braid_tlMat`). If this braid had finite order, the trace would be a
sum of three roots of unity (`exists_trace_eq_of_pow_eq_one`), which is impossible
(`Kauffman.mul_ne_add_add`): after replacing a primitive root of unity by a suitable power the
left-hand side has absolute value greater than `3`. Hence the images are infinite
(`pow_ne_one_of_tlMat`, `not_finite_range_homRep_four`, `not_finite_range_rep_four`), also on
the morphisms from `V` to `V^{⊗5}` (`not_finite_range_homRep_five_self`).
-/

namespace BraidRep

open CategoryTheory MonoidalCategory

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Place

/-- The endomorphism of `X ⊗ (X ⊗ Y)` that applies `f` to the first two tensor factors. -/
def onFirstTwo (X Y : C) (f : X ⊗ X ⟶ X ⊗ X) : X ⊗ (X ⊗ Y) ⟶ X ⊗ (X ⊗ Y) :=
  (α_ X X Y).inv ≫ f ▷ Y ≫ (α_ X X Y).hom

/-- The endomorphism of `X^{⊗(n+1)}` that applies `f` to the tensor factors in positions `i`
and `i + 1` (counted from `0`) and is the identity on the other factors. -/
def place (X : C) (f : X ⊗ X ⟶ X ⊗ X) :
    (n : ℕ) → Fin n → (tensorPow X (n + 1) ⟶ tensorPow X (n + 1))
  | 0, i => i.elim0
  | n + 1, i => Fin.cases (onFirstTwo X (tensorPow X n) f) (fun j => X ◁ place X f n j) i

/-- At position `0` the morphism is applied to the first two factors. -/
theorem place_zero (X : C) (f : X ⊗ X ⟶ X ⊗ X) (n : ℕ) :
    place X f (n + 1) 0 = onFirstTwo X (tensorPow X n) f := rfl

/-- At position `j + 1` the morphism is applied at position `j` of the last `n + 1` factors. -/
theorem place_succ (X : C) (f : X ⊗ X ⟶ X ⊗ X) (n : ℕ) (j : Fin n) :
    place X f (n + 1) j.succ = X ◁ place X f n j := rfl

/-- The identity applied to the first two factors is the identity. -/
@[simp]
theorem onFirstTwo_id (X Y : C) : onFirstTwo X Y (𝟙 (X ⊗ X)) = 𝟙 (X ⊗ (X ⊗ Y)) := by
  simp [onFirstTwo]

/-- Applying to the first two factors is multiplicative. -/
theorem onFirstTwo_comp (X Y : C) (f g : X ⊗ X ⟶ X ⊗ X) :
    onFirstTwo X Y (f ≫ g) = onFirstTwo X Y f ≫ onFirstTwo X Y g := by
  simp [onFirstTwo]

/-- A morphism applied to the first two factors commutes with one applied to the others. -/
theorem onFirstTwo_comm (X : C) {Y : C} (f : X ⊗ X ⟶ X ⊗ X) (g : Y ⟶ Y) :
    onFirstTwo X Y f ≫ X ◁ X ◁ g = X ◁ X ◁ g ≫ onFirstTwo X Y f := by
  simp only [onFirstTwo, Category.assoc]
  rw [← associator_naturality_right, ← whisker_exchange_assoc,
    associator_inv_naturality_right_assoc]

/-- The identity placed on two factors is the identity. -/
@[simp]
theorem place_id (X : C) : ∀ (n : ℕ) (i : Fin n), place X (𝟙 (X ⊗ X)) n i = 𝟙 _
  | 0, i => i.elim0
  | n + 1, i => by
    induction i using Fin.cases with
    | zero => exact onFirstTwo_id X _
    | succ j =>
      rw [place_succ, place_id X n j]
      exact MonoidalCategory.whiskerLeft_id _ _

/-- Placing on two factors is multiplicative. -/
theorem place_comp (X : C) (f g : X ⊗ X ⟶ X ⊗ X) : ∀ (n : ℕ) (i : Fin n),
    place X (f ≫ g) n i = place X f n i ≫ place X g n i
  | 0, i => i.elim0
  | n + 1, i => by
    induction i using Fin.cases with
    | zero => exact onFirstTwo_comp X _ f g
    | succ j =>
      change X ◁ place X (f ≫ g) n j = X ◁ place X f n j ≫ X ◁ place X g n j
      rw [place_comp X f g n j, MonoidalCategory.whiskerLeft_comp]

/-- Morphisms applied to disjoint pairs of tensor factors commute. -/
theorem place_comm (X : C) (f g : X ⊗ X ⟶ X ⊗ X) : ∀ (n : ℕ) (i j : Fin n),
    (i : ℕ) + 2 ≤ (j : ℕ) → place X f n i ≫ place X g n j = place X g n j ≫ place X f n i
  | 0, i, _, _ => i.elim0
  | n + 1, i, j, h => by
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => simp at h
      | succ j =>
        induction n with
        | zero => exact j.elim0
        | succ n _ =>
          induction j using Fin.cases with
          | zero => simp at h
          | succ j => exact onFirstTwo_comm X f _
    | succ i =>
      induction j using Fin.cases with
      | zero => simp at h
      | succ j =>
        have h' : (i : ℕ) + 2 ≤ (j : ℕ) := by
          simp only [Fin.val_succ] at h
          omega
        have ih := place_comm X f g n i j h'
        change X ◁ place X f n i ≫ X ◁ place X g n j = X ◁ place X g n j ≫ X ◁ place X f n i
        rw [← MonoidalCategory.whiskerLeft_comp, ih, MonoidalCategory.whiskerLeft_comp]

/-- Morphisms applied to disjoint pairs of tensor factors commute, with the positions in the
other order. -/
theorem place_comm' (X : C) (f g : X ⊗ X ⟶ X ⊗ X) (n : ℕ) (i j : Fin n)
    (h : (j : ℕ) + 2 ≤ (i : ℕ)) : place X f n i ≫ place X g n j = place X g n j ≫ place X f n i :=
  (place_comm X g f n j i h).symm

variable [BraidedCategory C]

/-- The braid generator is the braiding placed on two adjacent factors. -/
theorem gen_hom (X : C) : ∀ (n : ℕ) (i : Fin n), (gen X n i).hom = place X (β_ X X).hom n i
  | 0, i => i.elim0
  | n + 1, i => by
    induction i using Fin.cases with
    | zero => rfl
    | succ j =>
      rw [place_succ, ← gen_hom X n j]
      rfl

/-- The inverse of the braid generator is the inverse braiding placed on two adjacent
factors. -/
theorem gen_inv (X : C) : ∀ (n : ℕ) (i : Fin n), (gen X n i).inv = place X (β_ X X).inv n i
  | 0, i => i.elim0
  | n + 1, i => by
    induction i using Fin.cases with
    | zero =>
      change (braidFirst X (tensorPow X n)).inv = _
      simp [braidFirst, place_zero, onFirstTwo]
    | succ j =>
      rw [place_succ, ← gen_inv X n j]
      rfl

end Place

section Three

/-- The endomorphism of `X ⊗ (X ⊗ (X ⊗ Y))` that applies `h` to the first three tensor
factors. -/
def onFirstThree (X Y : C) (h : X ⊗ (X ⊗ X) ⟶ X ⊗ (X ⊗ X)) :
    X ⊗ (X ⊗ (X ⊗ Y)) ⟶ X ⊗ (X ⊗ (X ⊗ Y)) :=
  (reassoc X Y).inv ≫ h ▷ Y ≫ (reassoc X Y).hom

/-- The endomorphism of `X^{⊗(n+2)}` that applies `h` to the tensor factors in positions `i`,
`i + 1` and `i + 2` (counted from `0`) and is the identity on the other factors. -/
def place₃ (X : C) (h : X ⊗ (X ⊗ X) ⟶ X ⊗ (X ⊗ X)) :
    (n : ℕ) → Fin n → (tensorPow X (n + 2) ⟶ tensorPow X (n + 2))
  | 0, i => i.elim0
  | n + 1, i => Fin.cases (onFirstThree X (tensorPow X n) h) (fun j => X ◁ place₃ X h n j) i

/-- At position `0` the morphism is applied to the first three factors. -/
theorem place₃_zero (X : C) (h : X ⊗ (X ⊗ X) ⟶ X ⊗ (X ⊗ X)) (n : ℕ) :
    place₃ X h (n + 1) 0 = onFirstThree X (tensorPow X n) h := rfl

/-- At position `j + 1` the morphism is applied at position `j` of the last `n + 2` factors. -/
theorem place₃_succ (X : C) (h : X ⊗ (X ⊗ X) ⟶ X ⊗ (X ⊗ X)) (n : ℕ) (j : Fin n) :
    place₃ X h (n + 1) j.succ = X ◁ place₃ X h n j := rfl

/-- The identity applied to the first three factors is the identity. -/
@[simp]
theorem onFirstThree_id (X Y : C) : onFirstThree X Y (𝟙 _) = 𝟙 _ := by
  simp [onFirstThree]

/-- Applying to the first three factors is multiplicative. -/
theorem onFirstThree_comp (X Y : C) (g h : X ⊗ (X ⊗ X) ⟶ X ⊗ (X ⊗ X)) :
    onFirstThree X Y (g ≫ h) = onFirstThree X Y g ≫ onFirstThree X Y h := by
  simp [onFirstThree]

/-- Applying `f` to the first two factors of `X ⊗ (X ⊗ (X ⊗ Y))` is applying to its first three
factors the morphism that applies `f` to the first two factors of `X ⊗ (X ⊗ X)`. -/
theorem onFirstTwo_tensor (X Y : C) (f : X ⊗ X ⟶ X ⊗ X) :
    onFirstTwo X (X ⊗ Y) f = onFirstThree X Y (onFirstTwo X X f) := by
  simp only [onFirstTwo, onFirstThree, reassoc, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, comp_whiskerRight, Category.assoc]
  monoidal

/-- Applying `f` to the second and third factors of `X ⊗ (X ⊗ (X ⊗ Y))` is applying to its
first three factors the morphism `X ◁ f`. -/
theorem whiskerLeft_onFirstTwo (X Y : C) (f : X ⊗ X ⟶ X ⊗ X) :
    X ◁ onFirstTwo X Y f = onFirstThree X Y (X ◁ f) := by
  simp only [onFirstTwo, onFirstThree, reassoc, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  monoidal

/-- The identity placed on three factors is the identity. -/
@[simp]
theorem place₃_id (X : C) : ∀ (n : ℕ) (i : Fin n), place₃ X (𝟙 _) n i = 𝟙 _
  | 0, i => i.elim0
  | n + 1, i => by
    induction i using Fin.cases with
    | zero => exact onFirstThree_id X _
    | succ j =>
      rw [place₃_succ, place₃_id X n j]
      exact MonoidalCategory.whiskerLeft_id _ _

/-- Placing on three factors is multiplicative. -/
theorem place₃_comp (X : C) (g h : X ⊗ (X ⊗ X) ⟶ X ⊗ (X ⊗ X)) : ∀ (n : ℕ) (i : Fin n),
    place₃ X (g ≫ h) n i = place₃ X g n i ≫ place₃ X h n i
  | 0, i => i.elim0
  | n + 1, i => by
    induction i using Fin.cases with
    | zero => exact onFirstThree_comp X _ g h
    | succ j =>
      change X ◁ place₃ X (g ≫ h) n j = X ◁ place₃ X g n j ≫ X ◁ place₃ X h n j
      rw [place₃_comp X g h n j, MonoidalCategory.whiskerLeft_comp]

/-- A morphism placed on the factors `i`, `i + 1` of `X^{⊗(n+2)}`, as a morphism placed on the
three factors `i`, `i + 1`, `i + 2`. -/
theorem place_castSucc (X : C) (f : X ⊗ X ⟶ X ⊗ X) : ∀ (n : ℕ) (i : Fin n),
    place X f (n + 1) i.castSucc = place₃ X (onFirstTwo X X f) n i
  | 0, i => i.elim0
  | n + 1, i => by
    induction i using Fin.cases with
    | zero => exact onFirstTwo_tensor X _ f
    | succ j =>
      change X ◁ place X f (n + 1) j.castSucc = X ◁ place₃ X (onFirstTwo X X f) n j
      rw [place_castSucc X f n j]

/-- A morphism placed on the factors `i + 1`, `i + 2` of `X^{⊗(n+2)}`, as a morphism placed on
the three factors `i`, `i + 1`, `i + 2`. -/
theorem place_succ_eq_place₃ (X : C) (f : X ⊗ X ⟶ X ⊗ X) : ∀ (n : ℕ) (i : Fin n),
    place X f (n + 1) i.succ = place₃ X (X ◁ f) n i
  | 0, i => i.elim0
  | n + 1, i => by
    induction i using Fin.cases with
    | zero => exact whiskerLeft_onFirstTwo X _ f
    | succ j =>
      change X ◁ place X f (n + 1) j.succ = X ◁ place₃ X (X ◁ f) n j
      rw [place_succ_eq_place₃ X f n j]

end Three

section Preadditive

variable [Preadditive C] [MonoidalPreadditive C]

/-- Applying to the first two factors is additive. -/
theorem onFirstTwo_add (X Y : C) (f g : X ⊗ X ⟶ X ⊗ X) :
    onFirstTwo X Y (f + g) = onFirstTwo X Y f + onFirstTwo X Y g := by
  simp [onFirstTwo]

/-- Placing on two factors is additive. -/
theorem place_add (X : C) (f g : X ⊗ X ⟶ X ⊗ X) : ∀ (n : ℕ) (i : Fin n),
    place X (f + g) n i = place X f n i + place X g n i
  | 0, i => i.elim0
  | n + 1, i => by
    induction i using Fin.cases with
    | zero => exact onFirstTwo_add X _ f g
    | succ j =>
      change X ◁ place X (f + g) n j = X ◁ place X f n j + X ◁ place X g n j
      rw [place_add X f g n j, MonoidalPreadditive.whiskerLeft_add]

/-- Applying to the first three factors is additive. -/
theorem onFirstThree_add (X Y : C) (g h : X ⊗ (X ⊗ X) ⟶ X ⊗ (X ⊗ X)) :
    onFirstThree X Y (g + h) = onFirstThree X Y g + onFirstThree X Y h := by
  simp [onFirstThree]

/-- Placing on three factors is additive. -/
theorem place₃_add (X : C) (g h : X ⊗ (X ⊗ X) ⟶ X ⊗ (X ⊗ X)) : ∀ (n : ℕ) (i : Fin n),
    place₃ X (g + h) n i = place₃ X g n i + place₃ X h n i
  | 0, i => i.elim0
  | n + 1, i => by
    induction i using Fin.cases with
    | zero => exact onFirstThree_add X _ g h
    | succ j =>
      change X ◁ place₃ X (g + h) n j = X ◁ place₃ X g n j + X ◁ place₃ X h n j
      rw [place₃_add X g h n j, MonoidalPreadditive.whiskerLeft_add]

variable {k : Type w} [Semiring k] [Linear k C] [MonoidalLinear k C]

/-- Applying to the first two factors commutes with scalars. -/
theorem onFirstTwo_smul (X Y : C) (a : k) (f : X ⊗ X ⟶ X ⊗ X) :
    onFirstTwo X Y (a • f) = a • onFirstTwo X Y f := by
  simp [onFirstTwo]

/-- Placing on two factors commutes with scalars. -/
theorem place_smul (X : C) (a : k) (f : X ⊗ X ⟶ X ⊗ X) : ∀ (n : ℕ) (i : Fin n),
    place X (a • f) n i = a • place X f n i
  | 0, i => i.elim0
  | n + 1, i => by
    induction i using Fin.cases with
    | zero => exact onFirstTwo_smul X _ a f
    | succ j =>
      change X ◁ place X (a • f) n j = a • X ◁ place X f n j
      rw [place_smul X a f n j, MonoidalLinear.whiskerLeft_smul]

/-- Applying to the first three factors commutes with scalars. -/
theorem onFirstThree_smul (X Y : C) (a : k) (h : X ⊗ (X ⊗ X) ⟶ X ⊗ (X ⊗ X)) :
    onFirstThree X Y (a • h) = a • onFirstThree X Y h := by
  simp [onFirstThree]

/-- Placing on three factors commutes with scalars. -/
theorem place₃_smul (X : C) (a : k) (h : X ⊗ (X ⊗ X) ⟶ X ⊗ (X ⊗ X)) : ∀ (n : ℕ) (i : Fin n),
    place₃ X (a • h) n i = a • place₃ X h n i
  | 0, i => i.elim0
  | n + 1, i => by
    induction i using Fin.cases with
    | zero => exact onFirstThree_smul X _ a h
    | succ j =>
      change X ◁ place₃ X (a • h) n j = a • X ◁ place₃ X h n j
      rw [place₃_smul X a h n j, MonoidalLinear.whiskerLeft_smul]

end Preadditive

section TemperleyLiebB

variable (V : C) [ExactPairing V V]

/-- The Temperley–Lieb generator `U_i` of `End(V^{⊗(n+1)})`, for an object `V` with an exact
pairing with itself: the cap followed by the cup on the tensor factors in positions `i` and
`i + 1` (counted from `0`). -/
def tl (n : ℕ) (i : Fin n) : tensorPow V (n + 1) ⟶ tensorPow V (n + 1) :=
  place V (ε_ V V ≫ η_ V V) n i

/-- Distant Temperley–Lieb generators commute. -/
theorem tl_comm (n : ℕ) (i j : Fin n) (h : (i : ℕ) + 2 ≤ (j : ℕ)) :
    tl V n i ≫ tl V n j = tl V n j ≫ tl V n i :=
  place_comm V _ _ n i j h

/-- On three factors: `U₁ U₂ U₁ = U₁`. -/
theorem onFirstTwo_cupCap_whiskerLeft_cupCap :
    onFirstTwo V V (ε_ V V ≫ η_ V V) ≫ V ◁ (ε_ V V ≫ η_ V V) ≫
      onFirstTwo V V (ε_ V V ≫ η_ V V) = onFirstTwo V V (ε_ V V ≫ η_ V V) := by
  simp only [onFirstTwo, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [ExactPairing.evaluation_coevaluation_assoc, ExactPairing.coevaluation_evaluation_assoc]
  simp

/-- On three factors: `U₂ U₁ U₂ = U₂`. -/
theorem whiskerLeft_cupCap_onFirstTwo_cupCap :
    V ◁ (ε_ V V ≫ η_ V V) ≫ onFirstTwo V V (ε_ V V ≫ η_ V V) ≫ V ◁ (ε_ V V ≫ η_ V V) =
      V ◁ (ε_ V V ≫ η_ V V) := by
  simp only [onFirstTwo, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [ExactPairing.coevaluation_evaluation_assoc, ExactPairing.evaluation_coevaluation_assoc]
  simp

/-- The Temperley–Lieb relation `U_i U_{i+1} U_i = U_i`. -/
theorem tl_castSucc_succ_castSucc (n : ℕ) (i : Fin n) :
    tl V (n + 1) i.castSucc ≫ tl V (n + 1) i.succ ≫ tl V (n + 1) i.castSucc =
      tl V (n + 1) i.castSucc := by
  rw [tl, tl, place_castSucc, place_succ_eq_place₃, ← place₃_comp, ← place₃_comp,
    onFirstTwo_cupCap_whiskerLeft_cupCap]

/-- The Temperley–Lieb relation `U_{i+1} U_i U_{i+1} = U_{i+1}`. -/
theorem tl_succ_castSucc_succ (n : ℕ) (i : Fin n) :
    tl V (n + 1) i.succ ≫ tl V (n + 1) i.castSucc ≫ tl V (n + 1) i.succ =
      tl V (n + 1) i.succ := by
  rw [tl, tl, place_castSucc, place_succ_eq_place₃, ← place₃_comp, ← place₃_comp,
    whiskerLeft_cupCap_onFirstTwo_cupCap]

/-- The Temperley–Lieb relation `U_i U_j U_i = U_i` for adjacent positions `j = i + 1`. -/
theorem tl_tl_tl (n : ℕ) (i j : Fin n) (h : (i : ℕ) + 1 = (j : ℕ)) :
    tl V n i ≫ tl V n j ≫ tl V n i = tl V n i := by
  obtain _ | n := n
  · exact i.elim0
  · have hi : (i : ℕ) < n := by have := j.isLt; omega
    obtain ⟨i', rfl, rfl⟩ : ∃ i' : Fin n, i = i'.castSucc ∧ j = i'.succ :=
      ⟨⟨i, hi⟩, Fin.ext rfl, Fin.ext (by simp [← h])⟩
    exact tl_castSucc_succ_castSucc V n _

/-- The Temperley–Lieb relation `U_j U_i U_j = U_j` for adjacent positions `j = i + 1`. -/
theorem tl_tl_tl' (n : ℕ) (i j : Fin n) (h : (i : ℕ) + 1 = (j : ℕ)) :
    tl V n j ≫ tl V n i ≫ tl V n j = tl V n j := by
  obtain _ | n := n
  · exact i.elim0
  · have hi : (i : ℕ) < n := by have := j.isLt; omega
    obtain ⟨i', rfl, rfl⟩ : ∃ i' : Fin n, i = i'.castSucc ∧ j = i'.succ :=
      ⟨⟨i, hi⟩, Fin.ext rfl, Fin.ext (by simp [← h])⟩
    exact tl_succ_castSucc_succ V n _

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

variable {V}

/-- The Temperley–Lieb relation `U_i² = δ U_i` for the loop value `δ`. -/
theorem tl_comp_self {δ : k} (hloop : η_ V V ≫ ε_ V V = δ • 𝟙 (𝟙_ C)) (n : ℕ) (i : Fin n) :
    tl V n i ≫ tl V n i = δ • tl V n i := by
  rw [tl, ← place_comp, ← place_smul]
  congr 1
  rw [Category.assoc, ← Category.assoc (η_ V V), hloop, Linear.smul_comp, Category.id_comp,
    Linear.comp_smul]

variable [BraidedCategory C] {A : k}

/-- For a braiding of Kauffman bracket form `A + A⁻¹ U`, the braid generators on the tensor
powers are `A + A⁻¹ U_i`. -/
theorem gen_hom_eq (hβ : (β_ V V).hom = A • 𝟙 (V ⊗ V) + A⁻¹ • (ε_ V V ≫ η_ V V)) (n : ℕ)
    (i : Fin n) : (gen V n i).hom = A • 𝟙 _ + A⁻¹ • tl V n i := by
  rw [gen_hom, hβ, place_add, place_smul, place_smul, place_id, tl]

/-- For a braiding of Kauffman bracket form `A + A⁻¹ U` with loop value `-A² - A⁻²`, the
inverses of the braid generators on the tensor powers are `A⁻¹ + A U_i`. -/
theorem gen_inv_eq (hA : A ≠ 0) (hloop : η_ V V ≫ ε_ V V = (-(A ^ 2) - A⁻¹ ^ 2) • 𝟙 (𝟙_ C))
    (hβ : (β_ V V).hom = A • 𝟙 (V ⊗ V) + A⁻¹ • (ε_ V V ≫ η_ V V)) (n : ℕ) (i : Fin n) :
    (gen V n i).inv = A⁻¹ • 𝟙 _ + A • tl V n i := by
  rw [gen_inv, Kauffman.braiding_inv hA hloop hβ, place_add, place_smul, place_smul, place_id, tl]

end TemperleyLiebB

section LinearAlgebra

variable {k : Type*} [Field k]


/-- The matrices of the three Temperley–Lieb generators on four strands in their
three-dimensional irreducible representation, for the loop value `δ`. -/
def tlMat (δ : k) : Fin 3 → Matrix (Fin 3) (Fin 3) k :=
  ![!![δ, 1, 0; 0, 0, 0; 0, 0, 0], !![0, 0, 0; 1, δ, 1; 0, 0, 0], !![0, 0, 0; 0, 0, 0; 0, 1, δ]]

variable {H : Type*} [AddCommGroup H] [Module k H]

/-- Nine relations between three maps and three vectors, in matrix form. -/
theorem apply_eq_sum_tlMat (y : Fin 3 → H) (u : Fin 3 → H → H) (δ : k)
    (r00 : u 0 (y 0) = δ • y 0) (r01 : u 1 (y 0) = y 1) (r02 : u 2 (y 0) = 0)
    (r10 : u 0 (y 1) = y 0) (r11 : u 1 (y 1) = δ • y 1) (r12 : u 2 (y 1) = y 2)
    (r20 : u 0 (y 2) = 0) (r21 : u 1 (y 2) = y 1) (r22 : u 2 (y 2) = δ • y 2) (i b : Fin 3) :
    u i (y b) = ∑ a, tlMat δ i a b • y a := by
  fin_cases i <;> fin_cases b <;> simp [tlMat, Fin.sum_univ_three, *]

/-- An endomorphism acting on three vectors by a matrix is intertwined with the matrix by the
linear combination map of the vectors. -/
theorem comp_linearCombination (y : Fin 3 → H) (T : Module.End k H)
    (N : Matrix (Fin 3) (Fin 3) k) (h : ∀ b, T (y b) = ∑ a, N a b • y a) :
    T ∘ₗ Fintype.linearCombination k y = Fintype.linearCombination k y ∘ₗ Matrix.toLin' N := by
  refine LinearMap.ext fun c => ?_
  simp only [LinearMap.comp_apply, Fintype.linearCombination_apply, map_sum, map_smul, h,
    Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [mul_comm]

/-- If an endomorphism of finite order is intertwined with a matrix by an injective linear map,
the matrix has finite order. -/
theorem pow_eq_one_of_comp_eq (Y : (Fin 3 → k) →ₗ[k] H) (hY : Function.Injective Y)
    (T : Module.End k H) (N : Matrix (Fin 3) (Fin 3) k) (h : T ∘ₗ Y = Y ∘ₗ Matrix.toLin' N)
    {n : ℕ} (hT : T ^ n = 1) : N ^ n = 1 := by
  have hpow : ∀ m : ℕ, (T ^ m) ∘ₗ Y = Y ∘ₗ Matrix.toLin' (N ^ m) := by
    intro m
    induction m with
    | zero =>
      rw [pow_zero, pow_zero, Matrix.toLin'_one]
      rfl
    | succ m ih =>
      rw [pow_succ, Module.End.mul_eq_comp, LinearMap.comp_assoc, h, ← LinearMap.comp_assoc, ih,
        LinearMap.comp_assoc, pow_succ, Matrix.toLin'_mul]
  have h1 := hpow n
  rw [hT] at h1
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_one]
  refine LinearMap.ext fun c => hY ?_
  have h2 := congrArg (fun f : (Fin 3 → k) →ₗ[k] H => f c) h1
  simpa using h2.symm

/-- Three vectors on which three endomorphisms act by the matrices `tlMat δ` are linearly
independent as soon as the first is not zero, when `δ ≠ 0` and `δ² ≠ 2`. -/
theorem injective_linearCombination {δ : k} (hδ : δ ≠ 0) (hδ2 : δ ^ 2 ≠ 2) (y : Fin 3 → H)
    (hy : y 0 ≠ 0) (u : Fin 3 → Module.End k H)
    (hrel : ∀ i b, u i (y b) = ∑ a, tlMat δ i a b • y a) :
    Function.Injective (Fintype.linearCombination k y) := by
  have r00 : u 0 (y 0) = δ • y 0 := by simpa [tlMat, Fin.sum_univ_three] using hrel 0 0
  have r01 : u 1 (y 0) = y 1 := by simpa [tlMat, Fin.sum_univ_three] using hrel 1 0
  have r02 : u 2 (y 0) = 0 := by simpa [tlMat, Fin.sum_univ_three] using hrel 2 0
  have r10 : u 0 (y 1) = y 0 := by simpa [tlMat, Fin.sum_univ_three] using hrel 0 1
  have r11 : u 1 (y 1) = δ • y 1 := by simpa [tlMat, Fin.sum_univ_three] using hrel 1 1
  have r12 : u 2 (y 1) = y 2 := by simpa [tlMat, Fin.sum_univ_three] using hrel 2 1
  have r20 : u 0 (y 2) = 0 := by simpa [tlMat, Fin.sum_univ_three] using hrel 0 2
  have r21 : u 1 (y 2) = y 1 := by simpa [tlMat, Fin.sum_univ_three] using hrel 1 2
  have r22 : u 2 (y 2) = δ • y 2 := by simpa [tlMat, Fin.sum_univ_three] using hrel 2 2
  have hy1 : y 1 ≠ 0 := by
    intro h
    rw [h, map_zero] at r10
    exact hy r10.symm
  have hy2 : y 2 ≠ 0 := by
    intro h
    rw [h, map_zero] at r21
    exact hy1 r21.symm
  rw [injective_iff_map_eq_zero]
  intro c hc
  rw [Fintype.linearCombination_apply, Fin.sum_univ_three] at hc
  have e0 := congrArg (u 0) hc
  have e1 := congrArg (u 1) hc
  have e2 := congrArg (u 2) hc
  simp only [map_add, map_smul, map_zero, r00, r01, r02, r10, r11, r12, r20, r21, r22,
    smul_zero, add_zero, zero_add, smul_smul, ← add_smul] at e0 e1 e2
  have f0 : c 0 * δ + c 1 = 0 := (smul_eq_zero.mp e0).resolve_right hy
  have f1 : c 0 + c 1 * δ + c 2 = 0 := (smul_eq_zero.mp e1).resolve_right hy1
  have f2 : c 1 + c 2 * δ = 0 := (smul_eq_zero.mp e2).resolve_right hy2
  have g1 : δ * (c 0 - c 2) = 0 := by linear_combination f0 - f2
  have g2 : c 0 = c 2 := sub_eq_zero.mp ((mul_eq_zero.mp g1).resolve_left hδ)
  have g3 : c 0 * (2 - δ ^ 2) = 0 := by linear_combination f1 - δ * f0 + g2
  have c0 : c 0 = 0 := (mul_eq_zero.mp g3).resolve_right (sub_ne_zero.mpr (Ne.symm hδ2))
  have c2 : c 2 = 0 := by rw [← g2, c0]
  have c1 : c 1 = 0 := by rw [c0, zero_mul, zero_add] at f0; exact f0
  funext i
  fin_cases i <;> simp [c0, c1, c2]

/-- The trace of a complex `3 × 3` matrix of finite order is a sum of three roots of unity. -/
theorem exists_trace_eq_of_pow_eq_one (M : Matrix (Fin 3) (Fin 3) ℂ) {n : ℕ}
    (h : M ^ n = 1) :
    ∃ μ₀ μ₁ μ₂ : ℂ, μ₀ ^ n = 1 ∧ μ₁ ^ n = 1 ∧ μ₂ ^ n = 1 ∧ M.trace = μ₀ + μ₁ + μ₂ := by
  have hs : M.charpoly.Splits := IsAlgClosed.splits _
  have hcard : M.charpoly.roots.card = 3 := by
    rw [Polynomial.splits_iff_card_roots.mp hs, Matrix.charpoly_natDegree_eq_dim]
    simp
  obtain ⟨μ₀, μ₁, μ₂, hroots⟩ := Multiset.card_eq_three.mp hcard
  have hroot : ∀ μ ∈ M.charpoly.roots, μ ^ n = 1 := by
    intro μ hμ
    have h1 : Module.End.HasEigenvalue (Matrix.toLin' M) μ := by
      rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin']
      exact (Polynomial.mem_roots'.mp hμ).2
    obtain ⟨x, hx⟩ := h1.exists_hasEigenvector
    have h2 := hx.pow_apply n
    have h3 : (Matrix.toLin' M) ^ n = 1 := by
      rw [← Matrix.toLin'_pow, h, Matrix.toLin'_one]
      rfl
    rw [h3, Module.End.one_apply] at h2
    have h4 : (1 - μ ^ n) • x = 0 := by
      rw [sub_smul, one_smul, ← h2, sub_self]
    rcases smul_eq_zero.mp h4 with h5 | h5
    · exact (sub_eq_zero.mp h5).symm
    · exact absurd h5 hx.2
  refine ⟨μ₀, μ₁, μ₂, hroot μ₀ ?_, hroot μ₁ ?_, hroot μ₂ ?_, ?_⟩
  · rw [hroots]; simp
  · rw [hroots]; simp
  · rw [hroots]; simp
  · rw [Matrix.trace_eq_sum_roots_charpoly_of_splits hs, hroots]
    simp [add_assoc]

/-- The trace of the braid `σ₀ σ₁⁻¹ σ₂` in the three-dimensional representation. -/
theorem trace_braid_tlMat {A : k} (hA : A ≠ 0) :
    ((A • (1 : Matrix (Fin 3) (Fin 3) k) + A⁻¹ • tlMat (-(A ^ 2) - A⁻¹ ^ 2) 0) *
      (A⁻¹ • (1 : Matrix (Fin 3) (Fin 3) k) + A • tlMat (-(A ^ 2) - A⁻¹ ^ 2) 1) *
      (A • (1 : Matrix (Fin 3) (Fin 3) k) + A⁻¹ • tlMat (-(A ^ 2) - A⁻¹ ^ 2) 2)).trace =
      A * (2 - A ^ 4 - 2 * A⁻¹ ^ 4) := by
  simp [tlMat, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]
  field_simp
  ring

section RootsOfUnity

open Polynomial

/-- The cosine of `3π/5` is at most `-3/10`. -/
theorem Kauffman.cos_three_pi_div_five_le : Real.cos (3 * Real.pi / 5) ≤ -3 / 10 := by
  have h1 : Real.cos (3 * Real.pi / 5) = -Real.cos (2 * (Real.pi / 5)) := by
    rw [← Real.cos_pi_sub]
    congr 1
    ring
  rw [h1, Real.cos_two_mul, Real.cos_pi_div_five]
  have h5 : (0 : ℝ) ≤ 5 := by norm_num
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt h5
  have hs2 : (2.2 : ℝ) ≤ Real.sqrt 5 := by
    rw [show (2.2 : ℝ) = Real.sqrt (2.2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  nlinarith

/-- The complex number `2 - ζ - 2 ζ⁻¹` has absolute value greater than `3` for
`ζ = exp (2πi · 3/10)`. -/
theorem Kauffman.three_lt_norm :
    3 < ‖(2 : ℂ) - Complex.exp (2 * Real.pi * Complex.I * ((3 : ℕ) / (10 : ℕ))) -
      2 * (Complex.exp (2 * Real.pi * Complex.I * ((3 : ℕ) / (10 : ℕ))))⁻¹‖ := by
  have harg : (2 * Real.pi * Complex.I * (((3 : ℕ) : ℂ) / ((10 : ℕ) : ℂ)) : ℂ) =
      ((3 * Real.pi / 5 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, ← Complex.exp_neg]
  have hneg : -(((3 * Real.pi / 5 : ℝ) : ℂ) * Complex.I) =
      ((-(3 * Real.pi / 5) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hneg]
  set c := Real.cos (3 * Real.pi / 5) with hc
  set s := Real.sin (3 * Real.pi / 5) with hs
  have hcs : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have hcle : c ≤ -3 / 10 := Kauffman.cos_three_pi_div_five_le
  have hw : (2 : ℂ) - Complex.exp (((3 * Real.pi / 5 : ℝ) : ℂ) * Complex.I) -
      2 * Complex.exp (((-(3 * Real.pi / 5) : ℝ) : ℂ) * Complex.I) =
      ⟨2 - 3 * c, s⟩ := by
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im, Complex.re_ofNat, Complex.im_ofNat, Real.cos_neg]
      ring
    · simp only [Complex.sub_im, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im, Complex.re_ofNat, Complex.im_ofNat, Real.sin_neg]
      ring
  rw [hw]
  have hsq : (3 : ℝ) ^ 2 < ‖(⟨2 - 3 * c, s⟩ : ℂ)‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq

/-- For `A⁴` a primitive tenth root of unity, `A (2 - A⁴ - 2 A⁻⁴)` is not a sum of three roots
of unity: such a relation would persist after replacing a primitive root of unity by a power of
exponent prime to its order, which can be chosen to turn `A⁴` into `exp (2πi · 3/10)`, and then
the left-hand side has absolute value greater than `3`. -/
theorem Kauffman.mul_ne_add_add {A μ₀ μ₁ μ₂ : ℂ} {n : ℕ} (hn : n ≠ 0)
    (hA : IsPrimitiveRoot (A ^ 4) 10) (h₀ : μ₀ ^ n = 1) (h₁ : μ₁ ^ n = 1) (h₂ : μ₂ ^ n = 1) :
    A * (2 - A ^ 4 - 2 * A⁻¹ ^ 4) ≠ μ₀ + μ₁ + μ₂ := by
  intro h
  have hL0 : 40 * n ≠ 0 := by omega
  have : NeZero (40 * n) := ⟨hL0⟩
  have : NeZero 10 := ⟨by norm_num⟩
  obtain ⟨ξ, hξ⟩ : ∃ ξ : ℂ, IsPrimitiveRoot ξ (40 * n) := ⟨_, Complex.isPrimitiveRoot_exp _ hL0⟩
  have hA40 : A ^ 40 = 1 := by
    have := hA.pow_eq_one
    rwa [← pow_mul] at this
  obtain ⟨a, -, ha⟩ := hξ.eq_pow_of_pow_eq_one (ξ := A) (by rw [pow_mul, hA40, one_pow])
  obtain ⟨m₀, -, hm₀⟩ := hξ.eq_pow_of_pow_eq_one (ξ := μ₀)
    (by rw [mul_comm, pow_mul, h₀, one_pow])
  obtain ⟨m₁, -, hm₁⟩ := hξ.eq_pow_of_pow_eq_one (ξ := μ₁)
    (by rw [mul_comm, pow_mul, h₁, one_pow])
  obtain ⟨m₂, -, hm₂⟩ := hξ.eq_pow_of_pow_eq_one (ξ := μ₂)
    (by rw [mul_comm, pow_mul, h₂, one_pow])
  have hζ' := Complex.isPrimitiveRoot_exp_of_coprime 3 10 (by norm_num) (by norm_num)
  obtain ⟨i, -, hi, hζi⟩ := (hA.isPrimitiveRoot_iff).1 hζ'
  obtain ⟨v, hv⟩ := ZMod.unitsMap_surjective (⟨4 * n, by ring⟩ : 10 ∣ 40 * n)
    (ZMod.unitOfCoprime i hi)
  have hjN : (v : ZMod (40 * n)).val.Coprime (40 * n) := ZMod.val_coe_unit_coprime v
  have hji : (v : ZMod (40 * n)).val ≡ i [MOD 10] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    have := congrArg (fun u : (ZMod 10)ˣ => (u : ZMod 10)) hv
    simp only [ZMod.unitsMap_val, ZMod.coe_unitOfCoprime] at this
    rw [← this, ZMod.natCast_val]
  generalize (v : ZMod (40 * n)).val = j at hjN hji
  let P : ℤ[X] := 2 * X ^ a - X ^ (5 * a) - 2 * X ^ ((4 * (40 * n) - 3) * a) - X ^ m₀ -
    X ^ m₁ - X ^ m₂
  have hP : ∀ x : ℂ, aeval x P = 2 * x ^ a - (x ^ a) ^ 5 - 2 * (x ^ a) ^ (4 * (40 * n) - 3) -
      x ^ m₀ - x ^ m₁ - x ^ m₂ := by
    intro x
    simp only [P, map_sub, map_mul, map_pow, aeval_X, map_ofNat]
    rw [← pow_mul x a 5, ← pow_mul x a, mul_comm a 5, mul_comm a (4 * (40 * n) - 3)]
  have hy : ∀ y : ℂ, y ^ (40 * n) = 1 →
      2 * y - y ^ 5 - 2 * y ^ (4 * (40 * n) - 3) = y * (2 - y ^ 4 - 2 * y⁻¹ ^ 4) := by
    intro y hy
    have hy0 : y ≠ 0 := by
      rintro rfl
      rw [zero_pow hL0] at hy
      exact zero_ne_one hy
    rw [pow_sub₀ y hy0 (by omega : 3 ≤ 4 * (40 * n)), mul_comm 4 (40 * n), pow_mul, hy, one_pow]
    field_simp
  have h0 : aeval ξ P = 0 := by
    rw [hP ξ, ha, hm₀, hm₁, hm₂, hy A (by rw [pow_mul, hA40, one_pow]), h]
    ring
  have hdvd : minpoly ℤ ξ ∣ P :=
    minpoly.isIntegrallyClosed_dvd (hξ.isIntegral (Nat.pos_of_ne_zero hL0)) h0
  have hroot := hξ.pow_isRoot_minpoly hjN
  have h1 : aeval (ξ ^ j) P = 0 := by
    obtain ⟨Q, hQ⟩ := hdvd
    rw [IsRoot.def, eval_map] at hroot
    have hroot' : aeval (ξ ^ j) (minpoly ℤ ξ) = 0 := hroot
    rw [hQ, map_mul, hroot', zero_mul]
  have e : ∀ (x : ℂ) (m : ℕ), ξ ^ m = x → (ξ ^ j) ^ m = x ^ j := by
    intro x m hx
    rw [← hx, ← pow_mul, ← pow_mul, mul_comm]
  rw [hP, e A a ha, e μ₀ m₀ hm₀, e μ₁ m₁ hm₁, e μ₂ m₂ hm₂,
    hy (A ^ j) (by rw [← pow_mul, mul_comm, pow_mul, pow_mul, hA40, one_pow, one_pow])] at h1
  have hAj : (A ^ j) ^ 4 = Complex.exp (2 * Real.pi * Complex.I * ((3 : ℕ) / (10 : ℕ))) := by
    rw [← pow_mul, mul_comm, pow_mul, ← hζi]
    exact pow_eq_pow_of_modEq hji hA.pow_eq_one
  have hn1 : ∀ x : ℂ, x ^ n = 1 → ‖x ^ j‖ = 1 := by
    intro x hx
    rw [norm_pow, Complex.norm_eq_one_of_pow_eq_one hx hn, one_pow]
  have hnA : ‖A ^ j‖ = 1 := by
    rw [norm_pow, Complex.norm_eq_one_of_pow_eq_one hA40 (by norm_num), one_pow]
  have h2 : A ^ j * (2 - (A ^ j) ^ 4 - 2 * (A ^ j)⁻¹ ^ 4) = μ₀ ^ j + μ₁ ^ j + μ₂ ^ j := by
    linear_combination h1
  have h3 := congrArg norm h2
  rw [norm_mul, hnA, one_mul, inv_pow, hAj] at h3
  have h4 : ‖μ₀ ^ j + μ₁ ^ j + μ₂ ^ j‖ ≤ 3 := by
    calc ‖μ₀ ^ j + μ₁ ^ j + μ₂ ^ j‖ ≤ ‖μ₀ ^ j‖ + ‖μ₁ ^ j‖ + ‖μ₂ ^ j‖ := norm_add₃_le
      _ = 3 := by rw [hn1 μ₀ h₀, hn1 μ₁ h₁, hn1 μ₂ h₂]; norm_num
  have h5 := Kauffman.three_lt_norm
  rw [h3] at h5
  exact absurd h4 (not_le.mpr h5)


end RootsOfUnity

/-- For `A⁴` a primitive tenth root of unity, `A` is not zero and the loop value
`δ = -A² - A⁻²` satisfies `δ ≠ 0`, `δ² ≠ 1` and `δ² ≠ 2`. -/
theorem loop_ne_of_isPrimitiveRoot {A : ℂ} (hA : IsPrimitiveRoot (A ^ 4) 10) :
    A ≠ 0 ∧ -(A ^ 2) - A⁻¹ ^ 2 ≠ 0 ∧ (-(A ^ 2) - A⁻¹ ^ 2) ^ 2 ≠ 1 ∧
      (-(A ^ 2) - A⁻¹ ^ 2) ^ 2 ≠ 2 := by
  have hA0 : A ≠ 0 := by
    rintro rfl
    have h := hA.pow_eq_one
    rw [zero_pow (by norm_num), zero_pow (by norm_num)] at h
    exact zero_ne_one h
  have hsq : (-(A ^ 2) - A⁻¹ ^ 2) ^ 2 = A ^ 4 + 2 + (A ^ 4)⁻¹ := by
    field_simp
    ring
  have hndvd : ∀ m : ℕ, ¬ 10 ∣ m → (A ^ 4) ^ m ≠ 1 := fun m hm h => hm (hA.dvd_of_pow_eq_one m h)
  have hζ0 : A ^ 4 ≠ 0 := pow_ne_zero 4 hA0
  refine ⟨hA0, ?_, ?_, ?_⟩
  · intro h
    have h2 : (-(A ^ 2) - A⁻¹ ^ 2) ^ 2 = 0 := by rw [h]; ring
    rw [hsq] at h2
    refine hndvd 2 (by norm_num) ?_
    field_simp at h2
    have h3 : (A ^ 4 + 1) ^ 2 = 0 := by linear_combination h2
    have h4 : A ^ 4 + 1 = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp h3
    linear_combination (A ^ 4 - 1) * h4
  · intro h
    rw [hsq] at h
    refine hndvd 3 (by norm_num) ?_
    field_simp at h
    linear_combination (A ^ 4 - 1) * h
  · intro h
    rw [hsq] at h
    refine hndvd 4 (by norm_num) ?_
    field_simp at h
    linear_combination (A ^ 8 - 1) * h

/-- Products of endomorphisms intertwined with matrices are intertwined with the products. -/
theorem mul_comp_eq {H : Type*} [AddCommGroup H] [Module k H] (Y : (Fin 3 → k) →ₗ[k] H)
    {T₁ T₂ : Module.End k H} {N₁ N₂ : Matrix (Fin 3) (Fin 3) k}
    (h₁ : T₁ ∘ₗ Y = Y ∘ₗ Matrix.toLin' N₁) (h₂ : T₂ ∘ₗ Y = Y ∘ₗ Matrix.toLin' N₂) :
    (T₁ * T₂) ∘ₗ Y = Y ∘ₗ Matrix.toLin' (N₁ * N₂) := by
  rw [Module.End.mul_eq_comp, LinearMap.comp_assoc, h₂, ← LinearMap.comp_assoc, h₁,
    LinearMap.comp_assoc, Matrix.toLin'_mul]

/-- **Infinite order on four strands at a tenth root of unity.** Let three endomorphisms
`u₀, u₁, u₂` of a complex vector space act on three vectors, the first of which is not zero, by
the matrices `tlMat δ` of the Temperley–Lieb generators, for the loop value `δ = -A² - A⁻²`
with `A⁴` a primitive tenth root of unity. Then no positive power of
`(A + A⁻¹ u₀) (A⁻¹ + A u₁) (A + A⁻¹ u₂)` is the identity: its trace on the span of the three
vectors is `A (2 - A⁴ - 2 A⁻⁴)`, which is not a sum of three roots of unity. -/
theorem pow_ne_one_of_tlMat {H : Type*} [AddCommGroup H] [Module ℂ H] {A : ℂ}
    (hA : IsPrimitiveRoot (A ^ 4) 10) (y : Fin 3 → H) (hy : y 0 ≠ 0)
    (u : Fin 3 → Module.End ℂ H)
    (hrel : ∀ i b, u i (y b) = ∑ a, tlMat (-(A ^ 2) - A⁻¹ ^ 2) i a b • y a) {n : ℕ}
    (hn : n ≠ 0) :
    ((A • 1 + A⁻¹ • u 0) * (A⁻¹ • 1 + A • u 1) * (A • 1 + A⁻¹ • u 2)) ^ n ≠ 1 := by
  intro hT
  obtain ⟨hA0, hδ, -, hδ2⟩ := loop_ne_of_isPrimitiveRoot hA
  have hY := injective_linearCombination hδ hδ2 y hy u hrel
  have hgen : ∀ (a b : ℂ) (i : Fin 3), (a • 1 + b • u i) ∘ₗ Fintype.linearCombination ℂ y =
      Fintype.linearCombination ℂ y ∘ₗ
        Matrix.toLin' (a • 1 + b • tlMat (-(A ^ 2) - A⁻¹ ^ 2) i) := by
    intro a b i
    rw [map_add, map_smul, map_smul, Matrix.toLin'_one, LinearMap.add_comp, LinearMap.comp_add,
      LinearMap.smul_comp, LinearMap.smul_comp, LinearMap.comp_smul, LinearMap.comp_smul,
      comp_linearCombination y (u i) _ (hrel i)]
    rfl
  have hM := pow_eq_one_of_comp_eq _ hY _ _
    (mul_comp_eq _ (mul_comp_eq _ (hgen A A⁻¹ 0) (hgen A⁻¹ A 1)) (hgen A A⁻¹ 2)) hT
  obtain ⟨μ₀, μ₁, μ₂, h₀, h₁, h₂, htr⟩ := exists_trace_eq_of_pow_eq_one _ hM
  rw [trace_braid_tlMat hA0] at htr
  exact Kauffman.mul_ne_add_add hn hA h₀ h₁ h₂ htr


end LinearAlgebra


section HomRep

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [BraidedCategory C] {V : C} [ExactPairing V V] {A : k}

/-- For a braiding of Kauffman bracket form `A + A⁻¹ U`, the Artin generator `σ_i` acts on the
morphism spaces `Hom(W, V^{⊗(n+1)})` by `A + A⁻¹ U_i`. -/
theorem homRep_σ_eq (hβ : (β_ V V).hom = A • 𝟙 (V ⊗ V) + A⁻¹ • (ε_ V V ≫ η_ V V)) (W : C)
    (n : ℕ) (i : Fin n) (f : W ⟶ tensorPow V (n + 1)) :
    homRep k W V (n + 1) (Braid.BraidGroup.σ (n := n + 1) i) f =
      A • f + A⁻¹ • (f ≫ tl V n i) := by
  rw [homRep_apply, rep_σ, gen_hom_eq hβ, Preadditive.comp_add, Linear.comp_smul,
    Linear.comp_smul, Category.comp_id]

/-- For a braiding of Kauffman bracket form `A + A⁻¹ U` with loop value `-A² - A⁻²`, the
inverse of the Artin generator `σ_i` acts on the morphism spaces `Hom(W, V^{⊗(n+1)})` by
`A⁻¹ + A U_i`. -/
theorem homRep_σ_inv_eq (hA : A ≠ 0)
    (hloop : η_ V V ≫ ε_ V V = (-(A ^ 2) - A⁻¹ ^ 2) • 𝟙 (𝟙_ C))
    (hβ : (β_ V V).hom = A • 𝟙 (V ⊗ V) + A⁻¹ • (ε_ V V ≫ η_ V V)) (W : C)
    (n : ℕ) (i : Fin n) (f : W ⟶ tensorPow V (n + 1)) :
    homRep k W V (n + 1) (Braid.BraidGroup.σ (n := n + 1) i)⁻¹ f =
      A⁻¹ • f + A • (f ≫ tl V n i) := by
  rw [homRep_apply, map_inv, rep_σ]
  change f ≫ (gen V n i).inv = _
  rw [gen_inv_eq hA hloop hβ, Preadditive.comp_add, Linear.comp_smul,
    Linear.comp_smul, Category.comp_id]

end HomRep

section FourStrands

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] (V : C) [ExactPairing V V]

/-- Three endomorphisms of `V^{⊗4}` spanning a copy of the three-dimensional irreducible
representation of the Temperley–Lieb algebra on four strands: with `U₀`, `U₁`, `U₂` the
Temperley–Lieb generators and `p = 1 - δ⁻¹ U₂`, they are `p U₀`, `p U₀ U₁` and `p U₀ U₁ U₂`
(products in the order of composition). -/
def fourVec (δ : k) : Fin 3 → (tensorPow V 4 ⟶ tensorPow V 4) :=
  ![(𝟙 _ - δ⁻¹ • tl V 3 2) ≫ tl V 3 0,
    (𝟙 _ - δ⁻¹ • tl V 3 2) ≫ tl V 3 0 ≫ tl V 3 1,
    (𝟙 _ - δ⁻¹ • tl V 3 2) ≫ tl V 3 0 ≫ tl V 3 1 ≫ tl V 3 2]

variable {V}

/-- The Temperley–Lieb generators act on the three vectors `fourVec` by the matrices `tlMat`. -/
theorem fourVec_comp_tl {δ : k} (hδ : δ ≠ 0) (hloop : η_ V V ≫ ε_ V V = δ • 𝟙 (𝟙_ C))
    (i b : Fin 3) : fourVec V δ b ≫ tl V 3 i = ∑ a, tlMat δ i a b • fourVec V δ a := by
  have h00 : tl V 3 0 ≫ tl V 3 0 = δ • tl V 3 0 := tl_comp_self hloop 3 0
  have h11 : tl V 3 1 ≫ tl V 3 1 = δ • tl V 3 1 := tl_comp_self hloop 3 1
  have h22 : tl V 3 2 ≫ tl V 3 2 = δ • tl V 3 2 := tl_comp_self hloop 3 2
  have h02 : tl V 3 0 ≫ tl V 3 2 = tl V 3 2 ≫ tl V 3 0 := tl_comm V 3 0 2 (by simp)
  have h010 : tl V 3 0 ≫ tl V 3 1 ≫ tl V 3 0 = tl V 3 0 := tl_tl_tl V 3 0 1 (by simp)
  have h121 : tl V 3 1 ≫ tl V 3 2 ≫ tl V 3 1 = tl V 3 1 := tl_tl_tl V 3 1 2 (by simp)
  have hP : (𝟙 _ - δ⁻¹ • tl V 3 2) ≫ tl V 3 2 = 0 := by
    rw [Preadditive.sub_comp, Linear.smul_comp, Category.id_comp, h22, smul_smul,
      inv_mul_cancel₀ hδ, one_smul, sub_self]
  have hP02 : (𝟙 _ - δ⁻¹ • tl V 3 2) ≫ tl V 3 0 ≫ tl V 3 2 = 0 := by
    rw [h02, ← Category.assoc, hP, Limits.zero_comp]
  have r00 : fourVec V δ 0 ≫ tl V 3 0 = δ • fourVec V δ 0 := by
    change ((𝟙 _ - δ⁻¹ • tl V 3 2) ≫ tl V 3 0) ≫ tl V 3 0 =
      δ • ((𝟙 _ - δ⁻¹ • tl V 3 2) ≫ tl V 3 0)
    rw [Category.assoc, h00, Linear.comp_smul]
  have r01 : fourVec V δ 0 ≫ tl V 3 1 = fourVec V δ 1 := Category.assoc _ _ _
  have r02 : fourVec V δ 0 ≫ tl V 3 2 = 0 := by
    change ((𝟙 _ - δ⁻¹ • tl V 3 2) ≫ tl V 3 0) ≫ tl V 3 2 = 0
    rw [Category.assoc, hP02]
  have r10 : fourVec V δ 1 ≫ tl V 3 0 = fourVec V δ 0 := by
    change ((𝟙 _ - δ⁻¹ • tl V 3 2) ≫ tl V 3 0 ≫ tl V 3 1) ≫ tl V 3 0 =
      (𝟙 _ - δ⁻¹ • tl V 3 2) ≫ tl V 3 0
    rw [Category.assoc, Category.assoc, h010]
  have r11 : fourVec V δ 1 ≫ tl V 3 1 = δ • fourVec V δ 1 := by
    change ((𝟙 _ - δ⁻¹ • tl V 3 2) ≫ tl V 3 0 ≫ tl V 3 1) ≫ tl V 3 1 =
      δ • ((𝟙 _ - δ⁻¹ • tl V 3 2) ≫ tl V 3 0 ≫ tl V 3 1)
    rw [Category.assoc, Category.assoc, h11, Linear.comp_smul, Linear.comp_smul]
  have r12 : fourVec V δ 1 ≫ tl V 3 2 = fourVec V δ 2 := by
    change ((𝟙 _ - δ⁻¹ • tl V 3 2) ≫ tl V 3 0 ≫ tl V 3 1) ≫ tl V 3 2 =
      (𝟙 _ - δ⁻¹ • tl V 3 2) ≫ tl V 3 0 ≫ tl V 3 1 ≫ tl V 3 2
    rw [Category.assoc, Category.assoc]
  have r20 : fourVec V δ 2 ≫ tl V 3 0 = 0 := by
    change ((𝟙 _ - δ⁻¹ • tl V 3 2) ≫ tl V 3 0 ≫ tl V 3 1 ≫ tl V 3 2) ≫ tl V 3 0 = 0
    rw [Category.assoc, Category.assoc, Category.assoc, ← h02, reassoc_of% h010, hP02]
  have r21 : fourVec V δ 2 ≫ tl V 3 1 = fourVec V δ 1 := by
    change ((𝟙 _ - δ⁻¹ • tl V 3 2) ≫ tl V 3 0 ≫ tl V 3 1 ≫ tl V 3 2) ≫ tl V 3 1 =
      (𝟙 _ - δ⁻¹ • tl V 3 2) ≫ tl V 3 0 ≫ tl V 3 1
    rw [Category.assoc, Category.assoc, Category.assoc, h121]
  have r22 : fourVec V δ 2 ≫ tl V 3 2 = δ • fourVec V δ 2 := by
    change ((𝟙 _ - δ⁻¹ • tl V 3 2) ≫ tl V 3 0 ≫ tl V 3 1 ≫ tl V 3 2) ≫ tl V 3 2 =
      δ • ((𝟙 _ - δ⁻¹ • tl V 3 2) ≫ tl V 3 0 ≫ tl V 3 1 ≫ tl V 3 2)
    rw [Category.assoc, Category.assoc, Category.assoc, h22, Linear.comp_smul,
      Linear.comp_smul, Linear.comp_smul]
  exact apply_eq_sum_tlMat (fourVec V δ) (fun i f => f ≫ tl V 3 i) δ r00 r01 r02 r10 r11 r12
    r20 r21 r22 i b

/-- The Temperley–Lieb generators act on the three vectors `fourVec`, composed with any
morphism `c` into `V^{⊗4}`, by the matrices `tlMat`. -/
theorem comp_fourVec_comp_tl {δ : k} (hδ : δ ≠ 0) (hloop : η_ V V ≫ ε_ V V = δ • 𝟙 (𝟙_ C))
    {W : C} (c : W ⟶ tensorPow V 4) (i b : Fin 3) :
    Linear.rightComp k W (tl V 3 i) (c ≫ fourVec V δ b) =
      ∑ a, tlMat δ i a b • (c ≫ fourVec V δ a) := by
  rw [Linear.rightComp_apply, Category.assoc, fourVec_comp_tl hδ hloop, Preadditive.comp_sum]
  simp only [Linear.comp_smul]

/-- The last three Temperley–Lieb generators on five strands act on the three vectors `fourVec`
placed on the last four strands, composed with any morphism `c` into `V^{⊗5}`, by the matrices
`tlMat`. -/
theorem comp_whiskerLeft_fourVec_comp_tl {δ : k} (hδ : δ ≠ 0)
    (hloop : η_ V V ≫ ε_ V V = δ • 𝟙 (𝟙_ C)) {W : C} (c : W ⟶ V ⊗ tensorPow V 4)
    (i b : Fin 3) :
    Linear.rightComp k W (tl V 4 i.succ) (c ≫ V ◁ fourVec V δ b) =
      ∑ a, tlMat δ i a b • (c ≫ V ◁ fourVec V δ a) := by
  change (c ≫ V ◁ fourVec V δ b) ≫ V ◁ tl V 3 i = _
  rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, fourVec_comp_tl hδ hloop,
    whiskerLeft_sum, Preadditive.comp_sum]
  simp only [MonoidalLinear.whiskerLeft_smul, Linear.comp_smul]

/-- The identity of `V ⊗ V` is not a multiple of the cap followed by the cup, when `V` is not
zero and the loop value is not `± 1`. -/
theorem id_add_smul_cupCap_ne_zero {δ : k} (hloop : η_ V V ≫ ε_ V V = δ • 𝟙 (𝟙_ C))
    (hV : 𝟙 V ≠ 0) (hδ : δ ^ 2 ≠ 1) (x : k) : 𝟙 (V ⊗ V) + x • (ε_ V V ≫ η_ V V) ≠ 0 := by
  intro h
  have h1 : Kauffman.cupRight V ≫ (𝟙 (V ⊗ V) + x • (ε_ V V ≫ η_ V V)) ▷ V = 0 := by
    rw [h, MonoidalPreadditive.zero_whiskerRight, Limits.comp_zero]
  rw [MonoidalPreadditive.add_whiskerRight, MonoidalLinear.smul_whiskerRight, id_whiskerRight,
    Preadditive.comp_add, Category.comp_id, Linear.comp_smul, Kauffman.cupRight_comp_cupCap]
    at h1
  have h2 : x • Kauffman.cupLeft V + (1 : k) • Kauffman.cupRight V = 0 := by
    rw [one_smul, add_comm]
    exact h1
  exact one_ne_zero (Kauffman.eq_zero_of_smul_cupLeft_add_smul_cupRight hloop hV hδ h2).2

/-- Closing the first two strands: a cup on the first two factors, then `p` on the other
factors and the cap and cup on the first two, then a cap on the first two factors, is `δ² p`
for the loop value `δ`. -/
theorem cup_comp_whiskerLeft_comp_onFirstTwo {δ : k} (hloop : η_ V V ≫ ε_ V V = δ • 𝟙 (𝟙_ C))
    {Y : C} (p : Y ⟶ Y) :
    (((λ_ Y).inv ≫ η_ V V ▷ Y ≫ (α_ V V Y).hom) ≫
      V ◁ V ◁ p ≫ onFirstTwo V Y (ε_ V V ≫ η_ V V)) ≫ (α_ V V Y).inv ≫ ε_ V V ▷ Y ≫
        (λ_ Y).hom = (δ * δ) • p := by
  have h2 : (η_ V V ≫ ε_ V V ≫ η_ V V) ≫ ε_ V V = (δ * δ) • 𝟙 (𝟙_ C) := by
    rw [Category.assoc, Category.assoc, hloop, Linear.comp_smul, Category.comp_id,
      Linear.comp_smul, hloop, smul_smul]
  simp only [onFirstTwo, Category.assoc, Iso.hom_inv_id_assoc]
  rw [associator_inv_naturality_right_assoc, Iso.hom_inv_id_assoc, ← whisker_exchange_assoc,
    ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, h2,
    MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp, Linear.comp_smul,
    Linear.comp_smul, Category.id_comp]
  simp

/-- The first of the three vectors `fourVec` does not vanish after a cup on the first two
strands, when `V` is not zero and the loop value `δ` satisfies `δ ≠ 0` and `δ² ≠ 1`. -/
theorem cup_comp_fourVec_zero_ne_zero {δ : k} (hloop : η_ V V ≫ ε_ V V = δ • 𝟙 (𝟙_ C))
    (hV : 𝟙 V ≠ 0) (hδ0 : δ ≠ 0) (hδ : δ ^ 2 ≠ 1) :
    ((λ_ (tensorPow V 2)).inv ≫ η_ V V ▷ tensorPow V 2 ≫ (α_ V V (tensorPow V 2)).hom) ≫
      fourVec V δ 0 ≠ 0 := by
  intro h
  have h0 : ((λ_ (V ⊗ (V ⊗ 𝟙_ C))).inv ≫ η_ V V ▷ (V ⊗ (V ⊗ 𝟙_ C)) ≫
      (α_ V V (V ⊗ (V ⊗ 𝟙_ C))).hom) ≫
      V ◁ V ◁ onFirstTwo V (𝟙_ C) (𝟙 (V ⊗ V) + (-δ⁻¹) • (ε_ V V ≫ η_ V V)) ≫
        onFirstTwo V (V ⊗ (V ⊗ 𝟙_ C)) (ε_ V V ≫ η_ V V) = 0 := by
    rw [onFirstTwo_add, onFirstTwo_smul, onFirstTwo_id, MonoidalPreadditive.whiskerLeft_add,
      MonoidalPreadditive.whiskerLeft_add, MonoidalLinear.whiskerLeft_smul,
      MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id,
      MonoidalCategory.whiskerLeft_id, neg_smul, ← sub_eq_add_neg]
    exact h
  have h1 := cup_comp_whiskerLeft_comp_onFirstTwo hloop
    (onFirstTwo V (𝟙_ C) (𝟙 (V ⊗ V) + (-δ⁻¹) • (ε_ V V ≫ η_ V V)))
  rw [h0, Limits.zero_comp] at h1
  have h1' := (smul_eq_zero.mp h1.symm).resolve_left (mul_ne_zero hδ0 hδ0)
  have h2 : (𝟙 (V ⊗ V) + (-δ⁻¹) • (ε_ V V ≫ η_ V V)) ▷ 𝟙_ C = 0 := by
    rw [onFirstTwo] at h1'
    rw [← cancel_epi (α_ V V (𝟙_ C)).inv, ← cancel_mono (α_ V V (𝟙_ C)).hom, Category.assoc,
      h1', Limits.comp_zero, Limits.zero_comp]
  refine id_add_smul_cupCap_ne_zero hloop hV hδ (-δ⁻¹) ?_
  rw [whiskerRight_id_symm (𝟙 (V ⊗ V) + (-δ⁻¹) • (ε_ V V ≫ η_ V V)), h2, Limits.zero_comp,
    Limits.comp_zero]

/-- The first of the three vectors `fourVec` is not zero, when `V` is not zero and the loop value
`δ` satisfies `δ ≠ 0` and `δ² ≠ 1`. -/
theorem fourVec_zero_ne_zero {δ : k} (hloop : η_ V V ≫ ε_ V V = δ • 𝟙 (𝟙_ C))
    (hV : 𝟙 V ≠ 0) (hδ0 : δ ≠ 0) (hδ : δ ^ 2 ≠ 1) : fourVec V δ 0 ≠ 0 := by
  intro h
  refine cup_comp_fourVec_zero_ne_zero hloop hV hδ0 hδ ?_
  rw [h]
  exact Limits.comp_zero

end FourStrands

section Infinite

/-- In a finite image of a group, every element has a positive power equal to `1`. -/
theorem exists_pow_eq_one_of_finite_range {G M : Type*} [Group G] [Monoid M] (ρ : G →* M)
    (h : (Set.range ρ).Finite) (g : G) : ∃ n : ℕ, n ≠ 0 ∧ ρ g ^ n = 1 := by
  obtain ⟨a, b, hab, heq⟩ := h.exists_lt_map_eq_of_forall_mem (f := fun n : ℕ => ρ (g ^ n))
    (fun n => Set.mem_range_self _)
  refine ⟨b - a, by omega, ?_⟩
  have h1 : g ^ b = g ^ a * g ^ (b - a) := by
    rw [← pow_add]
    congr 1
    omega
  have h2 : ρ (g ^ a) * ρ (g ^ (b - a)) = ρ (g ^ a) := by
    rw [← map_mul, ← h1]
    exact heq.symm
  rw [← map_pow]
  calc ρ (g ^ (b - a)) = ρ ((g ^ a)⁻¹) * (ρ (g ^ a) * ρ (g ^ (b - a))) := by
        rw [← map_mul, ← map_mul, inv_mul_cancel_left]
    _ = 1 := by rw [h2, ← map_mul, inv_mul_cancel, map_one]

variable [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [BraidedCategory C] {V : C} [ExactPairing V V] {A : ℂ}

/-- **Infinite image on four strands at a tenth root of unity.** Let `V` be an object of a
complex linear braided monoidal category with an exact pairing with itself, of loop value
`δ = -A² - A⁻²`, whose braiding with itself is `A + A⁻¹ U` for the cap followed by the cup `U`,
where `A⁴` is a primitive tenth root of unity. If a morphism `c : W ⟶ V^{⊗4}` does not vanish
after composition with `(1 - δ⁻¹ U₂) U₀`, then the braid group on four strands has infinite
image on `Hom(W, V^{⊗4})`: the braid `σ₀ σ₁⁻¹ σ₂` has infinite order on a copy of the
three-dimensional irreducible representation of the Temperley–Lieb algebra. -/
theorem not_finite_range_homRep_four (hA : IsPrimitiveRoot (A ^ 4) 10)
    (hloop : η_ V V ≫ ε_ V V = (-(A ^ 2) - A⁻¹ ^ 2) • 𝟙 (𝟙_ C))
    (hβ : (β_ V V).hom = A • 𝟙 (V ⊗ V) + A⁻¹ • (ε_ V V ≫ η_ V V)) {W : C}
    (c : W ⟶ tensorPow V 4) (hc : c ≫ fourVec V (-(A ^ 2) - A⁻¹ ^ 2) 0 ≠ 0) :
    ¬ (Set.range (homRep ℂ W V 4)).Finite := by
  intro hfin
  obtain ⟨hA0, hδ, -, -⟩ := loop_ne_of_isPrimitiveRoot hA
  obtain ⟨n, hn, hpow⟩ := exists_pow_eq_one_of_finite_range (homRep ℂ W V 4) hfin
    (Braid.BraidGroup.σ (n := 4) (0 : Fin 3) * (Braid.BraidGroup.σ (n := 4) (1 : Fin 3))⁻¹ *
      Braid.BraidGroup.σ (n := 4) (2 : Fin 3))
  have h1 : ∀ i : Fin 3, homRep ℂ W V 4 (Braid.BraidGroup.σ (n := 4) i) =
      A • 1 + A⁻¹ • Linear.rightComp ℂ W (tl V 3 i) := by
    intro i
    refine LinearMap.ext fun f => ?_
    rw [homRep_σ_eq hβ]
    rfl
  have h2 : ∀ i : Fin 3, homRep ℂ W V 4 (Braid.BraidGroup.σ (n := 4) i)⁻¹ =
      A⁻¹ • 1 + A • Linear.rightComp ℂ W (tl V 3 i) := by
    intro i
    refine LinearMap.ext fun f => ?_
    rw [homRep_σ_inv_eq hA0 hloop hβ]
    rfl
  rw [map_mul, map_mul, h1, h2, h1] at hpow
  exact pow_ne_one_of_tlMat hA (fun b => c ≫ fourVec V (-(A ^ 2) - A⁻¹ ^ 2) b) hc
    (fun i => Linear.rightComp ℂ W (tl V 3 i)) (comp_fourVec_comp_tl hδ hloop c) hn hpow


omit [Linear ℂ C] [MonoidalLinear ℂ C] [BraidedCategory C] in
/-- Pulling a string around sends the zero morphism to the zero morphism. -/
theorem tensorLeftHomEquiv_zero (X Y Y' Z : C) [ExactPairing Y Y'] :
    tensorLeftHomEquiv X Y Y' Z 0 = 0 := by
  simp [tensorLeftHomEquiv]

/-- **Infinite image on five strands at a tenth root of unity.** In the situation of
`not_finite_range_homRep_four`, if a morphism `c : W ⟶ V^{⊗5}` does not vanish after
composition with `(1 - δ⁻¹ U₂) U₀` on the last four strands, then the braid group on five
strands has infinite image on `Hom(W, V^{⊗5})`. -/
theorem not_finite_range_homRep_five (hA : IsPrimitiveRoot (A ^ 4) 10)
    (hloop : η_ V V ≫ ε_ V V = (-(A ^ 2) - A⁻¹ ^ 2) • 𝟙 (𝟙_ C))
    (hβ : (β_ V V).hom = A • 𝟙 (V ⊗ V) + A⁻¹ • (ε_ V V ≫ η_ V V)) {W : C}
    (c : W ⟶ V ⊗ tensorPow V 4) (hc : c ≫ V ◁ fourVec V (-(A ^ 2) - A⁻¹ ^ 2) 0 ≠ 0) :
    ¬ (Set.range (homRep ℂ W V 5)).Finite := by
  intro hfin
  obtain ⟨hA0, hδ, -, -⟩ := loop_ne_of_isPrimitiveRoot hA
  obtain ⟨n, hn, hpow⟩ := exists_pow_eq_one_of_finite_range (homRep ℂ W V 5) hfin
    (Braid.BraidGroup.σ (n := 5) (Fin.succ (0 : Fin 3)) *
      (Braid.BraidGroup.σ (n := 5) (Fin.succ (1 : Fin 3)))⁻¹ *
      Braid.BraidGroup.σ (n := 5) (Fin.succ (2 : Fin 3)))
  have h1 : ∀ i : Fin 3, homRep ℂ W V 5 (Braid.BraidGroup.σ (n := 5) i.succ) =
      A • 1 + A⁻¹ • Linear.rightComp ℂ W (tl V 4 i.succ) := by
    intro i
    refine LinearMap.ext fun f => ?_
    rw [homRep_σ_eq hβ]
    rfl
  have h2 : ∀ i : Fin 3, homRep ℂ W V 5 (Braid.BraidGroup.σ (n := 5) i.succ)⁻¹ =
      A⁻¹ • 1 + A • Linear.rightComp ℂ W (tl V 4 i.succ) := by
    intro i
    refine LinearMap.ext fun f => ?_
    rw [homRep_σ_inv_eq hA0 hloop hβ]
    rfl
  rw [map_mul, map_mul, h1, h2, h1] at hpow
  exact pow_ne_one_of_tlMat hA (fun b => c ≫ V ◁ fourVec V (-(A ^ 2) - A⁻¹ ^ 2) b) hc
    (fun i => Linear.rightComp ℂ W (tl V 4 i.succ))
    (comp_whiskerLeft_fourVec_comp_tl hδ hloop c) hn hpow

/-- **Infinite image on four strands at a tenth root of unity.** Let `V` be a non-zero object of
a complex linear braided monoidal category with an exact pairing with itself, of loop value
`-A² - A⁻²`, whose braiding with itself is `A + A⁻¹ U` for the cap followed by the cup `U`,
where `A⁴` is a primitive tenth root of unity. Then the image of the braid group on four
strands in the automorphisms of `V^{⊗4}` is infinite. -/
theorem not_finite_range_rep_four (hA : IsPrimitiveRoot (A ^ 4) 10)
    (hloop : η_ V V ≫ ε_ V V = (-(A ^ 2) - A⁻¹ ^ 2) • 𝟙 (𝟙_ C))
    (hβ : (β_ V V).hom = A • 𝟙 (V ⊗ V) + A⁻¹ • (ε_ V V ≫ η_ V V)) (hV : 𝟙 V ≠ 0) :
    ¬ (Set.range (rep V 4)).Finite := by
  obtain ⟨-, hδ, hδ1, -⟩ := loop_ne_of_isPrimitiveRoot hA
  intro h
  refine not_finite_range_homRep_four hA hloop hβ (𝟙 (tensorPow V 4)) ?_
    (finite_range_homRep ℂ _ V 4 h)
  rw [Category.id_comp]
  exact fourVec_zero_ne_zero hloop hV hδ hδ1

/-- **Infinite image on five strands at a tenth root of unity, on morphisms from `V`.** In the
situation of `not_finite_range_rep_four`, the braid group on five strands has infinite image on
`Hom(V^{⊗1}, V^{⊗5})`. -/
theorem not_finite_range_homRep_five_self (hA : IsPrimitiveRoot (A ^ 4) 10)
    (hloop : η_ V V ≫ ε_ V V = (-(A ^ 2) - A⁻¹ ^ 2) • 𝟙 (𝟙_ C))
    (hβ : (β_ V V).hom = A • 𝟙 (V ⊗ V) + A⁻¹ • (ε_ V V ≫ η_ V V)) (hV : 𝟙 V ≠ 0) :
    ¬ (Set.range (homRep ℂ (tensorPow V 1) V 5)).Finite := by
  obtain ⟨-, hδ, hδ1, -⟩ := loop_ne_of_isPrimitiveRoot hA
  refine not_finite_range_homRep_five hA hloop hβ
    (tensorLeftHomEquiv (tensorPow V 1) V V (tensorPow V 4)
      ((λ_ (tensorPow V 2)).inv ≫ η_ V V ▷ tensorPow V 2 ≫ (α_ V V (tensorPow V 2)).hom)) ?_
  rw [← tensorLeftHomEquiv_naturality]
  intro h
  rw [← tensorLeftHomEquiv_zero (tensorPow V 1) V V (tensorPow V 4)] at h
  exact cup_comp_fourVec_zero_ne_zero hloop hV hδ hδ1
    ((tensorLeftHomEquiv (tensorPow V 1) V V (tensorPow V 4)).injective h)

end Infinite

end BraidRep
