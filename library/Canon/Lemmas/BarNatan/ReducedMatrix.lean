/-
Chain maps between formal direct sums that are reduced along a cap and a cup.
-/
import Canon.Lemmas.BarNatan.SplittingHomotopy
import Mathlib.CategoryTheory.Preadditive.Mat

/-!
# Reduction of matrices of morphisms along a splitting homotopy

This file applies `Canon/Lemmas/BarNatan/SplittingHomotopy.lean` to formal direct sums, that is
in the category `Mat_ C` of matrices over a preadditive category `C`.  An object is a family
`X : S → C` over a finite set `S`, a differential is a matrix `D` of morphisms with `D D = 0`,
and the splitting homotopy is the one of the second Reidemeister move: for three indices
`bot`, `circ`, `top` it has two non-zero entries only, a morphism `X circ ⟶ X bot` that is
a one-sided inverse of the entry of `D` from `bot` to `circ`, and a morphism
`X top ⟶ X circ` that is a one-sided inverse of the entry of `D` from `circ` to `top`
(`BarNatan.capCupMat`, `BarNatan.isSplit_capCupMat`).  The part that survives the reduction
consists of the indices other than `bot`, `circ` and `top`.

Two such reduced direct sums are compared by a matrix that identifies the surviving indices of
the first with those of the second (`BarNatan.identMat`).  The main results,
`BarNatan.IsReduction.comm_hom` and `BarNatan.IsReduction.hom_inv`, reduce the statements that
`(1 - h D) ι (1 - D' h')` commutes with the differentials and is inverse to its mirror image up
to homotopy to identities between entries.
-/

open CategoryTheory

namespace BarNatan

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C]

section Apply

variable {M N : Mat_ C}

/-- The entries of a difference of matrices. -/
theorem Mat_.sub_apply' (f g : M ⟶ N) (i : M.ι) (j : N.ι) : (f - g) i j = f i j - g i j :=
  rfl

/-- The entries of the zero matrix. -/
theorem Mat_.zero_apply' (i : M.ι) (j : N.ι) : (0 : M ⟶ N) i j = 0 :=
  rfl

end Apply

section Proj

variable {S : Type} [Fintype S] {X : S → C} {S' : Type} [Fintype S'] {Y : S' → C}

/-- The diagonal matrix that is the identity at the indices with the property `P` and zero
at the other indices: the projection of the formal direct sum onto these summands. -/
noncomputable def mproj (X : S → C) (P : S → Prop) [DecidablePred P] : (⟨S, X⟩ : Mat_ C) ⟶ ⟨S, X⟩ :=
  fun a b => if P a then (𝟙 (⟨S, X⟩ : Mat_ C) : (⟨S, X⟩ : Mat_ C) ⟶ ⟨S, X⟩) a b else 0

/-- A projection followed by a matrix keeps the rows with the property. -/
theorem mproj_comp_apply (P : S → Prop) [DecidablePred P]
    (A : (⟨S, X⟩ : Mat_ C) ⟶ ⟨S', Y⟩) (a : S) (b : S') :
    (mproj X P ≫ A) a b = if P a then A a b else 0 := by
  rw [Mat_.comp_apply]
  by_cases h : P a
  · simp only [mproj, if_pos h]
    exact congrFun (congrFun (Category.id_comp A) a) b
  · simp only [mproj, if_neg h, Limits.zero_comp, Finset.sum_const_zero]

/-- A matrix followed by a projection keeps the columns with the property. -/
theorem comp_mproj_apply (P : S' → Prop) [DecidablePred P]
    (A : (⟨S, X⟩ : Mat_ C) ⟶ ⟨S', Y⟩) (a : S) (b : S') :
    (A ≫ mproj Y P) a b = if P b then A a b else 0 := by
  rw [Mat_.comp_apply]
  by_cases h : P b
  · rw [if_pos h]
    refine Eq.trans ?_ (congrFun (congrFun (Category.comp_id A) a) b)
    rw [Mat_.comp_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x = b
    · subst hx
      simp only [mproj, if_pos h]
    · simp only [mproj]
      split_ifs
      · rfl
      · rw [Mat_.id_apply_of_ne _ _ _ hx]
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hx : x = b
    · subst hx
      simp only [mproj, if_neg h, Limits.comp_zero]
    · simp only [mproj]
      split_ifs
      · rw [Mat_.id_apply_of_ne _ _ _ hx, Limits.comp_zero]
      · rw [Limits.comp_zero]

/-- The projection onto the indices with `P` or `Q`, for exclusive properties, is the sum of
the two projections. -/
theorem mproj_or (P Q : S → Prop) [DecidablePred P] [DecidablePred Q] (h : ∀ a, P a → ¬ Q a) :
    mproj X (fun a => P a ∨ Q a) = mproj X P + mproj X Q := by
  ext a b
  simp only [mproj, Mat_.add_apply]
  by_cases hP : P a
  · simp [hP, h a hP]
  · simp [hP]

/-- The projection onto no index is zero. -/
theorem mproj_false : mproj X (fun _ => False) = 0 := by
  ext a b
  simp [mproj, Mat_.zero_apply']

/-- The projection onto the indices without the property `P` is the identity minus the
projection onto the indices with `P`. -/
theorem mproj_not (P : S → Prop) [DecidablePred P] :
    mproj X (fun a => ¬ P a) = 𝟙 _ - mproj X P := by
  ext a b
  simp only [mproj, Mat_.sub_apply']
  by_cases hP : P a
  · simp [hP]
  · simp [hP]

end Proj

section Circle

variable {S : Type} [Fintype S] [DecidableEq S] {X : S → C} {S' : Type} [Fintype S'] {Y : S' → C}

/-- The matrix with two non-zero entries, taken from a family `H` of morphisms: the entry from
`circ` to `bot` and the entry from `top` to `circ`.  For the square of the second Reidemeister
move these are the cap that removes the circle and the cup that creates it. -/
def capCupMat (H : ∀ a b, X a ⟶ X b) (bot circ top : S) : (⟨S, X⟩ : Mat_ C) ⟶ ⟨S, X⟩ :=
  fun a b => if (a = circ ∧ b = bot) ∨ (a = top ∧ b = circ) then H a b else 0

variable (H : ∀ a b, X a ⟶ X b) {bot circ top : S}

/-- The matrix `capCupMat` followed by a matrix: the row `circ` is the row `bot` of the
matrix after the cap, and the row `top` is its row `circ` after the cup. -/
theorem capCupMat_comp_apply (hct : circ ≠ top) (A : (⟨S, X⟩ : Mat_ C) ⟶ ⟨S', Y⟩) (a : S)
    (b : S') :
    (capCupMat H bot circ top ≫ A) a b =
      if a = circ then H a bot ≫ A bot b else if a = top then H a circ ≫ A circ b else 0 := by
  rw [Mat_.comp_apply]
  by_cases h1 : a = circ
  · subst h1
    rw [if_pos rfl, Finset.sum_eq_single bot]
    · simp [capCupMat]
    · intro x _ hx
      simp [capCupMat, hx, hct]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [if_neg h1]
    by_cases h2 : a = top
    · subst h2
      rw [if_pos rfl, Finset.sum_eq_single circ]
      · simp [capCupMat]
      · intro x _ hx
        simp [capCupMat, hx, h1]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · rw [if_neg h2]
      refine Finset.sum_eq_zero fun x _ => ?_
      simp [capCupMat, h1, h2]

/-- A matrix followed by the matrix `capCupMat`: the column `bot` is the column `circ` of
the matrix followed by the cap, and the column `circ` is its column `top` followed by the
cup. -/
theorem comp_capCupMat_apply (hbc : bot ≠ circ) (A : (⟨S', Y⟩ : Mat_ C) ⟶ ⟨S, X⟩) (a : S')
    (b : S) :
    (A ≫ capCupMat H bot circ top) a b =
      if b = bot then A a circ ≫ H circ b else if b = circ then A a top ≫ H top b else 0 := by
  rw [Mat_.comp_apply]
  by_cases h1 : b = bot
  · subst h1
    rw [if_pos rfl, Finset.sum_eq_single circ]
    · simp [capCupMat]
    · intro x _ hx
      simp [capCupMat, hx, hbc]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [if_neg h1]
    by_cases h2 : b = circ
    · subst h2
      rw [if_pos rfl, Finset.sum_eq_single top]
      · simp [capCupMat]
      · intro x _ hx
        simp [capCupMat, hx, h1]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · rw [if_neg h2]
      refine Finset.sum_eq_zero fun x _ => ?_
      simp [capCupMat, h1, h2]

/-- The matrix `capCupMat` between two matrices: an entry of the composite is a sum of two
terms, one through the cap and one through the cup. -/
theorem comp_capCupMat_comp_apply (hct : circ ≠ top) {Z : Mat_ C}
    (A : (⟨S', Y⟩ : Mat_ C) ⟶ ⟨S, X⟩) (B : (⟨S, X⟩ : Mat_ C) ⟶ Z) (a : S') (b : Z.ι) :
    (A ≫ capCupMat H bot circ top ≫ B) a b =
      A a circ ≫ H circ bot ≫ B bot b + A a top ≫ H top circ ≫ B circ b := by
  rw [Mat_.comp_apply, Finset.sum_eq_add circ top hct]
  · rw [capCupMat_comp_apply H hct, capCupMat_comp_apply H hct, if_pos rfl,
      if_neg (Ne.symm hct), if_pos rfl]
  · intro x _ hx
    rw [capCupMat_comp_apply H hct, if_neg hx.1, if_neg hx.2, Limits.comp_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The matrix `capCupMat` vanishes outside the rows and the columns `bot`, `circ`, `top`. -/
theorem capCupMat_apply_eq_zero {a b : S}
    (h : ¬ ((a = bot ∨ a = circ ∨ a = top) ∧ (b = bot ∨ b = circ ∨ b = top))) :
    capCupMat H bot circ top a b = 0 := by
  unfold capCupMat
  refine if_neg fun h' => h ?_
  rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨Or.inr (Or.inl h1), Or.inl h2⟩
  · exact ⟨Or.inr (Or.inr h1), Or.inr (Or.inl h2)⟩

end Circle

section Split

variable {S : Type} [Fintype S] {X : S → C}

/-- The matrix `h` is a **splitting homotopy** of the matrix `D` that contracts the summands
with the property `N`: `h h = 0`, the entries of `h` outside the rows and columns with `N`
vanish, and `(1 - h D)` followed by the projection onto the summands with `N` and by
`(1 - D h)` is zero. -/
structure IsSplit (D h : (⟨S, X⟩ : Mat_ C) ⟶ ⟨S, X⟩) (N : S → Prop) [DecidablePred N] :
    Prop where
  sq : h ≫ h = 0
  supp : ∀ a b, ¬ (N a ∧ N b) → h a b = 0
  kill : (𝟙 _ - h ≫ D) ≫ mproj X N ≫ (𝟙 _ - D ≫ h) = 0

/-- The zero matrix is a splitting homotopy that contracts no summand. -/
theorem isSplit_zero (D : (⟨S, X⟩ : Mat_ C) ⟶ ⟨S, X⟩) : IsSplit D 0 fun _ => False where
  sq := Limits.zero_comp
  supp := fun _ _ _ => rfl
  kill := by rw [mproj_false, Limits.zero_comp (f := 𝟙 _ - D ≫ 0), Limits.comp_zero]

variable [DecidableEq S]

/-- **The homotopy of the second Reidemeister move is a splitting homotopy.**  Let `D` be a
matrix and `bot`, `circ`, `top` three different indices such that the entries of `D` from
`bot` to `top` and from `circ` to `circ` vanish.  Let `H` give a cap `X circ ⟶ X bot` and
a cup `X top ⟶ X circ` such that the entry of `D` from `bot` to `circ` followed by the cap is
the identity, the cup followed by the entry of `D` from `circ` to `top` is the identity, the
cup followed by the cap is zero, and
`(1 - cap ≫ D bot circ) ≫ (1 - D circ top ≫ cup) = 0`.  Then the matrix with the two entries
cap and cup is a splitting homotopy of `D` that contracts the summands `bot`, `circ` and
`top`. -/
theorem isSplit_capCupMat (D : (⟨S, X⟩ : Mat_ C) ⟶ ⟨S, X⟩) (H : ∀ a b, X a ⟶ X b)
    {bot circ top : S} (hbc : bot ≠ circ) (hbt : bot ≠ top) (hct : circ ≠ top)
    (v1 : D bot circ ≫ H circ bot = 𝟙 _) (v2 : H top circ ≫ D circ top = 𝟙 _)
    (v3 : H top circ ≫ H circ bot = 0)
    (v4 : (𝟙 _ - H circ bot ≫ D bot circ) ≫ (𝟙 _ - D circ top ≫ H top circ) = 0)
    (z1 : D bot top = 0) (z2 : D circ circ = 0) :
    IsSplit D (capCupMat H bot circ top) fun a => a = bot ∨ a = circ ∨ a = top where
  sq := by
    ext a b
    rw [capCupMat_comp_apply H hct, Mat_.zero_apply']
    split_ifs with h1 h2
    · subst h1
      have h0 : capCupMat H bot a top bot b = 0 := by simp [capCupMat, hbc, hbt]
      rw [h0, Limits.comp_zero]
    · subst h2
      by_cases hb : b = bot
      · subst hb
        simp [capCupMat, v3]
      · simp [capCupMat, hb, hct]
    · rfl
  supp := fun a b h => capCupMat_apply_eq_zero H h
  kill := by
    have ha : mproj X (fun a => a = bot) ≫ (𝟙 _ - D ≫ capCupMat H bot circ top) = 0 := by
      ext a b
      rw [mproj_comp_apply, Mat_.zero_apply']
      split_ifs with h
      · subst h
        rw [Mat_.sub_apply', comp_capCupMat_apply H hbc]
        split_ifs with h1 h2
        · subst h1
          rw [Mat_.id_apply_self, v1, sub_self]
        · subst h2
          rw [Mat_.id_apply_of_ne _ _ _ hbc, z1, Limits.zero_comp, sub_zero]
        · rw [Mat_.id_apply_of_ne _ _ _ (Ne.symm h1), sub_zero]
      · rfl
    have hb : (𝟙 _ - capCupMat H bot circ top ≫ D) ≫ mproj X (fun a => a = top) = 0 := by
      ext a b
      rw [comp_mproj_apply, Mat_.zero_apply']
      split_ifs with h
      · subst h
        rw [Mat_.sub_apply', capCupMat_comp_apply H hct]
        split_ifs with h1 h2
        · subst h1
          rw [Mat_.id_apply_of_ne _ _ _ hct, z1, Limits.comp_zero, sub_zero]
        · subst h2
          rw [Mat_.id_apply_self, v2, sub_self]
        · rw [Mat_.id_apply_of_ne _ _ _ h2, sub_zero]
      · rfl
    have hc : (𝟙 _ - capCupMat H bot circ top ≫ D) ≫ mproj X (fun a => a = circ) ≫
        (𝟙 _ - D ≫ capCupMat H bot circ top) = 0 := by
      ext a b
      rw [Mat_.comp_apply, Mat_.zero_apply', Finset.sum_eq_single circ]
      · rw [mproj_comp_apply, if_pos rfl, Mat_.sub_apply', Mat_.sub_apply',
          capCupMat_comp_apply H hct, comp_capCupMat_apply H hbc]
        by_cases h1 : a = circ
        · subst h1
          by_cases h2 : b = a
          · subst h2
            rw [if_pos rfl, if_neg (Ne.symm hbc), if_pos rfl, Mat_.id_apply_self, v4]
          · by_cases h3 : b = bot
            · subst h3
              rw [if_pos rfl (c := b = b), Mat_.id_apply_of_ne _ _ _ (Ne.symm hbc), z2,
                Limits.zero_comp, sub_zero, Limits.comp_zero]
            · rw [if_neg h3, if_neg h2, Mat_.id_apply_of_ne _ _ _ (Ne.symm h2), sub_zero,
                Limits.comp_zero]
        · by_cases h2 : a = top
          · subst h2
            rw [if_neg h1, if_pos rfl, Mat_.id_apply_of_ne _ _ _ h1, z2, Limits.comp_zero,
              sub_zero, Limits.zero_comp]
          · rw [if_neg h1, if_neg h2, Mat_.id_apply_of_ne _ _ _ h1, sub_zero,
              Limits.zero_comp]
      · intro x _ hx
        rw [mproj_comp_apply, if_neg hx, Limits.comp_zero]
      · intro h
        exact absurd (Finset.mem_univ _) h
    have hN : mproj X (fun a => a = bot ∨ a = circ ∨ a = top) =
        mproj X (fun a => a = bot) + (mproj X (fun a => a = circ) +
          mproj X (fun a => a = top)) := by
      rw [mproj_or (fun a => a = bot) (fun a => a = circ ∨ a = top), mproj_or]
      · intro a h1 h2
        exact hct (h1.symm.trans h2)
      · intro a h1 h2
        rcases h2 with h2 | h2
        · exact hbc (h1.symm.trans h2)
        · exact hbt (h1.symm.trans h2)
    rw [hN, Preadditive.add_comp, Preadditive.add_comp, Preadditive.comp_add,
      Preadditive.comp_add, ha, Limits.comp_zero, zero_add, hc, zero_add, ← Category.assoc, hb,
      Limits.zero_comp]

end Split

section Ident

variable {S : Type} [Fintype S] {X : S → C} {S' : Type} [Fintype S'] [DecidableEq S']
  {Y : S' → C} (N : S → Prop) [DecidablePred N] (τ : S → S')

/-- The matrix that identifies the summands without the property `N` of a formal direct sum
with summands of another one: its only non-zero entries are those of the family `J` from an
index `a` without `N` to the index `τ a`. -/
def identMat (J : ∀ a b, X a ⟶ Y b) : (⟨S, X⟩ : Mat_ C) ⟶ ⟨S', Y⟩ :=
  fun a b => if ¬ N a ∧ b = τ a then J a b else 0

/-- The matrix that identifies summands of a formal direct sum with the summands without the
property `N` of another one: its only non-zero entries are those of the family `J'` from the
index `τ a` to an index `a` without `N`. -/
def identMat' (J' : ∀ b a, Y b ⟶ X a) : (⟨S', Y⟩ : Mat_ C) ⟶ ⟨S, X⟩ :=
  fun b a => if ¬ N a ∧ b = τ a then J' b a else 0

variable {N τ} {Z : Mat_ C}

/-- An identification followed by a matrix: the row `a` is the row `τ a` of the matrix. -/
theorem identMat_comp_apply (J : ∀ a b, X a ⟶ Y b) (A : (⟨S', Y⟩ : Mat_ C) ⟶ Z) (a : S)
    (c : Z.ι) :
    (identMat N τ J ≫ A) a c = if N a then 0 else J a (τ a) ≫ A (τ a) c := by
  rw [Mat_.comp_apply]
  split_ifs with h
  · refine Finset.sum_eq_zero fun x _ => ?_
    simp [identMat, h]
  · rw [Finset.sum_eq_single (τ a)]
    · simp [identMat, h]
    · intro x _ hx
      simp [identMat, hx]
    · intro h'
      exact absurd (Finset.mem_univ _) h'

/-- A matrix followed by an inverse identification: the column `a` is the column `τ a` of
the matrix. -/
theorem comp_identMat'_apply (J' : ∀ b a, Y b ⟶ X a) (A : Z ⟶ (⟨S', Y⟩ : Mat_ C)) (z : Z.ι)
    (a : S) :
    (A ≫ identMat' N τ J') z a = if N a then 0 else A z (τ a) ≫ J' (τ a) a := by
  rw [Mat_.comp_apply]
  split_ifs with h
  · refine Finset.sum_eq_zero fun x _ => ?_
    simp [identMat', h]
  · rw [Finset.sum_eq_single (τ a)]
    · simp [identMat', h]
    · intro x _ hx
      simp [identMat', hx]
    · intro h'
      exact absurd (Finset.mem_univ _) h'

/-- A matrix followed by an identification, at a column `τ a₀`: the column `a₀` of the
matrix. -/
theorem comp_identMat_apply (hinj : ∀ a a', ¬ N a → ¬ N a' → τ a = τ a' → a = a')
    (J : ∀ a b, X a ⟶ Y b) (A : Z ⟶ (⟨S, X⟩ : Mat_ C)) (z : Z.ι) {a₀ : S} (h₀ : ¬ N a₀) :
    (A ≫ identMat N τ J) z (τ a₀) = A z a₀ ≫ J a₀ (τ a₀) := by
  rw [Mat_.comp_apply, Finset.sum_eq_single a₀]
  · simp [identMat, h₀]
  · intro x _ hx
    have h : ¬ (¬ N x ∧ τ a₀ = τ x) := fun h => hx (hinj _ _ h.1 h₀ h.2.symm)
    simp [identMat, h]
  · intro h'
    exact absurd (Finset.mem_univ _) h'

/-- An inverse identification followed by a matrix, at a row `τ a₀`: the row `a₀` of the
matrix. -/
theorem identMat'_comp_apply (hinj : ∀ a a', ¬ N a → ¬ N a' → τ a = τ a' → a = a')
    (J' : ∀ b a, Y b ⟶ X a) (A : (⟨S, X⟩ : Mat_ C) ⟶ Z) {a₀ : S} (h₀ : ¬ N a₀) (c : Z.ι) :
    (identMat' N τ J' ≫ A) (τ a₀) c = J' (τ a₀) a₀ ≫ A a₀ c := by
  rw [Mat_.comp_apply, Finset.sum_eq_single a₀]
  · simp [identMat', h₀]
  · intro x _ hx
    have h : ¬ (¬ N x ∧ τ a₀ = τ x) := fun h => hx (hinj _ _ h.1 h₀ h.2.symm)
    simp [identMat', h]
  · intro h'
    exact absurd (Finset.mem_univ _) h'

/-- An inverse identification followed by a matrix has zero rows outside the image of `τ`. -/
theorem identMat'_comp_apply_eq_zero (J' : ∀ b a, Y b ⟶ X a) (A : (⟨S, X⟩ : Mat_ C) ⟶ Z)
    {b : S'} (hb : ∀ a, ¬ N a → b ≠ τ a) (c : Z.ι) : (identMat' N τ J' ≫ A) b c = 0 := by
  rw [Mat_.comp_apply]
  refine Finset.sum_eq_zero fun x _ => ?_
  have h : ¬ (¬ N x ∧ b = τ x) := fun h => hb x h.1 h.2
  simp [identMat', h]

/-- A matrix followed by an identification has zero columns outside the image of `τ`. -/
theorem comp_identMat_apply_eq_zero (J : ∀ a b, X a ⟶ Y b) (A : Z ⟶ (⟨S, X⟩ : Mat_ C))
    (z : Z.ι) {b : S'} (hb : ∀ a, ¬ N a → b ≠ τ a) : (A ≫ identMat N τ J) z b = 0 := by
  rw [Mat_.comp_apply]
  refine Finset.sum_eq_zero fun x _ => ?_
  have h : ¬ (¬ N x ∧ b = τ x) := fun h => hb x h.1 h.2
  simp [identMat, h]

variable (N τ)

/-- The families `J` and `J'` identify the summands without the property `N` of the first
formal direct sum with the summands without the property `N'` of the second one, along `τ`:
on the indices without `N` the map `τ` is a bijection onto the indices without `N'`, and the
entries of `J` and of `J'` between `a` and `τ a` are mutually inverse. -/
structure IsIdent (N' : S' → Prop) (J : ∀ a b, X a ⟶ Y b) (J' : ∀ b a, Y b ⟶ X a) : Prop where
  inj : ∀ a a', ¬ N a → ¬ N a' → τ a = τ a' → a = a'
  mapsTo : ∀ a, ¬ N a → ¬ N' (τ a)
  surj : ∀ b, ¬ N' b → ∃ a, ¬ N a ∧ τ a = b
  hom_inv : ∀ a, ¬ N a → J a (τ a) ≫ J' (τ a) a = 𝟙 _
  inv_hom : ∀ a, ¬ N a → J' (τ a) a ≫ J a (τ a) = 𝟙 _

variable {N τ} {N' : S' → Prop} [DecidablePred N'] {J : ∀ a b, X a ⟶ Y b}
  {J' : ∀ b a, Y b ⟶ X a}

omit [DecidablePred N'] in
/-- An identification followed by its inverse is the projection onto the summands without
`N`. -/
theorem IsIdent.hom_comp_inv (hi : IsIdent N τ N' J J') :
    identMat N τ J ≫ identMat' N τ J' = mproj X fun a => ¬ N a := by
  ext a c
  rw [identMat_comp_apply]
  unfold mproj
  by_cases h : N a
  · rw [if_pos h, if_neg (not_not.2 h)]
  · rw [if_neg h, if_pos h]
    by_cases hc : a = c
    · subst hc
      simp [identMat', h, hi.hom_inv a h]
    · have h' : ¬ (¬ N c ∧ τ a = τ c) := fun h' => hc (hi.inj _ _ h h'.1 h'.2)
      simp [identMat', h', hc]

/-- The inverse of an identification followed by the identification is the projection onto
the summands without `N'`. -/
theorem IsIdent.inv_comp_hom (hi : IsIdent N τ N' J J') :
    identMat' N τ J' ≫ identMat N τ J = mproj Y fun b => ¬ N' b := by
  ext b d
  unfold mproj
  split_ifs with h
  · obtain ⟨a₀, h₀, rfl⟩ := hi.surj b h
    rw [identMat'_comp_apply hi.inj _ _ h₀]
    by_cases hd : τ a₀ = d
    · subst hd
      simp [identMat, h₀, hi.inv_hom a₀ h₀]
    · simp [identMat, hd, Ne.symm hd]
  · refine identMat'_comp_apply_eq_zero _ _ (fun a ha hb => h ?_) _
    rw [hb]
    exact hi.mapsTo a ha

end Ident

section Main

variable {S : Type} [Fintype S] {X : S → C} {S' : Type} [Fintype S'] [DecidableEq S']
  {Y : S' → C} {D h : (⟨S, X⟩ : Mat_ C) ⟶ ⟨S, X⟩} {D' h' : (⟨S', Y⟩ : Mat_ C) ⟶ ⟨S', Y⟩}
  {N : S → Prop} [DecidablePred N] {N' : S' → Prop} [DecidablePred N'] {τ : S → S'}
  {J : ∀ a b, X a ⟶ Y b} {J' : ∀ b a, Y b ⟶ X a}

/-- **The data of a reduction of two formal direct sums with differentials to a common
part.**  The matrices `D` and `D'` are differentials, `h` and `h'` are splitting homotopies
that contract the summands with the properties `N` and `N'`, the families `J` and `J'`
identify the other summands along `τ`, and the entries of `J` commute with the reduced
differentials `D - D h D` and `D' - D' h' D'` between these summands. -/
structure IsReduction (D h : (⟨S, X⟩ : Mat_ C) ⟶ ⟨S, X⟩) (D' h' : (⟨S', Y⟩ : Mat_ C) ⟶ ⟨S', Y⟩)
    (N : S → Prop) [DecidablePred N] (N' : S' → Prop) [DecidablePred N'] (τ : S → S')
    (J : ∀ a b, X a ⟶ Y b) (J' : ∀ b a, Y b ⟶ X a) : Prop where
  sq : D ≫ D = 0
  sq' : D' ≫ D' = 0
  split : IsSplit D h N
  split' : IsSplit D' h' N'
  ident : IsIdent N τ N' J J'
  comm : ∀ a a', ¬ N a → ¬ N a' →
    (D - D ≫ h ≫ D) a a' ≫ J a' (τ a') = J a (τ a) ≫ (D' - D' ≫ h' ≫ D') (τ a) (τ a')

namespace IsReduction

variable (R : IsReduction D h D' h' N N' τ J J')

include R

/-- The homotopy of the first side, followed by the identification, is zero. -/
theorem h_comp_ident : h ≫ identMat N τ J = 0 := by
  ext a b
  rw [Mat_.comp_apply, Mat_.zero_apply']
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases hx : N x
  · simp [identMat, hx]
  · rw [R.split.supp a x fun h => hx h.2, Limits.zero_comp]

/-- The identification, followed by the homotopy of the second side, is zero. -/
theorem ident_comp_h' : identMat N τ J ≫ h' = 0 := by
  ext a b
  rw [identMat_comp_apply, Mat_.zero_apply']
  split_ifs with ha
  · rfl
  · rw [R.split'.supp (τ a) b fun h => R.ident.mapsTo a ha h.1, Limits.comp_zero]

/-- The homotopy of the second side, followed by the inverse identification, is zero. -/
theorem h'_comp_ident' : h' ≫ identMat' N τ J' = 0 := by
  ext b a
  rw [comp_identMat'_apply, Mat_.zero_apply']
  split_ifs with ha
  · rfl
  · rw [R.split'.supp b (τ a) fun h => R.ident.mapsTo a ha h.2, Limits.zero_comp]

/-- The inverse identification, followed by the homotopy of the first side, is zero. -/
theorem ident'_comp_h : identMat' N τ J' ≫ h = 0 := by
  ext b a
  rw [Mat_.comp_apply, Mat_.zero_apply']
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases hx : N x
  · simp [identMat', hx]
  · rw [R.split.supp x a fun h => hx h.1, Limits.comp_zero]

/-- On the first side, `1 - D h - h D` factors through the summands that are not
contracted. -/
theorem factor : (𝟙 _ - h ≫ D) ≫ (identMat N τ J ≫ identMat' N τ J') ≫ (𝟙 _ - D ≫ h) =
    𝟙 _ - D ≫ h - h ≫ D := by
  have hDD : h ≫ D ≫ D ≫ h = 0 := by
    rw [← Category.assoc D, R.sq, Limits.zero_comp, Limits.comp_zero]
  have key : (𝟙 _ - h ≫ D) ≫ (𝟙 _ - D ≫ h) = 𝟙 _ - D ≫ h - h ≫ D := by
    rw [Preadditive.sub_comp, Preadditive.comp_sub, Preadditive.comp_sub, Category.id_comp,
      Category.comp_id, Category.id_comp, Category.assoc, hDD, sub_zero]
  rw [R.ident.hom_comp_inv, mproj_not, Preadditive.sub_comp (𝟙 _) (mproj X N),
    Preadditive.comp_sub, R.split.kill, sub_zero, Category.id_comp, key]

/-- On the second side, `1 - D' h' - h' D'` factors through the summands that are not
contracted. -/
theorem factor' : (𝟙 _ - h' ≫ D') ≫ (identMat' N τ J' ≫ identMat N τ J) ≫ (𝟙 _ - D' ≫ h') =
    𝟙 _ - D' ≫ h' - h' ≫ D' := by
  have hDD : h' ≫ D' ≫ D' ≫ h' = 0 := by
    rw [← Category.assoc D', R.sq', Limits.zero_comp, Limits.comp_zero]
  have key : (𝟙 _ - h' ≫ D') ≫ (𝟙 _ - D' ≫ h') = 𝟙 _ - D' ≫ h' - h' ≫ D' := by
    rw [Preadditive.sub_comp, Preadditive.comp_sub, Preadditive.comp_sub, Category.id_comp,
      Category.comp_id, Category.id_comp, Category.assoc, hDD, sub_zero]
  rw [R.ident.inv_comp_hom, mproj_not, Preadditive.sub_comp (𝟙 _) (mproj Y N'),
    Preadditive.comp_sub, R.split'.kill, sub_zero, Category.id_comp, key]

/-- **The chain map of a reduction.**  The matrix `(1 - h D) ι (1 - D' h')`, where `ι` is the
identification of the summands that are not contracted, commutes with the differentials. -/
theorem comm_hom :
    D ≫ reducedHom D h D' h' (identMat N τ J) = reducedHom D h D' h' (identMat N τ J) ≫ D' := by
  refine comm_reducedHom (ι' := identMat' N τ J') R.sq R.sq' R.h_comp_ident R.ident_comp_h'
    R.factor R.factor' ?_
  rw [R.ident.hom_comp_inv, R.ident.inv_comp_hom]
  ext a b
  rw [mproj_comp_apply, comp_mproj_apply, Mat_.zero_apply']
  by_cases ha : N a
  · rw [if_neg (not_not.2 ha)]
  · by_cases hb : N' b
    · rw [if_pos ha, if_neg (not_not.2 hb)]
    · obtain ⟨a', ha', rfl⟩ := R.ident.surj b hb
      rw [if_pos ha, if_pos hb, Mat_.sub_apply', comp_identMat_apply R.ident.inj _ _ _ ha',
        identMat_comp_apply, if_neg ha, R.comm a a' ha ha', sub_self]

/-- **The inverse chain map of a reduction.**  The matrix `(1 - h' D') ι' (1 - D h)`, where
`ι'` is the inverse identification, commutes with the differentials. -/
theorem comm_inv :
    D' ≫ reducedHom D' h' D h (identMat' N τ J') =
      reducedHom D' h' D h (identMat' N τ J') ≫ D := by
  refine comm_reducedHom (ι' := identMat N τ J) R.sq' R.sq R.h'_comp_ident' R.ident'_comp_h
    R.factor' R.factor ?_
  rw [R.ident.hom_comp_inv, R.ident.inv_comp_hom]
  ext b a
  rw [mproj_comp_apply, comp_mproj_apply, Mat_.zero_apply']
  by_cases hb : N' b
  · rw [if_neg (not_not.2 hb)]
  · by_cases ha : N a
    · rw [if_pos hb, if_neg (not_not.2 ha)]
    · obtain ⟨a₀, h₀, rfl⟩ := R.ident.surj b hb
      rw [if_pos hb, if_pos ha, Mat_.sub_apply', comp_identMat'_apply, if_neg ha,
        identMat'_comp_apply R.ident.inj _ _ h₀, sub_eq_zero]
      have key := R.comm a₀ a h₀ ha
      calc (D' - D' ≫ h' ≫ D') (τ a₀) (τ a) ≫ J' (τ a) a
          = (J' (τ a₀) a₀ ≫ J a₀ (τ a₀)) ≫ (D' - D' ≫ h' ≫ D') (τ a₀) (τ a) ≫ J' (τ a) a := by
            rw [R.ident.inv_hom a₀ h₀, Category.id_comp]
        _ = J' (τ a₀) a₀ ≫ ((D - D ≫ h ≫ D) a₀ a ≫ J a (τ a)) ≫ J' (τ a) a := by
            rw [key, Category.assoc, Category.assoc]
        _ = J' (τ a₀) a₀ ≫ (D - D ≫ h ≫ D) a₀ a := by
            rw [Category.assoc, R.ident.hom_inv a ha, Category.comp_id]

/-- **The two chain maps of a reduction are inverse up to homotopy**, on the first side: their
composite is `1 - D h - h D`. -/
theorem hom_inv :
    reducedHom D h D' h' (identMat N τ J) ≫ reducedHom D' h' D h (identMat' N τ J') =
      𝟙 _ - D ≫ h - h ≫ D :=
  reducedHom_comp_reducedHom R.split'.sq R.ident_comp_h' R.h'_comp_ident' R.factor

/-- **The two chain maps of a reduction are inverse up to homotopy**, on the second side:
their composite is `1 - D' h' - h' D'`. -/
theorem inv_hom :
    reducedHom D' h' D h (identMat' N τ J') ≫ reducedHom D h D' h' (identMat N τ J) =
      𝟙 _ - D' ≫ h' - h' ≫ D' :=
  reducedHom_comp_reducedHom R.split.sq R.ident'_comp_h R.h_comp_ident R.factor'

end IsReduction

end Main

end BarNatan
