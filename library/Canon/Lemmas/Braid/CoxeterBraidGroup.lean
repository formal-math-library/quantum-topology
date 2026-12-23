import Canon.Braid.Basic
import Canon.Lemmas.Braid.Basic
import Canon.Lemmas.BraidGroup.SigmaWord
import Canon.Topology.Knot.Braid.SigmaRelations
import Canon.Topology.Knot.Braid.Word
import Mathlib.Tactic.Group

/-!
# The two presentations of the braid group

The library holds the braid group on `n` strands twice: `Braid.BraidGroup n`, by Artin's
presentation, and `BraidGroup n`, the braid group of the Coxeter matrix of type `A` with
`n - 1` generators. This file gives the isomorphism between the two that matches the generators
(`BraidGroup.artinEquiv`), and the value of a word under it.
-/

namespace BraidGroup

variable {n : ℕ}

/-- The Artin generators of `Braid.BraidGroup n` satisfy the braid relations of the Coxeter
matrix of type `A`: for every pair of indices the two alternating words have the same value. -/
theorem artin_braidWord_eq (i j : Fin (n - 1)) :
    ((CoxeterSystem.braidWord (CoxeterMatrix.A (n - 1)) i j).map Braid.BraidGroup.σ).prod =
      ((CoxeterSystem.braidWord (CoxeterMatrix.A (n - 1)) j i).map Braid.BraidGroup.σ).prod := by
  rcases lt_trichotomy i.val j.val with h | h | h
  · by_cases h1 : i.val + 1 = j.val
    · have hm : CoxeterMatrix.A (n - 1) i j = 3 := by
        show (if _ then 1 else _) = 3
        rw [if_neg (fun e => by subst e; omega), if_pos (Or.inr h1)]
      simp only [CoxeterSystem.braidWord, hm, (CoxeterMatrix.A (n - 1)).symmetric j i,
        CoxeterSystem.alternatingWord, List.concat_eq_append, List.nil_append, List.cons_append,
        List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      rw [← mul_assoc, ← mul_assoc]
      exact (Braid.BraidGroup.σ_braid h1).symm
    · have hm : CoxeterMatrix.A (n - 1) i j = 2 := by
        show (if _ then 1 else _) = 2
        rw [if_neg (fun e => by subst e; omega), if_neg (by omega)]
      simp only [CoxeterSystem.braidWord, hm, (CoxeterMatrix.A (n - 1)).symmetric j i,
        CoxeterSystem.alternatingWord, List.concat_eq_append, List.nil_append, List.cons_append,
        List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      exact Braid.BraidGroup.σ_comm (by omega)
  · have e : i = j := Fin.ext h
    subst e
    rfl
  · by_cases h1 : j.val + 1 = i.val
    · have hm : CoxeterMatrix.A (n - 1) i j = 3 := by
        show (if _ then 1 else _) = 3
        rw [if_neg (fun e => by subst e; omega), if_pos (Or.inl h1)]
      simp only [CoxeterSystem.braidWord, hm, (CoxeterMatrix.A (n - 1)).symmetric j i,
        CoxeterSystem.alternatingWord, List.concat_eq_append, List.nil_append, List.cons_append,
        List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      rw [← mul_assoc, ← mul_assoc]
      exact Braid.BraidGroup.σ_braid h1
    · have hm : CoxeterMatrix.A (n - 1) i j = 2 := by
        show (if _ then 1 else _) = 2
        rw [if_neg (fun e => by subst e; omega), if_neg (by omega)]
      simp only [CoxeterSystem.braidWord, hm, (CoxeterMatrix.A (n - 1)).symmetric j i,
        CoxeterSystem.alternatingWord, List.concat_eq_append, List.nil_append, List.cons_append,
        List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      exact Braid.BraidGroup.σ_comm' (by omega)

/-- The homomorphism from the braid group of the Coxeter matrix of type `A` to the braid group
of Artin's presentation that sends each generator `sigma i` to the Artin generator `σ i`. -/
def toArtin (n : ℕ) : BraidGroup n →* Braid.BraidGroup n :=
  PresentedGroup.toGroup (rels := (CoxeterMatrix.A (n - 1)).braidRelationsSet)
    (f := Braid.BraidGroup.σ) (by
      rintro r ⟨⟨i, j⟩, rfl⟩
      simp only [Function.uncurry_apply_pair, CoxeterMatrix.braidRelation, map_mul, map_inv,
        map_list_prod, List.map_map, mul_inv_eq_one]
      have h := artin_braidWord_eq (n := n) i j
      simpa [Function.comp_def] using h)

@[simp]
theorem toArtin_sigma (i : Fin (n - 1)) : toArtin n (sigma i) = Braid.BraidGroup.σ i :=
  PresentedGroup.toGroup.of _

/-- The homomorphism from the braid group of Artin's presentation to the braid group of the
Coxeter matrix of type `A` that sends each Artin generator `σ i` to the generator `sigma i`. -/
def ofArtin (n : ℕ) : Braid.BraidGroup n →* BraidGroup n :=
  Braid.BraidGroup.lift sigma
    (fun i j h => (sigma_commute_of_lt i j (by omega)).eq)
    (fun i j h => sigma_braid_of_succ i j h)

@[simp]
theorem ofArtin_σ (i : Fin (n - 1)) : ofArtin n (Braid.BraidGroup.σ i) = sigma i :=
  Braid.BraidGroup.lift_σ _ _ _ i

/-- The two braid groups of the library are isomorphic, by the isomorphism that sends the
generator `sigma i` of the braid group of the Coxeter matrix of type `A` to the Artin generator
`σ i`. -/
def artinEquiv (n : ℕ) : BraidGroup n ≃* Braid.BraidGroup n :=
  MonoidHom.toMulEquiv (toArtin n) (ofArtin n)
    (PresentedGroup.ext fun i => by
      show ofArtin n (toArtin n (sigma i)) = sigma i
      rw [toArtin_sigma, ofArtin_σ])
    (Braid.BraidGroup.hom_ext fun i => by
      show toArtin n (ofArtin n (Braid.BraidGroup.σ i)) = Braid.BraidGroup.σ i
      rw [ofArtin_σ, toArtin_sigma])

@[simp]
theorem artinEquiv_sigma (i : Fin (n - 1)) : artinEquiv n (sigma i) = Braid.BraidGroup.σ i :=
  toArtin_sigma i

@[simp]
theorem artinEquiv_symm_σ (i : Fin (n - 1)) :
    (artinEquiv n).symm (Braid.BraidGroup.σ i) = sigma i :=
  ofArtin_σ i

/-- The isomorphism `BraidGroup.artinEquiv` sends the braid of a word, read in the generators
`sigma i`, to the product of the same word read in the Artin generators `σ i`. -/
theorem artinEquiv_ofWord (w : List (Fin (n - 1) × Bool)) :
    artinEquiv n (ofWord n w) =
      (w.map fun p => cond p.2 (Braid.BraidGroup.σ p.1) (Braid.BraidGroup.σ p.1)⁻¹).prod := by
  unfold ofWord
  rw [map_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun a _ => ?_
  rcases a with ⟨i, b⟩
  cases b <;> simp

/-! ### The braid of a word -/

/-- The braid of the formal inverse of a word is the inverse of its braid. -/
theorem ofWord_invRev (w : List (Fin (n - 1) × Bool)) :
    ofWord n (FreeGroup.invRev w) = (ofWord n w)⁻¹ :=
  SigmaWord.ofWord_invWord n w

/-! ### Consequences of the braid relation -/

/-- In a group, two elements that satisfy the braid relation `a b a = b a b` satisfy
`a b⁻¹ a⁻¹ = b⁻¹ a⁻¹ b`. -/
theorem mul_inv_mul_inv_eq_of_braid {G : Type*} [Group G] {a b : G}
    (h : a * b * a = b * a * b) : a * b⁻¹ * a⁻¹ = b⁻¹ * a⁻¹ * b := by
  have h2 : b * a * b⁻¹ = a⁻¹ * b * a := by
    calc b * a * b⁻¹ = a⁻¹ * (a * b * a) * b⁻¹ := by group
      _ = a⁻¹ * (b * a * b) * b⁻¹ := by rw [h]
      _ = a⁻¹ * b * a := by group
  calc a * b⁻¹ * a⁻¹ = b⁻¹ * (b * a * b⁻¹) * a⁻¹ := by group
    _ = b⁻¹ * (a⁻¹ * b * a) * a⁻¹ := by rw [h2]
    _ = b⁻¹ * a⁻¹ * b := by group

/-- In a group, if `a b a = b a b` then conjugation by `a b a` sends `a b⁻¹` to `b a⁻¹`. -/
theorem conj_mul_inv_eq_of_braid {G : Type*} [Group G] {a b : G} (h : a * b * a = b * a * b) :
    a * b * a * (a * b⁻¹) * (a * b * a)⁻¹ = b * a⁻¹ := by
  have key := mul_inv_mul_inv_eq_of_braid h
  calc a * b * a * (a * b⁻¹) * (a * b * a)⁻¹
      = a * b * a * (a * b⁻¹ * a⁻¹) * b⁻¹ * a⁻¹ := by group
    _ = a * b * a * (b⁻¹ * a⁻¹ * b) * b⁻¹ * a⁻¹ := by rw [key]
    _ = a * b * (a * b⁻¹ * a⁻¹) * a⁻¹ := by group
    _ = a * b * (b⁻¹ * a⁻¹ * b) * a⁻¹ := by rw [key]
    _ = b * a⁻¹ := by group

/-- In a group, if `a b a = b a b` then `a² b⁻¹ a⁻¹ = b⁻¹ a⁻¹ b²`. -/
theorem sq_mul_inv_mul_inv_eq_of_braid {G : Type*} [Group G] {a b : G}
    (h : a * b * a = b * a * b) : a * a * b⁻¹ * a⁻¹ = b⁻¹ * a⁻¹ * b * b := by
  have key := mul_inv_mul_inv_eq_of_braid h
  calc a * a * b⁻¹ * a⁻¹ = a * (a * b⁻¹ * a⁻¹) := by group
    _ = a * (b⁻¹ * a⁻¹ * b) := by rw [key]
    _ = a * b⁻¹ * a⁻¹ * b := by group
    _ = b⁻¹ * a⁻¹ * b * b := by rw [key]

/-- The braid relation of the two generators of the braid group on three strands. -/
theorem sigma_braid_three :
    (sigma 0 : BraidGroup 3) * sigma 1 * sigma 0 = sigma 1 * sigma 0 * sigma 1 :=
  sigma_braid_of_succ 0 1 rfl

end BraidGroup
