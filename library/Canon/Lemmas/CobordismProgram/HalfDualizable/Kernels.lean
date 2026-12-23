import Canon.Lemmas.CobordismProgram.HalfDualizable.MaxPlusSegal
import Canon.Lemmas.CobordismProgram.HalfDualizable.Reading
import Mathlib.Tactic.FinCases

/-!
# The bimodules of the three-point space

The evaluation and coevaluation bimodules between two copies of the three-point space and nothing,
the renamings, and their composites.  An invertible bimodule from one copy to itself has in every
row and every column a strictly greatest value, which the negative of such a matrix does not.

## Main definitions and results

* `CobordismProgram.HalfDualizableTarget.capHom`, `cupHom`: identities bent to one side.
* `CobordismProgram.HalfDualizableTarget.renameHom`: the identity of renamed copies.
* `CobordismProgram.HalfDualizableTarget.not_isIso_of_eq_neg`
-/

open CategoryTheory Finset

namespace CobordismProgram.HalfDualizableTarget

open Colouring

/-- The distance of two of the three points. -/
def gap (p q : Fin 3) : ℤ := if p = q then 0 else 1

/-- A point has distance `0` from itself. -/
theorem gap_self (p : Fin 3) : gap p p = 0 := if_pos rfl

/-- The distance of two of the three points is symmetric. -/
theorem gap_comm : ∀ p q, gap p q = gap q p := by decide

/-- The triangle inequality for the three points. -/
theorem gap_triangle : ∀ p q r, gap p r ≤ gap p q + gap q r := by decide

/-- The distance on one finite set is the sum of those at its elements. -/
theorem dist_single (S : Finset ℕ) (a b : ℕ → Fin 3) :
    (single S).dist 1 a b = ∑ i ∈ S, gap (a i) (b i) := by
  refine (sum_congr (Finset.ext fun i => ?_) fun i hi => ?_)
  · simp [mem_support, single]
  · simp only [colour_single_eq_one.2 hi, true_and, gap, ne_eq]
    by_cases h : a i = b i <;> simp [h]

/-- A bimodule between two finite sets, from its values. -/
def kernelHom {S T : Finset ℕ} (v : (ℕ → Fin 3) → (ℕ → Fin 3) → ℤ)
    (h : ∀ a a' b b', v a b ≤ v a' b' + ∑ i ∈ S, gap (a i) (a' i) + ∑ i ∈ T, gap (b i) (b' i)) :
    single S ⟶ single T where
  val := ![fun _ _ => 0, v]
  val_zero _ _ := rfl
  le_add_dist j a a' b b' := by
    refine Fin.cases (by simp) (fun k => ?_) j
    obtain rfl : k = 0 := Fin.fin_one_eq_zero k
    rw [show Fin.succ (0 : Fin 1) = (1 : Fin 2) from rfl, dist_single, dist_single]
    exact h a a' b b'

/-- The values of a bimodule given by its values. -/
@[simp]
theorem kernelHom_val {S T : Finset ℕ} (v : (ℕ → Fin 3) → (ℕ → Fin 3) → ℤ)
    (h : ∀ a a' b b', v a b ≤ v a' b' + ∑ i ∈ S, gap (a i) (a' i) + ∑ i ∈ T, gap (b i) (b' i))
    (a b : ℕ → Fin 3) : (kernelHom v h).val 1 a b = v a b :=
  rfl

/-- The identity bent down. -/
def capHom (i j : ℕ) (hij : i ≠ j) : single ({i} ∪ {j}) ⟶ single ∅ :=
  kernelHom (fun a _ => -gap (a i) (a j)) fun a a' b b' => by
    rw [sum_union (by simpa using hij), sum_singleton, sum_singleton, sum_empty]
    have := gap_triangle (a' i) (a i) (a' j)
    have := gap_triangle (a i) (a j) (a' j)
    have := gap_comm (a i) (a' i)
    omega

/-- The identity bent up. -/
def cupHom (i j : ℕ) (hij : i ≠ j) : single ∅ ⟶ single ({i} ∪ {j}) :=
  kernelHom (fun _ b => -gap (b i) (b j)) fun a a' b b' => by
    rw [sum_union (by simpa using hij), sum_singleton, sum_singleton, sum_empty]
    have := gap_triangle (b' i) (b i) (b' j)
    have := gap_triangle (b i) (b j) (b' j)
    have := gap_comm (b i) (b' i)
    omega

/-- The renaming of one element. -/
def renameHom (i j : ℕ) : single {i} ⟶ single {j} :=
  kernelHom (fun a b => -gap (a i) (b j)) fun a a' b b' => by
    rw [sum_singleton, sum_singleton]
    have := gap_triangle (a' i) (a i) (b' j)
    have := gap_triangle (a i) (b j) (b' j)
    have := gap_comm (a i) (a' i)
    omega

/-- Renaming an element to itself is the identity. -/
theorem renameHom_self (i : ℕ) : renameHom i i = 𝟙 _ :=
  Hom.ext_one fun a b => by simp [renameHom, id_val, dist_single]

/-- Renamings compose. -/
theorem renameHom_comp (i j k : ℕ) : renameHom i j ≫ renameHom j k = renameHom i k :=
  Hom.ext_one fun a z => by
    refine le_antisymm (compVal_le fun b => ?_) (le_trans ?_ (le_compVal _ _ 1 a (fun _ => a i) z))
    · have := gap_triangle (a i) (b j) (z k)
      simp only [renameHom, kernelHom_val]
      omega
    · simp [renameHom, gap_self]

/-- Renaming as an isomorphism. -/
noncomputable def renameIso (i j : ℕ) : single {i} ≅ single {j} where
  hom := renameHom i j
  inv := renameHom j i
  hom_inv_id := (renameHom_comp i j i).trans (renameHom_self i)
  inv_hom_id := (renameHom_comp j i j).trans (renameHom_self j)

/-- Composition with an identification of tuples keeps the values. -/
theorem comp_eqToHom_val {m : ℕ} {c d d' : Colouring m} (f : c ⟶ d) (h : d = d') :
    (f ≫ eqToHom h).val = f.val := by
  subst h
  rw [eqToHom_refl, Category.comp_id]

/-- The evaluation of renamed copies is the renamed evaluation. -/
theorem sumHom_comp_capHom {i j i' j' : ℕ} (h : i ≠ j) (h' : i' ≠ j') :
    sumHom (disjoint_singleton.2 h) (disjoint_singleton.2 h') (renameHom i i') (renameHom j j') ≫
      capHom i' j' h' = capHom i j h :=
  Hom.ext_one fun a z => by
    refine le_antisymm (compVal_le fun b => ?_) (le_trans ?_
      (le_compVal _ _ 1 a (fun k => if k = i' then a i else a j) z))
    · rw [sumHom_val]
      simp only [renameHom, capHom, kernelHom_val]
      have := gap_triangle (a i) (b i') (a j)
      have := gap_triangle (b i') (b j') (a j)
      have := gap_comm (a j) (b j')
      omega
    · rw [sumHom_val]
      simp only [renameHom, capHom, kernelHom_val, if_true, if_neg h'.symm, gap_self]
      omega

/-- The first zigzag of three different copies, read on the unions. -/
theorem sumHom_cupHom_capHom {i j k : ℕ} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    IsIso (sumHom (disjoint_empty_left {k})
        (disjoint_union_left.2 ⟨disjoint_singleton.2 hik, disjoint_singleton.2 hjk⟩)
        (cupHom i j hij) (𝟙 (single {k})) ≫
      eqToHom (congrArg single (union_assoc {i} {j} {k})) ≫
      sumHom (disjoint_union_right.2 ⟨disjoint_singleton.2 hij, disjoint_singleton.2 hik⟩)
        (disjoint_empty_right {i}) (𝟙 (single {i})) (capHom j k hjk)) := by
  let M := eqToHom (congrArg single (empty_union {k})) ≫ renameHom k i ≫
    eqToHom (congrArg single (union_empty {i}).symm)
  have : IsIso M := by
    have : IsIso (renameHom k i) := (renameIso k i).isIso_hom
    infer_instance
  convert this using 1
  refine Hom.ext_one fun a z => ?_
  have e : M.val 1 a z = -gap (a k) (z i) := by
    rw [show M.val = (renameHom k i).val from eqToHom_conj_val _ _ _]
    rfl
  rw [e, ← Category.assoc]
  have hv : ∀ a b : ℕ → Fin 3, (sumHom (disjoint_empty_left {k})
      (disjoint_union_left.2 ⟨disjoint_singleton.2 hik, disjoint_singleton.2 hjk⟩)
      (cupHom i j hij) (𝟙 (single {k})) ≫
        eqToHom (congrArg single (union_assoc {i} {j} {k}))).val 1 a b =
      -gap (b i) (b j) - gap (a k) (b k) := fun a b => by
    rw [comp_eqToHom_val, sumHom_val, id_val, dist_single, sum_singleton]
    rfl
  refine le_antisymm (compVal_le fun b => ?_) (le_trans ?_ (le_compVal _ _ 1 a (fun _ => a k) z))
  · rw [hv, sumHom_val, id_val, dist_single, sum_singleton]
    simp only [capHom, kernelHom_val]
    have := gap_triangle (a k) (b i) (z i)
    have := gap_triangle (a k) (b j) (b i)
    have := gap_triangle (a k) (b k) (b j)
    have := gap_comm (b i) (b j)
    have := gap_comm (b k) (b j)
    omega
  · rw [hv, sumHom_val, id_val, dist_single, sum_singleton]
    simp only [capHom, kernelHom_val, gap_self]
    omega

/-- The second zigzag of three different copies, read on the unions. -/
theorem sumHom_capHom_cupHom {i j k : ℕ} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    IsIso (sumHom (disjoint_empty_right {i})
        (disjoint_union_right.2 ⟨disjoint_singleton.2 hij, disjoint_singleton.2 hik⟩)
        (𝟙 (single {i})) (cupHom j k hjk) ≫
      eqToHom (congrArg single (union_assoc {i} {j} {k}).symm) ≫
      sumHom (disjoint_union_left.2 ⟨disjoint_singleton.2 hik, disjoint_singleton.2 hjk⟩)
        (disjoint_empty_left {k}) (capHom i j hij) (𝟙 (single {k}))) := by
  let M := eqToHom (congrArg single (union_empty {i})) ≫ renameHom i k ≫
    eqToHom (congrArg single (empty_union {k}).symm)
  have : IsIso M := by
    have : IsIso (renameHom i k) := (renameIso i k).isIso_hom
    infer_instance
  convert this using 1
  refine Hom.ext_one fun a z => ?_
  have e : M.val 1 a z = -gap (a i) (z k) := by
    rw [show M.val = (renameHom i k).val from eqToHom_conj_val _ _ _]
    rfl
  rw [e, ← Category.assoc]
  have hv : ∀ a b : ℕ → Fin 3, (sumHom (disjoint_empty_right {i})
      (disjoint_union_right.2 ⟨disjoint_singleton.2 hij, disjoint_singleton.2 hik⟩)
      (𝟙 (single {i})) (cupHom j k hjk) ≫
        eqToHom (congrArg single (union_assoc {i} {j} {k}).symm)).val 1 a b =
      -gap (a i) (b i) - gap (b j) (b k) := fun a b => by
    rw [comp_eqToHom_val, sumHom_val, id_val, dist_single, sum_singleton]
    rfl
  refine le_antisymm (compVal_le fun b => ?_) (le_trans ?_ (le_compVal _ _ 1 a (fun _ => a i) z))
  · rw [hv, sumHom_val, id_val, dist_single, sum_singleton]
    simp only [capHom, kernelHom_val]
    have := gap_triangle (a i) (b k) (z k)
    have := gap_triangle (a i) (b j) (b k)
    have := gap_triangle (a i) (b i) (b j)
    omega
  · rw [hv, sumHom_val, id_val, dist_single, sum_singleton]
    simp only [capHom, kernelHom_val, gap_self]
    omega

/-! ### Invertible matrices -/

variable {i : ℕ}

/-- The matrix of an endomorphism of one copy. -/
def entry (f : single {i} ⟶ single {i}) (p q : Fin 3) : ℤ :=
  f.val 1 (fun _ => p) fun _ => q

/-- An endomorphism of one copy is given by its matrix. -/
theorem val_eq_entry (f : single {i} ⟶ single {i}) (a b : ℕ → Fin 3) :
    f.val 1 a b = entry f (a i) (b i) :=
  f.val_congr (by simp [dist_single, gap_self]) (by simp [dist_single, gap_self])

/-- Entries change by at most the distance moved. -/
theorem entry_le_add (f : single {i} ⟶ single {i}) (p p' q q' : Fin 3) :
    entry f p q ≤ entry f p' q' + gap p p' + gap q q' := by
  have h := f.le_add_dist 1 (fun _ => p) (fun _ => p') (fun _ => q) fun _ => q'
  simpa [entry, dist_single] using h

/-- An entry of a composite is at least every sum through a middle point. -/
theorem entry_add_le (f g : single {i} ⟶ single {i}) (p q r : Fin 3) :
    entry f p q + entry g q r ≤ entry (f ≫ g) p r :=
  le_compVal f g 1 _ _ _

/-- An entry of a composite is the sum through some middle point. -/
theorem exists_entry_comp (f g : single {i} ⟶ single {i}) (p r : Fin 3) :
    ∃ q, entry (f ≫ g) p r = entry f p q + entry g q r := by
  obtain ⟨b, hb, -⟩ := exists_compVal_eq f g 1 (fun _ => p) fun _ => r
  exact ⟨b i, hb.trans (by rw [val_eq_entry f, val_eq_entry g])⟩

/-- The entries of the identity are the negatives of the distances. -/
theorem entry_id (p q : Fin 3) : entry (𝟙 (single {i})) p q = -gap p q := by
  simp [entry, id_val, dist_single]

/-- An invertible matrix has a strictly greatest value in each row and in each column. -/
theorem exists_lt_of_isIso (f : single {i} ⟶ single {i}) [IsIso f] (p : Fin 3) :
    (∃ q, ∀ q', q' ≠ q → entry f p q' < entry f p q) ∧
      ∃ q, ∀ q', q' ≠ q → entry f q' p < entry f q p := by
  constructor
  · obtain ⟨q, hq⟩ := exists_entry_comp f (inv f) p p
    rw [IsIso.hom_inv_id, entry_id, gap_self] at hq
    refine ⟨q, fun q' hne => ?_⟩
    have h := entry_add_le (inv f) f q p q'
    rw [IsIso.inv_hom_id, entry_id, gap, if_neg hne.symm] at h
    omega
  · obtain ⟨q, hq⟩ := exists_entry_comp (inv f) f p p
    rw [IsIso.inv_hom_id, entry_id, gap_self] at hq
    refine ⟨q, fun q' hne => ?_⟩
    have h := entry_add_le f (inv f) q' p q
    rw [IsIso.hom_inv_id, entry_id, gap, if_neg hne] at h
    omega

/-- **An invertible matrix and the transpose of its negative are not both invertible.** -/
theorem not_isIso_of_eq_neg (f g : single {i} ⟶ single {i}) [IsIso f]
    (h : ∀ p q, entry g p q = -entry f q p) : ¬ IsIso g := fun _ => by
  obtain ⟨-, q, hq⟩ := exists_lt_of_isIso f 0
  obtain ⟨⟨r, hr⟩, -⟩ := exists_lt_of_isIso g 0
  obtain ⟨s, hsq, hsr⟩ : ∃ s : Fin 3, s ≠ q ∧ s ≠ r :=
    (by decide : ∀ q r : Fin 3, ∃ s, s ≠ q ∧ s ≠ r) q r
  have h₁ := hq s hsq
  have h₂ := hr s hsr
  rw [h, h] at h₂
  by_cases hrq : r = q
  · subst hrq
    omega
  · have h₃ := hq r hrq
    have h₄ := entry_le_add f q r 0 0
    rw [gap_self, gap, if_neg (Ne.symm hrq)] at h₄
    omega

end CobordismProgram.HalfDualizableTarget
