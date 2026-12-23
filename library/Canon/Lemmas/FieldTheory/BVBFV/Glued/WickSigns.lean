/-
Signs of contractions along common fields.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Glued.WickSetting

/-!
# The signs of contractions

* `BVBFV.two_mul_pairExponent`, `BVBFV.pairExponent_succAbove`.
* `BVBFV.SeamData.crossSign`, `BVBFV.SeamData.crossSign_succAbove`: one contraction taken out.
-/

open Finset

universe u

noncomputable section

namespace BVBFV

/-- The exponent `∑_{i < j} πᵢ πⱼ` of the sign of reversing pairs of fields. -/
def pairExponent {k : ℕ} (π : Fin k → ℤ) : ℤ :=
  ∑ i, ∑ j ∈ univ.filter (fun j => i < j), π i * π j

/-- Twice the exponent. -/
theorem two_mul_pairExponent {k : ℕ} (π : Fin k → ℤ) :
    2 * pairExponent π = (∑ i, π i) * (∑ i, π i) - ∑ i, π i * π i := by
  have h : ∀ i j : Fin k, π i * π j =
      ((if i < j then π i * π j else 0) + (if j < i then π j * π i else 0)) +
        if j = i then π i * π i else 0 := by
    intro i j
    rcases lt_trichotomy i j with hij | hij | hij
    · simp [hij, hij.not_gt, hij.ne']
    · subst hij; simp
    · simp [hij, hij.not_gt, hij.ne, mul_comm (π i)]
  rw [sum_mul_sum]
  conv_rhs => rw [sum_congr rfl fun i _ => sum_congr rfl fun j _ => h i j]
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, if_true]
  rw [sum_comm (f := fun i j => if j < i then π j * π i else 0)]
  simp only [pairExponent, sum_filter]
  ring

/-- One entry taken out of the exponent. -/
theorem pairExponent_succAbove {k : ℕ} (π : Fin (k + 1) → ℤ) (i : Fin (k + 1)) :
    pairExponent π = π i * (∑ j, π (i.succAbove j)) + pairExponent fun j => π (i.succAbove j) := by
  have h1 := two_mul_pairExponent π
  have h2 := two_mul_pairExponent fun j => π (i.succAbove j)
  rw [Fin.sum_univ_succAbove _ i, Fin.sum_univ_succAbove _ i] at h1
  linarith

/-- The sign of a product. -/
theorem koszulSign_one_mul {R : Type*} [Ring R] (a b : ℤ) :
    koszulSign R 1 (a * b) = koszulSign R a b := by
  rw [koszulSign, one_mul]; rfl

/-- The sign of a sum. -/
theorem koszulSign_sum {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι) (b : ℤ) (f : ι → ℤ) :
    koszulSign R b (∑ i ∈ s, f i) = ∏ i ∈ s, koszulSign R b (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, koszulSign_add_right, ih]

/-- The sign of a sum of a list. -/
theorem koszulSign_list_sum {R : Type*} [CommRing R] (b : ℤ) (l : List ℤ) :
    koszulSign R b l.sum = (l.map (koszulSign R b)).prod := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.sum_cons, koszulSign_add_right, ih, List.map_cons, List.prod_cons]

namespace SeamData

variable {W₁ W₂ : GradedSpace.{u}} {D : Type} [Fintype D] (d : SeamData W₁ W₂ D)

/-- The parity of the fields of a list of types. -/
def totalParity {k : ℕ} (q : Fin k → D) : ℤ :=
  ∑ i, d.parity (q i)

/-- The sign of contractions of types `q` past entries of degree `e`. -/
def crossSign {k : ℕ} (q : Fin k → D) (e : ℤ) : ℂ :=
  (∏ i, d.ε (q i)) * koszulSign ℂ 1 (pairExponent fun i => d.parity (q i)) *
    koszulSign ℂ (d.totalParity q) e

/-- The sign of no contraction. -/
theorem crossSign_zero (q : Fin 0 → D) (e : ℤ) : d.crossSign q e = 1 := by
  simp [crossSign, totalParity, pairExponent]

/-- The sign depends only on the parity of the degree of the entries. -/
theorem crossSign_congr {k : ℕ} (q : Fin k → D) {e e' : ℤ}
    (h : ∀ b, koszulSign ℂ b e = koszulSign ℂ b e') : d.crossSign q e = d.crossSign q e' := by
  rw [crossSign, crossSign, h]

/-- **One contraction taken out.** -/
theorem crossSign_succAbove {k : ℕ} (q : Fin (k + 1) → D) (i : Fin (k + 1)) (e : ℤ) :
    d.crossSign q e =
      d.ε (q i) * koszulSign ℂ (d.parity (q i)) (d.totalParity fun j => q (i.succAbove j)) *
        koszulSign ℂ (d.parity (q i)) e * d.crossSign (fun j => q (i.succAbove j)) e := by
  have ht : d.totalParity q = d.parity (q i) + d.totalParity fun j => q (i.succAbove j) :=
    Fin.sum_univ_succAbove _ i
  rw [crossSign, crossSign, Fin.prod_univ_succAbove _ i, pairExponent_succAbove _ i,
    koszulSign_add_right, koszulSign_one_mul, ht, koszulSign_add_left]
  simp only [totalParity]
  ring

/-- The degree of fields of the first kind. -/
theorem parity_ofFn_first {k : ℕ} (q : Fin k → D) (β : ∀ i, d.A (q i)) (b : ℤ) :
    koszulSign ℂ b (W₁.listDegree (List.ofFn fun i => d.first (q i) (β i))) =
      koszulSign ℂ b (d.totalParity q) := by
  simp only [GradedSpace.listDegree, totalParity, ← List.sum_ofFn, koszulSign_list_sum,
    List.map_ofFn, Function.comp_def, d.degree_first]

/-- The degree of the first few fields of the first kind. -/
theorem parity_take_first {k : ℕ} (q : Fin k → D) (β : ∀ i, d.A (q i)) (j : ℕ) (b : ℤ) :
    koszulSign ℂ b (W₁.listDegree ((List.ofFn fun i => d.first (q i) (β i)).take j)) =
      koszulSign ℂ b ((List.ofFn fun i => d.parity (q i)).take j).sum := by
  simp only [GradedSpace.listDegree, koszulSign_list_sum, List.map_take,
    List.map_ofFn, Function.comp_def, d.degree_first]

/-- The degree of fields of the second kind. -/
theorem parity_ofFn_second {k : ℕ} (q : Fin k → D) (J : ∀ i, d.B (q i)) (b : ℤ) :
    koszulSign ℂ b (W₂.listDegree (List.ofFn fun i => d.secondPoint (q i) (J i))) =
      koszulSign ℂ b (d.totalParity q) := by
  simp only [GradedSpace.listDegree, totalParity, ← List.sum_ofFn, koszulSign_list_sum,
    List.map_ofFn, Function.comp_def, secondPoint, d.degree_second]

/-- The degree of the first few fields of the second kind. -/
theorem parity_take_second {k : ℕ} (q : Fin k → D) (J : ∀ i, d.B (q i)) (j : ℕ) (b : ℤ) :
    koszulSign ℂ b (W₂.listDegree ((List.ofFn fun i => d.secondPoint (q i) (J i)).take j)) =
      koszulSign ℂ b ((List.ofFn fun i => d.parity (q i)).take j).sum := by
  simp only [GradedSpace.listDegree, koszulSign_list_sum, List.map_take,
    List.map_ofFn, Function.comp_def, secondPoint, d.degree_second]

end SeamData

end BVBFV
