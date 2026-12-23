import Canon.Lemmas.Cluster.ToricFrame
import Canon.Lemmas.Cluster.ExchangeType

/-!
# The exchange relation of a quantum seed

The exponent vectors and the binomial of the quantum exchange relation of a seed at an
exchangeable index, the reading of the compatibility condition on the bilinear form, and the
first properties of the exchange binomial: it is not zero, it commutes up to a power of the
parameter with the monomials that do not involve the index, and its powers lower the degree at
the index.
-/

namespace Cluster

namespace QuantumSeed

open Matrix

open scoped Pointwise

variable {k : Type*} [CommRing k] {v : kˣ} {F : Type*} [DivisionRing F] [Algebra k F]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι}

/-- The compatibility condition of an exchange matrix and a compatibility matrix, read on the
bilinear form: the form pairs any vector with the column of `l` to its entry at `l` times
`D l`. -/
theorem compatible_iff_form (Λ : Matrix ι ι ℤ) (B : Matrix ι ex ℤ) (D : ι → ℤ) :
    Λ * B = Matrix.diagonal D * Matrix.of (fun (i : ι) (j : ex) => if i = j then (1 : ℤ) else 0) ↔
      ∀ (α : ι → ℤ) (l : ex), α ⬝ᵥ Λ *ᵥ (fun m => B m l) = α l * D l := by
  have key : ∀ (j : ι) (l : ex), (Matrix.diagonal D *
      Matrix.of (fun (i : ι) (j : ex) => if i = j then (1 : ℤ) else 0)) j l =
      if j = l then D j else 0 := by
    intro j l
    rw [Matrix.diagonal_mul]
    simp
  constructor
  · intro h α l
    have h2 : ∀ j, (Λ *ᵥ fun m => B m l) j = if j = l then D j else 0 := by
      intro j
      rw [← key, ← h]
      rfl
    simp only [dotProduct, h2]
    simp
  · intro h
    ext j l
    rw [key]
    have h2 := h (Pi.single j 1) l
    rw [single_dotProduct, one_mul] at h2
    rw [Matrix.mul_apply]
    change (Λ *ᵥ fun m => B m l) j = _
    rw [h2]
    by_cases hjl : j = l
    · simp [hjl]
    · simp [hjl, Ne.symm hjl]

/-- The column of the exchange matrix at the exchangeable index `i`, as an exponent vector. -/
def col (S : QuantumSeed v F ex) (i : ex) : ι → ℤ := fun j => S.B j i

/-- The first exponent vector of the exchange relation at `i`: the positive part of the column
of `i`, minus the basis vector of `i`. -/
def ePlus (S : QuantumSeed v F ex) (i : ex) : ι → ℤ :=
  fun j => max (S.B j i) 0 - (Pi.single (i : ι) 1 : ι → ℤ) j

/-- The second exponent vector of the exchange relation at `i`: the negative part of the column
of `i`, minus the basis vector of `i`. -/
def eMinus (S : QuantumSeed v F ex) (i : ex) : ι → ℤ :=
  fun j => max (-S.B j i) 0 - (Pi.single (i : ι) 1 : ι → ℤ) j

/-- The exchange binomial at `i`: the element that the quantum exchange relation makes the new
cluster variable at `i`. -/
def exch (S : QuantumSeed v F ex) (i : ex) : F := S.M (S.ePlus i) + S.M (S.eMinus i)

/-- The diagonal entries of the exchange matrix vanish. -/
theorem B_self (S : QuantumSeed v F ex) (i : ex) : S.B i i = 0 := by
  have h := S.principal_skew i i
  omega

/-- The column of `i` vanishes at `i`. -/
theorem col_self (S : QuantumSeed v F ex) (i : ex) : S.col i i = 0 := S.B_self i

/-- The two exponent vectors of the exchange relation differ by the column of `i`. -/
theorem ePlus_sub_eMinus (S : QuantumSeed v F ex) (i : ex) :
    S.ePlus i - S.eMinus i = S.col i := by
  funext j
  simp only [Pi.sub_apply, ePlus, eMinus, col]
  rcases le_total 0 (S.B j i) with h | h
  · rw [max_eq_left h, max_eq_right (by omega)]; ring
  · rw [max_eq_right h, max_eq_left (by omega)]; ring

/-- The first exponent vector of the exchange relation has entry `-1` at `i`. -/
theorem ePlus_self (S : QuantumSeed v F ex) (i : ex) : S.ePlus i i = -1 := by
  simp [ePlus, S.B_self i]

/-- The second exponent vector of the exchange relation has entry `-1` at `i`. -/
theorem eMinus_self (S : QuantumSeed v F ex) (i : ex) : S.eMinus i i = -1 := by
  simp [eMinus, S.B_self i]

/-- There are positive integers `D` such that the form pairs any vector `α` with the column of
an exchangeable index `l` to `α l * D l`. -/
theorem exists_form_col (S : QuantumSeed v F ex) :
    ∃ D : ι → ℤ, (∀ j, 0 < D j) ∧ ∀ (α : ι → ℤ) (l : ex), S.form α (S.col l) = α l * D l := by
  obtain ⟨D, hD, h⟩ := S.compatible
  exact ⟨D, hD, (compatible_iff_form S.Λ S.B D).mp h⟩

/-- The form pairs a vector vanishing at `i` with the column of `i` to zero. -/
theorem form_col_of_eq_zero (S : QuantumSeed v F ex) (i : ex) {α : ι → ℤ} (h : α i = 0) :
    S.form α (S.col i) = 0 := by
  obtain ⟨D, -, hD⟩ := S.exists_form_col
  rw [hD, h, zero_mul]

/-- The form takes the same value on the two exponent vectors of the exchange relation at `i`
against any vector vanishing at `i`. -/
theorem form_ePlus_eq_form_eMinus (S : QuantumSeed v F ex) (i : ex) {α : ι → ℤ} (h : α i = 0) :
    S.form (S.ePlus i) α = S.form (S.eMinus i) α := by
  have h1 : S.form (S.ePlus i - S.eMinus i) α = 0 := by
    rw [S.ePlus_sub_eMinus, S.form_skew, S.form_col_of_eq_zero i h, neg_zero]
  rw [S.form_sub_left] at h1
  omega

/-- The two exponent vectors of the exchange relation at `i` are different. -/
theorem ePlus_ne_eMinus (S : QuantumSeed v F ex) (i : ex) : S.ePlus i ≠ S.eMinus i := by
  intro h
  obtain ⟨D, hD, hform⟩ := S.exists_form_col
  have h1 := hform (Pi.single (i : ι) 1) i
  rw [← S.ePlus_sub_eMinus, h, sub_self, S.form_zero_right] at h1
  have h2 := hD i
  simp at h1
  omega

/-- The exchange binomial is not zero. -/
theorem exch_ne_zero (S : QuantumSeed v F ex) (i : ex) : S.exch i ≠ 0 := by
  intro h
  have h1 : S.M (S.ePlus i) = -S.M (S.eMinus i) := eq_neg_of_add_eq_zero_left h
  have h2 : S.M (S.ePlus i) ∈ S.Mspan {S.eMinus i} := by
    rw [h1]
    exact Submodule.neg_mem _ (S.M_mem_Mspan rfl)
  exact S.M_ne_zero _ (S.Mspan_disjoint (C := {S.ePlus i}) (D := {S.eMinus i})
    (by simpa using S.ePlus_ne_eMinus i) (S.M_mem_Mspan rfl) h2)

/-- The exchange binomial at `i` commutes, up to a power of the parameter, with every monomial
whose exponent vanishes at `i`. -/
theorem exch_mul_M (S : QuantumSeed v F ex) (i : ex) {α : ι → ℤ} (h : α i = 0) :
    S.exch i * S.M α = v ^ (2 * S.form (S.ePlus i) α) • (S.M α * S.exch i) := by
  rw [exch, add_mul, mul_add, smul_add, S.M_comm (S.ePlus i) α, S.M_comm (S.eMinus i) α,
    S.form_ePlus_eq_form_eMinus i h]

/-- The exchange binomial at `i` lies in the span of the monomials of degree `-1` at `i`. -/
theorem exch_mem_Mspan (S : QuantumSeed v F ex) (i : ex) :
    S.exch i ∈ S.Mspan {α | α i = -1} :=
  Submodule.add_mem _ (S.M_mem_Mspan (S.ePlus_self i)) (S.M_mem_Mspan (S.eMinus_self i))

/-- The product of an element of degree `a` at `i` and a power of the exchange binomial at `i`
has degree `a - n` at `i`. -/
theorem mul_exch_pow_mem_Mspan (S : QuantumSeed v F ex) (i : ex) (a : ℤ) (n : ℕ) {x : F}
    (hx : x ∈ S.Mspan {α | α i = a}) : x * S.exch i ^ n ∈ S.Mspan {α | α i = a - n} := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [pow_succ, ← mul_assoc]
    refine S.Mspan_mono ?_ (S.mul_mem_Mspan ih (S.exch_mem_Mspan i))
    rintro _ ⟨α, hα, β, hβ, rfl⟩
    simp only [Set.mem_ofPred_eq, Pi.add_apply] at hα hβ ⊢
    push_cast
    omega

end QuantumSeed

end Cluster
