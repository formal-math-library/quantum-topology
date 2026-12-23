import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Tactic
import Canon.Cluster.QuantumSeed

/-!
# The toric frame of a quantum seed

Elementary consequences of the axioms of a quantum seed `S`: the bilinear form of the
compatibility matrix, the multiplication rules for the monomials `S.M α`, and the submodules
`S.Mspan C` spanned by the monomials with exponents in a set `C`. Linear independence of the
monomials turns these spans into a lattice of graded pieces: they intersect and add like the
sets of exponents, and every non-zero element has a lowest term for any integer-valued degree.
-/

namespace Cluster

namespace QuantumSeed

open Matrix

open scoped Pointwise

variable {k : Type*} [CommRing k] {v : kˣ} {F : Type*} [DivisionRing F] [Algebra k F]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι}

/-- The integer bilinear form on the exponent lattice given by the compatibility matrix. -/
def form (S : QuantumSeed v F ex) (α β : ι → ℤ) : ℤ := α ⬝ᵥ S.Λ *ᵥ β

/-- The form is additive in its first argument. -/
theorem form_add_left (S : QuantumSeed v F ex) (α β γ : ι → ℤ) :
    S.form (α + β) γ = S.form α γ + S.form β γ := by
  simp [form, add_dotProduct]

/-- The form is additive in its second argument. -/
theorem form_add_right (S : QuantumSeed v F ex) (α β γ : ι → ℤ) :
    S.form α (β + γ) = S.form α β + S.form α γ := by
  simp [form, mulVec_add, dotProduct_add]

/-- The form is skew-symmetric. -/
theorem form_skew (S : QuantumSeed v F ex) (α β : ι → ℤ) : S.form α β = -S.form β α := by
  simp only [form, dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [S.Λ_skew j i]
  ring

/-- The form vanishes on the diagonal. -/
theorem form_self (S : QuantumSeed v F ex) (α : ι → ℤ) : S.form α α = 0 := by
  have h := S.form_skew α α
  omega

/-- The form vanishes when its first argument is zero. -/
theorem form_zero_left (S : QuantumSeed v F ex) (β : ι → ℤ) : S.form 0 β = 0 := by
  simp [form]

/-- The form vanishes when its second argument is zero. -/
theorem form_zero_right (S : QuantumSeed v F ex) (α : ι → ℤ) : S.form α 0 = 0 := by
  simp [form]

/-- The form is homogeneous in its first argument. -/
theorem form_smul_left (S : QuantumSeed v F ex) (n : ℤ) (α β : ι → ℤ) :
    S.form (n • α) β = n * S.form α β := by
  rw [form, form, smul_dotProduct, smul_eq_mul]

/-- The form is homogeneous in its second argument. -/
theorem form_smul_right (S : QuantumSeed v F ex) (n : ℤ) (α β : ι → ℤ) :
    S.form α (n • β) = n * S.form α β := by
  rw [form, form, mulVec_smul, dotProduct_smul, smul_eq_mul]

/-- The form changes sign with its first argument. -/
theorem form_neg_left (S : QuantumSeed v F ex) (α β : ι → ℤ) : S.form (-α) β = -S.form α β := by
  simp [form]

/-- The form changes sign with its second argument. -/
theorem form_neg_right (S : QuantumSeed v F ex) (α β : ι → ℤ) : S.form α (-β) = -S.form α β := by
  simp [form, mulVec_neg]

/-- The form is subtractive in its first argument. -/
theorem form_sub_left (S : QuantumSeed v F ex) (α β γ : ι → ℤ) :
    S.form (α - β) γ = S.form α γ - S.form β γ := by
  rw [sub_eq_add_neg, form_add_left, form_neg_left, sub_eq_add_neg]

/-- The form is subtractive in its second argument. -/
theorem form_sub_right (S : QuantumSeed v F ex) (α β γ : ι → ℤ) :
    S.form α (β - γ) = S.form α β - S.form α γ := by
  rw [sub_eq_add_neg, form_add_right, form_neg_right, sub_eq_add_neg]

/-- The product rule of the monomials in terms of the form. -/
theorem M_mul_M (S : QuantumSeed v F ex) (α β : ι → ℤ) :
    S.M α * S.M β = v ^ S.form α β • S.M (α + β) := S.M_mul α β

/-- The monomial of the zero vector is `1`. -/
theorem M_zero (S : QuantumSeed v F ex) : S.M 0 = 1 := by
  have h := S.M_mul 0 0
  have h' : S.M 0 * S.M 0 = S.M 0 := by simpa using h
  exact mul_left_cancel₀ (S.M_ne_zero 0) (h'.trans (mul_one _).symm)

/-- The monomial of a sum, as a scalar multiple of the product of the monomials. -/
theorem M_add (S : QuantumSeed v F ex) (α β : ι → ℤ) :
    S.M (α + β) = v ^ (-S.form α β) • (S.M α * S.M β) := by
  rw [S.M_mul_M, smul_smul, ← zpow_add, neg_add_cancel, zpow_zero, one_smul]

/-- Monomials commute up to the square of the scalar of their product. -/
theorem M_comm (S : QuantumSeed v F ex) (α β : ι → ℤ) :
    S.M α * S.M β = v ^ (2 * S.form α β) • (S.M β * S.M α) := by
  rw [S.M_mul_M, S.M_mul_M, smul_smul, ← zpow_add, add_comm β α, S.form_skew β α]
  congr 2
  ring

/-- The inverse of a monomial is the monomial of the opposite vector. -/
theorem M_neg (S : QuantumSeed v F ex) (α : ι → ℤ) : S.M (-α) = (S.M α)⁻¹ := by
  have h := S.M_mul_M α (-α)
  rw [S.form_neg_right, S.form_self, neg_zero, zpow_zero, one_smul, add_neg_cancel, S.M_zero]
    at h
  exact eq_inv_of_mul_eq_one_right h

/-- Natural powers of a monomial are monomials. -/
theorem M_pow (S : QuantumSeed v F ex) (α : ι → ℤ) (n : ℕ) : S.M α ^ n = S.M (n • α) := by
  induction n with
  | zero => simp [S.M_zero]
  | succ n ih =>
    rw [pow_succ, ih, S.M_mul_M, succ_nsmul]
    have h : S.form (n • α) α = 0 := by
      rw [← natCast_zsmul, S.form_smul_left, S.form_self, mul_zero]
    rw [h, zpow_zero, one_smul]

/-- Integer powers of a monomial are monomials. -/
theorem M_zpow (S : QuantumSeed v F ex) (α : ι → ℤ) (n : ℤ) : S.M α ^ n = S.M (n • α) := by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [zpow_natCast, S.M_pow, natCast_zsmul]
  · rw [zpow_neg, zpow_natCast, S.M_pow, neg_smul, S.M_neg, natCast_zsmul]

/-- The structure map of the ground ring into the skew field of a seed is injective. -/
theorem algebraMap_injective (S : QuantumSeed v F ex) : Function.Injective (algebraMap k F) := by
  intro a b hab
  have h := S.M_linearIndependent
  rw [linearIndependent_iff'] at h
  have h2 := h {0} (fun _ => a - b) (by
    simp only [Finset.sum_singleton, S.M_zero, Algebra.smul_def, mul_one, map_sub, hab, sub_self])
    0 (Finset.mem_singleton_self 0)
  exact sub_eq_zero.mp h2

/-- A scalar multiple of a non-zero element of the skew field of a seed vanishes only for the
zero scalar. -/
theorem smul_eq_zero_iff (S : QuantumSeed v F ex) (a : k) {x : F} (hx : x ≠ 0) :
    a • x = 0 ↔ a = 0 := by
  constructor
  · intro h
    rw [Algebra.smul_def] at h
    rcases mul_eq_zero.mp h with h | h
    · exact S.algebraMap_injective (h.trans (map_zero _).symm)
    · exact absurd h hx
  · rintro rfl
    exact zero_smul k x

/-! ### Spans of monomials -/

/-- The span of the monomials whose exponent vectors lie in the set `C`. -/
def Mspan (S : QuantumSeed v F ex) (C : Set (ι → ℤ)) : Submodule k F :=
  Submodule.span k (S.M '' C)

/-- A monomial lies in the span attached to any set containing its exponent vector. -/
theorem M_mem_Mspan (S : QuantumSeed v F ex) {C : Set (ι → ℤ)} {α : ι → ℤ} (h : α ∈ C) :
    S.M α ∈ S.Mspan C :=
  Submodule.subset_span ⟨α, h, rfl⟩

/-- The spans of monomials grow with the set of exponents. -/
theorem Mspan_mono (S : QuantumSeed v F ex) {C D : Set (ι → ℤ)} (h : C ⊆ D) :
    S.Mspan C ≤ S.Mspan D :=
  Submodule.span_mono (Set.image_mono h)

/-- The span of all monomials is the underlying module of the based quantum torus. -/
theorem Mspan_univ (S : QuantumSeed v F ex) :
    S.Mspan Set.univ = Subalgebra.toSubmodule S.torus := by
  ext x
  simp [Mspan, torus, Set.image_univ]

/-- Membership in the based quantum torus, in terms of spans of monomials. -/
theorem mem_torus_iff (S : QuantumSeed v F ex) {x : F} : x ∈ S.torus ↔ x ∈ S.Mspan Set.univ := by
  rw [S.Mspan_univ]
  rfl

/-- Every span of monomials lies in the based quantum torus. -/
theorem Mspan_le_torus (S : QuantumSeed v F ex) (C : Set (ι → ℤ)) {x : F} (hx : x ∈ S.Mspan C) :
    x ∈ S.torus :=
  S.mem_torus_iff.mpr (S.Mspan_mono (Set.subset_univ C) hx)

/-- The span attached to the empty set of exponents is zero. -/
theorem Mspan_empty (S : QuantumSeed v F ex) : S.Mspan ∅ = ⊥ := by
  simp [Mspan]

/-- The span attached to a union of sets of exponents is the sum of the spans. -/
theorem Mspan_union (S : QuantumSeed v F ex) (C D : Set (ι → ℤ)) :
    S.Mspan (C ∪ D) = S.Mspan C ⊔ S.Mspan D := by
  simp [Mspan, Set.image_union, Submodule.span_union]

/-- An element of the span attached to a union is a sum of elements of the two spans. -/
theorem exists_add_of_mem_Mspan_union (S : QuantumSeed v F ex) {C D : Set (ι → ℤ)} {x : F}
    (hx : x ∈ S.Mspan (C ∪ D)) : ∃ y ∈ S.Mspan C, ∃ z ∈ S.Mspan D, y + z = x := by
  rw [S.Mspan_union] at hx
  exact Submodule.mem_sup.mp hx

/-- The span attached to an intersection of sets of exponents is the intersection of the spans:
this is the linear independence of the monomials. -/
theorem Mspan_inter (S : QuantumSeed v F ex) (C D : Set (ι → ℤ)) :
    S.Mspan (C ∩ D) = S.Mspan C ⊓ S.Mspan D := by
  have hinj : Function.Injective (Finsupp.linearCombination k S.M) :=
    S.M_linearIndependent
  simp only [Mspan, Finsupp.span_image_eq_map_linearCombination]
  rw [← Submodule.map_inf _ hinj, ← Finsupp.supported_inter]

/-- Spans attached to disjoint sets of exponents meet in zero. -/
theorem Mspan_disjoint (S : QuantumSeed v F ex) {C D : Set (ι → ℤ)} (h : Disjoint C D) {x : F}
    (hC : x ∈ S.Mspan C) (hD : x ∈ S.Mspan D) : x = 0 := by
  have hx : x ∈ S.Mspan (C ∩ D) := by
    rw [S.Mspan_inter]
    exact ⟨hC, hD⟩
  rw [Set.disjoint_iff_inter_eq_empty.mp h, S.Mspan_empty] at hx
  simpa using hx

/-- The product of two spans of monomials lies in the span attached to the sumset. -/
theorem mul_mem_Mspan (S : QuantumSeed v F ex) {C D : Set (ι → ℤ)} {x y : F}
    (hx : x ∈ S.Mspan C) (hy : y ∈ S.Mspan D) : x * y ∈ S.Mspan (C + D) := by
  have key : S.Mspan C * S.Mspan D ≤ S.Mspan (C + D) := by
    rw [Mspan, Mspan, Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨α, hα, rfl⟩, _, ⟨β, hβ, rfl⟩, rfl⟩
    change S.M α * S.M β ∈ _
    rw [S.M_mul_M]
    exact Submodule.smul_mem _ _ (S.M_mem_Mspan (Set.add_mem_add hα hβ))
  exact key (Submodule.mul_mem_mul hx hy)

/-- The span attached to a union of a family of sets of exponents is the supremum of the
spans. -/
theorem Mspan_iUnion (S : QuantumSeed v F ex) {A : Type*} (C : A → Set (ι → ℤ)) :
    S.Mspan (⋃ a, C a) = ⨆ a, S.Mspan (C a) := by
  simp [Mspan, Set.image_iUnion, Submodule.span_iUnion]

/-- Every element of a span of monomials is a finite sum of its parts of fixed degree, for any
function `d` on the exponents taken as a degree. -/
theorem exists_finsupp_of_mem_Mspan (S : QuantumSeed v F ex) {A : Type*} (d : (ι → ℤ) → A)
    {C : Set (ι → ℤ)} {x : F} (hx : x ∈ S.Mspan C) :
    ∃ f : A →₀ F, (∀ a, f a ∈ S.Mspan (C ∩ d ⁻¹' {a})) ∧ (f.sum fun _ y => y) = x := by
  have hC : C = ⋃ a, C ∩ d ⁻¹' {a} := by
    ext α
    simp
  rw [hC, S.Mspan_iUnion] at hx
  exact (Submodule.mem_iSup_iff_exists_finsupp _ _).mp hx

/-- Spans of monomials attached to pairwise disjoint sets of exponents are independent: a finite
sum of elements of them vanishes only if every summand does. -/
theorem eq_zero_of_sum_eq_zero (S : QuantumSeed v F ex) {A : Type*} [DecidableEq A]
    (s : Finset A) (C : A → Set (ι → ℤ)) (hC : (s : Set A).PairwiseDisjoint C) (y : A → F)
    (hy : ∀ a ∈ s, y a ∈ S.Mspan (C a)) (h0 : ∑ a ∈ s, y a = 0) : ∀ a ∈ s, y a = 0 := by
  intro a ha
  have h1 : y a = -∑ b ∈ s.erase a, y b := by
    rw [← Finset.add_sum_erase s y ha] at h0
    exact eq_neg_of_add_eq_zero_left h0
  have h2 : y a ∈ S.Mspan (⋃ b ∈ s.erase a, C b) := by
    rw [h1]
    refine Submodule.neg_mem _ (Submodule.sum_mem _ fun b hb => ?_)
    exact S.Mspan_mono (Set.subset_biUnion_of_mem (u := C) hb) (hy b (Finset.mem_of_mem_erase hb))
  refine S.Mspan_disjoint ?_ (hy a ha) h2
  rw [Set.disjoint_iUnion₂_right]
  intro b hb
  exact hC ha (Finset.mem_of_mem_erase hb) (Finset.ne_of_mem_erase hb).symm

end QuantumSeed

end Cluster
