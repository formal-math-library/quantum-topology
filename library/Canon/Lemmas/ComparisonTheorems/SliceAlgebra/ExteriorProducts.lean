/-
Products of the exterior generators of the algebra of a slice.
-/
import Canon.Lemmas.BorderedKnot.SliceAlgebraGenerators
import Canon.Lemmas.ComparisonTheorems.SliceAlgebra.AdmissibleData
import Mathlib.Algebra.Group.TypeTags.Hom
import Mathlib.Data.Finsupp.Basic

/-!
# Products of exterior generators

For a set `T` of upward points the product of the exterior generators `C_j`, `j ∈ T`, is the sum
over all states of the pure elements with these exterior generators and no weight.  These products
commute with everything, and two of them multiply to the one of the union, or to zero when they
share a generator.  So they define a homomorphism from the monoid of exponents, which sends every
exponent above one to zero.

## Main definitions

* `ComparisonTheorems.SliceAlgebra.exteriorProduct`: the product of the generators `C_j`, `j ∈ T`.
* `ComparisonTheorems.SliceAlgebra.exteriorHom`: monomials in the exterior generators.

## Main results

* `ComparisonTheorems.SliceAlgebra.ofData_mul_exteriorProduct`: an element given by data times a product
  of exterior generators.
* `ComparisonTheorems.SliceAlgebra.commute_exteriorProduct`: the products are central.
-/

namespace ComparisonTheorems.SliceAlgebra

open BorderedKnot BorderedKnot.SliceState BorderedKnot.SliceAlgebra

variable {m k : ℕ} {S : Finset ℕ} {x y : IdemState m k} {W : ℕ → ℕ} {J T T' : Finset ℕ}

/-- The product of the exterior generators `C_j`, `j ∈ T`, as a sum over the states. -/
noncomputable def exteriorProduct (m k : ℕ) (S T : Finset ℕ) : SliceAlgebra m k S :=
  ∑ x : IdemState m k, ofOption (PureElement.ofData x x (fun _ => 0) T)

/-- No weight at a state is admissible with every set of exterior generators. -/
theorem isAdmissible_zero (x : IdemState m k) (hT : T ⊆ S ∩ Finset.Icc 1 m) :
    IsAdmissible S x x (fun _ => 0) T where
  min_le t := by simp
  parity t := by simp
  support _ _ := rfl
  gens_subset := hT

/-- The product of no exterior generators is the unit. -/
theorem exteriorProduct_empty : exteriorProduct m k S ∅ = 1 := by
  rw [one_def]
  exact Finset.sum_congr rfl fun x _ => congrArg ofOption (PureElement.ofData_self (.idem x))

/-- An element given by data times a product of exterior generators. -/
theorem ofData_mul_exteriorProduct (h : IsAdmissible S x y W J) (hT : T ⊆ S ∩ Finset.Icc 1 m) :
    ofOption (PureElement.ofData x y W J) * exteriorProduct m k S T =
      if Disjoint J T then ofOption (PureElement.ofData x y W (J ∪ T)) else 0 := by
  rw [exteriorProduct, Finset.mul_sum,
    Finset.sum_eq_single y (fun z _ hz => ofData_mul_ofData_of_ne W _ J T hz.symm) (by simp),
    ofData_mul_ofData h (isAdmissible_zero y hT)]
  simp only [add_zero]

/-- A product of exterior generators times an element given by data. -/
theorem exteriorProduct_mul_ofData (h : IsAdmissible S x y W J) (hT : T ⊆ S ∩ Finset.Icc 1 m) :
    exteriorProduct m k S T * ofOption (PureElement.ofData x y W J) =
      if Disjoint J T then ofOption (PureElement.ofData x y W (J ∪ T)) else 0 := by
  rw [exteriorProduct, Finset.sum_mul,
    Finset.sum_eq_single x (fun z _ hz => ofData_mul_ofData_of_ne _ W T J hz) (by simp),
    ofData_mul_ofData (isAdmissible_zero x hT) h]
  simp only [zero_add, disjoint_comm, Finset.union_comm]

/-- The products of exterior generators are central. -/
theorem commute_exteriorProduct (hT : T ⊆ S ∩ Finset.Icc 1 m) (a : SliceAlgebra m k S) :
    Commute a (exteriorProduct m k S T) := by
  induction a using induction_linear with
  | zero => exact Commute.zero_left _
  | add a b ha hb => exact ha.add_left hb
  | single p r =>
    have h : Commute (basisElem p) (exteriorProduct m k S T) := by
      have hp : IsAdmissible S p.left p.right p.weight p.gens :=
        ⟨p.min_le, p.parity, p.support, p.gens_subset⟩
      have e : (basisElem p : SliceAlgebra m k S) =
          ofOption (PureElement.ofData p.left p.right p.weight p.gens) := by
        rw [PureElement.ofData_self]
        rfl
      rw [e, Commute, SemiconjBy, ofData_mul_exteriorProduct hp hT,
        exteriorProduct_mul_ofData hp hT]
    have h01 : ∀ r : ZMod 2, r = 0 ∨ r = 1 := by decide
    rcases h01 r with rfl | rfl
    · rw [zero_smul]
      exact Commute.zero_left _
    · rwa [one_smul]

/-- Products of exterior generators multiply to the one of the union, or to zero when they share a
generator. -/
theorem exteriorProduct_mul (hT : T ⊆ S ∩ Finset.Icc 1 m) (hT' : T' ⊆ S ∩ Finset.Icc 1 m) :
    exteriorProduct m k S T * exteriorProduct m k S T' =
      if Disjoint T T' then exteriorProduct m k S (T ∪ T') else 0 := by
  rw [exteriorProduct, Finset.sum_mul]
  simp only [ofData_mul_exteriorProduct (isAdmissible_zero _ hT) hT']
  split_ifs
  · rfl
  · exact Finset.sum_const_zero

variable {σ : Type*}

/-- The positions of the variables of a monomial. -/
def positions (ι : σ ↪ ℕ) (e : σ →₀ ℕ) : Finset ℕ :=
  e.support.map ι

/-- The positions of a monomial are positions of exterior generators. -/
theorem positions_subset (ι : σ ↪ ℕ) (hι : ∀ j, ι j ∈ S ∩ Finset.Icc 1 m) (e : σ →₀ ℕ) :
    positions ι e ⊆ S ∩ Finset.Icc 1 m := fun a ha => by
  obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 ha
  exact hι j

open Classical in
/-- Monomials in the exterior generators at the positions `ι j`: the product of the generators that
divide the monomial, or zero when one of them has an exponent above one. -/
noncomputable def exteriorHom (k : ℕ) (ι : σ ↪ ℕ) (hι : ∀ j, ι j ∈ S ∩ Finset.Icc 1 m) :
    Multiplicative (σ →₀ ℕ) →* SliceAlgebra m k S where
  toFun e := if ∀ j, e.toAdd j ≤ 1 then exteriorProduct m k S (positions ι e.toAdd) else 0
  map_one' := by
    rw [if_pos fun j => by simp]
    exact exteriorProduct_empty
  map_mul' e f := by
    have hd : Disjoint (positions ι e.toAdd) (positions ι f.toAdd) ↔
        ∀ j, e.toAdd j = 0 ∨ f.toAdd j = 0 := by
      rw [positions, positions, Finset.disjoint_map, Finset.disjoint_left]
      simp only [Finsupp.mem_support_iff, not_not]
      exact forall_congr' fun j => by tauto
    have hu : positions ι e.toAdd ∪ positions ι f.toAdd = positions ι (e.toAdd + f.toAdd) := by
      rw [positions, positions, positions, ← Finset.map_union]
      congr 1
      ext j
      simp only [Finset.mem_union, Finsupp.mem_support_iff, Finsupp.add_apply]
      omega
    rw [toAdd_mul]
    by_cases h1 : ∀ j, e.toAdd j ≤ 1
    · by_cases h2 : ∀ j, f.toAdd j ≤ 1
      · rw [if_pos h1, if_pos h2, exteriorProduct_mul (positions_subset ι hι _)
          (positions_subset ι hι _), hu]
        refine if_congr (hd.trans ?_).symm rfl rfl |>.trans ?_
        · exact forall_congr' fun j => by
            have := h1 j
            have := h2 j
            simp only [Finsupp.add_apply]
            omega
        · rfl
      · rw [if_neg h2, mul_zero, if_neg]
        exact fun h => h2 fun j => (Nat.le_add_left _ _).trans (h j)
    · rw [if_neg h1, zero_mul, if_neg]
      exact fun h => h1 fun j => (Nat.le_add_right _ _).trans (h j)

open Classical in
/-- The value at a monomial in the exterior generators. -/
theorem exteriorHom_apply (ι : σ ↪ ℕ) (hι : ∀ j, ι j ∈ S ∩ Finset.Icc 1 m)
    (e : Multiplicative (σ →₀ ℕ)) : exteriorHom k ι hι e =
      if ∀ j, e.toAdd j ≤ 1 then exteriorProduct m k S (positions ι e.toAdd) else 0 := rfl

end ComparisonTheorems.SliceAlgebra
