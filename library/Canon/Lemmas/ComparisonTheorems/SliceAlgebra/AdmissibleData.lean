/-
Products and differentials in the algebra of a slice of elements given by admissible data.
-/
import Canon.Lemmas.BorderedKnot.PureOption

/-!
# Elements of the algebra of a slice from admissible data

Two states, a doubled weight that is at least the minimal relative weight and congruent to it
modulo two, and a set of exterior generators give an element of the algebra of a slice: the pure
element with these data, or zero when the weight vanishes.  These elements multiply by adding
weights and uniting the sets of exterior generators, whether or not the factors are zero, and the
differential trades one exterior generator after the other for a full turn of weight.

## Main results

* `ComparisonTheorems.SliceAlgebra.ofData_mul_ofData`: the product of two elements given by data.
* `ComparisonTheorems.SliceAlgebra.differential_ofData`: the differential of an element given by data.
-/

namespace ComparisonTheorems.SliceAlgebra

open BorderedKnot BorderedKnot.SliceState BorderedKnot.SliceAlgebra

variable {m k : ℕ} {S : Finset ℕ}

/-- The conditions on the data of an element of the algebra of a slice, except that its weight
does not vanish. -/
structure IsAdmissible (S : Finset ℕ) (x y : IdemState m k) (W : ℕ → ℕ) (J : Finset ℕ) : Prop where
  min_le : ∀ t, |countFrom x.1 t - countFrom y.1 t| ≤ W t
  parity : ∀ t, Even ((W t : ℤ) - (countFrom x.1 t - countFrom y.1 t))
  support : ∀ t, t = 0 ∨ m < t → W t = 0
  gens_subset : J ⊆ S ∩ Finset.Icc 1 m

variable {x y z : IdemState m k} {W W' : ℕ → ℕ} {J J' : Finset ℕ}

/-- The weight of admissible data is a weight between the two states. -/
theorem IsAdmissible.isPure (h : IsAdmissible S x y W J) : SlicePure.IsPure m ⟨x.1, y.1, W, J⟩ :=
  ⟨x.le, y.le, x.card.trans y.card.symm, h.min_le⟩

/-- Admissible data at consecutive states compose. -/
theorem IsAdmissible.comp (h : IsAdmissible S x y W J) (h' : IsAdmissible S y z W' J') :
    IsAdmissible S x z (fun t => W t + W' t) (J ∪ J') where
  min_le := (h.isPure.comp h'.isPure rfl J).min_le
  parity t := by
    have e := (h.parity t).add (h'.parity t)
    rw [Int.even_iff] at e ⊢
    push_cast
    omega
  support t ht := by simp [h.support t ht, h'.support t ht]
  gens_subset := Finset.union_subset h.gens_subset h'.gens_subset

/-- An exterior generator may be traded for a full turn of weight. -/
theorem IsAdmissible.raise (h : IsAdmissible S x y W J) {j : ℕ} (hj : j ∈ J) :
    IsAdmissible S x y (SlicePure.raise j W) (J.erase j) where
  min_le := (h.isPure.raise j J).min_le
  parity t := by
    have e := h.parity t
    unfold SlicePure.raise
    rw [Int.even_iff] at e ⊢
    split <;> push_cast <;> omega
  support t ht := by
    have hj' := Finset.mem_Icc.1 (Finset.mem_inter.1 (h.gens_subset hj)).2
    have : t ≠ j := by omega
    simp [SlicePure.raise, h.support t ht, this]
  gens_subset := (Finset.erase_subset _ _).trans h.gens_subset

/-- The element given by admissible data is zero exactly when their weight vanishes. -/
theorem IsAdmissible.ofData_eq_none_iff (h : IsAdmissible S x y W J) :
    (PureElement.ofData x y W J : Option (PureElement m k S)) = none ↔ Vanishes m x.1 y.1 W := by
  unfold PureElement.ofData
  constructor
  · intro e
    by_contra v
    rw [dif_pos ⟨h.min_le, h.parity, h.support, h.gens_subset, v⟩] at e
    exact absurd e (Option.some_ne_none _)
  · exact fun v => dif_neg fun a => a.2.2.2.2 v

/-- Elements given by admissible data at consecutive states multiply by adding weights and uniting
their exterior generators; the product is zero when they share one. -/
theorem ofData_mul_ofData (h : IsAdmissible S x y W J) (h' : IsAdmissible S y z W' J') :
    (ofOption (PureElement.ofData x y W J) * ofOption (PureElement.ofData y z W' J') :
        SliceAlgebra m k S) =
      if Disjoint J J' then ofOption (PureElement.ofData x z (fun t => W t + W' t) (J ∪ J'))
      else 0 := by
  classical
  have hc := h.comp h'
  have e : (PureElement.ofData (S := S) x y W J).bind
      (fun u => (PureElement.ofData y z W' J').bind fun v => PureElement.mul u v) =
      if Disjoint J J' then PureElement.ofData x z (fun t => W t + W' t) (J ∪ J') else none := by
    refine PureElement.option_ext ?_
    rw [PureElement.map_bind_mul, PureElement.map_ofData _ _ _ _ h.min_le h.parity h.support
      h.gens_subset, PureElement.map_ofData _ _ _ _ h'.min_le h'.parity h'.support h'.gens_subset,
      apply_ite (Option.map _), PureElement.map_ofData _ _ _ _ hc.min_le hc.parity hc.support
      hc.gens_subset]
    have v1 := SlicePure.vanishes_comp_left h.isPure h'.isPure rfl
    have v2 := SlicePure.vanishes_comp_right h.isPure h'.isPure rfl
    simp only at v1 v2
    unfold SlicePure.keep SlicePure.mul SlicePure.keep
    by_cases d : Disjoint J J' <;> by_cases n1 : Vanishes m x.1 y.1 W <;>
      by_cases n2 : Vanishes m y.1 z.1 W' <;>
      by_cases n : Vanishes m x.1 z.1 (fun t => W t + W' t) <;> simp_all
  rw [ofOption_mul_ofOption, e]
  split_ifs <;> rfl

/-- Elements given by data whose states do not meet have product zero. -/
theorem ofData_mul_ofData_of_ne {x' : IdemState m k} (W W' : ℕ → ℕ) (J J' : Finset ℕ)
    (hne : y ≠ x') :
    (ofOption (PureElement.ofData x y W J) * ofOption (PureElement.ofData x' z W' J') :
        SliceAlgebra m k S) = 0 := by
  rw [ofOption_mul_ofOption]
  unfold PureElement.ofData
  split_ifs <;> simp [PureElement.mul, hne, ofOption]

/-- The differential of an element given by admissible data trades one exterior generator after
the other for a full turn of weight. -/
theorem differential_ofData (h : IsAdmissible S x y W J) :
    differential (ofOption (PureElement.ofData x y W J) : SliceAlgebra m k S) =
      ∑ j ∈ J, ofOption (PureElement.ofData x y (SlicePure.raise j W) (J.erase j)) := by
  classical
  rw [differential_ofOption _ J fun p hp => by
    unfold PureElement.ofData at hp
    split_ifs at hp
    · cases hp; exact subset_rfl
    · cases hp]
  refine Finset.sum_congr rfl fun j hj => congrArg ofOption (PureElement.option_ext ?_)
  have hr := h.raise hj
  rw [PureElement.map_bind_deriv, PureElement.map_ofData _ _ _ _ h.min_le h.parity h.support
    h.gens_subset, PureElement.map_ofData _ _ _ _ hr.min_le hr.parity hr.support hr.gens_subset]
  have mono : Vanishes m x.1 y.1 W → Vanishes m x.1 y.1 (SlicePure.raise j W) := fun hv =>
    hv.add_right (z := y.1) (W' := fun t => if t = j then 2 else 0)
      x.le y.le (x.card.trans y.card.symm) h.min_le (fun t => by simp; split <;> omega)
  unfold SlicePure.keep SlicePure.deriv SlicePure.keep
  by_cases n1 : Vanishes m x.1 y.1 W <;>
    by_cases n2 : Vanishes m x.1 y.1 (SlicePure.raise j W) <;> simp_all

end ComparisonTheorems.SliceAlgebra
