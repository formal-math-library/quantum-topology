/-
Maps over the field with two elements given by counts, and identities from counting broken pairs.
-/
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Counts of broken pairs

The maps of Floer theory have as matrix entries the numbers, modulo two, of the points of
finitely many finite moduli spaces, one for each class.  An identity between composites of such
maps holds when the composable pairs of points, sorted by the juxtaposition of their classes,
come in even numbers: one composite vanishes, as the square of the differential, or two composites
agree, as for a chain map.

## Main results

* `FloerAnalysis.BrokenCount.finsum_ite_ncard`: the sum over the classes is the number of all
  the points.
* `FloerAnalysis.BrokenCount.comp_single_apply`: the entries of a composite.
* `FloerAnalysis.BrokenCount.natCard_eq_zero_of_fibers`: even fibres make an even total.
* `FloerAnalysis.BrokenCount.comp_eq_zero`: a composite vanishes.
* `FloerAnalysis.BrokenCount.comp_eq_comp`: two composites agree.
-/

namespace FloerAnalysis

namespace BrokenCount

variable {G R : Type*}

/-- The coefficient of `y` in a finite sum of multiples of the generators is the multiple
of `y`. -/
theorem finsum_single_apply [Finite G] [AddCommMonoid R] (c : G → R) (y : G) :
    (∑ᶠ z, Finsupp.single z (c z) : G →₀ R) y = c y := by
  classical
  have := Fintype.ofFinite G
  simp [finsum_eq_sum_of_fintype, Finsupp.finsetSum_apply, Finsupp.single_apply]

/-- The entries of the map whose rows are given by `c`. -/
theorem linearCombination_single_apply {G' : Type*} [Finite G'] [CommSemiring R] (c : G → G' → R)
    (x : G) (y : G') :
    Finsupp.linearCombination R (fun x => ∑ᶠ y, Finsupp.single y (c x y)) (Finsupp.single x 1) y =
      c x y := by
  rw [Finsupp.linearCombination_single, one_smul, finsum_single_apply]

/-- The entries of the composite of two maps given by rows. -/
theorem comp_single_apply {G' G'' : Type*} [Fintype G'] [Finite G''] [CommSemiring R]
    (c : G → G' → R) (c' : G' → G'' → R) (x : G) (z : G'') :
    (Finsupp.linearCombination R (fun y => ∑ᶠ z, Finsupp.single z (c' y z)) ∘ₗ
        Finsupp.linearCombination R (fun x => ∑ᶠ y, Finsupp.single y (c x y)))
        (Finsupp.single x 1) z =
      ∑ y, c x y * c' y z := by
  rw [LinearMap.comp_apply, Finsupp.linearCombination_single, one_smul, finsum_eq_sum_of_fintype,
    map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finsupp.linearCombination_single, Finsupp.smul_apply, finsum_single_apply, smul_eq_mul]

/-- Sorting the elements of a finite type by a map, the whole is even when every fibre is. -/
theorem natCard_eq_zero_of_fibers {T C : Type*} [Finite T] (f : T → C)
    (h : ∀ φ, (Nat.card {t : T // f t = φ} : ZMod 2) = 0) : (Nat.card T : ZMod 2) = 0 := by
  classical
  have := Fintype.ofFinite T
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ,
    Finset.card_eq_sum_card_image f Finset.univ, Nat.cast_sum]
  refine Finset.sum_eq_zero fun φ _ => ?_
  rw [← h φ, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- A sum over classes of numbers of points modulo two is the number of the pairs of a class and
a point of it, when finitely many classes have points, each finitely many. -/
theorem finsum_ite_ncard {C P : Type*} {Q : C → Prop} [DecidablePred Q] {M : C → Set P}
    (hfin : Finite (Σ φ : {φ // Q φ}, M φ.1)) :
    (∑ᶠ φ, if Q φ then ((M φ).ncard : ZMod 2) else 0) =
      (Nat.card (Σ φ : {φ // Q φ}, M φ.1) : ZMod 2) := by
  set s : Set C := {φ | Q φ ∧ (M φ).Nonempty} with hs
  have hsfin : s.Finite := by
    refine (Set.finite_range fun p : Σ φ : {φ // Q φ}, M φ.1 => p.1.1).subset ?_
    rintro φ ⟨hφ, O, hO⟩
    exact ⟨⟨⟨φ, hφ⟩, O, hO⟩, rfl⟩
  have := hsfin.to_subtype
  have hM : ∀ φ : s, Finite (M φ.1) := fun φ =>
    Finite.of_injective (fun O => (⟨⟨φ.1, φ.2.1⟩, O⟩ : Σ φ : {φ // Q φ}, M φ.1)) fun O O' h =>
      by simpa using h
  let e : (Σ φ : {φ // Q φ}, M φ.1) ≃ Σ φ : s, M φ.1 :=
    { toFun := fun p => ⟨⟨p.1.1, p.1.2, p.2.1, p.2.2⟩, p.2⟩
      invFun := fun p => ⟨⟨p.1.1, p.1.2.1⟩, p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have := Fintype.ofFinite s
  rw [Nat.card_congr e, Nat.card_sigma, Nat.cast_sum]
  rw [finsum_eq_sum_of_support_subset _ (s := hsfin.toFinset) (fun φ hφ => ?_)]
  · rw [Finset.sum_subtype hsfin.toFinset (fun φ => hsfin.mem_toFinset) (F := ‹Fintype s›)]
    refine Finset.sum_congr rfl fun φ _ => ?_
    rw [if_pos φ.2.1, Nat.card_coe_set_eq]
  · rw [Set.Finite.coe_toFinset]
    by_contra hns
    apply hφ
    change (if Q φ then ((M φ).ncard : ZMod 2) else 0) = 0
    split_ifs with hQ
    · rw [Set.not_nonempty_iff_eq_empty.1 fun hne => hns ⟨hQ, hne⟩, Set.ncard_empty, Nat.cast_zero]
    · rfl

section Composite

variable {G' G₁ G'' : Type*} [Finite G'] [Finite G₁] [Finite G'']

/-- An entry of a composite of two counting maps is the number of the composable pairs. -/
theorem comp_single_apply_eq_natCard {c : G → G' → ZMod 2} {c' : G' → G'' → ZMod 2}
    {M : G → G' → Type*} {N : G' → G'' → Type*} [∀ x y, Finite (M x y)] [∀ y z, Finite (N y z)]
    (hc : ∀ x y, c x y = (Nat.card (M x y) : ZMod 2))
    (hc' : ∀ y z, c' y z = (Nat.card (N y z) : ZMod 2)) (x : G) (z : G'') :
    (Finsupp.linearCombination (ZMod 2) (fun y => ∑ᶠ z, Finsupp.single z (c' y z)) ∘ₗ
        Finsupp.linearCombination (ZMod 2) (fun x => ∑ᶠ y, Finsupp.single y (c x y)))
        (Finsupp.single x 1) z =
      (Nat.card (Σ y, M x y × N y z) : ZMod 2) := by
  have := Fintype.ofFinite G'
  rw [comp_single_apply, Nat.card_sigma, Nat.cast_sum]
  simp [hc, hc', Nat.card_prod]

/-- A composite of two counting maps vanishes when, for a map on the composable pairs, such as
the juxtaposition of classes, every fibre is even. -/
theorem comp_eq_zero {c : G → G' → ZMod 2} {c' : G' → G'' → ZMod 2}
    {M : G → G' → Type*} {N : G' → G'' → Type*} [∀ x y, Finite (M x y)] [∀ y z, Finite (N y z)]
    (hc : ∀ x y, c x y = (Nat.card (M x y) : ZMod 2))
    (hc' : ∀ y z, c' y z = (Nat.card (N y z) : ZMod 2)) {C : G → G'' → Type*}
    (f : ∀ x z, (Σ y, M x y × N y z) → C x z)
    (h : ∀ x z φ, (Nat.card {t // f x z t = φ} : ZMod 2) = 0) :
    Finsupp.linearCombination (ZMod 2) (fun y => ∑ᶠ z, Finsupp.single z (c' y z)) ∘ₗ
      Finsupp.linearCombination (ZMod 2) (fun x => ∑ᶠ y, Finsupp.single y (c x y)) = 0 := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun z => ?_)
  exact (comp_single_apply_eq_natCard hc hc' x z).trans
    (natCard_eq_zero_of_fibers (f x z) (h x z))

/-- Two composites of counting maps agree when, for a map on the composable pairs of both, every
fibre is even. -/
theorem comp_eq_comp {c : G → G' → ZMod 2} {c' : G' → G'' → ZMod 2} {e : G → G₁ → ZMod 2}
    {e' : G₁ → G'' → ZMod 2} {M : G → G' → Type*} {N : G' → G'' → Type*} {P : G → G₁ → Type*}
    {Q : G₁ → G'' → Type*} [∀ x y, Finite (M x y)] [∀ y z, Finite (N y z)]
    [∀ x y, Finite (P x y)] [∀ y z, Finite (Q y z)]
    (hc : ∀ x y, c x y = (Nat.card (M x y) : ZMod 2))
    (hc' : ∀ y z, c' y z = (Nat.card (N y z) : ZMod 2))
    (he : ∀ x y, e x y = (Nat.card (P x y) : ZMod 2))
    (he' : ∀ y z, e' y z = (Nat.card (Q y z) : ZMod 2)) {C : G → G'' → Type*}
    (f : ∀ x z, (Σ y, M x y × N y z) ⊕ (Σ y, P x y × Q y z) → C x z)
    (h : ∀ x z φ, (Nat.card {t // f x z t = φ} : ZMod 2) = 0) :
    Finsupp.linearCombination (ZMod 2) (fun y => ∑ᶠ z, Finsupp.single z (c' y z)) ∘ₗ
        Finsupp.linearCombination (ZMod 2) (fun x => ∑ᶠ y, Finsupp.single y (c x y)) =
      Finsupp.linearCombination (ZMod 2) (fun y => ∑ᶠ z, Finsupp.single z (e' y z)) ∘ₗ
        Finsupp.linearCombination (ZMod 2) (fun x => ∑ᶠ y, Finsupp.single y (e x y)) := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun z => ?_)
  have h0 := natCard_eq_zero_of_fibers (f x z) (h x z)
  rw [Nat.card_sum, Nat.cast_add] at h0
  refine (comp_single_apply_eq_natCard hc hc' x z).trans (Eq.trans ?_
    (comp_single_apply_eq_natCard he he' x z).symm)
  exact CharTwo.add_eq_zero.1 h0

end Composite

end BrokenCount

end FloerAnalysis
