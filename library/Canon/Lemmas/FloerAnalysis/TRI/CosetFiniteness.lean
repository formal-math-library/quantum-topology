/-
Finitely many domains with bounded below multiplicities in a coset of an admissible group.
-/
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Algebra.Order.Pi
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Order.WellFoundedSet

/-!
# Finiteness from admissibility

A domain gives an integer to every one of finitely many regions.  If a group of periodic domains
has no element with non-negative multiplicities other than zero, which is admissibility, then
every coset of it has only finitely many elements with multiplicities bounded below.  This is
the argument of Ozsváth and Szabó's Lemma 4.13 and, for the periodic domains of several families
of curves, of their Lemma 8.9.

## Main results

* `FloerAnalysis.finite_coset_bounded_below`: the finiteness for a coset.
* `FloerAnalysis.finite_of_sub_mem_of_bounded_below`: the finiteness for any set of domains whose
  differences lie in the group, the form in which it is used for the classes of polygons.
-/

namespace FloerAnalysis

variable {ι : Type*} [Finite ι]

/-- Integer vectors bounded below on a finite index set, two comparable ones of which are equal,
form a finite set: such vectors are an antichain, and bounded below sets are well quasi-ordered. -/
theorem finite_of_bounded_below_of_le_imp_eq (c : ι → ℤ) {s : Set (ι → ℤ)}
    (hc : ∀ D ∈ s, c ≤ D) (hs : ∀ D ∈ s, ∀ D' ∈ s, D ≤ D' → D = D') : s.Finite := by
  classical
  let f : (ι → ℤ) → (ι → ℕ) := fun D i => (D i - c i).toNat
  have hf : ∀ D ∈ s, ∀ D' ∈ s, f D ≤ f D' → D ≤ D' := by
    intro D hD D' hD' h i
    have h1 := h i
    have h2 : c i ≤ D i := hc D hD i
    have h3 : c i ≤ D' i := hc D' hD' i
    change D i ≤ D' i
    simp only [f] at h1
    omega
  have hinj : Set.InjOn f s := fun D hD D' hD' h =>
    le_antisymm (hf D hD D' hD' h.le) (hf D' hD' D hD h.ge)
  have hanti : IsAntichain (· ≤ ·) (f '' s) := by
    rintro _ ⟨D, hD, rfl⟩ _ ⟨D', hD', rfl⟩ hne hle
    exact hne (congrArg f (hs D hD D' hD' (hf D hD D' hD' hle)))
  exact (hanti.finite_of_wellQuasiOrdered wellQuasiOrdered_le).of_finite_image hinj

/-- A set of integer vectors bounded below whose differences lie in a subgroup without non-zero
elements `≥ 0` is finite. -/
theorem finite_of_sub_mem_of_bounded_below {P : AddSubgroup (ι → ℤ)}
    (hP : ∀ D ∈ P, 0 ≤ D → D = 0) (c : ι → ℤ) {s : Set (ι → ℤ)} (hc : ∀ D ∈ s, c ≤ D)
    (hs : ∀ D ∈ s, ∀ D' ∈ s, D' - D ∈ P) : s.Finite :=
  finite_of_bounded_below_of_le_imp_eq c hc fun D hD D' hD' h =>
    (sub_eq_zero.1 (hP _ (hs D hD D' hD') (sub_nonneg.2 h))).symm

/-- If every non-zero element of a group of periodic domains has a negative multiplicity, a coset
of the group has finitely many elements with multiplicities bounded below. -/
theorem finite_coset_bounded_below {P : AddSubgroup (ι → ℤ)} (hP : ∀ D ∈ P, 0 ≤ D → D = 0)
    (D₀ c : ι → ℤ) : {D : ι → ℤ | D - D₀ ∈ P ∧ c ≤ D}.Finite :=
  finite_of_sub_mem_of_bounded_below hP c (fun _ hD => hD.2) fun D hD D' hD' => by
    simpa using P.sub_mem hD'.1 hD.1

/-- The same for a family of classes: if classes with the same domain are finitely many and
differences of domains lie in an admissible group, finitely many classes have domains bounded
below. -/
theorem finite_preimage_bounded_below {κ : Type*} {P : AddSubgroup (ι → ℤ)}
    (hP : ∀ D ∈ P, 0 ≤ D → D = 0) (c : ι → ℤ) (dom : κ → ι → ℤ)
    (hdiff : ∀ φ φ', dom φ' - dom φ ∈ P) (hfib : ∀ D, {φ | dom φ = D}.Finite) :
    {φ | c ≤ dom φ}.Finite := by
  have himg : (dom '' {φ | c ≤ dom φ}).Finite :=
    finite_of_sub_mem_of_bounded_below hP c (by rintro _ ⟨φ, hφ, rfl⟩; exact hφ)
      (by rintro _ ⟨φ, -, rfl⟩ _ ⟨φ', -, rfl⟩; exact hdiff φ φ')
  refine ((himg.biUnion fun D _ => hfib D).subset ?_)
  intro φ hφ
  exact Set.mem_iUnion₂.2 ⟨dom φ, ⟨φ, hφ, rfl⟩, rfl⟩

end FloerAnalysis
