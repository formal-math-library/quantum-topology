/-
Linear maps over the field with two elements whose entries are numbers of points modulo two.
-/
import Canon.Lemmas.FloerAnalysis.HAT.BrokenCount
import Mathlib.LinearAlgebra.Finsupp.Supported

/-!
# From numbers of ends to identities of maps

A linear map between spaces spanned by generators is known through its entries.  When the entries
of some maps are numbers of points modulo two, so are those of their sums and composites: the
points of a sum form the disjoint union, those of a composite the composable pairs.  A map built
in this way vanishes when, sorted by a map such as the juxtaposition of classes, its points come
in even numbers.  A bound on the pairs of generators with a point is a bound on the supports, so
on gradings and levels.

## Main results

* `FloerAnalysis.Counts.add_entries_eq_natCard`, `FloerAnalysis.Counts.comp_entries_eq_natCard`,
  `FloerAnalysis.Counts.id_entries_eq_natCard`: counts of sums, composites and identities.
* `FloerAnalysis.Counts.eq_zero_of_fibers`: a map with even fibres vanishes.
* `FloerAnalysis.Counts.eq_add_of_homotopy_fibers`: the homotopy identity.
* `FloerAnalysis.Counts.apply_mem_supported`: supports from the entries that are not zero.
* `FloerAnalysis.Counts.exists_of_comp_entry_ne_zero`: supports of composites.
-/

namespace FloerAnalysis

namespace Counts

section Entries

variable {R G H K : Type*} [CommSemiring R]

/-- Linear maps out of a free module with the same entries are equal. -/
theorem ext_entries {f g : (G →₀ R) →ₗ[R] (H →₀ R)}
    (h : ∀ x y, f (Finsupp.single x 1) y = g (Finsupp.single x 1) y) : f = g :=
  Finsupp.lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext (h x))

/-- A linear map is the sum of the multiples of its values at the generators of the support. -/
theorem apply_eq_sum_support (f : (G →₀ R) →ₗ[R] (H →₀ R)) (v : G →₀ R) (y : H) :
    f v y = ∑ x ∈ v.support, v x * f (Finsupp.single x 1) y := by
  conv_lhs => rw [← v.sum_single]
  simp only [Finsupp.sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun x _ => by
    rw [← Finsupp.smul_single_one, map_smul, Finsupp.smul_apply, smul_eq_mul]

/-- An entry of a composite that is not zero comes from entries of the factors that are not
zero. -/
theorem exists_of_comp_entry_ne_zero {f : (G →₀ R) →ₗ[R] (H →₀ R)}
    {g : (H →₀ R) →ₗ[R] (K →₀ R)} {x : G} {z : K}
    (h : (g ∘ₗ f) (Finsupp.single x 1) z ≠ 0) :
    ∃ y, f (Finsupp.single x 1) y ≠ 0 ∧ g (Finsupp.single y 1) z ≠ 0 := by
  rw [LinearMap.comp_apply, apply_eq_sum_support] at h
  obtain ⟨y, hy, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨y, Finsupp.mem_support_iff.1 hy, fun h0 => hne (by rw [h0, mul_zero])⟩

/-- A map sends the chains on `s` to chains on `t` when every entry at a generator of `s` that is
not zero is at a generator of `t`. -/
theorem apply_mem_supported {f : (G →₀ R) →ₗ[R] (H →₀ R)} {s : Set G} {t : Set H}
    (h : ∀ x ∈ s, ∀ y, f (Finsupp.single x 1) y ≠ 0 → y ∈ t) {v : G →₀ R}
    (hv : v ∈ Finsupp.supported R R s) : f v ∈ Finsupp.supported R R t := by
  rw [Finsupp.mem_supported] at hv ⊢
  intro y hy
  rw [Finset.mem_coe, Finsupp.mem_support_iff, apply_eq_sum_support] at hy
  obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
  exact h x (hv hx) y fun h0 => hne (by rw [h0, mul_zero])

end Entries

section Points

variable {G H K : Type*} {f g : (G →₀ ZMod 2) →ₗ[ZMod 2] (H →₀ ZMod 2)}

/-- A number of points that is not zero modulo two has a point. -/
theorem nonempty_of_natCard_ne_zero {P : Type*} (h : (Nat.card P : ZMod 2) ≠ 0) : Nonempty P :=
  not_isEmpty_iff.1 fun _ => h (by rw [Nat.card_of_isEmpty, Nat.cast_zero])

/-- The points of a sum of two counting maps form the disjoint union. -/
theorem add_entries_eq_natCard {M N : G → H → Type*} [∀ x y, Finite (M x y)]
    [∀ x y, Finite (N x y)]
    (hf : ∀ x y, f (Finsupp.single x 1) y = (Nat.card (M x y) : ZMod 2))
    (hg : ∀ x y, g (Finsupp.single x 1) y = (Nat.card (N x y) : ZMod 2)) (x : G) (y : H) :
    (f + g) (Finsupp.single x 1) y = (Nat.card (M x y ⊕ N x y) : ZMod 2) := by
  rw [LinearMap.add_apply, Finsupp.add_apply, hf, hg, Nat.card_sum, Nat.cast_add]

/-- The points of a composite of two counting maps are the composable pairs. -/
theorem comp_entries_eq_natCard [Finite H] {f' : (H →₀ ZMod 2) →ₗ[ZMod 2] (K →₀ ZMod 2)}
    {M : G → H → Type*} {N : H → K → Type*} [∀ x y, Finite (M x y)] [∀ y z, Finite (N y z)]
    (hf : ∀ x y, f (Finsupp.single x 1) y = (Nat.card (M x y) : ZMod 2))
    (hf' : ∀ y z, f' (Finsupp.single y 1) z = (Nat.card (N y z) : ZMod 2)) (x : G) (z : K) :
    (f' ∘ₗ f) (Finsupp.single x 1) z = (Nat.card (Σ y, M x y × N y z) : ZMod 2) := by
  classical
  have := Fintype.ofFinite H
  rw [LinearMap.comp_apply, apply_eq_sum_support, Nat.card_sigma, Nat.cast_sum]
  refine Finset.sum_subset (Finset.subset_univ _) (fun y _ hy => ?_) |>.trans ?_
  · rw [Finsupp.notMem_support_iff.1 hy, zero_mul]
  · exact Finset.sum_congr rfl fun y _ => by rw [hf, hf', Nat.card_prod, Nat.cast_mul]

/-- The identity has one point at every generator. -/
theorem id_entries_eq_natCard (x y : G) :
    (LinearMap.id : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)) (Finsupp.single x 1) y =
      (Nat.card (PLift (x = y)) : ZMod 2) := by
  rcases eq_or_ne x y with rfl | hne
  · simp
  · have : IsEmpty (PLift (x = y)) := ⟨fun h => hne h.down⟩
    simp [Finsupp.single_eq_of_ne hne.symm]

/-- A counting map vanishes when, for a map on its points such as the class that they glue to,
every fibre has evenly many elements. -/
theorem eq_zero_of_fibers {M : G → H → Type*} [∀ x y, Finite (M x y)]
    (hf : ∀ x y, f (Finsupp.single x 1) y = (Nat.card (M x y) : ZMod 2))
    {C : G → H → Type*} (σ : ∀ x y, M x y → C x y)
    (h : ∀ x y φ, (Nat.card {t // σ x y t = φ} : ZMod 2) = 0) : f = 0 :=
  ext_entries fun x y => (hf x y).trans (BrokenCount.natCard_eq_zero_of_fibers (σ x y) (h x y))

/-- The homotopy identity: two maps differ by the boundary of `P` when the points of the two maps
and the composable pairs of a point of `P` and one of a differential, sorted by a map such as
the class that they glue to, come in even numbers. -/
theorem eq_add_of_homotopy_fibers [Finite G] [Finite H]
    {dA : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)}
    {dB : (H →₀ ZMod 2) →ₗ[ZMod 2] (H →₀ ZMod 2)}
    {P : (G →₀ ZMod 2) →ₗ[ZMod 2] (H →₀ ZMod 2)}
    {M N L : G → H → Type*} {DA : G → G → Type*} {DB : H → H → Type*}
    [∀ x y, Finite (M x y)] [∀ x y, Finite (N x y)] [∀ x y, Finite (L x y)]
    [∀ x y, Finite (DA x y)] [∀ x y, Finite (DB x y)]
    (hf : ∀ x y, f (Finsupp.single x 1) y = (Nat.card (M x y) : ZMod 2))
    (hg : ∀ x y, g (Finsupp.single x 1) y = (Nat.card (N x y) : ZMod 2))
    (hP : ∀ x y, P (Finsupp.single x 1) y = (Nat.card (L x y) : ZMod 2))
    (hA : ∀ x y, dA (Finsupp.single x 1) y = (Nat.card (DA x y) : ZMod 2))
    (hB : ∀ x y, dB (Finsupp.single x 1) y = (Nat.card (DB x y) : ZMod 2))
    {C : G → H → Type*}
    (σ : ∀ x y, (M x y ⊕ N x y) ⊕ ((Σ y', L x y' × DB y' y) ⊕ (Σ x', DA x x' × L x' y)) → C x y)
    (h : ∀ x y φ, (Nat.card {t // σ x y t = φ} : ZMod 2) = 0) :
    f + g = dB ∘ₗ P + P ∘ₗ dA := by
  have h0 := eq_zero_of_fibers
    (add_entries_eq_natCard (add_entries_eq_natCard hf hg)
      (add_entries_eq_natCard (comp_entries_eq_natCard hP hB) (comp_entries_eq_natCard hA hP)))
    σ h
  refine ext_entries fun x y => CharTwo.add_eq_zero.1 ?_
  exact DFunLike.congr_fun (LinearMap.congr_fun h0 (Finsupp.single x 1)) y

end Points

end Counts

end FloerAnalysis
