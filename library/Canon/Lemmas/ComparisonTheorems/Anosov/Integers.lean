/-
The boundary of the integers.
-/
import Canon.Lemmas.ComparisonTheorems.Anosov.BoundaryTopology
import Canon.Lemmas.ComparisonTheorems.Anosov.FreeWordLength
import Canon.Lemmas.GroupTheory.WordHyperbolicCriteria

/-!
# The boundary of the integers

The integers with the generator `1` have two geodesic rays up to bounded distance: one goes up and
the other goes down. So their boundary has two points.
-/

namespace ComparisonTheorems.Anosov.Integers

open FockGoncharov Multiplicative

/-- The generator `1` of the integers. -/
abbrev gen : Set (Multiplicative ℤ) := {ofAdd 1}

/-- The element `1` generates the integers. -/
theorem closure_gen : Subgroup.closure gen = ⊤ :=
  closure_int

/-- The word length of an integer in the generator `1` is its absolute value. -/
theorem wordLength_eq (n : Multiplicative ℤ) : wordLength gen n = n.toAdd.natAbs :=
  wordLength_int n

/-- The ray that starts at `n` and goes up or down, according to the sign `ε`. -/
def ray (n : ℤ) (ε : ℤˣ) : GeodesicRay gen :=
  ⟨fun i => ofAdd (n + ε * i), fun i j hij => by
    rw [wordLength_eq]
    rcases Int.units_eq_one_or ε with rfl | rfl <;>
      simp only [← ofAdd_neg, ← ofAdd_add, toAdd_ofAdd, Units.val_one, Units.val_neg] <;> omega⟩

/-- Each geodesic ray in the integers goes up or down. -/
theorem eq_ray (r : GeodesicRay gen) : ∃ n ε, r = ray n ε := by
  have h : ∀ i j, i ≤ j → ((r.1 j).toAdd - (r.1 i).toAdd).natAbs = j - i := fun i j hij => by
    have := r.2 i j hij
    rw [wordLength_eq, toAdd_mul, toAdd_inv] at this
    omega
  obtain ⟨ε, hε⟩ : ∃ ε : ℤˣ, (r.1 1).toAdd - (r.1 0).toAdd = ε := by
    have := h 0 1 zero_le_one
    rcases Int.natAbs_eq ((r.1 1).toAdd - (r.1 0).toAdd) with h' | h'
    · exact ⟨1, by rw [h', this]; rfl⟩
    · exact ⟨-1, by rw [h', this]; rfl⟩
  refine ⟨(r.1 0).toAdd, ε, Subtype.ext (funext fun i => toAdd.injective ?_)⟩
  show (r.1 i).toAdd = (r.1 0).toAdd + ε * i
  induction i with
  | zero => simp
  | succ i ih =>
    have h1 := h 0 (i + 1) (by omega)
    have h2 := h i (i + 1) (by omega)
    have h3 := h 1 (i + 1) (by omega)
    rcases Int.units_eq_one_or ε with rfl | rfl <;>
      simp only [Units.val_one, Units.val_neg] at * <;> push_cast <;> omega

/-- The end of the rays that go up, for `ε = 1`, and of those that go down, for `ε = -1`. -/
def point (ε : ℤˣ) : GroupBoundary gen :=
  (ray 0 ε).endpoint

/-- The end of a ray depends only on its direction. -/
theorem endpoint_ray (n : ℤ) (ε : ℤˣ) : (ray n ε).endpoint = point ε :=
  Quot.sound ⟨n.natAbs, fun i => by
    rw [wordLength_eq]
    simp only [ray, ← ofAdd_neg, ← ofAdd_add, toAdd_ofAdd]
    omega⟩

/-- The boundary of the integers has two points, the two directions. -/
theorem bijective_point : Function.Bijective point := by
  refine ⟨fun ε ε' h => ?_, fun x => ?_⟩
  · obtain ⟨D, hD⟩ := (endpoint_eq_endpoint closure_gen _ _).1 h
    have h1 := hD (D + 1)
    rw [← wordLength_inv_mul closure_gen, wordLength_eq] at h1
    simp only [ray, ← ofAdd_neg, ← ofAdd_add, toAdd_ofAdd] at h1
    rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases Int.units_eq_one_or ε' with rfl | rfl <;>
      simp only [Units.val_one, Units.val_neg] at * <;> first | rfl | omega
  · obtain ⟨r, rfl⟩ := isQuotientMap_endpoint.surjective x
    obtain ⟨n, ε, rfl⟩ := eq_ray r
    exact ⟨ε, (endpoint_ray n ε).symm⟩

/-- The two points of the boundary of the integers are isolated. -/
instance : DiscreteTopology (GroupBoundary gen) := by
  have := (metrizableSpace_groupBoundary ((Group.isWordHyperbolic_freeGroup Unit).of_mulEquiv
    FreeGroup.mulEquivIntOfUnique) (Set.finite_singleton _) closure_gen).2.1
  have : Finite (GroupBoundary gen) := .of_surjective _ bijective_point.2
  infer_instance

/-- The integers fix the two points of their boundary. -/
theorem smul_eq (g : Multiplicative ℤ) (x : GroupBoundary gen) : g • x = x := by
  obtain ⟨ε, rfl⟩ := bijective_point.2 x
  refine Eq.trans (congrArg GeodesicRay.endpoint ?_) (endpoint_ray g.toAdd ε)
  exact Subtype.ext (funext fun i => congrArg (g * ofAdd ·) (zero_add _))

end ComparisonTheorems.Anosov.Integers
