import Canon.Braid.StablePureBraidGroup
import Canon.Braid.ShortCircuit
import Canon.Lemmas.Braid.StablePure

/-!
# Tests for the stable pure braid group

The stable pure braid group `P_∞` for `m` components is the union of the pure braid groups on
`(2k + 1)m` strands along the stabilization maps: a pure braid and its stabilization give the same
element, each of the groups injects, every element comes from one of them, and two pure braids
give the same element exactly when they agree after straight strands have been added to both.
A family of maps out of the groups `P_{(2k+1)m}` that is compatible with the stabilization maps,
such as the short-circuit closures, is one map out of `P_∞`, and likewise for homomorphisms.

For one component the group is `Braid.InfinitePureBraidGroup`. For a positive number of components
it is not commutative, and without components it is trivial.
-/

namespace Braid.StablePureBraidGroup.Sanity

open BraidGroup PureBraidGroup

/-- A pure braid and its stabilization give the same element of `P_∞`: the maps to the union are
compatible with adding `2m` straight strands. -/
theorem of_stabilization (m k : ℕ) (x : ↥(PureBraidGroup ((2 * k + 1) * m))) :
    of m (k + 1) (stabilization m k x) = of m k x :=
  StablePureBraidGroup.of_stabilization m k x

/-- Each group `P_{(2k+1)m}` is a subgroup of `P_∞`: the map to the union is injective. -/
theorem of_injective (m k : ℕ) : Function.Injective (of m k) :=
  StablePureBraidGroup.of_injective m k

/-- The group `P_∞` is the union of the images of the groups `P_{(2k+1)m}`: every element comes
from a pure braid on `(2k + 1)m` strands for some `k`. -/
theorem exists_of_eq {m : ℕ} (x : StablePureBraidGroup m) :
    ∃ (k : ℕ) (y : ↥(PureBraidGroup ((2 * k + 1) * m))), of m k y = x :=
  StablePureBraidGroup.exists_of_eq x

/-- Two pure braids give the same element of `P_∞` exactly when they become equal after straight
strands have been added to both. -/
theorem of_eq_of_iff {m i j : ℕ} (x : ↥(PureBraidGroup ((2 * i + 1) * m)))
    (y : ↥(PureBraidGroup ((2 * j + 1) * m))) :
    of m i x = of m j y ↔
      ∃ (k : ℕ) (hi : i ≤ k) (hj : j ≤ k), stabilizationLE m hi x = stabilizationLE m hj y :=
  StablePureBraidGroup.of_eq_of_iff x y

/-- The iterated stabilization over one step is the stabilization map. -/
theorem stabilizationLE_succ_self (m k : ℕ) (x : ↥(PureBraidGroup ((2 * k + 1) * m))) :
    stabilizationLE m (Nat.le_succ k) x = stabilization m k x :=
  stabilizationLE_one m k x

/-- Maps that are compatible with stabilization fit together: a family of maps `S_k` on the groups
`P_{(2k+1)m}` with `S_{k+1} ∘ ι_k = S_k` for all `k` comes from exactly one map `S` on `P_∞` that
agrees with `S_k` on each `P_{(2k+1)m}`. -/
theorem existsUnique_map {m : ℕ} {T : Type*}
    (f : ∀ k : ℕ, ↥(PureBraidGroup ((2 * k + 1) * m)) → T)
    (hf : ∀ k x, f (k + 1) (stabilization m k x) = f k x) :
    ∃! F : StablePureBraidGroup m → T, ∀ k x, F (of m k x) = f k x :=
  StablePureBraidGroup.existsUnique_map f hf

/-- The group `P_∞` is the colimit of the groups `P_{(2k+1)m}`: a family of homomorphisms on these
groups that is compatible with the stabilization maps comes from exactly one homomorphism on
`P_∞`. -/
theorem existsUnique_monoidHom {m : ℕ} {G : Type*} [Group G]
    (f : ∀ k : ℕ, ↥(PureBraidGroup ((2 * k + 1) * m)) →* G)
    (hf : ∀ k, (f (k + 1)).comp (stabilization m k) = f k) :
    ∃! F : StablePureBraidGroup m →* G, ∀ k, F.comp (of m k) = f k :=
  StablePureBraidGroup.existsUnique_monoidHom f hf

/-- For one component the stable pure braid group is the union `P_∞` of the pure braid groups on
an odd number of strands: some isomorphism takes the element of a pure braid on `(2k + 1) * 1`
strands to the element of the same braid on `2k + 1` strands. -/
theorem exists_mulEquiv_infinite :
    ∃ e : StablePureBraidGroup 1 ≃* InfinitePureBraidGroup,
      ∀ (k : ℕ) (x : ↥(PureBraidGroup ((2 * k + 1) * 1))),
        e (of 1 k x) = InfinitePureBraidGroup.of k
          (MulEquiv.cast (M := fun n => ↥(PureBraidGroup n)) (Nat.mul_one (2 * k + 1)) x) :=
  exists_mulEquiv_infinitePureBraidGroup

/-- Value: for two components the full twist `σ 0 ^ 2` of two strands and the full twist `σ 0 ^ 2`
of the first two of six strands are the same element of `P_∞`, and it is not trivial. -/
theorem of_two_zero_sq :
    of 2 0 ⟨σ 0 ^ 2, σ_sq_mem 0⟩ = of 2 1 (⟨σ 0 ^ 2, σ_sq_mem 0⟩ : ↥(PureBraidGroup 6)) ∧
      of 2 0 ⟨σ 0 ^ 2, σ_sq_mem 0⟩ ≠ 1 := by
  constructor
  · exact (StablePureBraidGroup.of_stabilization 2 0 ⟨σ 0 ^ 2, σ_sq_mem 0⟩).symm
  · intro h
    rw [← map_one (of 2 0)] at h
    have h1 := congrArg Subtype.val (StablePureBraidGroup.of_injective 2 0 h)
    exact A_ne_one (n := 2) (s := 0) (t := 1) (by decide)
      ((A_adjacent (n := 2) 0).trans h1)

/-- For a positive number of components the stable pure braid group is not commutative. -/
theorem exists_mul_ne_mul {m : ℕ} (hm : 0 < m) :
    ∃ a b : StablePureBraidGroup m, a * b ≠ b * a :=
  StablePureBraidGroup.exists_mul_ne_mul hm

/-- Without components, outside the source's range, the stable pure braid group is trivial. -/
theorem subsingleton_zero : Subsingleton (StablePureBraidGroup 0) :=
  StablePureBraidGroup.subsingleton_zero

end Braid.StablePureBraidGroup.Sanity
