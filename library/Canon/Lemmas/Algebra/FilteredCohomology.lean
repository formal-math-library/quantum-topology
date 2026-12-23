/-
The cohomology of a filtered object from the long exact sequences of its filtration, when the
successive quotients have cohomology in one degree only: the algebra of cellular cohomology.
-/
import Mathlib.Algebra.Exact.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Cohomology of a filtration with quotients concentrated in one degree

Let `Y 0 ⊆ Y 1 ⊆ Y 2 ⊆ …` be a filtration, and write `A m i` for the cohomology of `Y m` in the
degree `i` and `E m i` for the cohomology of the pair `(Y (m + 1), Y m)` in the degree `i`.  The
long exact sequences of the pairs are

`E m i --j--> A (m + 1) i --r--> A m i --δ--> E m (i + 1) --j--> A (m + 1) (i + 1)`.

Suppose that `A 0 i = 0` for all `i` (the filtration starts at a point and the cohomology is
reduced) and that `E m i = 0` unless `i = k + m` (the quotient `Y (m + 1) / Y m` is a wedge of
spheres of dimension `k + m`).  Then the cohomology of the filtration is the cohomology of the
complex `C m = E m (k + m)` with the differential `d m = δ ∘ j : C m → C (m + 1)`:

* `A m i = 0` for `i < k` and for `i ≥ k + m`;
* the restriction `r : A (m + 1) i → A m i` is bijective as soon as `i + 1 < k + m`;
* `A N (k + m)` is isomorphic to `ker (d m) / im (d (m - 1))` for all `N ≥ m + 2`.

This file proves these statements for modules `A m i`, `E m i` and linear maps `j`, `r`, `δ`
that form exact sequences; no topology enters.  It is the passage from the exact sequences of a
cell filtration to cellular cochains.

## Main definitions

* `FilteredCohomology.coboundaries D m`: the image of `D (m - 1)` in `C m`, zero for `m = 0`.
* `FilteredCohomology.differential j δ k m`: the composition `δ ∘ j` from `E m (k + m)` to
  `E (m + 1) (k + m + 1)`.

## Main results

* `FilteredCohomology.subsingleton_of_le`, `FilteredCohomology.subsingleton_of_lt`: vanishing.
* `FilteredCohomology.bijective_restrict`: stability of `A m i` in `m`.
* `FilteredCohomology.nonempty_linearEquiv_homology`: `A (m + 2 + t) (k + m)` is the cohomology
  of the complex `(E m (k + m), δ ∘ j)` in the degree `m`.
* `FilteredCohomology.nonempty_linearEquiv_homology_of_model`: the same for a complex `(C, D)`
  isomorphic to it.
-/

open Function

namespace FilteredCohomology

variable {R : Type*} [Ring R]

section Complex

variable {C : ℕ → Type*} [∀ m, AddCommGroup (C m)] [∀ m, Module R (C m)]

/-- The coboundaries in the degree `m` of a sequence of linear maps `D m : C m → C (m + 1)`: the
zero submodule for `m = 0` and the range of `D (m - 1)` for `m ≥ 1`. -/
def coboundaries (D : ∀ m, C m →ₗ[R] C (m + 1)) : ∀ m, Submodule R (C m)
  | 0 => ⊥
  | m + 1 => LinearMap.range (D m)

/-- In degree `0` the coboundaries are the zero submodule. -/
@[simp]
theorem coboundaries_zero (D : ∀ m, C m →ₗ[R] C (m + 1)) : coboundaries D 0 = ⊥ :=
  rfl

/-- In degree `m + 1` the coboundaries are the range of the map `D m`. -/
@[simp]
theorem coboundaries_succ (D : ∀ m, C m →ₗ[R] C (m + 1)) (m : ℕ) :
    coboundaries D (m + 1) = LinearMap.range (D m) :=
  rfl

/-- Two sequences of linear maps that correspond under a family of linear isomorphisms have
isomorphic cohomology in every degree: the cocycles modulo the coboundaries. -/
theorem nonempty_linearEquiv_homology_of_linearEquiv {C' : ℕ → Type*} [∀ m, AddCommGroup (C' m)]
    [∀ m, Module R (C' m)] (D : ∀ m, C m →ₗ[R] C (m + 1)) (D' : ∀ m, C' m →ₗ[R] C' (m + 1))
    (e : ∀ m, C m ≃ₗ[R] C' m) (he : ∀ m x, e (m + 1) (D m x) = D' m (e m x)) (m : ℕ) :
    Nonempty ((↥(LinearMap.ker (D m)) ⧸
        (coboundaries D m).comap (LinearMap.ker (D m)).subtype) ≃ₗ[R]
      (↥(LinearMap.ker (D' m)) ⧸
        (coboundaries D' m).comap (LinearMap.ker (D' m)).subtype)) := by
  -- the isomorphism `e m` restricted to the cocycles
  have hker : ∀ x : C m, x ∈ LinearMap.ker (D m) ↔ e m x ∈ LinearMap.ker (D' m) := by
    intro x
    rw [LinearMap.mem_ker, LinearMap.mem_ker, ← he m x, LinearEquiv.map_eq_zero_iff]
  have hcob : ∀ x : C m, x ∈ coboundaries D m ↔ e m x ∈ coboundaries D' m := by
    intro x
    cases m with
    | zero =>
      rw [coboundaries_zero, coboundaries_zero, Submodule.mem_bot, Submodule.mem_bot,
        LinearEquiv.map_eq_zero_iff]
    | succ n =>
      rw [coboundaries_succ, coboundaries_succ, LinearMap.mem_range, LinearMap.mem_range]
      constructor
      · rintro ⟨y, rfl⟩
        exact ⟨e n y, (he n y).symm⟩
      · rintro ⟨y, hy⟩
        refine ⟨(e n).symm y, (e (n + 1)).injective ?_⟩
        rw [he n, LinearEquiv.apply_symm_apply, hy]
  let f : ↥(LinearMap.ker (D m)) ≃ₗ[R] ↥(LinearMap.ker (D' m)) :=
    { toFun := fun x => ⟨e m x, (hker x).1 x.2⟩
      invFun := fun y => ⟨(e m).symm y, (hker _).2 (by
        rw [LinearEquiv.apply_symm_apply]; exact y.2)⟩
      map_add' := fun x y => Subtype.ext (map_add (e m) (x : C m) (y : C m))
      map_smul' := fun c x => Subtype.ext (map_smul (e m) c (x : C m))
      left_inv := fun x => Subtype.ext ((e m).symm_apply_apply x)
      right_inv := fun y => Subtype.ext ((e m).apply_symm_apply y) }
  refine ⟨Submodule.Quotient.equiv _ _ f ?_⟩
  ext y
  rw [Submodule.mem_map, Submodule.mem_comap]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (hcob x).1 hx
  · intro hy
    refine ⟨f.symm y, ?_, f.apply_symm_apply y⟩
    rw [Submodule.mem_comap]
    refine (hcob _).2 ?_
    change e m ((e m).symm (y : C' m)) ∈ coboundaries D' m
    rw [LinearEquiv.apply_symm_apply]
    exact hy

end Complex

variable {A E : ℕ → ℕ → Type*} [∀ m i, AddCommGroup (A m i)] [∀ m i, Module R (A m i)]
  [∀ m i, AddCommGroup (E m i)] [∀ m i, Module R (E m i)]
  (j : ∀ m i, E m i →ₗ[R] A (m + 1) i) (r : ∀ m i, A (m + 1) i →ₗ[R] A m i)
  (δ : ∀ m i, A m i →ₗ[R] E m (i + 1)) (k : ℕ)

/-- The differential of the cellular complex of a filtration: the map from `E m (k + m)` to
`E (m + 1) (k + m + 1)` that is the composition of `j : E m (k + m) → A (m + 1) (k + m)` and the
connecting map `δ : A (m + 1) (k + m) → E (m + 1) (k + m + 1)`. -/
def differential (m : ℕ) : E m (k + m) →ₗ[R] E (m + 1) (k + (m + 1)) :=
  (δ (m + 1) (k + m)).comp (j m (k + m))

section Vanishing

variable {j r δ k}

/-- In a filtration that starts with zero cohomology and whose `m`-th quotient has cohomology
only in the degree `k + m`, the cohomology of the `m`-th term vanishes in the degrees
`i ≥ k + m`. -/
theorem subsingleton_of_le (hjr : ∀ m i, Exact (j m i) (r m i))
    (hA : ∀ i, Subsingleton (A 0 i)) (hE : ∀ m i, i ≠ k + m → Subsingleton (E m i)) :
    ∀ m i, k + m ≤ i → Subsingleton (A m i)
  | 0, i, _ => hA i
  | m + 1, i, h => by
    have hAm : Subsingleton (A m i) := subsingleton_of_le hjr hA hE m i (by omega)
    have hEm : Subsingleton (E m i) := hE m i (by omega)
    refine ⟨fun x y => ?_⟩
    obtain ⟨x', rfl⟩ := (hjr m i x).1 (Subsingleton.elim _ _)
    obtain ⟨y', rfl⟩ := (hjr m i y).1 (Subsingleton.elim _ _)
    rw [Subsingleton.elim x' y']

/-- In a filtration that starts with zero cohomology and whose `m`-th quotient has cohomology
only in the degree `k + m`, the cohomology of every term vanishes in the degrees `i < k`. -/
theorem subsingleton_of_lt (hjr : ∀ m i, Exact (j m i) (r m i))
    (hA : ∀ i, Subsingleton (A 0 i)) (hE : ∀ m i, i ≠ k + m → Subsingleton (E m i)) :
    ∀ m i, i < k → Subsingleton (A m i)
  | 0, i, _ => hA i
  | m + 1, i, h => by
    have hAm : Subsingleton (A m i) := subsingleton_of_lt hjr hA hE m i h
    have hEm : Subsingleton (E m i) := hE m i (by omega)
    refine ⟨fun x y => ?_⟩
    obtain ⟨x', rfl⟩ := (hjr m i x).1 (Subsingleton.elim _ _)
    obtain ⟨y', rfl⟩ := (hjr m i y).1 (Subsingleton.elim _ _)
    rw [Subsingleton.elim x' y']

/-- The restriction `A (m + 1) i → A m i` is injective when the quotient has no cohomology in
the degree `i`. -/
theorem injective_restrict (hjr : ∀ m i, Exact (j m i) (r m i))
    (hE : ∀ m i, i ≠ k + m → Subsingleton (E m i)) (m i : ℕ) (h : i ≠ k + m) :
    Injective (r m i) := by
  have hEm : Subsingleton (E m i) := hE m i h
  rw [← LinearMap.ker_eq_bot, (hjr m i).linearMap_ker_eq, LinearMap.range_eq_bot]
  exact Subsingleton.elim _ _

/-- The restriction `A (m + 1) i → A m i` is surjective when the quotient has no cohomology in
the degree `i + 1`. -/
theorem surjective_restrict (hrδ : ∀ m i, Exact (r m i) (δ m i))
    (hE : ∀ m i, i ≠ k + m → Subsingleton (E m i)) (m i : ℕ) (h : i + 1 ≠ k + m) :
    Surjective (r m i) := by
  have hEm : Subsingleton (E m (i + 1)) := hE m (i + 1) h
  intro a
  exact (hrδ m i a).1 (Subsingleton.elim _ _)

/-- **Stability.**  The restriction `A (m + 1) i → A m i` is bijective when `i + 1 < k + m`:
the cells of dimension at least `k + m` do not change the cohomology in the degrees below
`k + m - 1`. -/
theorem bijective_restrict (hjr : ∀ m i, Exact (j m i) (r m i))
    (hrδ : ∀ m i, Exact (r m i) (δ m i)) (hE : ∀ m i, i ≠ k + m → Subsingleton (E m i))
    (m i : ℕ) (h : i + 1 < k + m) : Bijective (r m i) :=
  ⟨injective_restrict hjr hE m i (by omega), surjective_restrict hrδ hE m i (by omega)⟩

/-- The cohomology of the `m`-th quotient in its degree `k + m` maps onto the cohomology of the
term `m + 1` of the filtration in that degree. -/
theorem surjective_j (hjr : ∀ m i, Exact (j m i) (r m i))
    (hA : ∀ i, Subsingleton (A 0 i)) (hE : ∀ m i, i ≠ k + m → Subsingleton (E m i)) (m : ℕ) :
    Surjective (j m (k + m)) := by
  have hAm : Subsingleton (A m (k + m)) := subsingleton_of_le hjr hA hE m (k + m) le_rfl
  intro x
  exact (hjr m (k + m) x).1 (Subsingleton.elim _ _)

/-- The kernel of `j : E m (k + m) → A (m + 1) (k + m)` is the module of coboundaries of the
cellular complex: the range of the differential from `E (m - 1) (k + m - 1)`, and zero for
`m = 0`.  In the degree `0`, which only occurs for `k = 0` and `m = 0`, no connecting map ends
in `E 0 0`, and the injectivity of `j 0 0` is a hypothesis. -/
theorem ker_j (hjr : ∀ m i, Exact (j m i) (r m i)) (hδj : ∀ m i, Exact (δ m i) (j m (i + 1)))
    (hA : ∀ i, Subsingleton (A 0 i)) (hE : ∀ m i, i ≠ k + m → Subsingleton (E m i))
    (hj : k = 0 → Injective (j 0 0)) (m : ℕ) :
    LinearMap.ker (j m (k + m)) = coboundaries (differential j δ k) m := by
  cases m with
  | zero =>
    rw [coboundaries_zero]
    cases k with
    | zero => exact LinearMap.ker_eq_bot.2 (hj rfl)
    | succ k' =>
      have hA0 : Subsingleton (A 0 k') := hA k'
      rw [eq_bot_iff]
      intro x hx
      obtain ⟨a, rfl⟩ := (hδj 0 k' x).1 hx
      rw [Subsingleton.elim a 0, map_zero]
      exact Submodule.zero_mem _
  | succ n =>
    rw [coboundaries_succ]
    have h1 : LinearMap.ker (j (n + 1) (k + (n + 1))) = LinearMap.range (δ (n + 1) (k + n)) :=
      (hδj (n + 1) (k + n)).linearMap_ker_eq
    rw [h1]
    ext x
    constructor
    · rintro ⟨a, rfl⟩
      obtain ⟨y, rfl⟩ := surjective_j hjr hA hE n a
      exact ⟨y, rfl⟩
    · rintro ⟨y, rfl⟩
      exact ⟨j n (k + n) y, rfl⟩

end Vanishing

section Main

variable {j r δ k}

/-- The cohomology of the term `m + 2 + t` of the filtration in the degree `k + m` does not
depend on `t`. -/
theorem nonempty_linearEquiv_stable (hjr : ∀ m i, Exact (j m i) (r m i))
    (hrδ : ∀ m i, Exact (r m i) (δ m i)) (hE : ∀ m i, i ≠ k + m → Subsingleton (E m i))
    (m : ℕ) : ∀ t : ℕ, Nonempty (A (m + 2 + t) (k + m) ≃ₗ[R] A (m + 2) (k + m))
  | 0 => ⟨LinearEquiv.refl R _⟩
  | t + 1 => by
    obtain ⟨e⟩ := nonempty_linearEquiv_stable hjr hrδ hE m t
    exact ⟨(LinearEquiv.ofBijective (r (m + 2 + t) (k + m))
      (bijective_restrict hjr hrδ hE (m + 2 + t) (k + m) (by omega))).trans e⟩

/-- **Cellular cohomology.**  Let `A m i` and `E m i` be modules with linear maps

`E m i --j--> A (m + 1) i --r--> A m i --δ--> E m (i + 1) --j--> A (m + 1) (i + 1)`

forming exact sequences, such that `A 0 i = 0` for all `i` and `E m i = 0` unless `i = k + m`
(when `k = 0`, the map `j 0 0` is moreover injective).  Then for all `m` and `t` the module
`A (m + 2 + t) (k + m)` is isomorphic to the cohomology in the degree `m` of the complex
`E m (k + m)` with the differential `δ ∘ j`: the kernel of the differential from `E m (k + m)`
modulo the range of the differential from `E (m - 1) (k + m - 1)`. -/
theorem nonempty_linearEquiv_homology (hjr : ∀ m i, Exact (j m i) (r m i))
    (hrδ : ∀ m i, Exact (r m i) (δ m i)) (hδj : ∀ m i, Exact (δ m i) (j m (i + 1)))
    (hA : ∀ i, Subsingleton (A 0 i)) (hE : ∀ m i, i ≠ k + m → Subsingleton (E m i))
    (hj : k = 0 → Injective (j 0 0)) (m t : ℕ) :
    Nonempty (A (m + 2 + t) (k + m) ≃ₗ[R]
      (↥(LinearMap.ker (differential j δ k m)) ⧸
        (coboundaries (differential j δ k) m).comap
          (LinearMap.ker (differential j δ k m)).subtype)) := by
  obtain ⟨e₁⟩ := nonempty_linearEquiv_stable hjr hrδ hE m t
  -- the restriction identifies `A (m + 2) (k + m)` with the kernel of the connecting map
  have hinj : Injective (r (m + 1) (k + m)) := injective_restrict hjr hE (m + 1) (k + m) (by omega)
  let ρ : A (m + 2) (k + m) →ₗ[R] ↥(LinearMap.ker (δ (m + 1) (k + m))) :=
    (r (m + 1) (k + m)).codRestrict _ fun x => (hrδ (m + 1) (k + m)).apply_apply_eq_zero x
  have hρ : Bijective ρ := by
    constructor
    · intro x y hxy
      exact hinj (congrArg Subtype.val hxy)
    · rintro ⟨a, ha⟩
      obtain ⟨x, rfl⟩ := (hrδ (m + 1) (k + m) a).1 ha
      exact ⟨x, rfl⟩
  -- the cocycles map onto the kernel of the connecting map, with kernel the coboundaries
  let f : ↥(LinearMap.ker (differential j δ k m)) →ₗ[R] ↥(LinearMap.ker (δ (m + 1) (k + m))) :=
    ((j m (k + m)).comp (LinearMap.ker (differential j δ k m)).subtype).codRestrict _
      fun x => x.2
  have hf : Surjective f := by
    rintro ⟨a, ha⟩
    obtain ⟨y, rfl⟩ := surjective_j hjr hA hE m a
    exact ⟨⟨y, ha⟩, rfl⟩
  have hker : LinearMap.ker f =
      (coboundaries (differential j δ k) m).comap
        (LinearMap.ker (differential j δ k m)).subtype := by
    rw [← ker_j hjr hδj hA hE hj m]
    ext x
    rw [LinearMap.mem_ker, Submodule.mem_comap, LinearMap.mem_ker]
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  exact ⟨e₁.trans ((LinearEquiv.ofBijective ρ hρ).trans
    ((f.quotKerEquivOfSurjective hf).symm.trans (Submodule.quotEquivOfEq _ _ hker)))⟩

/-- **Cellular cohomology, with a model of the cellular complex.**  In the situation of
`FilteredCohomology.nonempty_linearEquiv_homology`, let `D m : C m → C (m + 1)` be linear maps
and `e m : E m (k + m) ≃ C m` linear isomorphisms that carry the differentials `δ ∘ j` to the
maps `D m`.  Then `A (m + 2 + t) (k + m)` is isomorphic to the kernel of `D m` modulo the range
of `D (m - 1)`. -/
theorem nonempty_linearEquiv_homology_of_model (hjr : ∀ m i, Exact (j m i) (r m i))
    (hrδ : ∀ m i, Exact (r m i) (δ m i)) (hδj : ∀ m i, Exact (δ m i) (j m (i + 1)))
    (hA : ∀ i, Subsingleton (A 0 i)) (hE : ∀ m i, i ≠ k + m → Subsingleton (E m i))
    (hj : k = 0 → Injective (j 0 0))
    {C : ℕ → Type*} [∀ m, AddCommGroup (C m)] [∀ m, Module R (C m)]
    (D : ∀ m, C m →ₗ[R] C (m + 1)) (e : ∀ m, E m (k + m) ≃ₗ[R] C m)
    (he : ∀ m x, e (m + 1) (differential j δ k m x) = D m (e m x)) (m t : ℕ) :
    Nonempty (A (m + 2 + t) (k + m) ≃ₗ[R]
      (↥(LinearMap.ker (D m)) ⧸ (coboundaries D m).comap (LinearMap.ker (D m)).subtype)) := by
  obtain ⟨e₁⟩ := nonempty_linearEquiv_homology hjr hrδ hδj hA hE hj m t
  obtain ⟨e₂⟩ := nonempty_linearEquiv_homology_of_linearEquiv
    (C := fun m => E m (k + m)) (differential j δ k) D e he m
  exact ⟨e₁.trans e₂⟩

end Main

end FilteredCohomology
