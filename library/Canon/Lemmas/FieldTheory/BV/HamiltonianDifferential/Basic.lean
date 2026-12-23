/-
Differentials of observables that are Hamiltonian over compact sets.
-/
import Canon.Lemmas.FieldTheory.BV.PoissonBracket.Antisymmetry
import Canon.Lemmas.FieldTheory.BV.PoissonBracket.Differential
import Canon.Lemmas.FieldTheory.BV.PoissonBracket.Leibniz
import Canon.Lemmas.FieldTheory.BV.SmoothAlgebra
import Canon.Lemmas.FieldTheory.LocalConstancy.CELeading

/-!
# Hamiltonian differentials of observables

The differential of the observables of a classical theory is, over each compact set, the bracket
with an action that is cut off outside of it.  A map of observables with this property, with square
zero and with the derivation of the linear bracket as its leading part makes the observables a
commutative differential graded algebra and those with smooth first derivatives a P₀ algebra.  The
action itself need not exist, and the order of its terms may grow towards infinity.

## Main definitions

* `BVTheory.IsHamiltonianDifferential`: such maps.

## Main results

In the namespace `BVTheory.IsHamiltonianDifferential`:

* `isCommDGAlgebraOn`: the algebra of the observables on an open.
* `mem_smoothObservables`: the differential keeps smooth first derivatives.
* `map_poissonBracket`: it is a derivation of the Poisson bracket.

The differential of every local L∞ algebra is one: `LInfinityTheory.isHamiltonianDifferential`.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set
open TopologicalSpace (Opens)

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

/-- Finitely many observables on `W` have, in each polynomial degree, their supports in the power of
one compact subset of `W`. -/
theorem exists_compact_distSupport {E : FieldBundle n M} {W : Set M} {S : Set (Jet E)}
    (hS : S.Finite) (h : ∀ O ∈ S, ∃ p, IsClassicalObservable W p O) (k : ℕ) :
    ∃ C ⊆ W, IsCompact C ∧ ∀ O ∈ S, distSupport (O k) ⊆ univ.pi fun _ => C := by
  choose! p hp using h
  choose! C hCW hC hs using fun O (hO : O ∈ S) => (hp O hO).hasCompactSupportIn k
  exact ⟨⋃ O ∈ S, C O, iUnion₂_subset hCW, hS.isCompact_biUnion hC, fun O hO =>
    (hs O hO).trans (pi_mono fun _ _ => subset_biUnion_of_mem hO)⟩

/-- A compact set in an open has a cut-off with support there. -/
theorem exists_cutoff_within [T2Space M] [IsManifold (𝓡 n) ∞ M] {K W : Set M} (hK : IsCompact K)
    (hW : IsOpen W) (hKW : K ⊆ W) : ∃ χ : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ χ ∧
      HasCompactSupport χ ∧ tsupport χ ⊆ W ∧ ∀ x ∈ K, χ =ᶠ[𝓝 x] 1 := by
  have hι : Continuous fun (x : M) (_ : Fin 1) => x := continuous_pi fun _ => continuous_id
  obtain ⟨χ, hχ, hc, hs, h1⟩ := exists_pow_cutoff (n := n) (hK.image hι)
    (hW.preimage (continuous_apply (0 : Fin 1))) (by rintro _ ⟨x, hx, rfl⟩; exact hKW hx)
  have hsub : tsupport (fun x => χ fun _ => x) ⊆ (fun z : Fin 1 → M => z 0) '' tsupport χ :=
    closure_minimal (fun x hx => ⟨fun _ => x, subset_tsupport _ hx, rfl⟩)
      (hc.image (continuous_apply 0)).isClosed
  exact ⟨fun x => χ fun _ => x, hχ.comp (contMDiff_pow_iff.2 fun _ => contMDiff_id),
    (hc.image (continuous_apply (0 : Fin 1))).of_isClosed_subset (isClosed_tsupport _) hsub,
    fun x hx => by obtain ⟨z, hz, rfl⟩ := hsub hx; exact hs hz,
    fun x hx => (hι.tendsto x).eventually (p := fun z => χ z = 1) (h1 _ ⟨x, hx, rfl⟩)⟩

variable [MeasurableSpace M]

/-- `d` is a **Hamiltonian differential** for the fields, the pairing and the linear bracket of `T`:
over each compact set it is the bracket with an observable of degree zero, each coefficient of its
value depends on the coefficients of at most the same degree, the lowest one through the linear
bracket, and its square is zero. -/
structure IsHamiltonianDifferential (T : LInfinityTheory n M) (d : Jet T.bundle → Jet T.bundle) :
    Prop where
  /-- Over a compact set it is the bracket with an observable that lives near it. -/
  exists_eq_poissonBracket : ∀ {C W : Set M}, IsCompact C → IsOpen W → C ⊆ W →
    ∃ J, IsClassicalObservable W 0 J ∧ HasSmoothFirstDerivative T.density J ∧
      ∀ {U : Set M} {p : ℤ} {O : Jet T.bundle}, IsClassicalObservable U p O → ∀ m,
        (∀ j ≤ m + 1, distSupport (O j) ⊆ univ.pi fun _ => C) → d O m = T.poissonBracket J O m
  /-- It looks in each degree at the coefficients of at most that degree. -/
  congr_le : ∀ {U : Set M} {p : ℤ} {O O' : Jet T.bundle}, IsClassicalObservable U p O →
    IsClassicalObservable U p O' → ∀ {m}, (∀ j ≤ m, O j = O' j) → d O m = d O' m
  /-- Its leading part is the derivation of the linear bracket. -/
  leading : ∀ {U : Set M} {p : ℤ} {O : Jet T.bundle}, IsClassicalObservable U p O → ∀ {k},
    (∀ j < k, O j = 0) → d O k = opDerivationSmooth (T.bracket 1).toFieldOp (O k)
  /-- Its square is zero. -/
  d_d : ∀ {U : Set M} {p : ℤ} {O : Jet T.bundle}, IsOpen U → IsClassicalObservable U p O →
    d (d O) = 0

namespace IsHamiltonianDifferential

variable {T : LInfinityTheory n M} {d : Jet T.bundle → Jet T.bundle}
  (hd : IsHamiltonianDifferential T d) {W : Set M} {p q : ℤ} {A B : Jet T.bundle}
include hd

/-- On finitely many observables, up to a degree, it is the bracket with one observable. -/
theorem exists_eq (hW : IsOpen W) {S : Set (Jet T.bundle)} (hS : S.Finite)
    (h : ∀ O ∈ S, ∃ p, IsClassicalObservable W p O) (N : ℕ) :
    ∃ J, IsClassicalObservable W 0 J ∧ HasSmoothFirstDerivative T.density J ∧
      ∀ O ∈ S, ∀ m ≤ N, d O m = T.poissonBracket J O m := by
  choose C hCW hC hs using exists_compact_distSupport hS h
  obtain ⟨J, hJ, hJ2, he⟩ := hd.exists_eq_poissonBracket
    ((Finset.range (N + 2)).isCompact_biUnion fun j _ => hC j) hW (iUnion₂_subset fun j _ => hCW j)
  refine ⟨J, hJ, hJ2, fun O hO m hm => ?_⟩
  obtain ⟨_, hO'⟩ := h O hO
  exact he hO' m fun j hj => (hs j O hO).trans (pi_mono fun _ _ =>
    subset_biUnion_of_mem (u := C) (Finset.mem_coe.2 (Finset.mem_range.2 (by omega))))

variable [T2Space M] [IsManifold (𝓡 n) ∞ M]

/-- It is additive. -/
theorem map_add (hW : IsOpen W) (hA : IsClassicalObservable W p A)
    (hB : IsClassicalObservable W p B) : d (A + B) = d A + d B := by
  funext m
  obtain ⟨J, -, -, h⟩ := hd.exists_eq hW (S := {A, B, A + B}) (by simp) (by
    rintro O (rfl | rfl | rfl)
    exacts [⟨p, hA⟩, ⟨p, hB⟩, ⟨p, isClassicalObservable_of_coeff fun j =>
      Submodule.add_mem _ (hA.coeff j) (hB.coeff j)⟩]) m
  rw [h _ (by simp) m le_rfl, LInfinityTheory.poissonBracket_add_right, Pi.add_apply, Pi.add_apply,
    h A (by simp) m le_rfl, h B (by simp) m le_rfl]

/-- It commutes with scalars. -/
theorem map_smul (hW : IsOpen W) (c : ℝ) (hA : IsClassicalObservable W p A) :
    d (c • A) = c • d A := by
  funext m
  obtain ⟨J, -, -, h⟩ := hd.exists_eq hW (S := {A, c • A}) (by simp) (by
    rintro O (rfl | rfl)
    exacts [⟨p, hA⟩, ⟨p, isClassicalObservable_of_coeff fun j =>
      Submodule.smul_mem _ c (hA.coeff j)⟩]) m
  rw [h _ (by simp) m le_rfl, LInfinityTheory.poissonBracket_smul_right, Pi.smul_apply,
    Pi.smul_apply, h A (by simp) m le_rfl]

/-- It does not lower the polynomial degree. -/
theorem eq_zero (hW : IsOpen W) (hA : IsClassicalObservable W p A) {k m : ℕ}
    (h : ∀ j < k, A j = 0) (hm : m < k) : d A m = 0 := by
  have h0 : d ((0 : ℝ) • A) = 0 := by rw [hd.map_smul hW 0 hA, zero_smul]
  have hA0 : IsClassicalObservable W p ((0 : ℝ) • A) :=
    isClassicalObservable_of_coeff fun j => Submodule.smul_mem _ _ (hA.coeff j)
  rw [hd.congr_le hA hA0 fun j hj => by simp [h j (by omega)], h0, Pi.zero_apply]

/-- Where an observable vanishes at the zero field the linear part is the derivation of the linear
bracket. -/
theorem linear_part (hW : IsOpen W) (hA : IsClassicalObservable W p A) (h : A 0 = 0) :
    d A 0 = 0 ∧ d A 1 = opDerivationSmooth (T.bracket 1).toFieldOp (A 1) := by
  have hlt : ∀ j < 1, A j = 0 := fun j hj => by rwa [Nat.lt_one_iff.1 hj]
  exact ⟨hd.eq_zero hW hA hlt Nat.zero_lt_one, hd.leading hA hlt⟩

variable [BorelSpace M]

/-- It keeps the observables on an open and has degree one. -/
theorem mem (hW : IsOpen W) (hA : IsClassicalObservable W p A) :
    IsClassicalObservable W (p + 1) (d A) := by
  refine isClassicalObservable_of_coeff fun m => ?_
  obtain ⟨J, hJ, hJ2, h⟩ := hd.exists_eq hW (finite_singleton A) (by rintro O rfl; exact ⟨p, hA⟩) m
  rw [h A rfl m le_rfl]
  simpa using (LInfinityTheory.poissonBracket_mem hJ hJ2 hA).coeff m

/-- **It is a derivation of the product.** -/
theorem map_observableMul (hW : IsOpen W) (hA : IsClassicalObservable W p A)
    (hB : IsClassicalObservable W q B) : d (observableMul A B) =
      observableMul (d A) B + p.negOnePow • observableMul A (d B) := by
  funext m
  obtain ⟨J, hJ, hJ2, h⟩ := hd.exists_eq hW (S := {A, B, observableMul A B}) (by simp) (by
    rintro O (rfl | rfl | rfl)
    exacts [⟨p, hA⟩, ⟨q, hB⟩, ⟨p + q, observableMul_mem hA hB⟩]) m
  have hl : observableMul (d A) B m = observableMul (T.poissonBracket J A) B m := by
    simp only [observableMul_eq_sum]
    exact Finset.sum_congr rfl fun r hr => by
      rw [h A (by simp) _ (by have := Finset.mem_antidiagonal.mp hr; omega)]
  have hr : observableMul A (d B) m = observableMul A (T.poissonBracket J B) m := by
    simp only [observableMul_eq_sum]
    exact Finset.sum_congr rfl fun r hr => by
      rw [h B (by simp) _ (by have := Finset.mem_antidiagonal.mp hr; omega)]
  rw [h _ (by simp) m le_rfl, LInfinityTheory.poissonBracket_observableMul hJ hJ2 hA hB,
    Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, hl, hr, zero_add, one_mul]

/-- **The observables on an open form a commutative differential graded algebra.** -/
theorem isCommDGAlgebraOn (U : Opens M) :
    IsCommDGAlgebraOn ℝ (T.observables U) (observableOne T.bundle) observableMul d :=
  { T.observables_isCommDGAlgebraOn U with
    d_mem := fun _ _ hA => hd.mem U.isOpen hA
    d_add := fun _ _ hA _ hB => hd.map_add U.isOpen hA hB
    d_smul := fun _ c _ hA => hd.map_smul U.isOpen c hA
    d_d := fun _ _ hA => hd.d_d U.isOpen hA
    d_mul := fun _ _ _ hA _ hB => hd.map_observableMul U.isOpen hA hB }

variable {U : Opens M}

/-- **It keeps smooth first derivatives.** -/
theorem mem_smoothObservables (hA : A ∈ T.smoothObservables U p) :
    d A ∈ T.smoothObservables U (p + 1) := by
  refine ⟨hd.mem U.isOpen hA.1, fun k => ?_⟩
  obtain ⟨J, hJ, hJ2, h⟩ := hd.exists_eq U.isOpen (finite_singleton A)
    (by rintro O rfl; exact ⟨p, hA.1⟩) (1 + k)
  rw [h A rfl _ le_rfl]
  exact LInfinityTheory.hasSmoothFirstDerivative_poissonBracket hJ hJ2 hA.1 hA.2 k

/-- **It is a derivation of the bracket.** -/
theorem map_poissonBracket (hA : A ∈ T.smoothObservables U p) (hB : B ∈ T.observables U q) :
    d (T.poissonBracket A B) = T.poissonBracket (d A) B +
      (p + 1).negOnePow • T.poissonBracket A (d B) := by
  funext m
  have hAB : IsClassicalObservable (U : Set M) (p + q + 1) (T.poissonBracket A B) := by
    simpa using LInfinityTheory.poissonBracket_mem hA.1 hA.2 hB
  obtain ⟨J, hJ, hJ2, h⟩ := hd.exists_eq U.isOpen (S := {A, B, T.poissonBracket A B}) (by simp) (by
    rintro O (rfl | rfl | rfl)
    exacts [⟨p, hA.1⟩, ⟨q, hB⟩, ⟨_, hAB⟩]) (m + 1)
  rw [h _ (by simp) m (Nat.le_succ m),
    LInfinityTheory.poissonBracket_jacobi hJ hJ2 hA.1 hA.2 hB,
    Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
    LInfinityTheory.poissonBracket_congr (fun j hj => (h A (by simp) j hj).symm) (fun _ _ => rfl),
    LInfinityTheory.poissonBracket_congr (A := A) (fun _ _ => rfl)
      (fun j hj => (h B (by simp) j hj).symm), zero_add, one_mul]

end IsHamiltonianDifferential

variable [T2Space M] [IsManifold (𝓡 n) ∞ M] [BorelSpace M]

/-- **The Chevalley–Eilenberg differential is Hamiltonian**: over a compact set it is the bracket with
the action cut off near it. -/
theorem LInfinityTheory.isHamiltonianDifferential (T : LInfinityTheory n M) :
    IsHamiltonianDifferential T T.ceDifferential where
  exists_eq_poissonBracket hC hW hCW := by
    obtain ⟨χ, hχ, hχc, hχW, hχ1⟩ := exists_cutoff_within (n := n) hC hW hCW
    exact ⟨_, cutoffPairing_mem_of_subset hχ hχc hχW, hasSmoothFirstDerivative_cutoffPairing hχ,
      fun hO _ hs => ceDifferential_eq_poissonBracket hχ hχc hχ1 hO hs⟩
  congr_le hA hB _ h := T.ceDifferential_congr_le hA hB h
  leading hO _ h := T.ceDifferential_leading hO h
  d_d _ hO := T.ceDifferential_ceDifferential hO

end BVTheory
