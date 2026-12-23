/-
The differential as the bracket with the cut-off action.
-/
import Canon.Lemmas.FieldTheory.BV.CEDifferential
import Canon.Lemmas.FieldTheory.BV.PoissonBracket.Cutoff
import Canon.Lemmas.FieldTheory.BV.PoissonBracket.Jacobi

/-!
# The differential and the bracket

Each coefficient of the differential of an observable is that of the bracket with the action cut
off by a function that is one near finitely many of the supports.  So the differential keeps
smooth first derivatives and, by the Jacobi identity, is a derivation of the bracket.

## Main results

* `BVTheory.LInfinityTheory.ceDifferential_eq_poissonBracket`
* `BVTheory.LInfinityTheory.ceDifferential_mem_smoothObservables`
* `BVTheory.LInfinityTheory.ceDifferential_poissonBracket`
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set Finset

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

/-- A compact set has a smooth function with compact support that is one near it. -/
theorem exists_cutoff [T2Space M] [IsManifold (𝓡 n) ∞ M] {C : Set M} (hC : IsCompact C) :
    ∃ χ : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ χ ∧ HasCompactSupport χ ∧
      ∀ x ∈ C, χ =ᶠ[𝓝 x] 1 := by
  have hι : Continuous fun (x : M) (_ : Fin 1) => x := continuous_pi fun _ => continuous_id
  obtain ⟨χ, hχ, hc, -, h1⟩ := exists_pow_cutoff (n := n) (hC.image hι) isOpen_univ (subset_univ _)
  refine ⟨fun x => χ fun _ => x, hχ.comp (contMDiff_pow_iff.2 fun _ => contMDiff_id),
    HasCompactSupport.of_support_subset_isCompact (hc.image (continuous_apply (0 : Fin 1)))
      fun x hx => ⟨fun _ => x, subset_tsupport _ hx, rfl⟩,
    fun x hx => (hι.tendsto x).eventually (p := fun z => χ z = 1) (h1 _ ⟨x, hx, rfl⟩)⟩

namespace LInfinityTheory

variable [MeasurableSpace M] {T : LInfinityTheory n M} {U : Set M} {p q : ℤ}
  {A A' B B' : Jet T.bundle}

/-- The coefficient of degree `m` of the bracket depends on those of degree at most `m + 1`. -/
theorem poissonBracket_congr {m : ℕ} (hA : ∀ j ≤ m + 1, A j = A' j)
    (hB : ∀ j ≤ m + 1, B j = B' j) : T.poissonBracket A B m = T.poissonBracket A' B' m := by
  refine congrArg onSmooth ?_
  simp only [bracketId]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun r _ => ?_)
  have h := Finset.mem_antidiagonal.mp r.2
  rw [hA _ (by omega), hB _ (by omega)]

variable [T2Space M] [IsManifold (𝓡 n) ∞ M] [BorelSpace M]

/-- **Up to a degree the differential is the bracket with the cut-off action**, when the cut-off
is one near the supports. -/
theorem ceDifferential_eq_poissonBracket {χ : M → ℝ} (hχ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ χ)
    (hχc : HasCompactSupport χ) {C : Set M} (h1 : ∀ x ∈ C, χ =ᶠ[𝓝 x] 1)
    (hA : IsClassicalObservable U p A) {m : ℕ}
    (hC : ∀ j ≤ m + 1, distSupport (A j) ⊆ univ.pi fun _ => C) :
    T.ceDifferential A m = T.poissonBracket (T.cutoffPairing χ) A m := by
  have hJ := cutoffPairing_mem (T := T) hχ hχc
  have hJ2 := hasSmoothFirstDerivative_cutoffPairing (T := T) hχ
  rw [T.ceDifferential_eq_coderivation, poissonBracket_eq_coderivation hJ hJ2 hA]
  refine onSmooth_congr fun w hw => Finset.sum_congr rfl fun r _ =>
    Finset.sum_congr rfl fun π _ => ?_
  have hr := Finset.mem_antidiagonal.mp r.2
  have hu := ((hw.degreeTwist 1).castKernel hr.symm).reindex π
  simp only [coderivationArray, zero_add]
  refine (hA.isDistribution _).apply_congr (hA.hasCompactSupportIn _).isCompact_distSupport
    ((T.isInsertion_bracket _).isSmoothKernel_applyFirst hu)
    ((isInsertion_hamiltonianField hJ hJ2 _).isSmoothKernel_applyFirst hu) fun y hy => ?_
  filter_upwards [((continuous_apply (Fin.castAdd r.1.2 (0 : Fin 1))).tendsto y).eventually
    (h1 _ (hC _ (by omega) hy (Fin.castAdd r.1.2 0) trivial)).eventually_nhds] with z hz
  funext γ
  rw [applyFirst_eq, applyFirst_eq,
    hamiltonianField_cutoffPairing hχ hχc hz (hu.firstSlice _ _)]

/-- On observables with common compact supports the differential is, up to a degree, the bracket
with an observable of degree zero. -/
theorem exists_cutoffPairing (S : Set (Jet T.bundle))
    (hS : ∀ k, ∃ C ⊆ (univ : Set M), IsCompact C ∧
      ∀ O ∈ S, distSupport (O k) ⊆ univ.pi fun _ => C) (N : ℕ) :
    ∃ J : Jet T.bundle, IsClassicalObservable univ 0 J ∧ HasSmoothFirstDerivative T.density J ∧
      ∀ O ∈ S, ∀ {V : Set M} {d : ℤ}, IsClassicalObservable V d O → ∀ j ≤ N,
        T.ceDifferential O j = T.poissonBracket J O j := by
  choose C _ hC hs using hS
  obtain ⟨χ, hχ, hχc, h1⟩ := exists_cutoff (n := n)
    ((Finset.range (N + 2)).isCompact_biUnion fun j _ => hC j)
  exact ⟨T.cutoffPairing χ, cutoffPairing_mem hχ hχc, hasSmoothFirstDerivative_cutoffPairing hχ,
    fun O hO _ _ h j hj => ceDifferential_eq_poissonBracket hχ hχc h1 h
      fun i hi => (hs i O hO).trans (pi_mono fun _ _ =>
        subset_biUnion_of_mem (u := C) (Finset.mem_coe.2 (Finset.mem_range.2 (by omega))))⟩

/-- **The differential keeps observables with smooth first derivative.** -/
theorem ceDifferential_mem_smoothObservables {U : TopologicalSpace.Opens M}
    (hA : A ∈ T.smoothObservables U p) : T.ceDifferential A ∈ T.smoothObservables U (p + 1) := by
  refine ⟨T.ceDifferential_mem hA.1, fun k => ?_⟩
  obtain ⟨J, hJ, hJ2, h⟩ := exists_cutoffPairing (T := T) {A}
    (fun j => by
      obtain ⟨C, -, hC, hs⟩ := hA.1.hasCompactSupportIn j
      exact ⟨C, subset_univ _, hC, fun O hO => by rw [hO]; exact hs⟩) (1 + k)
  rw [h A rfl hA.1 _ le_rfl]
  exact hasSmoothFirstDerivative_poissonBracket hJ hJ2 hA.1 hA.2 k

/-- **The differential is a derivation of the bracket.** -/
theorem ceDifferential_poissonBracket {U : TopologicalSpace.Opens M}
    (hA : A ∈ T.smoothObservables U p) (hB : B ∈ T.smoothObservables U q) :
    T.ceDifferential (T.poissonBracket A B) = T.poissonBracket (T.ceDifferential A) B +
      (p + 1).negOnePow • T.poissonBracket A (T.ceDifferential B) := by
  funext m
  have hAB := poissonBracket_mem hA.1 hA.2 hB.1
  obtain ⟨J, hJ, hJ2, h⟩ := exists_cutoffPairing (T := T) {A, B, T.poissonBracket A B}
    (fun j => by
      obtain ⟨C, -, hC, hs⟩ := hA.1.hasCompactSupportIn j
      obtain ⟨D, -, hD, ht⟩ := hB.1.hasCompactSupportIn j
      obtain ⟨K, -, hK, hu⟩ := hAB.hasCompactSupportIn j
      refine ⟨C ∪ D ∪ K, subset_univ _, (hC.union hD).union hK, fun O hO => ?_⟩
      rcases hO with rfl | rfl | rfl
      · exact hs.trans (pi_mono fun _ _ => subset_union_left.trans subset_union_left)
      · exact ht.trans (pi_mono fun _ _ => subset_union_right.trans subset_union_left)
      · exact hu.trans (pi_mono fun _ _ => subset_union_right)) (m + 1)
  rw [h _ (by simp) hAB m (Nat.le_succ m), poissonBracket_jacobi hJ hJ2 hA.1 hA.2 hB.1,
    Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
    poissonBracket_congr (fun j hj => (h A (by simp) hA.1 j hj).symm) (fun _ _ => rfl),
    poissonBracket_congr (A := A) (fun _ _ => rfl) (fun j hj => (h B (by simp) hB.1 j hj).symm),
    zero_add, one_mul]

end LInfinityTheory

end BVTheory
